import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 999917871512141912) (lf 57349)) (node (lf 86322065875085) (lf 1035926877187407924) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 134702523875376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 693636810953408534) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 1188989884648439812) (lf 10470121500) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8338730055520019054755) (lf 864793388808405050) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405487) (lf 675614717875765256) (lf 106115691405487) (lf 106115691405487)) (node (lf 134155788370116) (lf 7674593220167616217120) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288473613) (lf 136348770959432) (lf 3288473613) (lf 3288473613)) (node (lf 11745452195) (lf 704584) (lf 11745452195) (lf 11745452195)) (node (lf 1026937276964839618) (lf 7674737322161552801800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141303419363537) (lf 7305793449980110340134) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546515) (lf 116558702215196) (lf 10671546515) (lf 10671546515)) (node (lf 16174686381) (lf 9150666044325327929434) (lf 16174686381) (lf 16174686381)) (node (lf 5436465227) (lf 882806691430170636) (lf 5436465227) (lf 5436465227)) (node (lf 7449862207) (lf 108864000032838) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 2214846487) (lf 9150611980239078457396) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 134703328346180) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 999900282413105174) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 81000833945388945089052676) (lf 98965106786356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 12482953274) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421881) (lf 7674566185375712411656) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941351) (lf 7305766425083811184672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 14630871130) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059301) (lf 8043735291414593568844) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821735768159698950) (lf 5682263784414951669772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 7305703380186586021930) (lf 2023669) (lf 2023669))) (node (node (lf 12416458901) (lf 9150666010240467468316) (lf 12416458901) (lf 12416458901)) (node (lf 12148170915) (lf 1103473177297993736) (lf 12148170915) (lf 12148170915)) (node (lf 1071978771065200838) (lf 972854491232157708) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 3318163) (lf 130854232637544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 8486367065097252634678) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 5534653800828964536328) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 828750302701420570) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 12214255627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282355879) (lf 7822338327135587500096) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595480224) (lf 765686708410073096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738633) (lf 828753601907441700) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 1080989262411497483) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 1117009263874195540) (lf 7449485359) (lf 7449485359)) (node (lf 57729259986953) (lf 5903633720499123699724) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 999900284157935664) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 1026915279751938092) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 1103475376589717516) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 7305631310497920057364) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 999903577860980798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 12953329821) (lf 1116992771199778870) (lf 12953329821) (lf 12953329821)) (node (lf 12685058205) (lf 828743704423596040) (lf 12685058205) (lf 12685058205)) (node (lf 1876195) (lf 999900282681540634) (lf 1876195) (lf 1876195))) (node (node (lf 1302673) (lf 105558888153099) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 9150611986836148224064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55530505150531) (lf 1071957875511640072) (lf 55530505150531) (lf 55530505150531)) (node (lf 13503521126143398363182) (lf 828755801064947750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 1080983764853276758) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 7305631306099873546252) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121139304) (lf 104465953275966) (lf 8121139304) (lf 8121139304))) (node (node (lf 8043492070650799079562) (lf 819754093060210740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107957911) (lf 1103489671583268896) (lf 101717107957911) (lf 101717107957911)) (node (lf 48384216547348) (lf 7305793440084505690132) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162395) (lf 972886377069363270) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 103914654638221) (lf 9150503893848021368884) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639157) (lf 1103500667773452336) (lf 12416639157) (lf 12416639157)) (node (lf 4353854988144777773078) (lf 720658408717680662) (lf 4353854988144777773078) (lf 4353854988144777773078))) (node (node (lf 1138699) (lf 1116978477548142599) (lf 1138699) (lf 1138699)) (node (lf 55528894341157) (lf 9150449853951027707962) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309471) (lf 7305604282303086018568) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 765699904562872352) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 13691347020) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 136347495612488) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 936823494653067272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753663541456) (lf 7674737338654227218470) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 819742003734659206) (lf 119857237147676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174817457) (lf 131956831289446) (lf 16174817457) (lf 16174817457)) (node (lf 5302214727) (lf 972878683977744396) (lf 5302214727) (lf 5302214727)) (node (lf 7382745150) (lf 122058139484234) (lf 7382745150) (lf 7382745150)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 4228112411) (lf 837769591081353270) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 134703328591940) (lf 16711688377) (lf 16711688377)) (node (lf 122060556427474) (lf 855766397539041302) (lf 122060556427474) (lf 122060556427474))) (node (node (lf 112709673787525) (lf 12080734260) (lf 112709673787525) (lf 112709673787525)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389089) (lf 828752500516749320) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846502) (lf 855771897110446112) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 13690912844) (lf 97318390243469) (lf 97318390243469)) (node (lf 126457193447558) (lf 6272559594774731063308) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023651) (lf 101166479114282) (lf 2023651) (lf 2023651))) (node (node (lf 14564139157) (lf 9150395803058917769260) (lf 14564139157) (lf 14564139157)) (node (lf 12282388627) (lf 1103486371437723656) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 8191327223218675843084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 882809987549134910) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 100061330079798) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 6493884492663606050824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967062734) (lf 7674566195271317061658) (lf 14967062734) (lf 14967062734))) (node (node (lf 647185) (lf 1080963973643681803) (lf 647185) (lf 647185)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 4765294659) (lf 792708306174345224) (lf 4765294659) (lf 4765294659)) (node (lf 16040878251) (lf 855785095276511268) (lf 16040878251) (lf 16040878251))) (node (node (lf 29139004465171) (lf 1117019160485757030) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 57730333745221) (lf 8781325796003048243212) (lf 57730333745221) (lf 57730333745221)) (node (lf 974951) (lf 855780691190202416) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 8043735273822407524396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002839869819446395028) (lf 1103490769752735756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 828759098391920660) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 126452897726475) (lf 73735) (lf 73735)) (node (lf 1335331) (lf 9150566945342316298294) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 7674512142180183867400) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 7674728324857902694426) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 1080969471201902603) (lf 1433739) (lf 1433739)) (node (lf 101166882275464) (lf 13690830920) (lf 101166882275464) (lf 101166882275464)) (node (lf 55531042054213) (lf 7969849198544423469064) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 855785095410728998) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 102265050841116) (lf 14295408773) (lf 14295408773)) (node (lf 35737416605713) (lf 16107044950) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336164282380) (lf 720652913172807692) (lf 42336164282380) (lf 42336164282380)) (node (lf 1153058410315284696) (lf 104465953521726) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 837768491569725492) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 1103478676735262756) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8191246162823429537812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 936857581124190278) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 6936696433977169445004) (lf 119858847760436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526455) (lf 134703463465030) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 828752501456273430) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 614411) (lf 94562832187399) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 1026922976333332538) (lf 11611185315) (lf 11611185315)) (node (lf 864796144299262110) (lf 6125039683181291503624) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365607) (lf 882806692772347936) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9731940489) (lf 119855827861590) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 16107044936) (lf 26941055082509) (lf 26941055082509)) (node (lf 56629748359235) (lf 8191291192222633558024) (lf 56629748359235) (lf 56629748359235)) (node (lf 140753663295664) (lf 936839987327483942) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14563860629) (lf 126454307012636) (lf 14563860629) (lf 14563860629)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 8191210129628363997196) (lf 7449731143) (lf 7449731143)) (node (lf 141303889133760) (lf 999913478834339920) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 6375858207) (lf 8412553067204515938358) (lf 6375858207) (lf 6375858207)) (node (lf 34088820293674) (lf 16442523722) (lf 34088820293674) (lf 34088820293674)) (node (lf 122060489244826) (lf 7305793441184017317910) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 95118293049477) (lf 837769590141796363) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628540203047) (lf 9150611983537613340730) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744801) (lf 738665112659066888) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243941) (lf 7674737335355692335136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 16107044871) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 136353133035596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933166964805) (lf 7231790286609372577804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 7674737340853250474026) (lf 1859763) (lf 1859763))) (node (node (lf 14564139145) (lf 837764093523214380) (lf 14564139145) (lf 14564139145)) (node (lf 1482805) (lf 1103496267042521096) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 828747003763834900) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326217) (lf 8191246185913173721150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 4630814725) (lf 4630814725)) (node (lf 1297054836638056464) (lf 1080963973643829302) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12953559227) (lf 7969624018563054534664) (lf 12953559227) (lf 12953559227)) (node (lf 14966964382) (lf 828753601236353050) (lf 14966964382) (lf 14966964382))) (node (node (lf 647179) (lf 102263910219834) (lf 647179) (lf 647179)) (node (lf 11208532105) (lf 1035933474257289280) (lf 11208532105) (lf 11208532105)) (node (lf 14161584323) (lf 855785093397463048) (lf 14161584323) (lf 14161584323)) (node (lf 1851562) (lf 999900283352629284) (lf 1851562) (lf 1851562))) (node (node (lf 10182836931262867980292) (lf 8043555121041219354652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702695) (lf 8486529211176512684116) (lf 11879702695) (lf 11879702695)) (node (lf 48933703852041) (lf 7231817308207136849932) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798647) (lf 7969885249331675054128) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 1116987273641639980) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 1103478675661520916) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 891813891221798932) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 107759119450180) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122439) (lf 819740897712504843) (lf 1122439) (lf 1122439)) (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (node (lf 35738356211743) (lf 5903633718300100444168) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 891797395594592282) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 9328836680) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 116554004594760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 7305793433487435923464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856913489) (lf 936849888703545382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 1117024657037197398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510062301325) (lf 828753600296828940) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153058410180837560) (lf 972885284000301124) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143888187405) (lf 864790089333997620) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 134701181108260) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 936830093333495828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277089) (lf 999907975907491910) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622839) (lf 1103489673596534846) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 891813891356016662) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 112162668904506) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 7010483398720960593928) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 972878685319921696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 126452897726550) (lf 10805715081) (lf 10805715081)) (node (lf 26391299260428) (lf 1117018059967332424) (lf 26391299260428) (lf 26391299260428)) (node (lf 56630687948871) (lf 8781623031379431981064) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 936839988938145830) (lf 811091) (lf 811091))) (node (node (lf 12416376969) (lf 8855464061865049227292) (lf 12416376969) (lf 12416376969)) (node (lf 3557187603) (lf 1103463281693196296) (lf 3557187603) (lf 3557187603)) (node (lf 16040730831) (lf 7674737324360576057356) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 118759604682840) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 7822284278442500816950) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 134704670769240) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 891795196571336726) (lf 14832804045) (lf 14832804045))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144912193109417990) (lf 12885491776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197630113) (lf 747672309900558344) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243913) (lf 1071944679626981408) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 16643981323) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 9150621000632472748108) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 7969660049559096819724) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 891813893100847152) (lf 2007269) (lf 2007269))) (node (node (lf 972878684649324680) (lf 9150449846254446313516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 29140413874196) (lf 1103463281961631756) (lf 29140413874196) (lf 29140413874196)) (node (lf 1080978823360118928) (lf 7674539170375017906196) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260685) (lf 7969930293024530235454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 10805829789) (lf 116560447045686) (lf 10805829789) (lf 10805829789)) (node (lf 12953559221) (lf 5534689829625983565832) (lf 12953559221) (lf 12953559221)) (node (lf 6778806339) (lf 882806692369694746) (lf 6778806339) (lf 6778806339))) (node (node (lf 647215) (lf 1116994971498381370) (lf 647215) (lf 647215)) (node (lf 12416589989) (lf 126456722931776) (lf 12416589989) (lf 12416589989)) (node (lf 1017928977795809475) (lf 936849886690279432) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 62129856897071) (lf 7969885242734605287460) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408787) (lf 98966515908636) (lf 14295408787) (lf 14295408787)) (node (lf 12819226795) (lf 9150621005030519259220) (lf 12819226795) (lf 12819226795)) (node (lf 12175202411205714526218) (lf 6493974566855176880140) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781943) (lf 972874283515314224) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 136350985551916) (lf 120407194820755) (lf 120407194820755)) (node (lf 531458844581576726) (lf 1103490770423824406) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1744981) (lf 101165002719252) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 8191327254005001420868) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 85770967367708) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 8855473083357955145782) (lf 15235063971) (lf 15235063971)) (node (lf 34638576148527) (lf 675614715862499336) (lf 34638576148527) (lf 34638576148527)) (node (lf 57181383442468) (lf 7305649331493499338784) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 7600842271574581133446) (lf 1138760) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745468587) (lf 1035944469373550664) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 8191237149027105013768) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129789796432) (lf 1071957877524906022) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10256632915856606773254) (lf 10469572636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686383) (lf 136354072559706) (lf 16174686383) (lf 16174686383)) (node (lf 120960239378572) (lf 828755799320117260) (lf 120960239378572) (lf 120960239378572)) (node (lf 2007261) (lf 108863999787078) (lf 2007261) (lf 2007261))) (node (node (lf 15944663597068) (lf 98961818452020) (lf 15944663597068) (lf 15944663597068)) (node (lf 135801968320663) (lf 134701315325990) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 5903651740395191353366) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309861) (lf 8191327260602071187536) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 1071975465952804952) (lf 90117)) (node (lf 103914386186389) (lf 1080962874132201524) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361651826838) (lf 1103489672657010736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 828750302432985110) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1188989885118226438) (lf 1026906486007955484) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 5903651732698609958920) (lf 106115691405471) (lf 106115691405471)) (node (lf 134155788370084) (lf 747685506053357600) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5435957261) (lf 954875280517398604) (lf 5435957261) (lf 5435957261)) (node (lf 12550791339) (lf 125351037157448) (lf 12550791339) (lf 12550791339)) (node (lf 954875284410613892) (lf 7969885227341442498568) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 141303419363505) (lf 7674728331454972461094) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159251) (lf 9150539909450900865052) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 126459138850916) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 891813890684928012) (lf 5436465223) (lf 5436465223)) (node (lf 7919747166) (lf 1071965575314260038) (lf 7919747166) (lf 7919747166)))) (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 1103496271069052996) (lf 16711622837) (lf 16711622837)) (node (lf 423388398255423514) (lf 101165136936982) (lf 423388398255423514) (lf 423388398255423514))) (node (node (lf 81000834017446539126980612) (lf 98965375221812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 1035930175722405946) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421873) (lf 8191075019440519381000) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 855771895097180192) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 8486457149184428113996) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007486173379) (lf 5903624713299868942348) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007267) (lf 891813892698193962) (lf 2007267) (lf 2007267))) (node (node (lf 14563942549) (lf 810742495758942252) (lf 14563942549) (lf 14563942549)) (node (lf 12148170899) (lf 1103475376321282056) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 76972793872396) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 7305793463174249873470) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 9150449851752004452406) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 5682227753418909384712) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 7010483408616565243930) (lf 6376087639) (lf 6376087639))) (node (node (lf 139275) (lf 12214951990) (lf 139275) (lf 139275)) (node (lf 15503581351) (lf 9150503900445091135552) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 7674611221371986198536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66528037642313) (lf 7305658340891777351716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 1080989264223535204) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (node (lf 48933703852101) (lf 7010438364923710062604) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147495) (lf 101166881767472) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 1116987273641525292) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 1103478675124649996) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 7674566191972782178324) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 1071961172301643838) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893777) (lf 119858981978166) (lf 106113677893777) (lf 106113677893777)) (node (lf 12684992669) (lf 7231790284410349322248) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 855768596562296858) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 981890277923356683) (lf 1433745) (lf 1433745)) (node (lf 101166882275492) (lf 8855473088855513284672) (lf 101166882275492) (lf 101166882275492)) (node (lf 55531042021443) (lf 7231979435594699227144) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175194343) (lf 7305676356389798494246) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147990677) (lf 8412535038512355262492) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 1117012562409111638) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 720652911159541772) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121139288) (lf 936853188446388286) (lf 8121139288) (lf 8121139288))) (node (node (lf 8043618172539944263818) (lf 8043600170231632674868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015777091751) (lf 1103500666699710496) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734747664404) (lf 882786897804951572) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195163) (lf 108858631077958) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 121506840682637) (lf 116560312827956) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416639157) (lf 134701986414640) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 7674566193072293806102) (lf 1777753) (lf 1777753))) (node (node (lf 106507) (lf 810742494416699403) (lf 106507) (lf 106507)) (node (lf 55528894275589) (lf 918836583665827898) (lf 55528894275589) (lf 55528894275589)) (node (lf 7084410014100092207262) (lf 693629114372014088) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029942616135) (lf 7305703374689027883040) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 981901276059746388) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 14630469704) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276964839556) (lf 972852292208902152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140753663541424) (lf 7969885243834116915238) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10805764245) (lf 8486484144393913319452) (lf 10805764245) (lf 10805764245)) (node (lf 16174686353) (lf 136354877866086) (lf 16174686353) (lf 16174686353)) (node (lf 6375989323) (lf 999900281742016524) (lf 6375989323) (lf 6375989323)) (node (lf 17249018097) (lf 12348883018) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 6375596059) (lf 7822257256844736544822) (lf 6375596059) (lf 6375596059)) (node (lf 2039993) (lf 1103496271203270726) (lf 2039993) (lf 2039993)) (node (lf 999920078253867162) (lf 7674701301061115166742) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 95118293082253) (lf 1026919677798285323) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 7231862342004387381256) (lf 141300197744825) (lf 141300197744825)) (node (lf 1071983720075411622) (lf 8781505950983259668512) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 1117004865827684428) (lf 103915728511117) (lf 103915728511117)) (node (lf 126457663250566) (lf 6493920523659648335884) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023635) (lf 855777392655319082) (lf 2023635) (lf 2023635))) (node (node (lf 12416458889) (lf 819749695013699628) (lf 12416458889) (lf 12416458889)) (node (lf 12550824099) (lf 1103489669972656136) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 972854492306014220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 891817184790626366) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 35736342749213) (lf 12214403126) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844155546) (lf 828739306377019400) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610177917086) (lf 720660609754202138) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 90119) (lf 1116992772475125814) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 9150539929242110165056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730115) (lf 7674638242969750470664) (lf 5033730115) (lf 5033730115)) (node (lf 1949922) (lf 891813892295540772) (lf 1949922) (lf 1949922))) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 48933166948361) (lf 5903651734897633214476) (lf 48933166948361) (lf 48933166948361)) (node (lf 974935) (lf 7305793455477668479024) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897410068490) (lf 116559775957036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857884217955877012) (lf 1103496267310956556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 792714905257377812) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 891820485338775620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 774704900767711243) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 7969660047360073564168) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 882790196339834906) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 1116998270033264704) (lf 1695883) (lf 1695883)) (node (lf 101166882259080) (lf 1035940071326974024) (lf 101166882259080) (lf 101166882259080)) (node (lf 55531042086981) (lf 8191210127429340741640) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911023) (lf 882806693175001126) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670933) (lf 9150422815860589019164) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446957) (lf 16643981398) (lf 62126769446957) (lf 62126769446957)) (node (lf 43985633050636) (lf 8781370831999322030092) (lf 43985633050636) (lf 43985633050636)) (node (lf 1153058410315284664) (lf 891820490707484740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888236565) (lf 8043618184630142189620) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669479) (lf 1103490771363348516) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 891794097059708948) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178785) (lf 8191327255104513048646) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 8117288054694580748428) (lf 8855419039062914973748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 136902151184567) (lf 134704134553680) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 828753600967917590) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1155211) (lf 94567328710700) (lf 1155211) (lf 1155211)) (node (lf 12148056227) (lf 1080966172667084858) (lf 12148056227) (lf 12148056227)) (node (lf 864796144030826654) (lf 6272613635771236352008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 891813892027105312) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 1106006) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309604) (lf 16643981384) (lf 26391299309604) (lf 26391299309604)) (node (lf 47834058006599) (lf 936823496263729160) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 91266445033510) (lf 974947) (lf 974947))) (node (node (lf 10805764233) (lf 131951865233436) (lf 10805764233) (lf 10805764233)) (node (lf 3691421747) (lf 9150666049822886068324) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 855760901994168332) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 114361558171728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 10805829787) (lf 8486340043499488362550) (lf 10805829787) (lf 10805829787)) (node (lf 34088820293658) (lf 1103500669920936016) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832853205) (lf 882787997316579350) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093893) (lf 864791188308672523) (lf 112710479093893) (lf 112710479093893)) (node (lf 10846928735012479320070) (lf 9150666026733141884986) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171361) (lf 828753600028393480) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 7969885240535582031904) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 16107044875) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123788) (lf 8486529206778466173004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259987013) (lf 7305577262904345001996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 891806191687614506) (lf 1728691) (lf 1728691))) (node (node (lf 828750302433935496) (lf 102266124582956) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 29140413874196) (lf 1103500665089097736) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178579089) (lf 7010456383720266088468) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 891817186803892286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 1297071879269629980) (lf 1116992771199664182) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12685107381) (lf 8190984947447971807240) (lf 12685107381) (lf 12685107381)) (node (lf 122610177917086) (lf 7305658335394219212826) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 385031) (lf 12483387450) (lf 385031) (lf 385031)) (node (lf 12416589991) (lf 1116998268757917760) (lf 12416589991) (lf 12416589991)) (node (lf 15235326147) (lf 882806691161735176) (lf 15235326147) (lf 15235326147)) (node (lf 15973761194) (lf 101166076461092) (lf 15973761194) (lf 15973761194))) (node (node (lf 10182981046450943836164) (lf 94568469331996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 8855464092651374805076) (lf 12819243183) (lf 12819243183)) (node (lf 57729796874249) (lf 7305604284502109274124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986667575) (lf 891809490222497840) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 119858310889516) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 1103489670777962516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 101165002473492) (lf 14698569923) (lf 14698569923)) (node (lf 3326229) (lf 7969930296323065118788) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1237127) (lf 1237127)) (node (lf 3422904355) (lf 8486529194683838267446) (lf 3422904355) (lf 3422904355)) (node (lf 4362592311) (lf 828744803935240200) (lf 4362592311) (lf 4362592311)) (node (lf 55531981545509) (lf 936833391868379162) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433759) (lf 119855827861576) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 981901273039798344) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117111747289283) (lf 882780298721918984) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856913457) (lf 972878685722574886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 9150449837458353291292) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678096) (lf 125358956118106) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121509793800333) (lf 7305658327697637818380) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105589) (lf 999906881764573252) (lf 2105589) (lf 2105589))) (node (node (lf 144131132739452940) (lf 864790090273521716) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105015642742935) (lf 134702523793446) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 972858890352525332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326241) (lf 1071965570348154950) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 136351522422836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526453) (lf 1103500668712976446) (lf 12953526453) (lf 12953526453)) (node (lf 16644776148) (lf 101165136691222) (lf 16644776148) (lf 16644776148))) (node (node (lf 42334217707533) (lf 1116987274648551468) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185285) (lf 9150503897146556252218) (lf 11611185285) (lf 11611185285)) (node (lf 4362584112) (lf 7231844327605877866504) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 999900283084193824) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 136348770959446) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 1080990361923141704) (lf 97318390292645) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 999873891047030792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 972868785957175334) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 9150611967044938924060) (lf 14563860617) (lf 14563860617)) (node (lf 3959873587) (lf 1103464381204840456) (lf 3959873587) (lf 3959873587)) (node (lf 14966972615) (lf 7969885229540465754124) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 1071975470918910040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 864791189785149494) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648939) (lf 134705073422430) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832803997) (lf 936831192845123606) (lf 14832803997) (lf 14832803997))) (node (node (lf 7526974222789667537028) (lf 100064618528822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 88859811120685952352403462) (lf 1026926274868215872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7121298999747529801888) (lf 7674593206973476683784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755017) (lf 936836690403262496) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 9150666036628746534988) (lf 3288719403) (lf 3288719403)) (node (lf 44535120453641) (lf 8191020978444014092300) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 101166881521712) (lf 2007253) (lf 2007253))) (node (node (lf 972878685320429704) (lf 94563771940908) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3557064724) (lf 1103466580496564236) (lf 3557064724) (lf 3557064724)) (node (lf 1080978823360118928) (lf 828750302298767380) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3293453) (lf 936853183077679166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 106113677910173) (lf 12214517814) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953559213) (lf 5682263782215928414216) (lf 12953559213) (lf 12953559213)) (node (lf 6913024067) (lf 891813891624452122) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 105562176553024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 131954281152576) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 972878683709308936) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 891802893152731172) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339626131) (lf 9150395794262824747036) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 9150666041026793046100) (lf 16040452267) (lf 16040452267)) (node (lf 12175256455500821782538) (lf 828750301761896460) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136356019617974) (lf 8781623053369664536624) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120409073901723) (lf 9150611975841031946284) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581478422) (lf 1103500666028621846) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 46734814781461) (lf 1071957876316946452) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 972885278631592004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188959098322862084) (lf 85771235803164) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11476983971) (lf 9150666024534118629430) (lf 11476983971) (lf 11476983971)) (node (lf 4228341815) (lf 7674521149379438624776) (lf 4228341815) (lf 4228341815)) (node (lf 55531914428452) (lf 738678306798600224) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1187857) (lf 125353654517832) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 1080980466318344264) (lf 102815948431523) (lf 102815948431523)) (node (lf 117111747289221) (lf 882780300735184904) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129789796400) (lf 7305766428382346068006) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10256777031044682629126) (lf 1026906483658915868) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607919) (lf 8486529214475047567450) (lf 132504104607919) (lf 132504104607919)) (node (lf 120960037978252) (lf 7305676342096147333132) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007229) (lf 936857586492899398) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397525) (lf 981883680853655604) (lf 88521223397525) (lf 88521223397525)) (node (lf 7010591510958326464662) (lf 1103478677137915946) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 828747003898052630) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 972891875701358672) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 103914386186381) (lf 1116991671688036404) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653868811560468630) (lf 1103490772168654896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 7010483406417541988374) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1122437) (lf 1026906483658555403) (lf 1122437) (lf 1122437)) (node (lf 29140078338083) (lf 8412580091001303466042) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691372703) (lf 828747002958528520) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099004218327990436) (lf 7305676353091263610912) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731785) (lf 981896878281670732) (lf 2214731785) (lf 2214731785)) (node (lf 12550758563) (lf 126450683002952) (lf 12550758563) (lf 12550758563)) (node (lf 1026932878448541828) (lf 8191246156226359771144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507191877809) (lf 882796793409601574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 10469687324) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607917) (lf 131956697071716) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376005711) (lf 101164465602572) (lf 6376005711) (lf 6376005711)) (node (lf 7919747134) (lf 114361557975114) (lf 7919747134) (lf 7919747134)))) (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 1581241) (lf 1103500669115629636) (lf 1581241) (lf 1581241)) (node (lf 122610379350171) (lf 1071957876451164182) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017453136196747268) (lf 12080021511) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125906229502117) (lf 1116994970223034426) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 720650714149552136) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805189808295) (lf 7674701306558673305632) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 15301640199) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460059277) (lf 8855392030659290234956) (lf 103915460059277) (lf 103915460059277)) (node (lf 113263053914246) (lf 6051198665889813790732) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007251) (lf 101166478868522) (lf 2007251) (lf 2007251))) (node (node (lf 12416360585) (lf 8043591158634331406380) (lf 12416360585) (lf 12416360585)) (node (lf 12550856883) (lf 1103478674856214536) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 8191291194421656813580) (lf 62127843434573) (lf 62127843434573)) (node (lf 3350935) (lf 7674728344649111994430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 918834384642572342) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 5903588682303826657288) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087631) (lf 7231844337501482516506) (lf 6376087631) (lf 6376087631))) (node (node (lf 253969) (lf 1026920777309929483) (lf 253969) (lf 253969)) (node (lf 15503646887) (lf 954868679890862144) (lf 15503646887) (lf 15503646887)) (node (lf 9445602263833815416992) (lf 828759097586614280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13282160193960349040712) (lf 828755800930730020) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 1117018060974129252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 8855419056655101018196) (lf 4228243499) (lf 4228243499)) (node (lf 57729796874309) (lf 7305586270103599759372) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 112161729380396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 134702523580428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 828753600833699860) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 891820483325509700) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 12953329809) (lf 8412697182392592056374) (lf 12953329809) (lf 12953329809)) (node (lf 7084401006900703232156) (lf 7305577260705321746440) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 855768598575562778) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 12885426187) (lf 1695889) (lf 1695889)) (node (lf 96768164659336) (lf 9150666030031676768320) (lf 96768164659336) (lf 96768164659336)) (node (lf 46734412161093) (lf 7305766411889671651336) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194319) (lf 828759099599880230) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 9150404801462079504412) (lf 14295474325) (lf 14295474325)) (node (lf 35737416622125) (lf 15301640278) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 7674566187574735667212) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121024600) (lf 972881985465417790) (lf 8121024600) (lf 8121024600))) (node (node (lf 8043618171440365453450) (lf 100067638165556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015777091735) (lf 134700912672800) (lf 105015777091735) (lf 105015777091735)) (node (lf 48384216432660) (lf 7674737328758622568468) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244315) (lf 7969930297422576746566) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 548871) (lf 548871)) (node (lf 103914386137229) (lf 12080300084) (lf 103914386137229) (lf 103914386137229)) (node (lf 136901614297269) (lf 134702926594110) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603593) (lf 720658410730946582) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 221195) (lf 819749699509993516) (lf 221195) (lf 221195)) (node (lf 10773132750418740527108) (lf 102260353335354) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144299327662) (lf 7674539163777948139528) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029942616103) (lf 792721502327144480) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 15301640264) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 74773770616840) (lf 1630279) (lf 1630279)) (node (lf 132507124760752) (lf 891803992664358950) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659209) (lf 9150566931048665137180) (lf 10134659209) (lf 10134659209)) (node (lf 132504104607889) (lf 136355548954736) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731147) (lf 101164465848332) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 130854232637514) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 4228112407) (lf 837769592020877366) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 1103500669249847366) (lf 1531963) (lf 1531963)) (node (lf 122060556427418) (lf 7969849206241004863510) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 112710479126669) (lf 1080962874132037643) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 738665110645800968) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 7305793446681575456800) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3422724115) (lf 15436144742) (lf 3422724115) (lf 3422724115)) (node (lf 103915460010125) (lf 119860458373196) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035941177349128326) (lf 828743704692031500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7305793452179133595690) (lf 2023603) (lf 2023603))) (node (node (lf 14563942537) (lf 100067101294636) (lf 14563942537) (lf 14563942537)) (node (lf 12550824083) (lf 1103490769484300296) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226540220432) (lf 999876090070286348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3260681) (lf 7674737351848366751806) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 2483200005) (lf 2483200005)) (node (lf 35736342732817) (lf 1026920777310076982) (lf 35736342732817) (lf 35736342732817)) (node (lf 846779546229620890) (lf 7305541231908302716936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967062686) (lf 828752501724708890) (lf 14967062686) (lf 14967062686))) (node (node (lf 253963) (lf 864793387331960843) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 981890277923536960) (lf 11879637157) (lf 11879637157)) (node (lf 5033746499) (lf 7969786148149640167432) (lf 5033746499) (lf 5033746499)) (node (lf 15973761194) (lf 936849888569327652) (lf 15973761194) (lf 15973761194))) (node (node (lf 46732801187861) (lf 1117024657037197319) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (node (lf 57729259970569) (lf 828747003226963980) (lf 57729259970569) (lf 57729259970569)) (node (lf 974903) (lf 882802290967740464) (lf 974903) (lf 974903))) (node (node (lf 102815008792731) (lf 9150539918246993887276) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424645268) (lf 134699570495500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 855785094202769428) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 8781541999571487998020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 810733698323546123) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 4362592315) (lf 8191020976244990836744) (lf 4362592315) (lf 4362592315)) (node (lf 1859779) (lf 891797393581326362) (lf 1859779) (lf 1859779))) (node (node (lf 1302663) (lf 116553870278663) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 1080976068271767624) (lf 1400875) (lf 1400875)) (node (lf 55531042021381) (lf 855758702970912776) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080995317645164718) (lf 891813892429758502) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626117) (lf 864776895194464284) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446929) (lf 1080989262411497558) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301381) (lf 828752500785184780) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445854497302812229816) (lf 107764488159300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888236557) (lf 102266661453876) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802102669463) (lf 1103496268921569316) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 936830091722833940) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 972886378143219782) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515703) (lf 134704671424600) (lf 1515703) (lf 1515703)) (node (lf 1549287205854937160) (lf 7305658333195195957270) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 1269899) (lf 94567328825388) (lf 1269899) (lf 1269899)) (node (lf 15369281699) (lf 1116994970222919738) (lf 15369281699) (lf 15369281699)) (node (lf 860289795624386718) (lf 6493974564656153624584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 4353927054535982596166) (lf 101165807779872) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 11879456909) (lf 704523) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309580) (lf 1035953265466703944) (lf 26391299309580) (lf 26391299309580)) (node (lf 56630687899719) (lf 8191327221019652587528) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 1071947978161864742) (lf 974931) (lf 974931))) (node (node (lf 12416458903) (lf 136349911810076) (lf 12416458903) (lf 12416458903)) (node (lf 3959857203) (lf 9150666050922397696102) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 7305793435686459179020) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 1071971072872398928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 9150422830154240180278) (lf 10805829783) (lf 10805829783)) (node (lf 34088820228122) (lf 134704133898320) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832853197) (lf 7674737329858134196246) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 864791193341919286) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144907794593103878) (lf 954868679756546112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557105825) (lf 7231871349203642138632) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498697) (lf 891800694129475616) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (node (lf 846771849111306380) (lf 8855464088253328293964) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 40136939708425) (lf 666609715630997516) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019663920054450) (lf 8781541985277836836906) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972865490509791368) (lf 9150422824656682041388) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557179428) (lf 134699302060040) (lf 3557179428) (lf 3557179428)) (node (lf 131955422773452) (lf 7231817312605183361044) (lf 131955422773452) (lf 131955422773452)) (node (lf 3195149) (lf 8781541996272953114686) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 1297071879269629968) (lf 7822338321638029361206) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12685107373) (lf 630578721601978376) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 7305676349792728727578) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 1026922976333217803) (lf 385055) (lf 385055)) (node (lf 11879637129) (lf 119859653066816) (lf 11879637129) (lf 11879637129)) (node (lf 14161600707) (lf 891813890416492552) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 7969849213937586257956) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 57730333745161) (lf 7674539165976971395084) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130791) (lf 7969930285327948841008) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 279253416822489110) (lf 1103500665894404116) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14698569875) (lf 936849887495585812) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 8191291225207982391364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 8855464076158700388406) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 7231799291609604079624) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 8191327230915257237530) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695903) (lf 589831) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 14227767368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125907840311491) (lf 7674728314962298044424) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856716849) (lf 999900283486847014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 918820090991411228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (node (lf 120960239378628) (lf 747674508923813900) (lf 120960239378628) (lf 120960239378628)) (node (lf 2105565) (lf 107764488405060) (lf 2105565) (lf 2105565))) (node (node (lf 17594132414484) (lf 105565196386356) (lf 17594132414484) (lf 17594132414484)) (node (lf 135802505322663) (lf 1103489671985922086) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 999880488116797460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195173) (lf 114356189265994) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 8486529193584326639668) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 134702925938750) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 936849887629803542) (lf 1794139) (lf 1794139))) (node (node (lf 42334217805837) (lf 819754097288069172) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (node (lf 4362584096) (lf 7305631303900850290696) (lf 4362584096) (lf 4362584096)) (node (lf 127008828350631) (lf 101165808025632) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 14630838362) (lf 14026940553) (lf 14026940553)) (node (lf 103915728511147) (lf 1117019159478976584) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217785703672605851654) (lf 1071931485487693832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 999890383721447462) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 8855473069064303984668) (lf 14564139159) (lf 14564139159)) (node (lf 12282405043) (lf 1103469878763061256) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 891789699013197836) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 122058139566174) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 134706147213416) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 972859989864153110) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046280383705464964) (lf 981884783653765174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282290339) (lf 1080969471201968192) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545776) (lf 7969741112153366380552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66528037642341) (lf 8781587015776552484896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 1035953267681312868) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 981901273039814740) (lf 3288719399) (lf 3288719399)) (node (lf 57730333745223) (lf 666609717644263436) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007221) (lf 936849889374634032) (lf 2007221) (lf 2007221))) (node (node (lf 972878685320413320) (lf 981879282807144492) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103915996995749) (lf 1103469879031496716) (lf 103915996995749) (lf 103915996995749)) (node (lf 131955422773392) (lf 7010483405318030360596) (lf 131955422773392) (lf 131955422773392)) (node (lf 3326221) (lf 8191327250706466537534) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 12953329823) (lf 1026920777310191670) (lf 12953329823) (lf 12953329823)) (node (lf 12953559197) (lf 5903624711100845686792) (lf 12953559197) (lf 12953559197)) (node (lf 6913024035) (lf 101165405126682) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187979) (lf 954868679756480523) (lf 1187979) (lf 1187979)) (node (lf 12416491657) (lf 136352327729216) (lf 12416491657) (lf 12416491657)) (node (lf 42336097181763) (lf 999900281473581064) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449927759) (lf 936838889426518052) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670547) (lf 6863008536317934354460) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 14630469718) (lf 12819226791) (lf 12819226791)) (node (lf 12175256455500754599946) (lf 7010483400919983849484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 882809992917844030) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 9150620983040286703660) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091763) (lf 134700241584150) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 8191210134026410508308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 999906876395864132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205138888510980100) (lf 981870490002604060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12013887651) (lf 864793387868880954) (lf 12013887651) (lf 12013887651)) (node (lf 96111964126363120197550110) (lf 7969669054559328321544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57181383196708) (lf 828753601639006240) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1140957193) (lf 126453166161992) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 1117009263874179144) (lf 11611234467) (lf 11611234467)) (node (lf 125907840311429) (lf 8781532959386884407304) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129789599792) (lf 855775195645329446) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10256777044239291965446) (lf 1035913683047874588) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953460909) (lf 8855464095949909688410) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989720716) (lf 828759097855049740) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1810621) (lf 972886383511928902) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397517) (lf 12080185396) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925158) (lf 1103496269324222506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 7010456384819777716246) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 8781623070961850581072) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 121506572230797) (lf 112162266251316) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288719541) (lf 1103496269726875696) (lf 106115288719541) (lf 106115288719541)) (node (lf 4353854988144777773126) (lf 7305631311597431685142) (lf 4353854988144777773126) (lf 4353854988144777773126))) (node (node (lf 1187977) (lf 1080949679992307723) (lf 1187977) (lf 1187977)) (node (lf 55528894275619) (lf 8486367067296275890234) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309487) (lf 7231817306008113594376) (lf 105015911309487) (lf 105015911309487)) (node (lf 134155788124324) (lf 7674611234566125731872) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288473609) (lf 13690830859) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 131948912230472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026937276495052932) (lf 891787499989942280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141303419117745) (lf 891803990651093030) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 100615985488019) (lf 1116978477548617756) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460881) (lf 136354743648356) (lf 12953460881) (lf 12953460881)) (node (lf 7449747535) (lf 936849886958714892) (lf 7449747535) (lf 7449747535)) (node (lf 7919616062) (lf 118759604551754) (lf 7919616062) (lf 7919616062)))) (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 2080595991) (lf 9150666023434607001652) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 1103503967650562116) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 7305766419586253045782) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 95117487743109) (lf 12080021515) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 8486484160886587736122) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 8781370829800298774536) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846534) (lf 8191210140623480274976) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 9150539935839179931724) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035941177349128326) (lf 6124985642184786214924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 936849888971980842) (lf 2007219) (lf 2007219))) (node (node (lf 14563844233) (lf 98967589650476) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 134702523547656) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 936825695286984716) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 7969876249829001691198) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 954863182198407222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844221098) (lf 6124949611188743929864) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6376054863) (lf 7305631313796454940698) (lf 6376054863) (lf 6376054863))) (node (node (lf 385041) (lf 1035927978913873974) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 8043735284817523802176) (lf 127005875298467) (lf 127005875298467)) (node (lf 1597507) (lf 7231916385199915925512) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028488) (lf 828759099465662500) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1220629) (lf 1117018061242564708) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 9150566961834990714964) (lf 7449468971) (lf 7449468971)) (node (lf 44535120437257) (lf 675616916899020812) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 7305766433879904206896) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 9150503889449974857772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424759956) (lf 1103489670241091596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 747678908983590932) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7674737355146901635140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 864779649745649808) (lf 8855419040162426601526) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1564735) (lf 666607516607741960) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 7305793443383040573466) (lf 1892579) (lf 1892579))) (node (node (lf 1302667) (lf 1035933476472012864) (lf 1302667) (lf 1302667)) (node (lf 101166211170440) (lf 112155958018120) (lf 101166211170440) (lf 101166211170440)) (node (lf 55530505183301) (lf 7674701293364533772296) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194287) (lf 8781442903887011250214) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 7084387479601361141788) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446959) (lf 15435874390) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 8191075021639542636556) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775325369) (lf 999903583229689918) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618172539877081226) (lf 9150404814656219037748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505339063) (lf 1103475378200330276) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 7969885233938512265236) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 121506572181645) (lf 1116991671688151092) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526455) (lf 134703329247300) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 8781370837496880168982) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 352267) (lf 837764092583575563) (lf 352267) (lf 352267)) (node (lf 10773348923200854310916) (lf 12482838586) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144299327646) (lf 693629116385280008) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731273252903) (lf 855785095008075808) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 14228217940) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 15435874376) (lf 24741897609229) (lf 24741897609229)) (node (lf 47833655337027) (lf 7969930263337716285448) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153054011731607728) (lf 8781541983078813581350) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12416376981) (lf 125354795368476) (lf 12416376981) (lf 12416376981)) (node (lf 8855301943827497320592) (lf 8855473108646722584676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989319) (lf 855760899980902412) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 972891881070067792) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (node (lf 34638576050203) (lf 134703462809670) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960977617050) (lf 8191210135125922136086) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 112711552868493) (lf 1116991672695062580) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724199971) (lf 136351925076026) (lf 30239724199971) (lf 30239724199971)) (node (lf 141300197744817) (lf 7674584199774221926408) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 882793494874718240) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5570207763) (lf 15435874315) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580123812) (lf 125358016593996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535120453701) (lf 7010429357724455305228) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 891806189674348586) (lf 1859795) (lf 1859795))) (node (node (lf 14564139169) (lf 9150404810258172526636) (lf 14564139169) (lf 14564139169)) (node (lf 6863008549520194945170) (lf 134699301814280) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540187664) (lf 675621314945531924) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293449) (lf 7969885257028256448574) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 10625612834976808796176) (lf 1035927976699035702) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 855786745484361882) (lf 630578719588712456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610177917086) (lf 7305649328194964455450) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 385035) (lf 954865384912748602) (lf 385035) (lf 385035)) (node (lf 12416508069) (lf 12885606464) (lf 12416508069) (lf 12416508069)) (node (lf 13356277955) (lf 792708308187611144) (lf 13356277955) (lf 13356277955)) (node (lf 1949866) (lf 972878685588357156) (lf 1949866) (lf 1949866))) (node (node (lf 46732801122309) (lf 774704902646890524) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (node (lf 57730333810761) (lf 7010456379322219577356) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798679) (lf 7674737344151785357360) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 11543429164) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 1103472078591655956) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 882806691967041556) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 936856480001900612) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (node (lf 35738356211759) (lf 666607518621007880) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859747) (lf 7674737332057157451802) (lf 1859747) (lf 1859747))) (node (node (lf 1433735) (lf 116557292929096) (lf 1433735) (lf 1433735)) (node (lf 25841543503907) (lf 1117004865827602504) (lf 25841543503907) (lf 25841543503907)) (node (lf 97926090784102505085681668) (lf 8781505937789120135176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974385) (lf 101166210433062) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 8043645193033766928412) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 1117019159478976598) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 7674584201973245181964) (lf 114912724033677) (lf 114912724033677)) (node (lf 1121531563521802424) (lf 936856486981271620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 9150422829054728552500) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 1103500666968145956) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 81370840383508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244321) (lf 8781623065464292442182) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 548883) (lf 548883)) (node (lf 8117414157133615939724) (lf 126455917625396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622839) (lf 16443179112) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486510664) (lf 882806692101259286) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 1400971) (lf 11543085067) (lf 1400971) (lf 1400971)) (node (lf 125906229436579) (lf 7822338323837052616762) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (node (lf 4353927054535982596134) (lf 936849888300892192) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14026940557) (lf 1138774) (lf 14026940557) (lf 14026940557)) (node (lf 24741830492172) (lf 1080989262411497544) (lf 24741830492172) (lf 24741830492172)) (node (lf 56630687883331) (lf 972852293282758664) (lf 56630687883331) (lf 56630687883331)) (node (lf 974899) (lf 8191291208715307974694) (lf 974899) (lf 974899))) (node (node (lf 14563942551) (lf 8486529180390187106332) (lf 14563942551) (lf 14563942551)) (node (lf 3557187619) (lf 1103458883646619656) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 891789696999931916) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 999917876880851032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 864791188845625398) (lf 12819112095) (lf 12819112095)) (node (lf 32438948806682) (lf 1103512764549021776) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832853149) (lf 7969885235038023893014) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552966797) (lf 100064618414134) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912192639614982) (lf 105558888218688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115288670369) (lf 7305658325498614562824) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642343) (lf 936836688792600608) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580074636) (lf 9150611993433217990732) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48933703852103) (lf 7674512144379207122956) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040053) (lf 999892582744703018) (lf 2040053) (lf 2040053))) (node (node (lf 972878685320429716) (lf 864785691287486508) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3557179412) (lf 1103512759717183496) (lf 3557179412) (lf 3557179412)) (node (lf 114912791199888) (lf 7305604288900155785236) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244301) (lf 104460584566846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1297071879269613584) (lf 112162400469046) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12685107357) (lf 8781280757807751200776) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 828759098794573850) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 1080966172666970123) (lf 647199) (lf 647199)) (node (lf 12416508041) (lf 125357211287616) (lf 12416508041) (lf 12416508041)) (node (lf 15235342531) (lf 101164197167112) (lf 15235342531) (lf 15235342531)) (node (lf 7584211047) (lf 7674737337554715590692) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 810733699665920028) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 8855473099850629562452) (lf 11745452199) (lf 11745452199)) (node (lf 99739700883462732043010058) (lf 6272613637970259607564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 936845486496284720) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (node (lf 531458844581576742) (lf 1103489670912180246) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 981901281160872082) (lf 999900282278887444) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 936856481612562500) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 954848892238331932) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 9150611981338590085174) (lf 11476967587) (lf 11476967587)) (node (lf 4362592287) (lf 7305586267904576503816) (lf 4362592287) (lf 4362592287)) (node (lf 57181383442500) (lf 999883786651680794) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1695919) (lf 1105992) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 1026937269984591944) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377182403) (lf 7969876220142187741192) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454063665) (lf 101166210678822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 954848888547246108) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 131956025983066) (lf 12953460911) (lf 12953460911)) (node (lf 114362968211596) (lf 747674510937079820) (lf 114362968211596) (lf 114362968211596)) (node (lf 2105533) (lf 1071964475802632260) (lf 2105533) (lf 2105533))) (node (node (lf 17594132414476) (lf 9150449850652492824628) (lf 17594132414476) (lf 17594132414476)) (node (lf 135802505322647) (lf 1103500667102363686) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834291348) (lf 1071938082557460500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227941) (lf 118754235842634) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 2214846491) (lf 8855464075059188760628) (lf 2214846491) (lf 2214846491)) (node (lf 1515701) (lf 1103490773510832196) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 972878684648833046) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 80999653353768227677749252) (lf 864790088797028363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 9150539925943575281722) (lf 12148056197) (lf 12148056197)) (node (lf 4362469408) (lf 720650712136286216) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941383) (lf 1071957877122252832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 1117024657037197384) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768226848774) (lf 5534689831825006821388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 64877763379250) (lf 828759099868315690) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10805747849) (lf 9150620974244193681436) (lf 10805747849) (lf 10805747849)) (node (lf 12550840499) (lf 1103472077786349576) (lf 12550840499) (lf 12550840499)) (node (lf 16040845519) (lf 8781541968785162420236) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 1071978769453793374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 8412580088802280210486) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276715) (lf 5460866824533992112136) (lf 105015911276715) (lf 105015911276715)) (node (lf 995415378645057692) (lf 999881587628425238) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 7527046286980976582794) (lf 12214919222) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15503515811) (lf 1116998268757803072) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 747672311913824264) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454227529) (lf 8191327234213792120864) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161207443) (lf 1035953267949748324) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 14227783764) (lf 4228259887) (lf 4228259887)) (node (lf 48933166964745) (lf 8781316788803793485836) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 972878686393663536) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 1103472078054785036) (lf 103915996995733) (lf 103915996995733)) (node (lf 131955422757008) (lf 7231844334202947633172) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162383) (lf 972881980096708670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 10805813393) (lf 1035927976699150390) (lf 10805813393) (lf 10805813393)) (node (lf 12685058221) (lf 6124985639985762959368) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 105562176667712) (lf 1187975) (lf 1187975)) (node (lf 12416589961) (lf 8855464081656258527296) (lf 12416589961) (lf 12416589961)) (node (lf 55530236715075) (lf 101164197412872) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449927727) (lf 972867686445547556) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283283) (lf 7084369465202851627036) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 1035947767908483158) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 7231844329804901122060) (lf 1679437) (lf 1679437)) (node (lf 66528373178456) (lf 891817192172601406) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 6862900449933387776138) (lf 9150666019036560490540) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107957927) (lf 1103469879971020826) (lf 101717107957927) (lf 101717107957927)) (node (lf 48384216547396) (lf 855765300040679444) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326231) (lf 1071964470836527172) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205138888510980100) (lf 10469212171) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235113123) (lf 7822284280641524072506) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405495) (lf 8191029983444245594120) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909316706469) (lf 7305658338692754096160) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 131950724382792) (lf 2214731789) (lf 2214731789)) (node (lf 12550774955) (lf 119852807929928) (lf 12550774955) (lf 12550774955)) (node (lf 125908377182341) (lf 891787497976676360) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129386946608) (lf 8781505954281794551846) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 9150612001129799385178) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 7305703363693911605260) (lf 1695823) (lf 1695823)) (node (lf 140753864720572) (lf 999907981276201030) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 103914654638235) (lf 1026919677798449204) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651925142) (lf 1103500667370799146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 7305604289999667413014) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 999913473465630800) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfc085849906dd202686688088fb30234217834904de0bd440588630fb24466114806d07a644623d5c7ab10c61fbc128452d80ee14b28bdc2390ca1206e429881aa2f31dd43be84bc89871cc436844bb89861ddc25d483f903a20fa3f0c8650fc1443604581010622012404f4803803644344015177825205e28bac095047e45a28b9c0370042141a8b8c23501f145be0c181448f8b1d2c3c242b580da0ad206dc7c501b5449e0369126a2db01b41e990c6a2d7048c2ca80f8a2d3048c4b3c59701f125764ae847312cd459e1bb80f88fa321743e851658932093a8b1c08f21d145861e990c4a2bf20a43d3515d8fc620aa8adc00522b301a403d5111a22209528abc4cd0ab9431e86380daa1470d0c851515582461efa89ec82b106f219c41b47bf812e0d3c07c407f80d2036c3df88650f4e01fc00390a4a19301a489e482d81b643240bd47c381b61efc3e1886510c61e9c416913da27a146a8a9c07506a203e28a8c5470b514536114808d229925b624c896ca29f0f4c857514d82620f4c874514b807e028a8a4d0ed1015451e0838589226d450e2c08069099a450a8a2c069228714ec28e5141908216aa89fc1150e2144f6004807c8f931f2406d513b80d205ea89cd0ed108944de2a0879b80d21e6a89ac7bf01b5429685282b4a2570f4c8954a2d88e628b2898c069226144ce8768812810701a40415131808601ea897c069217d440e0349102a25b12641b9512b869242be03490d110a6200c1598015000e42ba868c0690f5e1f7486850c7a18e0ae2894c1e904a1449e0988227011e10bc1e981c52232432c3f250b58036036c85a8796901b214c406512584820ff2891c0f70b79208e43188229067207441947c18f82036a85bc42f01b642dc0e2502d81b616bc81687bea2430d54384511fa1de093a88ec06901fa027c03e911ba1da1eda88cc13102f1445e11e911586a61242178c08f05e1444e236849aa223432c3f7510f901a214c3dd50e18126045419490e08f431e84425510d90a61e7a84ec0db213a01f23e3c7c701b541561ca83b6900f201c82a836ea21710541fe510988e6126a883c23d0929441621284bca2071534022807ea2031acc3b050ff873611ec21950fd872a10ca87dc59901f143e61b182e88f4b04443d2509b81c2039c84d50f7872a0ed287ac2f301b642d440450f390ca201a878c26f0d260aea3ffc8630ffd43be3f790ed90c61eaa875c1eb049d438e03690e2a1d301ac06d90c902fd439e07a8494a1cb20248668370a1c7010403d47b590ce1ed284fd09f06e1438602e80b8a1ab023c036826f21aa0bcc3fe90df90ce2022863d0c70ffd430e03690d48ff7040418883708f4b024c02980b88f43036c3d287c88f2b1fec40187950f421e9c41890c2a1bb1f0c06d479b81b61efc3e187950f361e9c41690c3a18601fa86dc0db0a3a1f0c86cc8631059435e40188531061435613782b4a1a713343018520a1a301ec0028178a19f1ed4866c8671021431686280daa197218c3ec50c98fb2431e43187c2a18b1f148248178902b1e8440a50c3801214723eac8650fa943060358043020a42fe03d90bd81b6427684e87a6a15742ac3fd50bb844e05e285cc8650ff51f8e43387e29053219441450b78fc642d643387c0a16712b424847e78fce217441d41e3812a078a858c0db0f7e1e543f582508fb71f6c42e8800a15f05e403d90ad8faa42ae43287a6a1531fb43e6c8670f99429e3d08802a14b200c06d87a10f8d079e04a81e6a14709bc15941e78276079a850c36f213f036c407909d90ca1efa84dc05b0171426607080e30929425e3a48784a12b02540f350938e821d82247c7410f09123624780f3091942463a68784a11f03d4248508d8d861d7a835c45d0c7a41aa1d9c14705060eca845c087037542263a186bb0ebd421e3a08786a0fb1cf483e508586c6126a841c12104cd42062e185e0a0ff1d3c28a8606a0fb0e741e3507b848a41d424850798e6e1e2c3b547698e6e1e2c3b450778e6e10643b7507388ae058c839507581ee1942839c737073e108c1e3507184be059410a506f8e9a1e1a836c73b073e05ac1e3438d8e6e1da21bdc38d06f603e2835c263015a085a834c45d0efd419e1ac83068b7f18d42ba45b58b6a03942df50658e9a11cc1eb50638c1a41862e185dea0bf008401b8502a0bb09dc1908306a0b71cf420d84590789416682c8d0f0a72340a82cd04d1a2614f4680505786e21fec82ac865101d414e22a844ca0a30384072864aa09f166c121864aa09b153c29b8d068a4b01dc29240018012001400085830a6e17fc28d817b209720bc824c85d0fb5411e229839f0789411607580f10075410e384871106aa41062cf80f8a07f04e42eb47718f1a1dc281ec7550edd40ee2c085aca073037c0768266a06f1cdc3b850358b2e16f2819c0f304cd40c625a902f823e0e3a816c865108140ae1aa86eca0531cf415086868c9b1654293c077099e149a324c64d01ea1922813c5950b790aa62ca8524852f0aa414b803aa04b18f4811c4630efd408631e877ea03f09ec183501d8e661cac20a82c50801406e351900aa033050c0f05017969a40563078b68a0271d1c3b150118b9e174401d500f8ec61c5c1da500d873611a4218500b84f60d5c1655009959e184455c500786d60c4a802c5a71661) (ReplayFast.packedGroup 6 0x19043c152a1872611cc1ec529f8e5e1a0c340806509a2140a94ec4590efd4a6e1ce83c8a53313e4342529785fe414a94ac6610d954a4e31a8628a523199401d528f8e821d8a946c78f07121312945c35909214a260b785f4a50f1994331803aa50b1734314528388aa1dfa940c7450ec549fe3058762a4fb05c41e5527b82ca17c293cc36b062949de0a681f8a4eb183c3b1527388ce1272938c2ff0d9949be0d48214a4db1984341526b85fe111a934c395086d499e20d83cca4cb0df425e510786b2110c883526380da20c486c90a724c3437400882b4a4bf02442c68858a4bb024c08980f8a0d718f4835845d01f2024c10b525b8c6a18ba92cc05f0175495e3da882aa4ab13342a0924292cf08e40908966a4a701ac30190d3209605fa928c04700d603fc927904d0faa1eca927c1f1013d493619f849908f9492e02281070a9a01f2924c6670d95491e19f84990f8e206c23e5245808a14d4921c51d2483457c03e523f80a602ea91ec23b0276077a91dc627203148e6378868b0dc148de3b88266a46b08b41e98178a467077c0f181430c514396185826d21c948c640182b4a45f167426c522da3a61bb2871c66f21c548ae30e864a8d331a6434f8734a4531a2429552278c761dfa887c1ed221d489610a863d0179488e1a9838ea443135c26a8734a16f023c1a290b6a43f11841e2521da1560ad288cc3d322321f6c159521ba2ae140a25ac4b9096a1dfa90cc63d0429485e135913121560aca90ac7290ed5484e1ce83c4a423161442c520f80e6090407c520d807e151c2b3807d2417446c05052098cc21a028fcc4910926115c8fc517180e645c2903c55f01411c1e383877ea40b195c33d51c781fa471a901c34721b9480608f85b6a3ff18e43bf51fd879e124a8fdc49323f30e9422651f7890603e28fac353048a45a28f9c24520811fde13682f30fee0a3a8f8c6ed23df199c36851ed8992146a8f5c6e501f147a60998188a3cf0194281517f848201cc8bf51e5806e14928f1c25101421ed43f651e1a2ae141a8efc59f235947762cd852ca3b70cf434686f30dc141061b09040a3b3166c29551d78cc21b428eac7cf0f6d474e33386aca3a3133c8e7c59b0a49443e187910ea39b16548dc51cb8ace02828e4c6390be1368e6cb868f1b45471e01f9158a38b05ec824879ca38716542db51c1872a10c28dfc0e301c212428dec7a7042546ee255877ea373133c29251b7899e140a8dac0390a0946ce1cd8432a0af0cf434686f320ae0ad28a0c859228146c62ee8152a35f165c32851ad86c21bb28d5c2450c9546a636886610cde0aaa8d3c42d09154696876807ca347167429351a18b2a14b28cfc361233b167407c50e586764394179519b86c212428ccc8410b51465e10480b8a32b1f5485d51938262087c3db87b30f72432c3f087f102f2071412783cf232310b424b848aa31f1edc8c6d0ed22b1462e08b856f017946262678506a30f45248ac51858082460e3d59158a21f0124136809f221e0bca8bbc7f104a1201e047830b04da201a8b5d0ad22b1455e26984d10e6945460838041229b456485690baa2970d84249514787260ed2405c78b206d1fde3fb880a880704842db43fb87f61cb420150d7a1ae1472403c33b100d429603690a4a18f01b486351458122451a3cac06f0f29430611090c0a27704248a8512d867e44b289ac09122ad44761a4914ca1e301bc87850d38b16434a86ac08b223940268048adca09b08848bb486780ee45aa432c2212275218e2c1914490c3022c8a5485f8686435242ec55120990206034808080fb01a403e41c5811a0712159c06d0565028e04580a2814b022c05242f3811e0bca0e3c08d038d072e04681ca8a3b01bc28e409f8116027a2acc0910ab1146e037851a8a4301bc290451f80de147a0e4c08d03910ade03682b6857701b415d42b980da0ae20bfc06b02fd05ee035817a82fb01ac0be417980d605e22abc0910aad156e048855a8143022c05042f5811e0bd22aec0910ab91e6643187988fef218c3fb47cf90c61f3a42cc86522691e4e432879290af219442c483590ca20d240ec81d10c1215640e885690a32074428484b903a212a413c81d104d214e429885e909f214c42a47f990a61fe2410c85d109d1fc642e87f08f2f219c3cb47f590ce20823d1c8670fe9006e3d1801a8f3f1e7c00d479d8f3a006a3ccc79900351e5e3cb801a8f271e4c00d407b820a01a403d50a380da428a85dc13100d642ea838c63b20e145f610f917ca0db114c8365067812e419a81ec7372079417604b905c8ee31cdc3b842a980ee0aa2813c11d204d460609090348183024c06040bd812602f2341c7390d050f2639e83c887971cf41e5501b80ea406a165c07505950c1e04b8306a03f025c80f45f18e7617c20c4c073031102ee04980ba8173024c05c40bf812602fa340c7390d011a1e39c86868d0b1ce434245f78e7617da2f9c73b0be517be39d85ee8beb1cec2fa43c78e7a0f1a1e6c73d07990f1639e83c48ed71cdc3b5476f8e6e1dba3b6c7370ed9406604a901883c302540f041df812a077a0f2c09503c914a603b85288a5701dc29550478e7a411a805c075201545fe1b090fa900f201c179511f8ea21c7a03dd11f00f545f6046812b03d60712871c66d0075084e08390e28423084c3be8210a19b)) (q (ReplayFast.packedGroup 6 0x337a9e3c07700e231bc29c8c64a48700640039242a78b01dc0398071190214e463b53b788ae4eda9e1c45b070a131294ec6352539104e3ab841311954f0629d85391a350ac689887a705622162922c4c92489346603b80711a321a4c68153bfa2660dc29ddc7f509dd31fe03b807300e2345463f85ff1a0922ee21588bb11ce4eea9dec7490dae1e0a9ddc07300ee01d47cb8f7f1c423bd42ff876f0eaa24643478f9c91cf03c4076865091b70aec3ed817e917710ac30c860b27764f0446d88bb118d236e9e093bb01da03c432880ef277a4efc2498f6711ce236c28a891291b711cc46d48e788e6239a9e0c07700ea1d548e953bf81da03c432893bd11961d5448988f70a2a24b29dec0771efd4eee07780ed00ea01cc1fd87570802232c1d28490a77311cc83752e388c64b8a9dbc63703aa08529dac129105940862309020a76718dc3bf52b9854a4ae41e248bb916e22ec9d788b8a763197c35653af8b8641fa864c7ad105e14ec864524d844649329d6c33d24c54eae19e90a48f2b1e5415a53a98e5e1ccc14053a788aa11229d2c4c90a62146a9d1c26b27430d2c15a539f8b5246968d288448be700940168033007240442f9539d8b3a14b29cdc34102024372313c627212920f62ac86e110a620f29ccc0b9017a4e5e22b9020a72b187c0e55393844e04c40bf539180d608bc3e3538f86860aea9c6c13f03114e2e40e86e0a6af4d5c370538989fe0184342538784064b3a972c45125c94e160e08620a70711443bf53818d7a424a3b6c757082e1db21dcc71b07714bb620592eca6ff08dc981537d8e821d7a2edc7190bb619ea9bdc217042a016c05e52c78cc2475c96386caa6f3197c34053778d6a4dd632b8676a56b4ad41db537388e612728f7c09723dd4dc625e936f86c61bea9b6ccb31dd614d4776536b8eaa232a198c331086d4d8e0498097054a0cd2198c093012e0df414c8330a6bf0a641e65343812602541308210a43b487403e4437886e234a6bcc459078922361888d78886f10dc446893a9caf0e243c78710911b223448b4e4d8b4e1be2481c7550ed52236446842501d603a407389030c961254490847b1ecd248632189209257133485a4909884a232a481c78d084a230c3b548cb8f1a1daa461c0eb01ce025439586510c61223621b842511961e343b58877812e1ca43684437918622349a5842526c622041cd8093012a21dc0e084371a9a37ec186830f0866395c72683d3059a394243bc877117b4d4c4904877911a10949b1890910ee24ac1cd87470126025c04a86cf0da21b5439786550c5e240c04e8d4d038222f43c2492b812e475c0498033003e4d7a43bc8770e8e49d443d4909911a4d8c484490589d619da481c9030e3e1714482490987361d1c04b890f121218d449085c526861b42484c4251102242404e890f012600cc00f809723ae24ac28484eb1b014d8e9b188c2a6d313ac2ef5367812e475a9b2c63d0af14d8e1cd8093012a0984108814702c60edc45453618daa1e126d8c47b0f092256371870a912736ec6d881ed1a59223644687470ec622543088892a6bf141c2bd535d8e8e1d829adc45b0126025c1c28332a6b30e4c1db535790a61f1a9aac28921ed4d4e04a86330b9a18ba9a2c45f268922d623d846d116922f623d88bca6a300fc92ac58924a94d1614c83349b7b024c04a8d4f9a9e4d146de81ef1ab9353e6a78e42a69f0b6c262529d8e7a4a729a6c5bd0af14d2e01780e7031135560f881eb1aa94d268f886cea68f17142f04db38efa13126a7cdb303e2353a9a2c1eb03da34ba9a1c6550e3d4d0602f80bca67f1c4c38c8606a67b09f413f8734a67744f42ae5339824616ea99bc06d04d61e4a99ac58d099a1a4c2905333826220b2998c0910b162162997c34904624372996c10102163112995c16707994ca608a831f01794c9e11e844303bd4c9608f9323846e03e2990c11f047203e298fc59d0a554c761a7831b263709dc18353059d663ebc7a8931b046e4c1298dc4b709523d1a58dc6c10d7a2c6a98cc6b70d761acc58b53178b8a188298ac5630ac234c2989c36b09354906920851aa62304840898d3687b7160c29d92410a3d0f561ea871707b54c3e01f930d8ac60282985c61f0aad4c2635182caa60f089c09881c4a60b0d4c245520781fa00fc84185b703d2481a8d8c04f23614c0e04b835901f14c0609481311a414bfe3cb87a8905b01ac4165149a2920bc297ec30d25f709bc17852f980ca00ea97bc6690eb21cd2404c33b06de202417852f5867609b418582f2a5e71644345851ca5e3433c1b852ef847604ec0c452ed873a11841e352eb847a110c1ac848aa5d3110c83352e7813a15aa972c47f074a111a971c63d016e086a970c59f20554b7e32b8678a5bb10841e352db884e1dc296cc42325af058c1e352d585320f12969c16b083a0f1a968c78d0efd4b3e09a81dea59b1cbc34052cb86b2124a964c5cd0bdd4b1e1ad905ca57f1cdc95f52c58b3e1bb2961c5c30c1a1782960c0b7066d142e38d867a8a031404012850aa57f1e2c3bf52bd850649b295dc38d0e521a0a95cc7310d094ade31985cd0be14ad638d8676a5670e7c22646238c86188a958c5cd0be910d62368434a55f022c0479278a55b075410c52ab8daa1e0a954c2a107914a9e3c783890e154a963a0927ea547) (q (ReplayFast.packedGroup 6 0x17b407880df278e16dc6344203840606840d48071123a24340398c5b0c0631642a08dae98b737a4486891d0406068462d854118b6157c2c780f101be01d403980671be2371c6d785bd045e37bc04884cd18ce4cd46fb87051be6372a633c82b18bf20dc2ac4c5b80e2157c2c780ed00ea01cc033802918d2316462f856d0ade319c2668c6f0d1e434c41588370aae187430f8c5b18da07840d7821a9bd32474038853b0a7231ba3d0c7a10b59247603b8071123a3b646f28de918c93c6e13582b29db3080c759c1a90341376636b869498ff1b5c239909698db03b4014909508ae078248ec2030342243432080f101be16dc2b6890b0bce18a44898643123924463608764921710ac30d4203a7ca136c0d0860b121a03c406f807700ea01c44888c6d18fe37646e885bd1216080c9c3490b80ee3de43208e5b0c5a187c2f2890a9bb331b463f891100e224346ec8c6100e200b400e850319ae15bc2af93e501e2037c2de8cdf099a01c40398c73045e01d4659858f01da019c014868f21a620ac41b85570c3a187c642820303c21c1c0fd8cc5265a4eb26ecc90d0b1e31b4016801d18fe140c2b780f101be01d403980670a823e2c7118ef71b1a0244117860301fa16f46ec8df31e85376603a8ef700e6388c7c580670e0a3e841a593fb266931fe03881a100ee17b46ec8c6098db01c46368eb318fe3362759cc6d0a764f22636c07100ee33546368f7a92234f940d0890d00ee00b400e87750bd6140c31a89451db224447bc8eb31cb53b66038802d003a17ac281877527ca18d44a28cd7190a3ace30f891c922300b400e81a10bd6140c3ba93e50c6a25142b6890d00e614ec70e8f851cbe180c30f89109a1715b42db41a18342501a666ce370aaa38e2635cf510aaa3d4a0d0cc6b121a06846858ccc9be7041c19e8859105a1e9c8ad4d0b9a1603c406f85b700ea01cc0338eb30a8250547ac8f1b1c7a15bc083833d045e3fdc6f98daa9d67342c07880df0b6e01dc03a807300ce3d4471b8f0b27a2041c117833d0ade3f846cd8df3a66200fc68cc7a722b1342e4898611085624da666d3e918d706844868c6b283601dc0398071283931ae07880df0b6e01dc03a807300e2019c6668d0318fa32f42c7822f1a2e14cc3478cf70ade342c62890d302024eb248cc53d0a9233c20d0c07700e2068448c8c6518d614f46374919834224642a0853f1be5246603b8de70aaa37aa0d0c90d280e01dc68c93e701e2037c03b807500e60b640d085bd0e0a1aac75985410a7e3c6c71e90030c061a4c48c4eb380ee01d4039941f0aaa3b647598e371e163fbc9f88fe0a83f01dc03a80731fe63b6c7868e391d6a3f8c9f8c59306964fc268cc0f101be01dc03980710b7a1c1468c8d03283b31dc2fe89129a3301d403b86ab00e601c4a0d8c7d197a34643018918a83717ec489540380ee01c4a079402a83303c406f87070b79505e88d9130a7a34f447e485551f954f462a593d0a82b14d42a0853f1fb550363018912a80f01dc038940d10ba5054a038d00a82b14f429f8d12a81b5054a069406a82b01dc03890591a2d504e13790a4a8230a241dd540f8a7e50362a0853b1ff5502e1a190c2a81344ac786540780ee4ff2a02c22d229d500e82c8d1700ee01c482c85371a254fde03a93f6a803341c2988cfaa7ff340c9f7ccf70a66345a9f6cbb30a7a2eb29f2c02d003a1cec39c8506a7bf07541d2844898ff15047c94c6d8aa63e02493c5531f952436636890d124e31fc45d807127be06a46faccdf0a66334a63fc8bb00ee06a49f24927921a249c2a093ee924f03c407689130ca231fa486c8bb126e01dc03889271bea243430993cd1a063f249e8c54d1fd937d69e88c6d1bea249c03b81a927c54f466368df500ee01c40d48cd49beb01dc03893d11bea340a9e8c92701e203b406f80771bea3fac7e485471fca16dc31c93d10bdd249e45d8937124e2434309861b27d9249e63688bb126e4ffc03b85ed09f2249c3608fed1beb22ec6fa8936a7ff03c406f807700e200b400e85b70a0617b4a0093ff27fa3402a00c0f101be16dc016801d0a0617b403b807127fa340a9ffc07700e221729fed3fd0aa2154c7f653fd9fca15547f44de98aa637aa636cc6d1bd137d630889129bd301dc4738de898db31b42a088e71be931b603888e718d94fee41790d920924374007817a92931a3c49e89489a3b14cc67a4cfd9a3a14cc67e53f98cbe1a0a49ec6bb0d8224f29fbc07105c9408639e9020a7eb497c3d353f3906e1ff29f8c09121814fbe29f88e720014fb607880ed00ee19447f546af8f1e4e0a355c6af0e521aaa9f5c03f217d37666e885411bb14fa603b93e7a7ce155429f8f80a7cf3df42a08f98a7cb186c2f693e3a7c6153429a8f80a7c73dac2a08f74a7c3004c29053878e0e0ba2101c0ed00520074101938708a605d29efc5ed0c354f760a985d90c354f6e0209158a3ab07c48ea4e47a7b6391c0f78d60a7b707c40f58d52a7b31c7438b8606a7af1f540bc53d58e721dfa9e9c0b70af94f462e6864aa79f09ac9d553cd9176186a999c4cd0aad320e1139332928b03b401481e1272e4252457c5c50bbd226e44d88af0512251262ecc4318ba30fc0f68c5a9887310c62281ef1905310e0f881eb18854f2e144867ca3ab02848ea8152a79301dc0388cd50a72) (ReplayFast.packedGroup 6 0x3c2c7d7833d280907fe48581fe89bb249c2a3854d1fd107fe03b80f101be07fc0d784b78b6e4ff20ffc4b71afe01dc07680df035e4ff4a0c826708c607a403b93fd096e35fc26e8363049203bc07680df00ea01cc015838f0e0e07fc22b8415060e122c6ca85551e1a38e47998e71224e3eca6cac07700ea01cc71b8d9b260a3c2c07e8d7a89bb01dc26e81af1ae535fe07680df0c7a099a6b9d3fd0ade4f425ecc2090efd242e03b93e51ae5220e2a68c1e89bb01dc0789201035e4ff218ec8bf034201dc18e8e9311063a2c26e890b1d6a01dc07880df0aa616dc758490b80ee242c75a44dd80ee01cc703812900ea39fc0208067005a00746b0808b01fa2f646bf87b70142157c16c8e79226209ac3d487970f9a13740a98ead0bb2140a6bfc0771ac203f46bf4bd980ee358407e80731c0e01d473f804103d2391c5ec8ea11af708b48954bd9805203b40ef842d00ee4c9c7428bd9061e0b6473c4bd980ea01dc73f826f068603f48c382f09107068403b8073063a381c09480751cfe22fc076802904260cf43d390f30faa48d4750888303d22f646b08e47264e077c742842d25f92f660d088bf063a01dc44181e900e6381c09480751cfe084c3d387d5246a1ebc40a833d020e037c00e80b9061212741b7490b8aa61534758856f1d59220e03b80731c0e04a403a8e7f04261ea43e687b5020e01040a985d911063ac44858ead0a9a3ad2485c077005a0074281855f0ade02846b0488380ee154c75a432d8bb2054a18ec31d117e154c44181a1020a0104196807700e638e218ec883063a22fc0d080771ef601cc03b8e3502520414020940722b21ea43e681530bb2242a441c31d117e068408280ed01be01dc03a8073005200740f481f103d6220c7848e351b3239bc11080b903be0c242168bd921c20c7c76b8f31226209ac1a1914897b300a407681df085a01cc03b8e3500ea3c247a78d7b0426453c3d38fad21e64c9c97d8f30910722fc03b80730aa638e445f855300ee01d478681a103d222fc2a98bd903e201dc4418d9c9aa718d42bc4883917e068406f801d0172354c870831f0aa601dc6cb8d951db63ccc04888829b2f16046cac0771fc5354e110802901da077c2a9810500ee35ec6ca8d530b023f8a6cac08f01223cbc221914f1f5535ee03b8029067a0d241a18f47264e3c826a9c221020a010403390be97b307ac03b8e7091070d0c860432d8442460a18ec31d044222fc0d0807300ee041402080f101be16dc2af8e390a9a38c48ac856f0f5235143da8dae863b22fc0d08105008203c407680df00ee00a42db85bd0abe0c741968d5311062f6431e86350ada07847238d7b0a9a36543db8daf1b3936560828d7f808246326bdc0ef01da01dc0398d951c62399c6d7812923261edc7d190cb24692f662af8105008201dc033877f0e0e1c048ac87a70f521ed46d78d7f1b3e0cf492f8d969107051c03b80730e721de49f28bd9183e2f2410d812903e2475427488829aa703c406f85bd0b6e01dc2b785711aa635ce39d8737183e152c30d8c2c9aa70414020807700ce1dfc38387011bd60d2c6a9854d1f8a4fd48ac4d538696041403b80671fc63d4c92f91bc865b03c406f85b7117e01dc0d08075065a35cc2b78f010a9a3c32196c0f101be16dc2af8105008231ba18ec32d01e2037c2db855f117e0684082804100ee01d418e8d730b93463c6d7431d865a03c406f85b70abe22fc0d08105008245643d387a90fc21ed46d785c900ee0c74216843d22fa354a18ec0ef00ea01c4015830720ba0c7417245c9820a010403b807300ce45643d387a90faa42e43da8daf1a8a36746cb8d7b025221942aa83431b8e430c99885c920fd0cb63bd877701e2037c2de85b7117e0684082804100ee03bc03a807300ce0074015856f1bc245643d387a90faa42e43e68de3065a4e6418393e327a20b643058dcb1c623c047a58fc51e5a04a4432833d2662430c9d781529b97010403b807500e6019c2a68f0d1c723f8c79981291b95378e3bd8777020a01dc07780df00ce007401593f707021c149cc83071bc637a46f5925f1f8a15347f14deb9f9a15347f94de986960d0c79a4de380ee01d40398e151e0e3b8c7618f0f01220d1c2c690c09bc3037c0f4801d017207ac082804101da01dc03a807300ce00a4192832d08aa077c7368e4f1caa399c7298dff099644c40948dc70f51372e2658dc69b5f07c46d74dc7811e09bc3cb4daf81fe028268ec04703de054a65bc7cf0fc931de076802903fe10e40ef4c6f83e2478a636c04718d303fc8ea4c658e5e17d262cc63909f24b342fa48bf80ea01dc0388cb700e631dc66a80ef01da10542128493117e0f4c672491d8d1e0cf408592630a42004c00c93aa840701dc038891d040633c248ecc6319f614bc68942039a02151468341a1923a080c03b8071034237d466a41a1923a068403b807118b206a46324c638a72347262cc203123a31640d04c5b8a66320262ccc5900e214cc0d48c6298b301c40d48c6e923b316c2a6891d18b23acc03b8dea98b3080c62c40a38622028a493c9271f8d316e03b8203123a3dac0d081a91bc1316603b93e2923b080c03b93e30342080c29a85410352378a486c0731c65080e0d080f101be00b400e891d0406140c2f6890d0a7615042db8df0921b01c4016801d0a06)))) (q (q (ReplayFast.packedGroup 6 0x35cc6cb8c4f188a311c2af87998122162426682210f323124085833d095621bc301883718a620f691585568f3313342c48d970abe01c403a8d73188e144462a86ef0e0a1a3c41e8c568a1f06bc094807500e2342465d8ca10b121334110850f02f61f7c41985210d1e344a287c0710c06239c68843d18dc61aaa101c7b70f6a432c437817b01b2143c3cc40ef83fe12cc1098c8510d2242c0d781a1025201d4038806701de31dc2c48203196a326c6638ce3067a08840859160840701c42998ca50a6601c4667853300ea01c465f810b044204a40388067067a43141e98cec81df07fc2598213190a21a448581af034204a4077807500e2019c0158203193e32e46798cc904421324027810b067a21bc3f187b50f2e371c1358cc1195a0f449748307191610b40f5930687a30c24191924f189d080e485820301de03b41e884a110f222743bd877701be007422a939890f31df407880df0af616da255c221021620b21e8c1ff121612cc1098203190a21a40d781a101e2037c03883d10b6e15ec3ba87790c7a18d431c8945188612ac45d860310f112ae30d84b287a304a42c480f101be01c42db857107a232f41108ccd0956042c6674ccd80ea01c4667833d197d32f60388ca4895703c406f85b70abe13342c480ed00e2019c416886f0c0620dc2ab861d0c96346a1e8c0ef01da01d4038853307a232d464d8cc70efe1a3c110810b067a12ac8fe90c699631cec39b861a990b024463bc07119e614cc686486f8fae21bc3e042038426080a628c3cf25d524f6038802903d207ac9938c8c913b1054245489b825221643e593dc90df144c0bd48698426242c0ff81a1040601c4288870519fa01d403b86ab085601c4094807500ce0e0416c841f0d0e21bc65f8cfb19621a4c264804f04d621a440193a290df01c4299893d113632aa288c0f101be16f21e8cbb50a662eaa109c4b3121606bc0ff85350a820f4443782131ae63aba109c86f03fe1504259890b035e01d4741886f03fe068402084b3121604a41098541035e019c6b480fd0a220b6473d421390de0f44259890b035e07fc0d0821301fa041c6ac42139b2e157c0d780f101be227410986ef0b7922762a08e8c84271504109833d0f5e20541b88d69061204a410987a70faa48d43d487b50a82010401580a1061a07bc7258ea925d23a22437c3d103fe150429a81a101e2037c033886f113a16dc2de855f0dde31446b98c770e0a3f447ef8589099a1a4c41ec34b107931de6b98f4c98a30414020916b01e2037c2db855f00ce150409480ed096e219428785130f3219446d6486f87a207fc2a08535034212cc08280410c1604a407880df00ea16dc2af886f1aee3c4c46fcdaf23aa162426687b3106a22bc2ab48b98b22162478a486f81e2037c2db80750ade3c121e8c1ff03420104259890b035e21bc08283d11172456429d853500ea3c0c020812901e203b43d387a90faa20d43e684b710ca333478b850f0a26157c3258f110c3a155a45cc8b9020a150429d80410252019c76e915904d61e9c3d487d510ca3fd428780910f2d22e6033889d0a76150416c8f56913b0884082812904260cf43d390ed0faa42e443285150a2649821e8c53b0a8222746d385410a7601d478c8283020a01041e8489d820a150429d8041025201d4033889d1e32144476e489d820a14ec07880ed1ade44c43d387d5096e19446d243d1a2b207c4020812900ce1e9c3d487d50f9a41340a883d107691446045851090df14ec2a08eba8a2309ac28891310a1e4bfa288c26b011603f489887a70faa42e499b817b0a22035415a44b383fe12cc49b940d117512ce0ff84b30a7e15043b244b383fe12cc2ff8912896706840a3807300e206d40ff940300e22ecc03a8cbd1216068407880df0b6e16f446f878f095212cc674877f07a6104420e82610c7222e4437814d1139237e03881ff01da037c13380f10b6e31dc62881e90abe092446f86511a29237e0d08047025207fc30184b711be1f5c3da80a10202127a63bc0711ae64fba485c071121631dc9e48cd898ef01c448581ff1bea06840388073121631cc094807519662e9c0ff80f101be019c6b98c4b1b2e157c2b68cd70b1213342de8799192e317c3eb92351b3633441138c8518ee4e1a6cdc90b00e206840398c7303fe04a407880ed02f6180c3288cdc8f33011c0458129044236bc07f87b70f66432c3cc8859055e05e26cbc0f101be16da6b9c0f101be31aa485c1ff01e2037c03b853b0a82242c07e93e31f263634635c56f0b6d1fe63fc828e92170684020915903fe150429d80f101be1e9c41a8f930b6e157c7c58589117f13342ac44b7845e0c76301817a83ff01dc45f81ff27c622fc0d0807703fe304418e804101e203b406f80291f02154c7bd85b70b7a157c2b6856f1b0603f48ac87a90f6a02840f481ef2072396c3c7938303bd07fe18e88bf00ee07fc6cb8c6b1b2e0c740d088bf096e242a666c0df005a007405d850303d20cb225bc07701e2037c6b984b69217333409480f101da037c03b807527fa366c48585551e1a084c3d387a90faa1ed491a8fb30952481a485c0f101da037c03b80751e16242c10984a90f521ed49034d9b9b3a15546cd4ccd80ee01cc6664d97835e0c726cac311013d35fe1178178924f0dac24f490b820e01dc03a80731c6e) (ReplayFast.packedGroup 6 0xe9423f8448a24f1d64645511f8512446604e8316a20b017405d50f1872641fa86ac2c50d59434e27590c9829a3852861c60b1c6142de233849aa0ff0a0c1da507785d6237c19b4e159c2a178a82cc4eb0bc941362e19368a0830e9497b50399f723ebc2978fa6a03f07848fd48f7803a23da7fbd27710fd393e3c68e4e9d67116c7594a038d7a1b045014ff38e96190c3c34fef8eae41da7f1c0f509253f8631c84fb25113f7e30c85f09f9b116c7614fc586b23eae11e84909eaf051c82a4f5388da10c27a7c03521293d362d186fe9e97119c3c34f478492127279ac71d07693cce1c083369e631d34797c4730f093cb612c80f89e431adc8494f1587fe3c4e11d813b03c13c4609085bc9e1f119c3c24f018cbe3c02786c6570d6219da783c393223d3c1624483fe9e070ba418d82e69e031d543534ee393e211cc4f0493d84ba10a425f485d927a217276dc64316cd3b660879140989f313c0dd4ec38e6e4b4275ac4e920c53ace1be83369d5f183c9404ead80ca15f2746c14d26b13a260a685e0854f13f415386849d0b37346ed87811bad3a0e38c85de9cff26840a68b5a9cf71b5c84b4e79846603e2738c14d076d39b60a683ba9ccf11b424e48a1803a228272ac29d0d0d394e14e868291df00744774e4f86fa116c8824e4b829a179271ec23304cd38ce1c0871086ff0dfc19b4e318bc2385638e83b69c1b04249cf4dff848606226fbc229216d0abe35982ae8967042c25940ef81fe03ba6fac7491bb137c608490c89bdf022c9cd4deb89ce4dda6f4c06d265d378e082825087b704241ed4de1845e494a6e5c5912471371e1a491189293168c4a4490d8126243268ec12b1a39028e02480a29b5f01b46e34c638a82318a6d6d41527a1369e11593949b4b18d42bd4b1b8d662c6a6cfc103239536761a993249b37011c92746238b8e188a6cbc10324193656085912c9aef162489a4d73868e43c26b7c06f21a5356601f90d4993718dc64d489b8b02226a67ec46125ad144608a8510999f011c6d74ccd8c7a4f4a665c78f2785332622c92d2998f118496c4cc38d624b7a660c35f261132f6122914a997308e48414cb580d64132430c0fd10c131d61cf8c748c4f08fc3134caf88be4d8a656c16325d9329e11f923a99470d5c80f4ca180ba0aaa64fc6930f29326e0ea862c993302340479268992b167c649c35b01f132460b285f499170e941fe4c85885640da63ec74b0f0531e6215876a98ef1d544844c7588a6111a3e1c7c30006004c9204c718226465a637d243056d31a639886ac98b7041c3ca4c578e66100262ad0ad00f9314e1cf84530891313e8f481bc98930c2c8664795a4861e52623c59f23553116137938e98871afc35c86c31721310608a8329071d252629d84dc927b24f482c485d927a344c42e8d16928b27fc57b814d12f524f6a0793fc926f2d642758b38925b1ac435f86bd1639244e58c93191629189e0a18626921b01c40889040921709ac1a482b291bf044491f48bb8b9a18aa45cc23f259d19ae335803a9137132c2b0855690f312542498451089913c602885450cea13c2437c45f257121a63c5842388461daa41ec66d0d951e6612084928e8709d4165471f85fe0cba2e4c6d70f09144618f850f80be02e2157c7430ec107fe1c9871e81e31a4c9d0401d80e607fc00e80f1055e14fc2a08e3c855f01cc0388c7d0a7a32020d0c63d043503c600e81ff00e601c4078853518b503c648581af00e601c400e81ff034203c406f82af18e231d42878c7b0b6e35cc2af8c4118f2011c2c488de8a1f00749e242af80e614ec2a082af1c7512ce0f88d94855f150403981af121a38340398d7301e2037c2db855f0a82010408285c91a8d084e31c85f4840707f405d40ef808e31ba033c7fd056900760ff89130c0618140ff81a1121612cc10980ef003a14e430588bb0ebe24da00ec1af025201c4033802d003a0abc28385050bb218642af82030a1e14446848ca1012213343cc80c70216332c16c8d13195e1a3c026826b24611e6611084cd0b12024409480710f32332c16c8d13195e1a3c026826b266e42943e583490686054c673893d19851e6611084cd0b12024407880ed00e2019c19e84ab10de180c41b883d1a2114460d782af005a007428386190406143c282855f025203c4076807100ce35cc62787991889143e03a8071197635cc6234203803a00b4282855f0a0e1764094807500e2011c1018c691921080e04c801d005a14142af80f101da037c03880670406328464f85bd0b1213342878511192a4cb4434822f0ca2328a288c07700ea01c43828ca50d562522287c33d069632543828ca6855f06bc094807500e2019c016801d0a1e022c02385111a1232ec6508589099a08840f880ff0406157c28185d90c32054c44d87cb0faa1e4c157904c8a23143c26d81af00ee01d403880671b2e157c27c88790a221c1435588b904063294347892c917301d42af804700e2324465c88b911bf36bc26687b3113b20d42ac4879808e182c094807500e221e46488cb901fe237a43cc09900e2019c1018c95193e4cb419e8589099a21a411793cc90d3019c10180470132022c09480710052431443783d30f6a371c64c80a1192607a49938c428407011c0458129044203fc1018dae8a1f06bc09480f101da01d403880670a1e)) (q (ReplayFast.packedGroup 6 0x524a9fad3f514e1524e94794b9292553ae22b878f071252741319444a9d317342e89094a9cf18ec0b293dc82bb18ec808815d007553961199094a9c70ea484a54e1846e0842a6fc03b03a24f9aa6eca0b115e2842a6dc23725953ca67698d8d061e3ca2a6cc30b0935535e27b85cf0be9535637186cc9e3f025404b844c9d8b1ddc10d488d9e3e22347624f4f9e9e0c1a7bbcf5d1ee61e047bb54d3848a1122479c7770e1510ce236843291df23bc00e88af11e551f60e9947ca9a3194431654cf869e0d5436654cd8e7253343bf87032529533622b94cba96a49b2a64c34f060d531e070942aa98b01943404d9f8096367aa61c39f078d53065478613153952fe07b8306a97b04a40bd54bba6ee2de2a5ccadd08e629c2a36c7330e6251b25b7c74b16dd4a863a692a0a96f180c64154b58cc24a543688277293d239e473803aa5af3d947cb87811f352d8e96b8b63168d0576a4b815d08ae07440a28197042952ce3719294a93b1c44a4e870a84b307342448259030a091aa43c759074e1cd29a8d48726a152c62368a28a95f010403e54ada93e4a52a55cacb08da2a7aa54c401294f04fc39a54a59fe24f047ff54a38a72154c66a54a18d061cc41e2549f8da21b9c183415b82b600eaa4dc3a1074600ea1d3c3a72935462e02f918aa93b16642db549b875200eaa4cc5970b6d37ce0368df2a6a32a2423d8a429e7f10041fe8359048212426c4c6490ca2073c12c821499b7362479f8f871de63df466d81010d1e4d42a4bc63b202200ec0ae85f0a92b086c10c82592129524e84b8b8aa92302dc9b2548f82c60f32a46c73307f928b62368a2ca9172b74564861315713a667b28f3f09323a625a1cb3f0c862d0aa44cb4d16d2183458847c380de1f0a53fc75b0e6928e653f847b1471521e239846d14693cb631b81cf0c5d04de09b81390e6929863a08a6084bf097c79654858c7a15eaa41c6370c5152063308e52a8ff11b473d547d8baa18aa8fbc2ff0da12cf617f91d6890312048fb4aff91ce47ca579caf30c26183c57f4af3967a1844579547ba5de0852511c6b30d7a288aa3cce9d1e8612647b4547783aa18baa3ac6f50f412dbe3a48b6ea8e7038c0708492a8e315d405e546f857a1002a36c4d927c551ae2678528a8d3289c35f8a04972b1ad45ca546788364a32a32c3530925518ea2483c4a8c3041403e4acd8b8a2b32a2cc4eb28b1517e4ef8289144d29863a5874d14c1517641b88429bb3195c6ec545b88e64c4aa2cc4e915dd4b5e2e292d6a8af18eca26466b8cd219aa9e3c467278d51561448678a8a713cc2fa545190961fcaa27c40f24631e3c918544d8512512e1dd83b5028e1c6c7ef85f4a8930a4c14f803aa88f0d841ae86aaa88b109494654438f1e4e5aa20cb491d5e2d92a1fc10f0dea0d0484f4aed89d613a4576543d89d613a4574543b85da0c4aa1cc0b3034150de1448cc2a86b19043c35433837e0852a18c63d257d465e3c591969fbf136c33d4f3582ca3f7a310cf350c41467603b919ca85f4884296542d89b61a02566c5c3159950ae07a85b6a8530a8420f90468b7703d42dd5427883e33f2a12c7cd1055508e213928ca843017c10c541f8e5a1daa965c44d25961122a0ec7491609506e1b586faa4df06bc937436988ce39ea1b2c36906ca036aa0cc4e520c5505621281bca81f085410c81130179503601180390a05501e02c82e4a80b4804947540385461a1a9fec4f50d094fee1c9874707ad4fde50d89fd0c26282a9faca590c26292a9a6c09301ba03ac9a64027812a009c9f353efa7c6111a900d3f524024fba9facb3f169e184457a53f18b6615e29f7cb130c1a2daa838c63b02ca41c49a08218a7d327f43618a18a7cf1124225809727c54f9604a809708954f8e1d583ad00754f7604a809304314f4e08b85bca7a31d143a38a5aa153054c8548250a79b0b3c3b553c9885640f295cc16525714f1e9e38620a49f1d1492751938eb2464a9e3c1bf089131f63218c7ca78b1ab435493c38b3a14929d7c6c321254eb627c9378a4730dac91c53a18d864df29cfc6d50df51bf61b586fca737197c3424df58a2a37d23b2c60b0ec94e3e3a2876083f707ec0f0527f8c721d0427c938f0e5e49fa9cac61925b54e3e27c868094d30b5435549d594d2456c4ea538380b6045405c53778c862daa648c63b19214d8e3328680a66f18e405984fb0af94cbe2a785490a7a3f1a996c731088d4c963088b64a4ff49fc2f75319828e07e2984c665052a1a0a982c415224d4bfe1d28487088d4bf603085f4a5f70d8c88452ed8f1631e296cc737074a1d5c39a52d78b8e2d02969c4e70ced4b462e28b638b862d8a966c85310614ae6130821a8a17142c1da529189d2177a944c0650a0d4a063a48782a4e7190c5b25127858a449a930c72d0e621a9a80fc1e1203e112a929c6031a75493e3088762a4870924939523f87161c4291cc49f24720c6291dc6870d0613f4948508588ce421291cc1f1077548c61c484bca2434484388520d874a481e3ac8400a40b0a0c34152018c1e184c58050d58eb243528fec38b01f147ee1448e6ca3ab1e2c8d551cba6b229aa8dec6132025465e3ac9196a3571d5c8cbc4170ed5464e162910aa30f1d448805183851248128b5c05d0181458636a8f30a2b70a248a351498ed60b4c385512d88a2) (q (ReplayFast.packedGroup 6 0x561e39d86330efd42a60948221215153c602994f0ab0311ec1cd8430a9ab199ca6a4d4dab0e56046a6428f8622006400487fd0f6a1e8c051828f0cb2138433b558b8c7617d2909c409242556263719248ab0f07c46a655859ebe1a3c774558386920ae2a46c72b29192a1e347955c94832a1c23d8a40993f164464f4e4581fa01f26e0c223021a1f226dfc5950a55357e2078bdf858a0b8a5dec6390bed2eee5de8bdf03e22eea5dec1ef03d62ef26a8cd5103de07ac6af4d519aa207c47224db79b6e34ca6dacdb503da36fa6dbcdc103da36da6a6cd5b03d63532ac0c1ef1c8155fe0198504aafb04c40bd557b88ba085a99ed33d060d55e611e8443246555de30e81e0aaeb134c2825573a67a419a1b7d13306dd37f61118dfcaae313342c4851caadf1d1c3a28a488b7703842dd55678042559aab6c23f03bd55ae032803b09ee554aab4c67f2aa52026136830b1011019e1a18066900f34ac69288071a51559e01b8504875f00e401b83af22ad4446110911102f15596047833b06164282ab1c56f11bd558677683d31ebd26764be86bf1339557e0868250aabb498c28e92cd802600648524dafa59a1b82033cdaf00cd556e0b583cca77f041c9df807caab30d7c3a1555784c21174a2255558b0216aaaa9c0650555554621082a12aa20f143bb9215a42a1a0aaa8c7310d05553ea4d803b02ae0f1aaa6c637257d4dc62339370aa970b14aa4c7592a8f199c354554585da4702794c6e50d95264612e8485097525c622c954492d30ab41714881910225c24a9c37d0e3d2206aa48953110225a44c98f29132a424c79086bd13224fe44c74f2998ee109c46589910e5a1ca482d868312b2263c14486b11da525a6440926d131e0e24aa4896912f21ad4360899118ee26524b4c95321262654213954705d61e947944881850655344c887492a9e264c3c7838911022654157898f0e160a8436a89590f0a119c87b8969076a11441c984bd081e2582440c3890506552c440554faa9a26441418f21132a553c661898eaa9f0a0c15089590826451c4b0554d98ee2654849889513261b0c4bc48958f1e0e2444a554b88a211644b490f712b1552622d837d2902263c440899521260abc35e899113261e3c44a4881910223dc63b84270f1a264425e84c508ce08dc73d89930e221c2c1b0950eaa8f31dc213841320160b8a203c40720f955162039212aa87043c2c290a09b131ddc3ba81651b11550603993e7027600eaa9fc61f1ca154f6349868d1f01316e19e8c5a97b3082c5ec50b3846e42caa9dc20103c14276034909caa7340dc3c585bc99b7010409581eb020a071c66d807caa6f15842785535845e17f4a5e53a58b1e4e92a99c09706ae03e2a98c589099a146a258c12b043e071a13fc30704fe1b2a252c4b1094a1dfaa97c11d293154b633086cc917718cc45d552b9de60f4c7b25529820e01f2235c46b0935549e3339270aa4b1cb4395862b0efa1122304c41507f5172e09485cb0c11548e22b8448a1af164413590d6a4f718ec93d55218a6a3f5a834c63b20d1547e21281baaa3b3bb4a8dc6031de9546639887290801545e1cd846907ad49ae3c783850e1531d622a926a92170bfc63a480384d6200c485493d8f1a24f2259c0470965521605b9484a91f1184a47546788b2519aa3bc63728ed3cd631d8f34921b0914486471f88aa1c7a051c1010145366e07f8d9aa8fb18dca3e54c388a6530a964c63325910ac603682b0a18b01ac86252478446491a86bc69321ae03c2920c221297937c62a3804500f921966f8853b2092219400b80052481320e0468c82998f526c6635515853a4fe296ac45f25a9544e22f877eaa2306241d183c6aa1f048487d54a186aa4c8200ec01d11cf1184150841f2941007600e88e708c602dc14e8f32aa1b11b43c2550b812615eaa84c0950c5d4ffe6d693feaa0f1ddc388550587fe0b3c20255038b16187c999550183061002a7fc3ff29fb0b047d554fb85be2172a7cc72b0e5a0512a01c4fd2805239e47394ca91df0de4373870c91cf007431e93090e72510c330868109fa13d401388ef193651dc2ea88e691df007439c94430cc21a0427e84f5004e13e426d9309240223bc27a84fd08ae18f4a6f93e3007605540e8844d04320854056937f29ef1b9494a402788ae025404b80e701d247e4013401da9020072a7ac65f29e71d6416293c4a9e3044405e54ef8cc613dc34054ed835a086aa75c6870d06198c28154e788da27a2a66c661293d52e627f9402a9671cc439483fea92706bc0d682e6803b0074a654cdb8fc61ea25b7c21125de06ca45bc0e70ca122863a08b6e8e071a8439a43f98352069c1744259848a1242016c7590d59007639c84570cc21a04341828305460a54016863b09ee1dfca7392950e0605740388075003a1054174415da7c6057200ec8a1003a451c45b402d8e72198434182a3005a02f434086d1265204440898259082a0e9430d82e903760fe490d42598cc21a0c151802d0d02462c36893290e221e3ca5992950daa524a016c7390cc21b4494a835b0dca1b5434086830546140c01680332966115c12c877f299a1c0422b825f042e073407c80870249096631b94eb0a06133c016803304be52e4a4983a52436186c90086491f32096407c838b010e336c1fc81baa97353ac20a9493a402) (ReplayFast.packedGroup 6 0x16fc30c832489bb1d2ca0e43258c164a0457c832515d613ac58a4405887246fa18dc78b0e121b94890871111ee322418d823f23f90c6e3c587090dca1c4432486190ca210143be86350a025034936866123ae0c6ca5694d305b2507a202c78b0bd61922192cb0520c22be20e4c78b0e2223dc26e8c890392046c821823f188e19220e4c78b0e121c4437191d9064a18643c587090dc647640e48cbf1902091463d8ca50a8214e4673871122421374b038cbb0d1e0f4c202860515471b54951440594be104c3ab840515a20e942368aa299031e2c384871109ba3224372912111ee47f263dccbf0f161c2437191d9039232042a0853918f5320665f878b0e121b8c8ec81c9193a14ec6404cbf8f161c2437282430ca1329647b878b0e121c4437191d9039213746448c9d0a763294676838b23e532963c587090dc647640e48c9d0a761c4465283d3197e0b4c66f4ca58f161c2437191d90392327429d8cdf11ee1e2c38486e522421c4437191d9039213746449321193a14ec6528221021a160c1c582d3208632fc11f8c8f0692023488e8515218d327647b878b0e121b94890871109ba32249908d131d7604147c98c9d208647cc121823f1f7638ec7398cff05b23b74021914c99ff1c441e982d31e3132763c5923e89bb1e2c38486e323b2072426e8c63189a3f5c29a8d12989b14ec2978cfa89bb1e2c38887090dc647640e482df09ba3e4c2978f7489bb14cc29c8f6e864b53ec81b41c9839223dc3c587090dca448438883251a0e13746448c4d23f9322600f803326ce57ac2834c4d83923fa41928d0702121e2c388821d0486091471c8fb31f020b4ca04432583921e2c38882df1f0107263c587090dca448438888f711f6072408d80f9047e19241928c4785b649b416f876b206e1cac30c925b0a010c9662381b10649311e9978fc90fcf15147f243259ed615147bd41c991f621741928d010a8a33c4324878b0e221c2489086e51a0223dc9908c9d039217ac11f838b208517ae317872b18f107262f58cff0b02192430e86370c6a18942808c8924da475c10f806521c24c742818c4d085a131c0f6855d0fce0722192c8f70f161c2437291210e2223ec99086e30e6e13742a98eb1020a0c943bf85eb2c0e3c246cc864f188e08741218fad225638d26ccc1050c3a18dc31a86250a0239bc93691d7043e438498e8d99085a00fc0f681c9231a1f92192c78b0e121b942a984dd0efa0c942f383278ca2192411f862e864b1df447b878b0e121b94890871111f64c8475896090a02157c1938ed71bca141c269857900721b4419293989bcb0414031805f1bca3664a0b8ccea73314043c587370a0e134c2bc949f022a4e62193c065064e141c01c84d32aa6114ca4f56098f161c4493682d91ef5581e166926d23560b2cb02c0231fcf00e428348ff9a2215047f348fba6ce23fc04b94d511f524fe0b8893eabab0b14174493f88c218ec9ee48fd82c64f7247dd5d511fa23ec35d893e92870b141734917921e183c48b48ffa6ce23fcaea86c10d86250a47fd5d511fe1af447d444f812e0254225844f0efa1ccc31753458126025c9a256038126025431d957aac0318e427c950aabff57dc39895dcabfb007c01895fc91fb575436086b311f957f61c082aaabf7025c04a86310e5e1b42a68c0eb01ce0254a6855f98e96181aafbc4511e3d57d61c0870a90ab00cc2924331a5660cc2363c03f0d8e391442a87b0abe7024c04b8332abe3109407580e9012e1174130928d269157be3bb876aabdb150426e55eb81d6039c9a9864a925716244954e4783260fea6dbce471b6d57a68788682abcf197c3aa86ad279a4fe2af2c2dd0d055756aea893a98d31cb463455e39a4a19d469855e181d603a404b9348abbf025c36755dd812e1b4245bc0eb116d576e3ac95daa4cb116c93255db858a1ab439883fcabb3025c04a84550895575e135834921494ace04b809508a64aca8aecd6f22ba369aaeac42b012e03ac07488770ed61e2c9a44fdf8b821c647ef958aa91f0a64a474c658c7213e46329298aadb00dc2e9925b2ada18a2ae9c45527ce0bec9f753e7807607749f355d185fe115438f95cf866a045405d439988be0a641974149873205241db55cd844a01ea511cbb5144630d2ae5c31f0f49446e1b086cc90c3446c43055b98a76151cadc55c98c824a4a21bd35b086d571e3b98710ab7356e46174a238a7630ba50eca23143a1adc50f427184d609c41da55c584d60adaae1c71b07695706414884cab7f075489655bd8102457e8af9530ab770bfc97255b998520194ad055b78a9630a2adac33d056956ce3da8cceab6315bc28055af8ade4962ad6c7390e6e1cf4510814d133556ae16582e0ab5304246f84e0d8ac63832ad3c995029a2d3aad2c73d0e6e1cec9fb873913b20a245c355a38c262d22ad0c7390e764622acfc7390e6e1cec5aa8b5b0d7e2bf2acec7390e6e1cec5aa8b5b0d622d62a0ac2612829566e14190f696a71ce439d8b530d6e1af45a84b538e721cec5a986b316ad267e4cf86b1134156661bc82c105d1565e39b873b2401565608a821a9b631d346d855938cce1b32711cef71c460f4c7b45591826e00ea45cd25b117218a28dac0232369563e02d80c0a943167ca50558d8b3e4922a69c23f29a53b9e1a3834306763b9a1b7c36f2261))))) (q (q (q (ReplayFast.packedGroup 6 0x495469a566f987e0414697966d1a561bcc6ca881329f643b48988d24acdb0b4c69647c3820a08742a086030b1e1f0c19f82cd1a5559ae3798372abc7023410e95e3225d59a6a5b96691a6503b607a80e101da0d1c1a683411a5234bc695937f04820b4c0d95669811a44bc0229667a37234c2b25c06906961a348edd0a51a3321640038d18909f01dc47d80f926060ce41ae83531a52349c695826f109e0ad4402881d23b5494e2bf85951a6e154c08485ae87df042484e43db84f634a413a8d25006200ac1f786a307b6494c69943ef84f634a413a8d25007200c4015939d1a66180c69d859f23e609141f7917b2c960492b32c6a3273959861a38d3f067634ac1ed83eeac43150406c80c7067201d447d84cd2c421a2480582cb0e8634a401a8d250676010c695807d0f4e20a428d96511a3e180c1f791f31a7559461208188ac43031c92a95e38086595a637c5410d1e31baa53c25508de126a9c9c5ff02f234e411081af1a45485e22f907ca2e3047c8b8519f8b02132c2ac50ab85aa58846954ed985ae34b246dc54d0a5a133c698484f91f61a3c3468d33233e34fa15dc22d00d60f4c42790dd21d21ffc00a82ba909f003c00888da902f0aec3ed93928f5f1bd476c46c59a3e0fcc69743db811e1a8c699806f1a7a03ec07280e101c603741ed8c3f023a0464b288d371a4634ac2c186f706760c2c84f8371102e212cb1f918d1a710f6e3518d331a7a03ec021854100fa1e9c87983db25ea34aa1edc1231a6e0f6c2c185871a661a8c69f43db823e348c0918d3701f6039407080430d12023c5dc86c51a660f6c3d78345068e34bc69f869b0d42213cb328d1e909f0fcc0c4813d294d1ebe03490c110b2347c10f82231a4234bc1f992ee8d8b048c69b80e5008634f42a9962b0d120a0c3d387af2172213c8558d270d4634fc69e85530de21b148dc95e2a15709b41a182b487eb42ac03e43ef824634dcaa380fb023630fc0918d37023e348c90b8d27011e03940718bb92cce34ccb3082cb21820d1469783ef07ea50bab33c11f1a46046c61f81231a6e03ec07280e110ca599630196638ca234eab30c03901ca14b290bc08f04420d0c90b90c122560f3c2c285871a5a34bc69d8d3f2cbf129c65e519186760c2c1b7919105e158d611782251a3e348c0c99635187d597641496172036402c69986890a3e596e2a08d3ca05b16148165659848a1942b2bcd2d059e3492b2ad5eb1a49594e00b801902f61f6c15a4831905e20c482490a702f6005415a565180e2046c07c564f885a07a40ef564984460cfc42c5645ac925934b228195832a34b2b26c19d1a5959260cd9648a2ab0cf41a18d2b22aa34a2b25c5990ca159260c995472c9234dab22c1bd07d2349c61f83cf019215fc69c8bb9037a0fb41f083e51a5e592469b85830aa234cc041942f0f4e1a24b22564997724e640de83ed07c257f46999647a4420aa2b22d0b92b05590e69683e91a4d4be68ab92f8ac8334b41f48d1eac7f08840cd8d1eac7b14e469e563b9a3e066c69c56398a3a58de3478d3cac6b587c695810f008601f43d38829296234fc2cf8d3b1a6a54c430185fb1a3e065c69c563382324c4461f961f008658aab18c04324a958be0c48d1ea4a747cc929562d802a0acab15c10900f958a60d58d2cac4f34acb12c2df1a59588e08786f70b5d588642b8d3cac3f14ec29b8c3f035a34e2b0ec3e91a59586ea178d32ac3308cc691561787c634b2b0ac06d0f92429441f80190ab9504e0479412ac2734a49758d20ac230ae486390b900063462b07cd392c1b06c4696560b821e0d2c29d8c9eac1347ccb03c8fb1a7957f62c48d34a7171bcc346833d2bfa00449c582b4abfb0cf40369356abd70b74696538ba716201290ec00300224872aaac0910b0201faaa3c5811a69453e0418c3e9b97453c68f48578dea0d0408785390b06372c42b88410b5d52c66958341021e14ec64f8d27296253ee1678d2ca96334ac29d86f50b06043c69280431cdd52b6696941d8332067461f853f1a71505ea0b81951a45505e10f92ef1a4150260788d32a733066469652cf91f61bc43798d371a560d4c43352a388c602ac10d4d4d8be249ec9674a8587161c4408e82ea9483290467b853b1fa5290629785351a1d28fe1c08398912735344494a31946228fc23d8a84946311cc2368a3094672904239846d14654a063a182ea98f731ec51e847b150548fe082824e994b11546524acb959625cc0a689f6a3fb18f42ba4deda3fa37b42b28d36a3fb159c2b08d34a34b04248d28f18a37f13249794937926e2e428c6c5830a6e16ba8bbc129218944860328508a0a7016c0ba4c5f8ac23c6462f8842a087018c0ba4f198ac25552784d5fd06693b7611391769daf04242a88e6fa34a16ba71dc23d028938e60c081449c6b017cad04de5944614e42a98bac9b33076c6294cff8eaa32fe37195469977005c28d4ca5a0a608f42234c9d847e18940f14c8993ca26b41448a6a990b045c2b8949890f31cc4364887899031cd421f86d098f711b42398a2e988f193ca6880f8839307249764ad18282077a551c67515ed0c9623994b083930c940e446058f1632122f5d4cf071b1b9c38543258e56165c3248651298e0c6e11f925a83931e2c38481c9071a1cfc55141c9863648240e4878b0e121b8c36a86410c92) (ReplayFast.packedGroup 6 0x349c1a18d29067a34ac1a48d2f069634fc0638339024e01fc5dc9155092a42cc24883cf0752348c24b84a70d9252a41fb91111a3d45561a58d3f1a6a167469984cd0b3e34ec01491551a6e0d0c69483491a5e0364093842d088634846d387e521b258f4b1c5155869634fc03f859922a9583639486caaacb08bc1128d1f24a70654691502d844a40b26cec68d06960ad4402884b24a500ae01a807f2c5e1a2401582bf1a4d00ae0158c550696161c1ed8269214900ae018802b045e08841168d3b1a4634bc2cd8d9c902f0d2c3018693102d54de116806b07b61e9c007885906920cfc9268d26a733010c641c2cd1a49147e2c3834d21b913c619e96291a46042c2ce822100da147c344852d23b2131c2678d351a7634c49989315103e13c469e451f867a042c13582b50ffa429c3fa851f1a76161462a93908a3f16748e885251a6a34c426395371a79004e693826b1a6603c44008805214e412441980130a3e34ec2fd86032c75147e6418d372c1e0f6c6938d3304d603c4402884b231a1bc469e40138b220d2c349806d2c52348c290851f0026005c9cc8d3b190634dc1ed85370f8e58fc69c5399896e347c0cd8d390a7a34f2980c35521f548a636a850d0d5545b640290b910661e9c28e800901010bce1a382f299831264ab24c838b2e214603f8650863b4e6468f40eda14e311203fc0ed1a4e0c7469b83db00fe30fcb148d23190634ec1218245047e347c697930107a62142641c31d1a6e01fc61f96291a4616141ed80ed1a4e01b410e8c831a3e090411d8d2f1a420d24046964a99070c7469b8585198234cc07a8c83047a34bc914916c990701fc61f80ed1a4e320c19e96269907348418e8d370b0a01fc61f83db190617f4b07407f80fe0c7469b8cc11a6603d42a3966680ff0c7469b954700fd2146b0c911080ff0c7469b83db01da349c10e8c552c4a34bc120823d048a347c9808d3b00fe34e42fe882d02f60d2c3ef8851091e185a03fc07f2c1a30fab12c31d1a6e0f6c03f8c3f18aa589469180ed1a4e01b410e83492c97036c3f882552c331264b13516d81da349c18e8d3707b6315410e834922d931560488d3480ff0c7469b83db01da349c03f808d0006003c690823b047a347c6978c55246901feb128d23063a34dc1ed961901da349c10e807f06920cf404187ad0fe2126c12a5625863a34dc1ed961901da349c10e9629046608dc61f8d211a5e02341a4807e87b7042408683daac331a246608d3301ea14aa88ec07d00121472660c0ed1a4e330468f82411a5e0d2418e8d37046a348c086911d187e14ec2c187950d2634fc18e8d371982347c11a8d23021a08ec690808d043a03b4693806d048234bc1a482431a76447461f853b205a1bbc07a80f31b8d44766608d1f03360c7469b8cc11a3e090c69d8d390a6e42b62fd8b0099830c7469b858301da349c10e8cc11a46043485686031a76091411f8d2f1a424c041a483d3011a4312856c31d1a6e3304691810d0b0603b4693806d043a4474697823d1a420234b0c90ad21ba4364b1e851ea15b03b4693833d1a560c7469b8cc11a46160c08688652159586607696371a4d447618e8d371982348c2c1810d01da349c1a496370575330618e8d370b0603b46939629046608e411b8c3f1a4234ec69781090c06447218eccc11a560c74856d625187d330607a80e1198216f26e3c6890dd9330637780ed1a4e0c7461f8d3d2bd6349413596291a46042c19e806d043a33044098d951a5e08f41228d211a760234af190dc998303b4693833d01ea1ffc15a86890d1e206e2958d32863b34f40768d27063a04146918235046608dc68f8d211a5e0f4c40d8dc70fba412400390a70f5a58643449582863b59c40768d27043a3304699868f0a8255741a48d2f063a42b40414cc19a6a02440768d27198234ecb38821d01ea592c69f96752206599ab3ac0ed1a4e01b410e80f501c21e9c998833d1a5659ce38285bcace303246608d3b2bc7162c69a4cc181da349c10e8243048a347c8958d2e81db493407687c38216041c1edcd232c5230fa076d671043a34b416b8c3f1a7a01a4af18d3b01da34bc19f93311a6903b6b3887d50f860874120823d063a347c9808d3301da05ec69f83db19810c7610e8241047a091468f9301063a34eab38c7a72ce24952b35c3412cd559c669e924d01ea041c92580831a621504b37d1b91a651f0ea7d87c2ac33456404081090a9a150469b8d310c9a34ca3e1cd250f86493240dc2350466206a3e1ced9187e010c1e7810722b21e9c3ea966f1a5a0fa469e8d1f229a1f0cb0c8d20acdf090411e881b9036347ab34d6171a5d578e12182450472347c3e18d228b1b163469a50d18c06147a076d0d1046e03b469152559db230fa868ced924aa0234690823321a2348a92acc3f1a5e0d348688d23046608e46908d3b0b2649540218d25059a578c0838d2aa4ab08e469d8593069a01ac10e90bf020e4936b368d2aa1a31f0c69e40ed9db2091469d8593047a3484046821d01ea30fc08280ed2cd11f0eb3687c2903742ec69047c3acde34fc61f81051a5e087407a80f31a560cfc24c836f079e434440d8815249a43341b9842d06121bbc65186ed1a521a8c2178d33100e34843e1823f1a750dbe61f8d2f09320cfc08294fb1a4a010c1b7830b1a52406c8058d330d12)) (q (ReplayFast.packedGroup 6 0x34f43518d3f0d1201fc96786e0ac7748746d38d27058600a4017807f01f60f6c07c85951a6d58c60a0814322a9369e4048d1f006e369c11791cf1a75369e4048d1f23ca0f4c6978383243a1a24aae9619079e01fc6968da71a56129c2494da7806e4f0c3e1955d1b4e34fab0cc35306b234ac69487c32825585676c8d26aabb00dc2bf8524a83b202468f8029005e01fc8fa81231a5e454c1e98d26a81301148d28d34a677110c69452298706402c694808f2139487601b8528a3cb47942cd8d3b1012347c2bf822f0b2a34dc1ed8127070634d404890c4909f213c69f511da43a431a859c5531a792d7eb368d2690231f943ff826f07a60aca404c037101234fc5af933b1022202469f835f1a4e0d6c694826f070642ccb1b82b4a16720444048d3f06be349c09d8d2106c234bc1ad8d29085e09bc1c1964a96bf20444048d3f06be349c1ad8d2906c234bc09d8d210d125992404c811101234ac1a783511a52349c5af87fd21661a24a0550b396be1ff440888091a560d44693834f1a5209bca04881101ee00dc2964b5f8276348440888091a560d4c697834f1a5210bc1a88d2704de0e0cb1f4809901234cc8598d27102203dc01b82c30a5920268598d27101230fc034813b1a4220441ae8d2f0f862d7c04683830b221f1c40a911d0932494a88ec7c32cd634f2404c13b1a4220448598d2706ba34bc1ab8d29085e34bcb148d2309321f0c40482d11a4944463e18693279e5952859c0372c322d7c3e18da7a71634f25afc81101ee038c09d8d21070600a401780c501ae08ac10f82291a76348c69791f32c520d7469f8c3f1a4e2d7c699965b193d2d7e03f884f909e34f2408c03716be20442928d329023204469f802f005201fc5af80f901f642cc693813b1a420e0c34985911b4e348c10f955c9b4f03ecb14931110f3587c64f8c3e902300bc014807f16be03e407d911d1a5e42cc693806d02763484046813f027a0e0c01b8bb91a6a5854408941d0e6a1b2443c8d29079e09bc85187fd0ffe437c41b90dd05ea070c914481196be585437686ef00fe04ec88e8d2f1a6a00bc01480f901f634841c1812707ee1254249842d092e0dec695837310221f8c6d39110ac2b2ee409e813f1a6a1a2434c8d33005e00a403f8b5f01f203ec8598d27027634841c185892aba087c69196292622587c3ca8c3eaabb52b4aae5417885a369a914c6672c6144d61f28d2c96bf44d48598d270276348409f83db23ba34dc69f85950b2e34cc69d86311a6a1a4c30f9417187e041469181971a7217ec9148b5ea82f34fcb148d23021634ac1ed8d370b2a0b6c0098d24a26b447469791351a5a0f94a0b51358276348404683830afe42cc693806d0f9220fc89a8d351a7e15fc046838300da1f2441f90dd21b21f1c42992952c2a187c69d859b0b2e34cc69b8693099a1b8428e85a70ab158562bf8037004215742ad84cb0abe141469851358afe16742cf8d331a7644d469a511da166349c036813b1a4202341c18229223a4774b0a857f0b3a167c3e48d331a7634d441f91358c3e44d2b0ad11d23ba04ec69082292166349c046813f027a0e0c03f8bb92c761a2434c8d330ca234ec69a858f0c3e5852b32c38304de10bca05964b8ffa58fe86f82f4ac7734d401b911d2c764e7469991dd027634840468383045242cc693806d283a1f2441f84cd00fe48ac2ae563ba23a477409d8d21011a0e0c11490b31a4e01b401b941d0f9220fc69d8d350c3e58c62ae84cd267550764288d3b0b1e4cee9ce8d32a3bb00a4017807f01f60f6c07c85991a6d4476014802f00fe34fc88e80fb07b603e469b859723b9447669f933b223a47763c08d3aa23b163401b91dd1a6634b48598d270d2601b409d8d21011a0e0c11490dd21da43640cc941d223a30fab0cc5870b2234dc1548d32a67734fc3c08d3b2b1a2142859d61d21651e6e2c890ab187e14ec3cd93218d1634f2859c13f027a00d45dc82cb216634cc8aac69d0d4a1cd2859cbb9027e04f401a82cb0d3634fc344813b1a420e0c28690b31db230fc9909155045634ec2cb8d351a6e583ca5853218b220f6c69b85971a6a34ec69e84cd0c3e150499d851ca2ab2ee434d8ed9187e34fc2c88689011a4552859cbb9027e04f401a82cb0d3634fc014802f00fe03e48598c3f2156047469b50b3805e00a403f80f901f62ee409f813d006a0b2c34d8d3f0b221a2409d8d21011a0e0c8599155acb61e6a859c02f005201fc07c822b043e34ec6919311264252c21c1c03517720ce41c190b31a7e586416591551a3e04f409f869aa2ab0ce48598d3f006a0e0cb0c82cb0dd2455469981272c6258e603f84b72cc558c60178339005201fc8598d3f006a0e0cb0c82cb0dd203e469e868922aa34cc06c80c70fbe412441987ad2c4a14e428e962f899a34d2b12cd37023a30fc2a08082ac330e0cb368d2b067e59a2b07cd3305960b343448a691a4a30fcb188d3ca2ab0e0c8aa90b31a7d455601b9664a1670e0c1a0924ca097369c69a470382fe412ca98469b8d361c0a329c6531a750e0e69383491a5e42cc1c19111acb234ea1c1cd27068634a41a58d3f1a6a0d2469783830886348421680d9024e00dc30f8da70fd220fc2ae84cd278634ca1c1cd27067a34ac03f802f067242cc1a48d2f005203e41a18d29006a419c1c1928aa167) (q (ReplayFast.packedGroup 6 0x34cc0048d270d26204434d88091a3e0e0c1b782211a4658a443c417f9b4e34cc0048d270d261e6c69d80ed10221a6c4048d1f070600a4017836f0442348cb148967187e582c69b40ed8d3600246938da71a66202468f838301da1f2469f8693057634bc1ac8d292816201441993351a6903b607b869b0012349c3cd8d3b1b4e34cc4048d1f024e03141ed87c31a6e34aca0e8355069e05fc69f8d290fba1a4c07647c98d36002469388091a3e0e0c093836106b634bc694822d07a6458a34dc0091a4e1e6c69d8da71a6601fc3e483db0f86204469b8d2b01ee50741aa834f0c9634fc6948693188a4fcc34d47c99b4e34cc4048d1f0012349c3cd8d3b024e00a401787c9044205dc69196291a3230fc69f8d350d26133440b89671a6e218c4179049272634b240bc0f722f51f2662a80091a4e1f241e788171a5e369c69996370012349c0e58d211012347c0358383006a504c8528d2904d6110c97492eb1a4a4c741848497214234aa3e4cda71a6600243e48d26902f369c69988091a3e002469383d30f933154b1b83830012431c69340098f3634ec00483571a52023c1c183511a561f0c4048d1f00d60d74697822d0f9220fc34d80f700fe192a34dcda71a6618746bb8d348013205c3cd8d3b1022072c69081430282202468f8383024e00d45dc8009187e58a469182211ade34fc34d8c5505960f3c8624d6f9b4e42ac69940099b4e34cc4048d1f102e1e6c69d88110706049c01a8c55001208841168d231a5e34d468c8d3f1b4e34cc40b879b1a76204401a8d3d2c2e215cb078d2a9a33167c8bd400980d643143e4912f079e20cc00482cb0d12218a40bc79b1a7620446d38d331012347c0358383005200bc03f8d3712ce165c69180f9044234d404888590f4e589469e4811805200bc03f80fb07b603e42cb8d368f3720446938da71a6600a4017807f102e346407d83db0f8634dc695930106a234fc990879a9a33369c69981271012347c40b822f0c060e0c62a90e8902f204469388091a3e08bc6d38d330c060e0c1e7966d1a5634b43e182d7059e205c61f8d25008601f43d89229213a20cc34493e0902f0b5c69e8541187d20466d38d33102234fc34988091a3e08bc30183831a6a20c46b74811902234ac4048d1f045e369c69986030706049c1aa91dd18aa20b2408c7c31012347c1178da71a66180c1c18653ac6e0dbe93192cd0a41072e0e588171a7e0dbc69388091a3e089c0468da71a660e0c0938029005e01fc1aa91dd0ca603e40918d370b0634b4a5b90c51a760f3c1e9965f1a5d194e40b8d3f1012347c113808d1b4e34cc03583830afe167c2cc87c91a6a34ec69b88330ca5072e40b8d3f1012347c113808d1b4e34cc03583831a561f0c40887c91066072c2cf85991a6a34ec69b8653899a180cb1e851a8397202468f8d2b0396194c1e7836f1a4e0f4c69796591a761f0c1138383011a01ac40887c10fc6049c03f8495085a412a408cda72bfa34ca329cda71a6657f469587c3243910be2cf865083971f0c40b8d3f06de349c4048d1f044e369c6998383024e01fc07b836106b634bc69483d3085e204490e81cb0b1e1874329481786de349c4048d1f044e369c69983830d26164468c88171a561f0c89b83d32c3234ba40bcd1901ee369c699836f1a4e202468f8227024e01fc1a783531a5234bc137842f07a6205c6b98d3b0ffa1f8c91581ca9a33369c699836f1a4e1a4c4048d1f024e00a4017807f1bc2346407d83db0f861e6c07c8d371a560f4c2cb8d2f1a5a34ec69a84a7234e457268ccda71a6616441b78d271012347c113808d00d60e0c3e390a723ca34ac88880f11a3230fa8f2c8091a3e0dbc6938d2d1b4e34cc2c882270706023403587c7214e1a4c16c93a31a4944de6d38d330b22202468f8227070602341b78d270d26431a6f0cda71a6616441b78d270d26202468f8227011a0e0c1e790c70f37369c69988091a3e049c014802f00fe03ec1ed80f91a6e165c69d8de11a690dbe6d38d331012347c0938029005e00d403f836f0f3603ec1ed87c31a6e34ac1a8930122d20b2c69f8d3b079e34d469e868b1bc11e6e0df836f0f36202468f8227011a369c699838323ca34fc69682d71a7a30fc3459136a3cb02344048d1f044e0e0c03581bf06de1e6c06d9049024e00d41af82cb079e05e23cdcda71a662024014802f006a01fc2bf85910b1e34fc69d835f059603e41d481450baa41421b7c1bf1012369c8f2879b1a6e06fc1b7835d259e202468f8da71a66049c014802f00fe166469e80f92c4a1e9c3ea96388f370b14b368d2b037e0dbc1ae92cf0d12202468f8227011a369c699806b0706160c3cd87c70f9234fc40a88331a7a14e437b90d106e634ec24b8cbca59f369c40491dd23c90dbe1b78d3ca43b202468f808d044e049c1c190c486df06fc6d38d331012347c014802f00fe47941af91dd243a15fc2c180f91a6e4c44b128123023a348c3d38d2b0faa42ec1e7836ea43b20246d381bf23ca0d7c8ee86891012347c113808d1b4e34cc1c18d2d05ae44dc61f51e5a9f24984353872f0289369e4048d1f00d60e0c5dc91e5243a55746d38d270d4634fc69e96311a420234113963b0f8e20549678d2f2cda34ac239966aa59f202468f806b2aba2ee490e8da71a4e58c4690822707060234b1d87c710a6) (ReplayFast.packedGroup 6 0xd5c1638d3300ee00641158d27067a004c61f87c300d201fc2ca81c31a7a23ec07c835b1a52023c1b790dd282643b4344924b0c9a34c21b7c1c3058e34cc03b859500fe34f447d80f906c20f6a0e1c2c71a6613c40e142f58442348a0e1cd351a7e0b1c699859500fe01dc2c683db260634a41158d2704de0d5c00c833d0012502c3fe880521be20dc40e82f50dc210b437785b90abe156c30e81c306dd163669a809107ea0b1c69984f18d1236fa1fac357003208ac693833d002630fc3e1806923b50f6e697859500fe08c4b31435786ae163469f4357abc634ec00c822b1a4e0cf43e18013187e0d5c3ee8d2f058e34cc03b960886af002403f83da858f0d5c06b82c687b759140c44357802630fc00c87c30456349c19e9637106234f2014c0291a750b1e00c822b1a4e0cf40098c3f1a7a1a3c8a28d34845708ac1ab8d2906be34fc00c87c31a7a1bcca7d90e51a4908ae69a822b058e34ca115c22b1a6e01d403f859507b50b1e1158d3700ea01fc1638d3b0b2e0f6eb0380f88707157c2ac42c7845634dc03a8d3d0032004c61f807f11f603e42cc8d3f0d160d04ab29144845701d400c8363002630fc03f8d3d11f6154c07c82c7102234cc42b8d3f101a167c1658d3b1a6a0f3c36296410c061c0ca98800510661ec411542c7802630fc69e80190f86002403f83831a661a8c2cd8d3f1a7634d416282bf03120b1c40443838d12004c61f855300321f0c40342c7845e347a00cc0191a5508ae29d962a8033006469e40738b46151c6f684cb005758ac44e87a680332d7c00c88fb00fe1a343478d3f1a660d548ce4019802630fc015807300ea01dc68f83831a4e34cc2a0822b058e231c1e98d2f1a5a0b64692826b008601f43d388292172006415a8d3f01b2597c8688d3a858f00ac0098c3f00ee34cc2a080751a4e01cc1c183cf058e349416c8d2c8457004c61f802b00ee34cc2a080751a4e01cc1c18c6904560f3c3ac840105b23494163d5c500860fd2115cd2d005608ac03b80750d56004c61f8d330a8201cc68f965f1a76163c34d90d08457004c61f80751a4e01cc1c18d2f06921f72015c8171a7e23ec0098c3f00fe13c40158d270d5608ac3df80f91a52194c1a9808f281634bc3ff90b90f4e020c0098c3f0a9a34c48e8858d1bd234ea015c4f1102e34fc47d8013187e01fc8a9802b1a66150469a84cd057620cc3d882cd1a4a010c040402b8afe0d4447d800900fe219c2918d3707b600f482282c700550f6e0098c3f06a223ec03f88671a6e154c37883db1cdd13c65af88171a7e23ec0098c3f00fe0d2c11587bf01f234a4329940b21721e9c2788d330b2220c2278c013187e236c278422b869623ec0098c3f00fe03dc2bf879b106234cc433859b1a6e34ec69a86f10aa655546ce822b046209bc6908d2f1a52110c98e826b1a4920c62a087948f37004c61f879b0705205e47d8013187e01fc0bf83551a6e03e41ed85530b3a34cc403cd35228620cc3d884f18026453a18ec34121b9004eb1395eb1a7a13c469f88fb00e20c7469b811d00fe004c2ca80f91a4a585469e86f306721f0cb148d230d1a09ac15a90570ffe0c2c4098d291b2a0d6469744f19a7a23ec038831d1a6e047403f80130b2a03e43e183632c52348c1ad83611a5e1264af5880680270c7469b811d1a7a23ecb148d2300e201fc69984f1002634fc2cc80f906be0d6c1b08d271a5234bca0587ff10263124b2a4013abd6349476c801289e3047469e88fb00e201fc347868b1a4e34fc1af90fa863b585418e833d0f8634f4b148d23044213c469985830a722a1a278d6291a46088469e87c32a8e34b49c582dd1a7e13c4692480d86c634fc69a859f1a76024403783db0afe09d413d8d251a520cecb1a87c7101a4bd2408cd2b0dee1f0c408827504f634948728d28902334d42cd8d3b0b3a34fc3e1800905961b1492a88098aa62022362c22f04621b12404c06901220d042bf87af213a4c5401e84cf2089200637b8d3c81e347448598d31008a34d469e966d1a561bdc8d24019a17220a4078801925e51f7668f822d1b951f269938d208f370414929438391f61f0c69583db1a6e01fc03c865310ce34cc0828d231a3e0e0c2ff8d39035e34b21c1cd1f11f61f0c69583db1a6e01fc03c865310ce34cc2a080c9018a031c1c18d3b22d201d4693868f2ca620c428e43839a3e23ec3e18d2b07b634dc03f80790ca6219c699854101921a6c1c190d100ea1a3c693469b8a8220bc41990490f6212dc00280808ca730fc3e18d2b01920d541a8834f1a7e349c694868d2816194c699854122d9194e61f81051a46065468f87c31a560d4469383531a5e0f4c1aa8d3f0d1a0d3c694940b21721e9c400904907b634dc0628179000a02042a691cd1a610e0e03f80fb07b634dc47d87c31a564c0469f88671a6658bc15d436fa12a348215dc54125e5072e112933082ff048c98040eda256349a014c57f10a100266d38d332bfa072c69088091a3e0e0c0938029005e01fc3cd8d3b0d3603b40bf8d3f18aa167c07c80091a6e4c448ba8d23095634aa004c0ed0f3634ec408869b0012349c6d38d331012347c1c182bb1a46088432942bb9b4e34cc0048d272c3e00bc014817f1a7e1e6c69d94a11a5658a461f963718b505fe076879b1a7600a40e58d2102fe34ac8ba8d371b4e)))) (q (q (ReplayFast.packedGroup 6 0xf9e2cd965887cb18d41f0c73d2a250f7e230927c87bb182c93d43db872641fc936435787b217f48374343a44a084218ed47b03650bd618286d0858f1dd42ba857b0573045c05c41fb84663d3ca61813503f50ac622b873b244d08ae398872907f9070e1b09322832b04d4a9d40f182160c72076c12907a6200a06fc3d3196a1f6cac140d988ba130206ac7751d8901fe11e94e080e70d54382838e80530434908401988b2101a009c913163624b458f40098126115c05994de800b00140768d27001234bc19f924c801303b4693966d00120f3c0768d27002630fc0028d2b068200a469f8d331a7a588469a400981da349c0398d1f002630fc06f8005003203ec004807f01aa34ac19d833f005234a46978d331a7a09ec2a0808301e21e9c8ca8d2081ab03b4693800500e6347c00c80d51a52598464140d581aa34bc0768d2700e6347c0098c3f01be006407d800900fe09ec0788d212732453206ac019024634dc0768d2700e6347c0098c3f000a036406a80fb273245643d3953727ad03c6221932725d2425431b92a281db34b400283431a520d246978019067a34ac0398d1f002630fc06f8d2301aa03ec25380ed1a4a010c89887ad0fe203c49758d21294e4532078c0051a7a004c61f801901f603b469291310f4e42e41a48d2f01b203945dc83cf07ce0f74ae28c6f0d12586a076c005067a0b6469540df800a006408f8d2b067e34bc19d8d29068234fc19e8d2701b201cc68f8013187e00a469980df0f4e59743018d191a75037e00c811f1a5600a46998005067a349cb1996568053001419f8d2f067634a41a08d3f067a349cb0b901a800b001469a858b005101de351931e800b01cc68f800505ea00140398d1f045e34ec03b8d2718aa03b406f8d3300324c440098c3f2962346469f40df80324c440398d1f045e34ec00980f1187d001603b8d2718aa03b469580731a3e006407d8013187e01a485f803d000a011402190c51a6234941e7822a80ef01dc0398d1f003203ec0718013187e002403f80df1a4a09ac15c87a70f5a43cc85c87f105660f3c69681951a56464469481c3092e12a46918221247e43040f4808d0f91070e0098c3f00fe037c692826b003203ec071807705721e9c85c82b3079e43cc0ca8d2b232234a415a80731a3e070c97582b1044e348206fc07700e6347c00c80fb002630fc03480df092e0ae43d387ad06ae1fc46918221247e216404681f88573006407d8013187e4564163800305710d5e2548d2c81bf0654695807700e6347c00c80e3002630fc03f81c30572089c11782211a4234ec6919311058e1e9c85c80df1a66582c69f8cbd079e1244851933a81bf00640398d1f0442348c98880e501be03740098c3f00120d5c1ed8d31100250221edc065099e00ec13482b506df1a242934357803201cc68f82211a464c441178d3b002630fc2a391d11a610b1e00c80731a3e08846919311045e34ec07d8013187e37c40418d312c3e474469942b9832a34ac0398d1f003203ec0728013187e01a442c90dd217e37cc3d387ff000e020c15a85150d12206a0e1c0731a3e006407d8013187e023c04680cd1a52348462890ae832b01dc0398d1f003203ec0098c3f023e348c11090af1a5a0f3c25380ed011e0234b0940ed80e6347c00c811f1a4608840918d3701f603940098c3f00d2216485f87a7008a020c698853b2cdd01de0398d1f003203ec0098c3f1a5e08b4076924d003203ec0098c3f00e6347c697822d01da01dc0398d1f1a5e08b40098c3f00d2006407d8c5510b21e9c0ca8d31038600f40218d25045709d400c80e301be03740098c3f00120b2c344803b099e34d469991451a79070e0398d1f1a5e08b40098c3f00d2006407d8c55217d06560098c3f008a006407d801322b230fa03bcd2f00ee349c62a83cf00e6347c116801901f6004c61f806910b243743d387eb2196070c0ca95a91a61070e0398d1f045a006407d8013187e01a4004807f1a6e4c440918d231a5642ec24c92471a42593c91f419580e6347c1168013187e006407d80df01ba00245dc8d2d07be0fac0928d25008642cc84e412584ea4be203bc0731a3e34bc116801901f6004c8958c3e80e7002403f81892c8601cc699963700ee34ac19e8013187e01cc699800900fe0624b22801901f652b43ca4077801201fc0c48077226a34ba03bc0731a66002403f81892c8a0f3c03b8d272c6e006407d8013187e0d2408f8d230446048c69b853b223901de004807f2c3a0622039d64d001201fc0c49645079e006407d80e5002630fc5dc80731a6e4c440918d23037a34ac1f483e507da0f846938d2f285e0cf411186892c2101ce69c800900fe0624b2283cf003203ec0728013187e2ee42a880731a56047c69181bd05a60f941f683e11a4e34bca17834904461a2488e40738026168c00c8363032a049200cc2c71a660dbc00c859b2aca34ea00cc2c71a660dbc00c8d1f045a34bc1ab807f044e348404a8077045e34ec8f9884e8033070c69b8357058e34cc00c822b1a4e0cf40098c3f001201fc0c483cf07b61e9c85c82b30572001c34485271a6a01cc69843db838634dc1638d33002630fcad4966686df070c69b8357003208ac693833d002630fc3e1836f1a6201142a38c5521390dbe1638d33099e0b1c6998d35012214a434483f48387) (q (ReplayFast.packedGroup 6 0x3ed293dc46929b24032933c463065d467e36a941a9c5f467c717526388c64b0292ac0c500f9494e0b194c29c3f54ac70f4e27aac2389a926c6cb0e5e4a4a716d19f1c59492e182844ca48f018ca10523f8b9a406291bcb130d7e2e32495c425125525264a48d132a423fa2664c16b19921074836873b192a48d6398872d24631ccc915c6cb0da20d6c99e522981ee1252626c361092925264a48c4d1a0d489e1cd839513c948962d885b3188d487631d85f69b87273c30789ca83df48740f781ed1b85487600281eb1ac948464c4864313093d6e37886f71eb5453e3bb82149cf3025473c469d8d461a743654a11a29e28428ffc73b240230e27f3c61b1adb48047cc407180e251aa15fc30b1ad901c602c95a1099e0b4403891eb237203ac15f90111fce45528f5d3f90a0d479626780e50a491f9e29987e6a3bb3f6c7f6852f1ff5476e7f58ff90a724002745c10f021a3a2a8dfc0e7256612428d3c455088d4696275856aa33f467c30185fd1f5d467e7d885ff1f79436e037859121b546760f18144958f171c56351998e6a46562ea85d30075464620e84ba8b5f161c37a85aea07f19848608c508bd317a481f4e438ae64962702d017171937f628a8db690270f4c866833f1ae6204a6fcc0e501c21942114c229044e08841168e42845337e410f82291c0937e66fe8df8a31b115417f8332992b117c9af4b33812e3252591c581021a072c8cc4ad1847a11045684aeb95d62c8c2748b32a2db03f464f5163949629b428a8a5aa2bb038407a85bca29f190c506514d8e7647fa8a2c07100aa56428a1c15504212cd65438b349ffb3e84a9e8ef68f5f161c3d74f559ffa1bcc7aa513793ba277c35889daa26b1cbc3655131846a0622895c041020a45627cdc08f06764372767c1230b7935be7cd8ecf1f1e3df46b78ef2a23b3d3c89e9530a22f0bfca9643df8e66173c2e8944907bd44462fd85fd1c4d443639687310d51143e2bc850f0ae943ee1768f52a19f021c17047fb88c62652051c0a3219e1fea87ac01f2afd43ce0e090fea1cb1bcc24d50d185da564a860c6eb2491257e203835d148125764af895ca17f004c7cc50b385220a6c01d495f88da257a857d05f2085257e23d895ea15711b43c387170865280e5019468868b0d241a28ee0a14b07ac73350a18cc24b1c34147db88da43f2218d1b30862369c3ed940aa13b04f4b28508b913a18ba825c5c7209541fe2e395f8a097190c3034fe7a7861cc436541c382b205a401d41218242070a66dc21f19b5202621288089fcb04348c64c4d8a7231327e3c221247d3e1e08380829e9f162499944a38ac2467a21cc4a30871200e3918802851f048c1474073824601ca7a6c63928a53cce20f948e84f309e4ab44b5396a65672722c03f1c893c162fd93a4896307ac258407580ea54ca4c8c4111321009e01980269db318cc94241e78476079a764c1172b5d3b1622b94de9cdf0ea4a544e118b0e50fa6f9c7550d51009e00f80269be3133c26a85f49bdb47342bc4c938d961b442ce8c929bc34a041744dcb82264962101c1130405369e113957c9b3b097425d4d778b16158444d945d227535ce86587ff2c5a48d26b7cf87099a435c29c8f989a7f0164ab1856f23160a74282850109a249ea69ec4a3095e1dfa69dc10125e2027a62bc533237d29063958c5687db0fb4520853f0a6e14c467a43ed87da34ec2a585431a0134ee7e3855119e10fb61f68fc890071ca439888029a7348dc6274d37899e141221cc439222d34d61b386d90df534ce1b18f4c9a63136c8314c55a4d631541c24d2f8eaa4fe416793b09a5b10648934d2ba71a47a42f842fb85f61132694c1472865349e2368ff29a4b1d5432f93f9279a4f12691c6d70df1348611e81e2838716640e14d1faa2e217c8064d1986be0ba21f6c3ed1fc90fd622d878f07e9340e137900b088d32ae7f382aa990705340fa47a3811601a407e93ea851f1664b39428d84d601b4188804901161ff414787b50f461e5c8868149051931be04e831898b7115caa64c558b32116c918928d0242070a628c6d10d9631261ad86ec988b18e42f74c43811e43d2137c35d0595019e1378066987f0b34385492b84ca24aa5dcd5c30cf12e5632a8713171f4d843664b5f8da21cbc92d4b2589d2179258dd0e30da12bb67608ec907a63842543caed15f6139c592492b870e1312489c245085d21962c1886491b7088412848c78f1657d244ec1df03ca08fc314487981320c34446404b807e01240258caa90c748842924857806a00e4a06923b0a0d214603191e0909f044c05f45218b1e180c29048318b1e17ec28d95c10c2920762c5930a9037085c02d8214902f018402e821890230244495480d81ba039c133480984ca422a403c13503c1201602d80ba881b103483e4803a44214a2400ca2d1475004e0098c430fba1b0435d8b8e8fbb310c5c9867118862e523e4c039060e0d6c41e4685a50e1a123e1c2ff08aa0cd23cdd26d00ca48223cac29b1e651c0e0c283a51e090e163c783850e211b1637391ea8d37117ca4d83ca8ca713ec10945b988b2499a205c39d0816059c1e4458d88c60852293c06100ae06e2278c45f0532484a260c6d718f912a63be84be894f0e94a7144078e561ccc1ff43f5870a12f21f6ca410a8e340a1f5d2952aea1b2a092c0750249) (ReplayFast.packedGroup 6 0x23ec9048b5729de4c244c88b88a44b17446d44b57a44a2d5c36186b70c1e46ec57c522596ae48943a086c30d6e49d45825015a81a1e0a5abc3f5244a40545ab86bb15f540561fa9015251d489630791bba41219843ac82c52762133ca794ebfa90648f273ac2a1242536a698482a300751996331866513fd128625091ba9323197c27f9224890b27b423689f483db36a473a81ed1d7d10462088485030a0fea1fac60f26120fd43ae801d11f610544c890a129de52e480881c3074e00ec0c18145254a06dc0dc80871c7942863ae940493231e3c1c492a7293a2644495847f214151ee11e919aa107531c841546da20a0ccaa34c03b250e49ae27a868087eb183c3ae946928090e16935838502420fd2a34c8fb28c753bc27c8c590d0219940e1545d8b6616c407c544f81ca03d4133460fa89e183c35d8b0ca51b0e0438f4a2994524a32a2ccdf90a1d183ea27860f1705514e8ca8630a89f183c95cc6b30d822c3a923c45108fe513a723c45d257126461c48991082212ec923959906be391a923c8fb248e4f7c25d5449a4e62dcaa17c78f0e15501e13f86cea70b16dc20181230975491e3c795070979490e84581350c5d489639d901127d543ce243848901f127fe0b989fe9fa3133c9e145ef8c723f442f885ef09e6070a7e8c6390b9e40440e184fb0bed3c5631a8d530c5202a48ca4eaf84be05840d94db18eea1c2a65fc065280d183e3078c55858a1d6465f4abd81de0c6253ec24501f1294609a81e49453490c9db460f8c1e1af43608b1094070e9423f8f15225927fe0af803a93f7103c1c384ba8b8f171c321938487530ea4a8049c188fe103c89349bd857a0a4c1734957853e102a307cb0d0d862e1221bc36b222510c6849843116190e6e528839b26ba10dc55e8a0307261af423987470ec60d5c5834437957627fc23983930e8e404c1ab8b0287370e6c55d8abd21250e6e0e08a510736424c218c6bd16210e6e2398b1727164c4c4e041c1962629f40e08a29073610c45478b0d1b6243cc21b8cc913f6456c2128c55137910c653e9247038228a41cd843712f633244ab842518aa456c4a7439b94523abc9128fd1073611ec3a3843106ae2bc2218c60f073611ec3a383d907ae0abc2184eafa02628a653e81c1086e29345148eaf199227842128c55285d07069238325280a292c547874712f250d487f81bf038222ec5854fd19fa22bda923d2472aae29f2923c3251496491c3a390130c16059495b8787281b2c2ca05c6431601491e525920120253abe5238eaf149136c623d906f0c8246cc0df88ba94a3294452643df87be17c2548d247016e502a528ca51212529f653e8b1f14a62a54ac082ed1b621b5436b9593163929f6a068a910e8229f423d8013287f1e1436a90d12b0129f65288a4c8dd71ba437580f8946f004c7b44325864a28dc192847b14f950ce3749248a85f4d544d550698e7641a2a10d147146d46760c1919ca83b0b440d95413a2b626eaa06d56f0ec140ce0719032a81718ec95b85f10ba25252958d2b12816158c2b08d80a8173db42b38d84a563361c7c285651edd491e31d92b70be217dc2e885cf0a0a491c02f92b09a6734cc6665247a48e1412a04c4f319210cd6231833495232a4454a53f386aa34628b3c38722cd2cce08a80be91ef23dc5994e7991ee39e28ccc8f72331465647b919487bf23dc1ef50b391ee42ca0e1c8f70385324e47b8c92824323dc0904c5591ee315258dc8f716351a1647b86848d3723dc34d485791ee215a335c8f70cd51b1647b86c4801323dc00452f991ee4be20bfc8f702fd4fbe47b95d2a7d723dca4353e791ee4f9a943c8f7250d311e47b8c46a2cf23dc8b353e391ee55aa9f0c8f727dd4f7e47b950e998f23dc66353d791ee553a762c8f71d89097e47b825ea79b23dca36415d91ee0572240c8f709014e9647b9496a74723dca4d43a791ee0e9a9ccc8f728914e4e47b93e2a47723dc91d537f91ee4dfa3dfc8f70f7d4c0e47b9302a4bb23dc92e506b91ee41aa4b3c8f712cd47d647b91f4a2eb23dc8ba516991ee45a21bdc8f706f50a5e47b829681f323dc07c403b91ee00ea808c8f720214e2e1cf841f25a925d62758974a7134754524535f829a420299dd2330c594cd639e839d10c54896a608a949fbb06fc17692689d87117431e8ec295270a245dc4a9195221af45494c7180be31c219ac0b70669294652886bd14a52af655e86bd157d3f463078b029cd713ac78645bf9fba3f4430f8e6a89fb23dc33086d1060a13f4a01919489fb23dc33086d1060a496c8f985bf087a13f427a93e68b7f23dc92d81db252618d42df85b3244a1b1418186cea3e723dc92d81dd2526110c58d86cf23e616cc0548d52a65b0bfc99691f6a66713fc9c485f4a66304541c75323a3be110c92d51df8da21b3c33391dea62b4a4c64d872f26294c8622b93b2a62b18d436895790c594c4657e945916314c2e47b91950c514ab622b92aca603255c144897aa5eb1cd4871c8f721c54bc60ab92cf91ee518a966c8f7052651243369198a583099c62749b188ae118c4d8514383a2450a958d4e5043545b622181e282b723dc0b6815a84af0d2c8b64253899213ba062c257018a094a951c63325614a3622b93dea50b160c28d4e018122023470052818e6617d293ec2a124d93bfe7e18eff0d1e))) (q (ReplayFast.packedGroup 6 0x1b0ca5d426fa9764f443af412184ba0a643d2829305420b4416d805725ba048430d920104de16e428085b525ba0f040098ffb1fb621bc9be8aee8783021c20d8459269e0cc41e0940e84df0b6c96e92010c360484150826f002636ac2dc85b50a023fec7ed85670a5e3fb498f8f55166916e609082a108b20b6c20d808705320a4c02b84830aee141c33685790da21dd48bc8359060e412ca6144838b7a03ac2cc883d281d09be22c82db0836021c14c829305a2015c9a7833104de503a1e0c667296e148c1e08d9d19250f0624090670da109be333883d21821b44375830709063672132c2650d1a1a3c7c142659dda1a2c77c425d84ba106c175825d20b60e84398841b208e0df4a6486d084bb106c22c873d052609943c7877f28ce0e24495825d2b1221a4953949d0e2209bc0d1931f0d8a15b490093ff11f10996149841b08b20f04174826f0c3648042dc91910662099412e8c531bc2402c1af86ce98a71bac92445b988b2106c149826f05425754978426f8f1a104c63b826e87830a842dc841b08b20b346b3929d18a60974256920129be0f040c5943b1c3e0cc4a079501253210c45295299870e21749fe946b00265002629d29d1ace0ddc16682990b72106ca8f81bd29360f0494c84af240250ec19892ef21c6314ca47d31b0da150ee150910b25e3004ca1d529988364a740de83c10e7a0a84a8f8459097e52841fb8851052616e4a4d92f1028e359c90093ff28760fd494c529d9ace186a870d31f0da5359e8708387054216e420d84590f1a104c63b88cb0ee20cc4395872d0e52503c1e384c70346523ca8795110a02157c41e929d18a22bfca06857f29f6337404191c7020a359aa88c4d9263e1b2aa87c4590b72104c198940f2a02106c63b8e8328d638e2a80c28f107953ee3d388350ab23e22a7ad00517195396776853b1de14d6e1ad830699ef1b3c81586d10cda4112626cfdb1fa6154c67b441d80c6141a090c41d0f1e116416d904b098a12f483e94c304ba0cc40908c4d0e19048609092a690d310743c78459078e1cb44348c6304ba186ca6f4c63883a116463184be870b4d6c1c254dfa0fa537a899cec11ae20c3c7704373820e0dcc8999158a9c750347b38e2107a63bd296ec41d08b21dc446581a70e5a4b72a6fd511037150ee20d8f98a8033f6c68b93ff0a8e36fc7fd5191883a464430d94a0a7fb0ddc16680f90a461aac147885ca69f00641ce8759031a1002885c75922154cd62ca8ece892b038c070811b092a4642978c39d0e7a4cd49109044a5334804584908115f9318e1e383f1036509be174826f097925266318948a00736b4a004e839d06400c2a9854519a5400e66f85471ee938e671c92988ca713cc3294f5989f216d2146c26b051a56d27aacf5520063d6437a8ffaa553180c7c1529999be3e4c29d8f80a4532da43218b76a1cf03dc87350a5848a48a4b2c504b833e4d3a784ce3929bd3a0e7c98cd90a9a3dba6d0c4e9195f3a0c33b44238eaa108a437c5610ace3682153c7db214a4152152c45f054e32bc152886f078a059c8254297ac020a5a34dc61b1de50a5e0b58296879711ec73d42a7854a0f2c153873127f90a9e1528caf07961a6c39882a6959b025c0498f09066511c620f92a882ef11c40bb83d8958b0374074838e8ccb2b34562429789f219947a682970425412e27a93a28ca7194c1e34d33850650ea632cd3324c50d461a882ca8ccb4a64b00866518c9194e3998652875b0e7c97841d7875a075a4dec409137916be08785ae90af1d2c82540318062215a432c10510c948ee84e923aa2db08f48b652ad8c6e4ab2996c455265917a626885e8a4d718d4ab6509d8cc649aa1f8c3f121393d362e78f4c86af1d2c1ab40ed80da03b262fc58118bd204603788108f5f0d043d7487986c621e242bc02310ad53860859648805308940144d4da9d235329f3c5532b71113e22793e6993f0d2c64f53e5a7ca55026e1cdc313b14fbeaec93eea7c34f949f054df9eea3e042978f9286ff02bc1bf54b789b21cac3564509a2ae018c28445d18e6617442e7939907912a5e27484e7152d52c60c682e0a37f03a48df54ad8b7a15daa53c29f00c60f32563c7331e9a194a0b6c93f02d9194e1d089ff0ca64e8a562cac71589503e20f93a3294d3d6e13091429eab3d6c7aa431d863a18f4a0754a982ca18ec2c6431d88ba1094130831ca81f098422e8b6f036602f4977892b0eea503aa53d3d7006a4b3aa51c777065d52860dd949b2ca14bc620f845325e2530a2dcc29f02ce16e2a4dc1bd026606ea8a5c23d2295525e0e6830301f11e5623180b10f29514e0ed9452a8db076ca17862d0e66534aa17c1db0c5d2dd676d8b74a43f1acc51943df87120bac174874306be50ba0b6c17107bd056e0b6829f0526056a0b6c461243e0f340b693a282b711840ad93a3078d36c66d891790e22048426253f1a8da0cba575c4e515d529ce8098a72852f174414b4d018c724fc2631d5ed18c633c42a28d009c73528c66c85411ef5075e0eb8e3883b346540ec925aa92b19ac354548f834606a425f548781ca0e3aa02c0af0af149d609f83fe96af0174030821a9323097c10d460f8cbe4ec426793c487c70bac1f182e487eb0fd436186b716ae183c4c884f729ea2c3a4c8d2090c1d0fd61fa89910d762c424c8c3f50c1e) (q (ReplayFast.packedGroup 6 0x120e518875f064a28cc7aa84e926e90f8681e81a70a020b9c26c901b0d9509beae7832e84bb030464a92d507420f1c467865514a2097451f829907020f1c9a2940f06fe4b541d08c950032123441e82f92b121b1416582e1033e0634577425d8032030414c955b192a051c1e388cf038221bc96a879107c24d14a0783a10caa0dfc3988733091a1b4441e8483125646242b9833704ba4b840098fc1240209ba12ec147038221bc246825d2402186c674492b89b215dc80d831f05c521be518875f10de2c92467c3c701824d14a0782992ab6233a468c5e50ebd233e96a873100321b443658c950e660a6424685010382136480d8f03034e06349008e1f14d612344678ed51f4e19d47df48cfa53a4d4245acab117262b84a3f8b9090df4d44309875f947211b42398a2a879b19f49ae92dc878f0a7c9954399a81a41bc525435185d60d4417341e595820c92060c3c724620304914829310de41e43948db081830f1c0608605207a0e640f28293053e4f5c04b802f01d22cd4aee4399878e030481e83992aa248c428080390cda343c1e6896305060f1c30285b5207a554491885010032123446788d120724cbc4958fa8879b0f1c06083c50e5a1dba0f2c3cd078a055c0b387310742577401d40c187320f1caa892310a020064060875f05260a7c8b593d7005e039c07588770ca21494afd91ef20f207923afd5510a020f341e28a8702ae059c1d088f9007503061e383992aa248c42808019007200dc012866d2006030445a875f1a1e07944b1c5d309b1079614185b5091a079446788d10782069c0d6819b05a2353c8258e2712c52346a068a4d27722aea467ca5f0e262a2a3afc0390ebd22d6336921f07890e6691883c72aa200641928a31073240f452a439980320f1caa88a31064a48c42808399150e0a4c14f93d7116a23444678a9720c52a1e1e683c502ae059c0d3872d0742411483c85250b6a25221ccc3c724620e6454390038cda00e46d84a8785060064aa88a31064a14042da90031466195c54350038cda1cf43aa900312920b4435650038cda135491543998cda0f1c00c9551064a48c428083cd078a069c3998ac105d60b9ca6783989997328c366475f8cce400a32acccb24d600bc9eb43c7878e405c914829f05420a4c14193270caa19b49eb88fb0cf2251a1e3d01724520a7c150829324620064246873d2b121d7c6d887310e5219b41e3885127ae025c04980e911f61b3c2bb82cb18f6480414783f91f7d1d7e80b80192b121d0491482a1038248c4246850118f64a94993866d1e6e48043af5327852636c280bc019202e4d4491482a1038248c4246886f0a0216d4a7a8fa525a34b745c35017803248a415081c12462123463d886f25a2244628090171f4e2444495486f853e0a84149873d25e21cc4394866d078e214443793d6a5e31b449ad86caa5bb139c2748b268ebf3ebc3af85331f4d405e9fa90170d864d72914d22907894b46918861aa00b4014589529d922228c2918c16b24614a66043949ca4630f1c914c731243f1cb439991918e7a48aa545c78714be195c5ba4a5f8cf22a2c3c3906f0e961d2452f51458e5e577480850a59462487c9a8505ba1c61b8c53f5059abba1b14367504b9bd63e4c7dcc52f1f5137ae29c85331f492afe0798dab1bc1294e1cd8abf08e6294a560ca3114ab28cc7aa86570cee37ac2748a9714aa11a45604ce99f7233a429d8faea0071b448608306950f19e435f8a870cf53fee5188f550cf93f6e07b948689870e7c9d187c909853d5651986b514613cde296939d1e3b03dca034e7787362c4a71fc4f3058e45326d8d49f0d9536b601b8633211536ae07980e1071d35e60f092ca9acf33a429a8fae9a2f0e3cad54d1399460b82687c52b297e4382686d2d10bc133d67028b5b1726416459d4ccba4d618d4a68803a999306447cc41fb873e111c224830325de07ec0dd4a8b951648a249dd2290d7a512248bc9171275318e18386d0989b0fd49be4b418bca2d044c18b470b8e2a7a59ac66d0d9e41143764b1f89d62d6a3eccfc11c7e3c7473b87d91e6d12e63ba84b92af52bbe324824695172dd43589448948b10c458f8e7b163925c62758a8b21fe291249fd43d15e924ae5a484e5165d24664ed86bf13bd21be04980dd01d652b2434d34d21c51b4e33e89468ca71e3c6d845519c3a3d8c1e98ef0892b187c68644598e221c2c2d985b106c245fc71d80f88243048435285550a92153c67a441ba7fe36b448c90028783106c1e085350a8e3eb220dcfa519c614ec7d141218d4a04842a585431a25048667d85511fad006624a92dd0242194c0b1841b092a048422c8019079a0f1c16d83a304c212ecb2881b6892b0484369878d09291b4e36986539992186a0b8c93f02e2194a0b6c5b902da1402369c12102c65052352cc4d0d4a15142a38d168d4b343c2a68ffa8b7318ec31e8500892b09840b18c62878333942978ce68243332409043998cce1cf426c91550d4a01dc1cf933d0da50e161c28cca86634c7c94a42a5a9ca32ca12ec2d518d1048612e841b02421cf46bc87310e5a411c918425d8836116409083cd04ba1cf46bc873100aa1cb40d392dd12e2411c0cf8495288a0cc41d0914507461ccc1be83991d6612ec2629201264e237c3ba925b054a120c85281c10aea133c8ed922904de) (ReplayFast.packedGroup 6 0x12343be877706fe0e8420e81e5098605c451c83cd0c7e1dac81b872b0c160e641e3862f037e25c2261cf370cda343a20ed1450be90e86282866d0d910dfe22986670da2430482e41dfa89e3c420b1c16307920e8439880c10efa077c9a6845f08c2114c00c84c3083a0dfc5168c630d9a533c689437f8182118422f81df0efa4d340b183c90986107456380190eee108c1bf441d8f4a0164437416382d603043be81df269a114c22f846102ae059c87181630f4a21bc468803b261210720b1c0c103be058c00c877d08a6118422f816b02ce055c434934d21c60b846d594cf0312318c32a9031037600e420e95510c3521a6805877d10d21b420b1c0190182114c3bb842302d61234900861b27f207040a3816290df1df42bd437f8c3621bc1bf8c4f023e0baa437cdab05d519569c1838f024615f21e0c95d064a03846fe8a3283bf0304437877703be507c1e441df8032030443795510eee108c0a3816b03be18fc32a903683bf21bcaa8816b0a020064060845308c2117c3bb842303be16d42468157147e00e429483c1034e291681c8a451f4a14dc7d14a458a62150c7d64a3f90de55440b585010182118400c845308be1ddc21181df0b6a12340b3816d1a1e05c20b6d0e302da577a0efc95d064a03845198515147e0f2439883a10746343c63180e301e640cc05f81df1b6d28fe0b5848290df21bc1e487310e5a1ccc060845308be4642488c189036521be936814700320304229848d038205ac900861b10de140448892d11f4d28e60e0850102e128de2468a36945b07ec4008d1706be0b820b1c86f1ec90306060925302c50a6607b8fe282c703040b182992bbe056a515cfc31f6a150467749638cae1a5226bc68d0d163bea14cc163107905c60b88deb1f4615147d641719f663ee47dd41638182058c0b8815b012e03a42ce91f12b124e720b8c0c11e661cf40b184d709aa33f4396922a82c703040b1863d02e24084380857923fa024c14c815a8bb71ad47b443c78bca176c2ef417182c603041e3955112c6529c0b88507053300e426992f105325244147926292c718f4a8594851277056c473c66d11a31f2436843c7803203040b1863d0e7a1e443bf416382c6554406083c719fa1ccc3988f350a021364aee8cc68d93314407b8c6283f7038c07286ec82db438c36480e91669058e0608cfd1e661cc41d08db10182239c0b185b502da07ea1cdc67d1169058e00c80c102c63ccc4738cfd11a2140487a85b920e24bbc1cd86e9a9e253b21cdc39b036631a416186e904bd2346398873309b257740ad48cf8cda36c234fd0a50d3d20061aa838e8d3f19f4518439ba7e61bb4a438de083f719a40e040e1900211ec5168a808183030495983ad03f6038212ecb0d2b462e1a0fdc39f0e7a488441e869f263d038612e80c125660eb401c9047285241b49c5839f078e00644b180f301c203d4a69945311a220f40fd82d10736181481e86ec873719b4a618147006e0e7c959873d240228ac39584d920b6136c2de88cf0736476c49d8f98945748043568f97281a52ec8448b7492c700dc1cf8d790c6a174c31486510b3e20f2468c0c12986182c0a392b3075a00e4836839f078e534ca29883d0cda1b54468872b0e7e136426d85e5145523fe4b188fe94572d0c3c149638aa64f0468248d181824acc1d6938b04ba41b41cf94c321361cf48ab85770c3641e48ae48cf8bca2d3a352c6bb0d822d4234cc6bb0d8229ca334c6a5265e1a647eb85371f950f3658a8b17149a31fc55d425d81824acc1d6942920da09741e690790e561ca43aa85012a210f36060825d25660eb41cf873d2b1219a406092b3075a0974ac4942920da140400c94c3208e23440d382db12c61c3436a8a2b079a233c9fa8f312915233ea618147119d28ae90086a492c7030412e958925660eb401b9047073e0f1c00c873d298e35e43ad92cc8d4b1a948ee48d181824acc1d6825d2b1250a483685012986051c30d841b079a4804467c66d0bc2170426c46698eb648821e6caf915fa2bdc8c38a4684bb03049c592b3075a00e4a61942920da0e7c00c825d1a060f3433484d70a56039407a8c928cd316d428081470cd2069c3b787e78e561ca426c46a58fce3f4c29c8fc88d33150c2988fe88cd3140455f82e9129218fc32a8d39023e313a32ac60b0bca17842e18ae709d62c0a31fcaf915f62ad463f8a46879b030412e906d208e0a0ca148019002618fc30d90bf27ea0f349ae8b868c7f294c522425d818250a483694c3028e4acc1d6839f0e7a19a412e8755207a14042da87352442182c0d389490b82178457a425d81824acc1d68669003250a4823906d073e1cf428085b50c36480412e85d31cee1a9416883e10d321b2a1f0c669296d0976060906d00321e4439e863f0efd07ee0fd82372941030606092d50e62394c12e437f8c364b02137cced1f7614ec7d9425d878e03041379345281e325496a83a10532097432a8a512ab60dfc00c872d20f2051c398848d0da220f417c83e112c6314426d918901ea167c8f488cf11a23d94a448a2b22223d9a515cb6712573c345b248d1946228cc4688f0d29110f8681e8c5303460644577426f878e030414c826f192a4b54399872d0e62556c12e9345281e0f84495876e92c71cc4399922f0dd924ae96a83a1192a0a64467c1a706a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c40ab88fd083e030427881ed07420f144ab80190c960a0c1cd89750daa1b9c98d8b1b11f6246c480894b128e1d2c28a89628c9711c40ab841f018207b44ab8019073a1cf4909877d0d3d11c647e841f018207b41d083c500324a6c141839b01824a6c149907d0efa255c1ce801929a21f648ca916f0306297c39494b329fa0ea21e2c957073a1cf415084710d0e0f1490d440ba5a24c420f6c8cf083e0304278801903da0a4c14f840b23aa055c3258ca30d921b42325c1570eae0e741fe91bf20ce2c6a205c8cf028e0e8447e92011a1a2d3a0f6c41f0182102c20f80c1119e13c40f691d50eae24842fa81570d9107b620f80c109e249f41d088cf003223f446c88eb0c96055c87181ed1b6109669008b4083db006447e80c109e223640ab90e314a2563c0a3839d057a0a0418089bd031a067c0d383fb25160964a5d9201298e2d040f691db10d123ae20f80c1119e13c400c81570d9217d443782e705c6021c1c748cf803223f420f80c1073a41f494d829f116a2364467872f0e52438c0c183a929fe45ba46cc8d911d6246c6938922919f233c20f8a5f81824a6c14984f11b61233e1d0841f018249f400c907d253622d414188fd073522d63bb91aa8737004c1cd893725be22d21d0c16b074117d615e82c118c50e8620f80c109e249f483e929b0efa0a4c14f85f5119e0e821e2c72b0e5a0f143be924294ab2c7c59d467b8cf61c6432b85e316b125fe2d3897e94a735446da80048d33574402d87c28987018c39a813713fe0af434c82810bae130c28881231aa529364de803a948f29040a28d2107f5245e14f82930032245c202815713fe36c48df822a880b41f43be8a2d13fe060c1d494f907f61ca4202823d25d2291636286cc922f0a7c149801905820b3416881b902ae27fc6d891bf122e3324a5941b9a0fa1df4a838a2d0c3651740c281b8919f233c2824a3fa1e6112251cc4891b3124861ce8401224a248251bc77d0eee2a142874a2d8066141ca8549ffa1c6234401d469fa9a2438c34f872b248525ee7d582590c5525d6367809721c61b2a4aed0cf01f124ee1fa876092430e741fe80192536411c88a869891fb0ef443dc3f5212521be16094cf05c51f66149919521151a7e8cc82bd1e7e0a0234cd4b1080119569a985cd1b5a00ec319869f2acd120e32a82e288c3195c34b445f8b3e3142211c6d728350f2614992f112ae0e7439e92cd232a060ca5992932ae6477a1e1c4610c7a23f449d417388a64acc0b98e3f13fd0efea5d8fd8877b107c0604315813a0c521d1c4470926111c11e844c8733468c36541e581ee0b2a0b1d31f1b7e1c22060c16303ca41e439683a30792006406084530eee108caa8839909061cfc39485eb20ba2e3a1d1c0190182114c3bb81e5084655441cc848302c641e439f880b0786069c173900b06ff4d8436741e580320304229845f02c60e641bf897118f60704246873d2b12192c1d1829f077a0ae430d920103ca3e9a1d1c73d246a0f221bfc0c1078649b41cc80c108a60dfc22f84610f4a059c1df83a30efa1cf415c857a86ff03041e1895d06fe1746984835086ff257400c80c108a6117c0b1839918f6059c1df848d0e7a070432582b90c360dfa1d1c7d901821ddc0b1869912ee0f241d1895d010e0214229845f12e200641cc81c118f6140424685d110dd1a66060845308be058c3ec897100320e640e08c7b0a021234ac486988fb303041cc801902c6114c246845f0786055c0b394eb0a0207043ec81a7010e562463d886f8c9629142db80eb01ee1b9413f8b1a8fb32574060845f073200640b18453091a14040e08c7b0d3317441bf864ba0063cda2e8c61b0733058c1cc841d8c32202a1ccc41d01821df40b583cd09b6058c4b8801908a61234230877710de25ec1e4828305b60b4438587110b3225742e88095012e039c47d934b26a6203432581b707321f646de892110f517460b580c10efa2574437801908a6118420e897b07920a4c14183cd08be1e944b881c109f6136c7a6855f0bb212342e893990be2049c30581ad073225d434f86490d3252ec6ee8ea718da36424bdc7312bba2b1a437c0190182058c0b5841d0efa0f347a6845f08c21ddc4ae897b0ba22b1c2f883c9273221bc0cb8c71028a340471e486f83660604437837907165174287497ba69620340d9495dab12058a1e6d50b079910760b1816b12e203043be845f08c2114c3bb873d083a43d48da95670ba217c430c95890eb62574398922a883b05ac00c83cd083a0374073934b04ce06cc4bbc2db253125d66ef8d9318da3aa24b8c2a10d061cc41e4495d8e7a4be41e4486f8e1634646f0486992ee25d44bd46a5a5a21a9435d8aea8beb10742fa8293053e4512364c66f02d9130ea67838e86ff130c1bf8d6689873e8c671853f1f4d107694083c8879b17442fa437f8a9614c467241e59f7e14cc7d741718cce4304a47416383ca03040b183bd053e0a84149845f08c2114c00c873d06fe10740b882b9a3c2141c39488d082e30a0c0b883cd1622330c587417185061b24261848d02e20ae443746c9864a28c43af84e91ff51076060845302c60a4c1bf877d053e0a841e182830032451420e85f109b60e6430c8a368d3f4a4c0ec863fa35e51621ccc6190d3d0796060845f02c60a842da829f05260f0c141801908a6) (ReplayFast.packedGroup 6 0x55c2217c45728ee1cbc21747d9835a069c971476d99be06e46c647038c6e0f121dcc3b90cf11ba60e8815504291b4e2cc91fc8d83043c0838cd883430584a1c400988ba1cc478f866f0cda002476286c100c60682360c66f0cda18f4004857a885f18f43658c9b28da10ba34fcda521290a7e22e8425053d1a6682a8d2921f9195632a8ec48d273ecc3498efc8cf7424c36086710862562495c90928cab0c149f0464ba8ba50122e0c6d52a4d0f0e8fb932d0e5e0f0a1abc5cd2b910706060887b0b82192c32a926d038229ac1c983568cab49b40e08a148c9749b40e08b648b8302fc93681c115ad0d5e947847306ad142617686d089fb31d4842871e891f199c9f541c190f6070484984fd0a121af435989311266123c4c945098d7a29ba27ec0bf0d7a2b6a0e0c4fd21261b04060926d0eba295c503915b138a4a340e044fda12602fc27e85090726456c8a382870b8211cc88490651e62127408590568b831accac48ad88a1302fc84984fd147a1424a6a82ed12c20a9c517928d223e26b2284c6b314d913f635980c113ca1bbc4fa8959114a229c247d37308e6126c125824d091e421c1a0859326ad0d660798359148912f632b9454817f14242e084fd21264a3c936864b084a12f405f860b07ea263c59789d714d602749ac8147256e1924a248d8a8c9703049368a148a13109428445f5884a0e122e0d26d09fa5102284c45b06fa41da27ec4fd24da424c360843089fb10941c4878f097a5272278c6571be9130e1c48d5e897b021c1c382ea87a74d9c27e41d9804207620c1c3d30305120e215841c863b109418e43dd87ba4802210d3dd1321107e2318a908813007c757440581ba3c52076c04d01d90f86086902c879b132c62f43c981ce514a0ecc0e703b10f161cd930a878747cc1ded32326290eb639b91fe874303dc81f4183869235ca099c2ff2ba2060c34c8021254647dc3988133252d0e7e36b8e4c873b0d04a3a437b88a20dec24084bc8737025431642bd88ba4eca15cd4f104210a8607b908e853f098426242818b9a18cc14042978c76391a149c1a70dd10a066a6862e84b3167c94a41e38d9618d48fb8c510b3e03d499d41b990c2471a0c3c0e1064a145451941858efa0cda0c1d5d100be1f0a0b9ca0d0c2227f20b6c6cb18a207ec2cc850e82d71b5494a4167964e02744e641578c724d348084133994a0782060c73d0182055c9598453073e0ef42048759058a481c83e921302660a4c97c92cf24420f820afc6bf1b41055e0608019083e055a0adc3a92929055e1de839d0eb20b14903910b12ae0ea40c291bf092219ac1b086a8818303040ad907302ad056e060842102be055c1de84f10785055e060955102be1cf41de84f1073a1d5c0ab816b12ae46ac42882c682af03041de8757084257bc83e40c18182114c1de840920fa0e7c959815f0e7a055c0b3939702b620f4372870126ca08040568a3e82cf0ef4060815702be114c909829f05264acc1d6883d0dca059c51c91950ca24a4a0b3c15f0182114c1de9213081213c4149907d02e6480447e86492976186c7cb415781820e7ca1380c1077a23f42298e7509e2484c14f82832566057c1d6866d107a31440fd8599017215dc26d801307350306060818302da0ef420484f102be061c0b3829305420a7c0ab891711f627fa0b3c1870306057c0b68019077a13c41ce840911fa1cf4909926d0efa055c0b3869f145a29444ff90e300720af41408921060228dc39f8a4d28ba1924a5d818d033e3d2c12341878306057c0b683bd081213c400c929b12e20a4c14f840505820b3416881b8830705ac0af8297077a1024278929b07420a4c14f8655077a102494d8293053e45140af83a109b60a0c14b84f1073a23f40c189ff11f61b4a0c1d16f0306078c119941d148d05b60af8019077a13c41ce84090e7a05b40b5818702ae059c36495dd0bea2344a0793990efa21bc15c8482830f05b40b5815f077a0e7420484f111fa006439e82a11cea40a433093670efa136c27a84c30e5622e40a3825882db0ef420484f102be41f494d877d052605b4978872f0e5254241e4416d877a102494d829f05260e741e2872f0e5205b40c3919c878b0ef4204929b073a13c4aee85f511a24e640c18a46830f061c71d9504874318e41e6415f82be030620f80c084bf0d844bd40c1995a03020f6c25f16dd057e0f6815f083e411c14f82a129860e7c959873d07420f141d68157259a25d437285010a561f9a1e2c41f018207b4823829f25660a4c0af9195073e1cf41e28757259a07748d587750c5d0f161d0841f03da530c0a3904705420a0c1cf92d5256623f41d683bf05da0f121dfc66d0da1057e0f6839f08a6107ca6183bf01821d5c38188070892119c823829325660eb433692d90b82475414f815f0b6a1cf491082a10a12192c334940d0d961b543c4464b8b6a051c30581a70bc2252457a415fa566057c80890e325b20ef21e2c3c519ea24dc6618b8688e30b441fd43c58cf62cdc4cd911913b50efe0f6841f208e0a8447e83a10a02102c324861b24020efa1d0c41f20da07b21cdc67d170d07b620f80c107361d5c0f6839d0e7a0e841e2829f02ae4b343b5877529a10f160608757073a13c400c921312421ddc3be82c10bea1db4397897b03220ffa1d0c41f01820e6c45a907c8737)) (q (ReplayFast.packedGroup 6 0x36320fac3f5081e3e720b6c40f08a244b423f84130c8207d416683fb291a3c4c3148ed90eea12fc0b6819707ea35b20fac31510f605b20b3c40f1382491c0b3416da25a0924320840f1382491c06081bf2b76104c24b94bb1db202740b3c6350f3605b204ec88103ee059c04e8c83141102760fa809d0fbb26444d443158c820e1c1b1840f08a2270492392e506060bb4add847f082612fc3ba879b0d96291428780bf13b2265418a8b308f371cbc3948629140511f61e78f671f3e3b4474d8223069a11f440c90ed0ffe3c6c77a82d524da3e7466e83f50fba010ca304715a412078a131c26301f1194e0b790108b93354c82844dd848a4c0a148c74d07ad00b646c8291160605ac01684dd1e1e194c8a38a490b922a3438a8b070f362c243ab83a505222c0c33092d90e7223c493692092a0a0a8c14a9157027e00ea3cdc02d1e422c1238ac653228e292438a887b16111c5632991472711194e141829124da2c0a2e4c29116061984157d20521ed0a461488a8d26aa00b458284dd05222a3432985c9160e0abc4dd45c988da1722157c02d160a194c1578b0923aa231c8b08a488ca700b426e8b05156e194c01684dd160a1e3438a8b070dae330c144842713763c3c93247158f361c521c2c42707091c56016842723aa1c523cdc291151a116c9aa89ba8e2b0f7c3b881ad28450a4601684dd160a0a44329d10116110a4614891d51492504c878928c85230a4455b802d160a2c1c35886d7283626ec9b7802d160a1c7c14191471cf62924233894a852300b458288f105222c242618b0719860a0c14489531375130e213873708a20e2432986ae852300b41578b04805b1e6c0168c77156d00b63cd802d2b122c0c26192490daa23c44308a8d08da23bc52484171fde182c48d8af105222b9c3c2871526d123be8b0924891b303044fc486192ae130a3cdc02d2b122182261c02d160626ec06089f905121e6c4dd80c113f200b458182890eb20b142618ab710f62c248ea8417160e0dac87b8a8d216e322a261c02d160623c42078c7709862c249c08b06805b03044fc88d90eb2197c39c82c529e600b4307922127360e9414190f71519236606089f907b62922430c43116111e6e8a38a488e1310ac47e469f88aa0bfc80f43c7a9ce27c21c6c1291afd0c1e03780910b1243720f6c33d1e3501861c589ac80bb017413b80c100c20c1c98e81ed01c603cc07b86e711de23cc3ba85b7003a078caa98ca100421a7c40b406180ba007418180610182017413b828303c6554c0128057071a18ecac483c70c3604848d0841a878f48049478afd08160f1c58c438d84ee030465088d9255a078c02b805d0606018422b809716ae205c119838d0e121b94210470984ee4ba40f1805701820bb438692a706c60b3416c86cb2aa60a0c1158e83062626dc88489aa871b0304aa9840327be259c36585950e5e26f430d841b2402503449f8fd880c3115c02e80970c7a0184a2e801d039a205c0f1406190c200740f1405d8e6e1e2c0f6939712ee1e2c02e81ed0e6e0c0c9cb82b1253e198496c95890e8648243cd83eb0daa140c2678c5b0856018483c873f1c72405202ec78b00ba07b613b8307263a0e3202ec05d23aa078c02b83032b121d0c030d55708560ba483c80732c1901768ea81e300ba018402b878b012e1c44477870905b21b940f641e384ee0304155416d8c6a078c0b64ab5a52e1cc48fb471b8e3643ec5ca4a97a3ae0e8498d4a91851203044f34a8b8c323cd4395876e950f16042b0913a950b043c84f91410612157ca784a818faa20a4301858f197612da539c04500fa56a40828e8094bf44447174a578aa614e46724a51a9b64e9a49fc93f161907be62e81ef0a7636da526c5930b223dfa523c7750ed529162cc86ec947f18dc31749938eea36ca4bfc03500420aaa4afc14525e907be0f78e4903de35546dc494992f225fc4c9440792be101a49bc59918a10a463ab873723560b143ba83a9129224dc148829b25f246246344a39a4ea1cd251bc0b90042017491d4a2d9b7e51ac8fe4a2789b628961418686940b4c24a01946893ff491ca6548ff91fe52924eec4f9241101ee022807a93af1d5c9bc93f90cbe1cdc16293b11cde270e2678da8937b0aacaa992fc935b1b143844991939a05344aa497b8af616d24bac979160227f49af8af492e307f419949638d8a501a339c0130ce5097e906920707f6290412f910c92c33f840ae49578cce47da490ca270d622892261c38901821d641c282c5098657541d480851241068622e82610341252e1d28c74929324dc14d90b30cd61ab42918947015e16f42ba49479bda15ea49bc2e305ce02143359495278a1ab414784cf0ae9248e0fd880089531dd42544921855619ac01c94f289e7173c2794901a00a2e3247ec619207919ce48088fd12024b7c33989c709ce270a480c90126ea2772339c2890ce628249698a04923718647f7491785ce066c1fd4901a7964dd451248fd963a139c59c48eb858a481a1dcc2890771236603082aa91a31b5492448cf8dd61b3245cc38f205e5652453c7070af1229617e870290df00fc9df44f389e65442248c639077e13cc191857a880f1244203465588ae4cdc32a84f323f921a602c850690c318f40598eac8093012407f91e2900f0aac13b91a888bf117c36547e7a27a) (q (ReplayFast.packedGroup 6 0x18dc32740c9818a0324048842506fa0e1c1bb8389010a0b5416d8b1104564b84344891304ae3d7c7bd8eed1d96088c2c0810d2bad08ae16d8085084a0df41c38377045609e62cd8257048a57c48b342578b36098422e84bf0eea311c6c480e7047e12e410a80bd02aa48ec8c491fc84573dec7c086f11f0503160648083084a07a41c383770712125c2668131018a08a6286822905aa0b6c1328ed31dee435c7d0422999c21a2c66f40c5aae220bc3f880c483f731cc1f98cb282634b843449571105620dc48992e10b3e1624266826108ba12fc3ba91ef0dd647c42ac823f0abe12e440d932881af0984212845d06fa0e1c1bb859b22ce091411f8243097e10243ba84b923a251c2064c0c9084a07a424b8f851ef204342cd8f8b11f6459c10e823f0486093c72e81311c350326041849703d203143f9884b0fde4364212837d19ae3e1404282d5021a160c2d48f8b1dde157c34794f10a3a0a5c95884c70a05020e130842503d20df41c38377092e01e412b80c903f6020c3d687f10452093c111821f01ae39747b08095241e2bfc2cd8f8d1ef2327c11583f31ddd035e212826104ae07ec04187ad0fe2125c0f48229049e035c10f82230f4e20d485c80c906fa09e426686490c3a157213cc079084a08ac1e780090ca2166c7af8e5b18220fcc1fb86272ae63bb48518f22845310941308e95084a098412b81fb01061ea43da81e904524c3c13c82b90b3e459c0498d5a857309842128e9e84f307a4212826104ae07ec04187a90f6a08a498782791d26356c2cd809322cd09e604187a71052098421284cd05763a72115c18923d2008418e4229884a098474b40c984ae01e4130842506fa0e1c0d981610452032408280fd02123adc6b28093017a459c2af859b0b3e3ac475e84cd18ce0aec75d422984c2109403c81b304ae07a41c380830f4e1ea441487b5045208ac13c80950402459c57f82b90b363a541d0930f1d2d0e866b084cd057635a213cc22b0452020c3d487b50f4e09840f4837d06ee09e4489845f08fe11f41d0447f9c924c3c6a5447d85721f840348227260e497c216834704fe3a1c9878d5688bf09842128e9484f308ac04187b11096098421280790366058412b837d070e024c05e91670abe15fc2cd82790b523ada13cc37d084a01e413081b302c20e1c05e80830f4e20d4749855f117d08ae04187ad0fe210940f48497049e3f1c10f8dfb01061eb43f881e9092e3f1c11487a90f6a1e9c4148261084a01e40d98257070e0254100916715fe166c70d822b1a92351426682bb1a8d08ae01f80a10ac63872114c0830f5a1fc43d487b50f4e20a4212807904c206cc12b845d03d20e1c1bb8497097e1dd4623859b0b3e08ac114820104f23f1c1118d431c524c3c7154279857209e41168e090743382c9878d4084f33a8c75084cd05763aa2115c42506ee095c1c3826108ba12fc3ba8c470b3e166c2bf80830f5a1fc43d487b50f4e20d403c81b303d2125c127822b04020ae413c8ea31d423a946ae84cd062b158c2ac42b99d7235ac01f930d1d7909e6034834d0f46497c6b1422b81061eb43f881e9092e093c212837704ae0e1c130845d097e1dd4623859f0b3615fc3d8884b21da01e40d9816100d20df425c80bd0abe09e41158e011c16147c70742799d4a3aac754825d8de216aa12bc07904c2109422e81e906fa0e1c1bb849701ea0874122823f048612fc20484b9017a47f48e881fb01061eb43f8824f1d1e125c04187ad0fe2093c3d3882921da01a41bb8389045638247008e0b1c0e147cab88dc71c1d08ae24b80830f5a1fc412787a70fc21f548768e931d2a390418390bb08f24c1a0fdc10502123a5a0fbd3f504ba370c9fb828915d904c63f687e3026207d60e381a18c3a19220b6c18d2432063415c40bfa9024c2405f4167a2ce257205fc9ff0cc200241d08c62813b00ec1d3946e80130e94afb89c1248e4b94182847f0826027405f800903423b1484e8012801302fc04e840f074a57dc4e0924725ca0c0c23f841304c200243658a450caa3f9a05fd12d013a0744adf8451074a57dc2099247081e270497283032b7611fc2168497017e12fc4fd84bb0eea059c8498497085a104c1d2845108fe4b9489695bb2bee0c0c92389c1081e0274adf81d1017e27ec25d84bf0eea059ca5d86491f39059e1fa8167148a45d4365822b059a05b20b3c1672412004a0b6d4bb08f9059e1fa93410436018c871845f03e902fe130809d90f611fc20780bf097656ec8bc8167225a08cc1248413248e270406081bf25ca0c0c24b816d148a07ec47b809d1db207d6a5d89011f2105b620995bb074a57dc207847f017e12ec8bc8167109e491c06089c125ca0c0c36594b30f36064c320896703ee4ac413c82ea82cf103c1d295f71382491c97283032b76059c36587290f36280c4b38d530226143a0b3ca4503f6143a05fc413248e103c4e095bb225a11fc0b680bf03ea095c0b38f13140652cc39f92ab0d95095e7c48b331b1607dc2b185b51f2107de59c93bd167507d6add8413018202fc1c38451074a57dc92389c125ca0c0c89694d325c245a432492950c4a143c3398b86817f05b41c3840f08a20e94afb89c1248e4b9418195bb225a0fd40fa94d325c245a48b3859b0c9218942878b33017e0b3416d8ef71c72337c7d08f8104ae) (ReplayFast.packedGroup 6 0x3bdc3018541005905562c3802c80c7018c02a8bf3231205540b4946b0cbe04dc3aa92010d3505a6060904282ab159c0aa805500c64624267803b138600c202ac1470bb2094c77883871de605a477682811c26193c02a8cb30efa133c0b281bb12f209243cd8615109a20843ea87ad1b4e39140f9479b8bfa473c77a477d80aa32cc1298ef10d0b3bac0acd5a90f62212c5438eee80ab094c77883871de6193c02a81590efa3bc477b868505b63b9437b8b1110162c4c33d920916191a1677b8eeb11f23b04342867516191df61298ef1070e3bcc0b48eed0c9e133c77b877d05b63f4477c86f11622202c589867b24da2c323becef71de23b9437b8b110a4a16743864281870e3bcc1298ef10502193e2a78ef685030e1c0b48eed0c9e0594140464fa3a24b2482742819dde3bd476c8b0b1e2654fa0b4c3871de6094c7788537000600b42fd85ff1dea384c0b48165048623e432492c90c661944140859f07d60f0c28745ed89963bba1c3c5ed1dd6094c77885d9034e32cc7778547008a56a42b084cb27761ea2129c00304a60e1c77591c329323bb477a864f034e4db401686030322384a327cef51dda3bcc29890ac870f094c00180630b6e16641f5425384a60e1c77691cd0c9d1dc618881b88c9f2fcc622872b0e66591a1c3c2531de6176477784cd0c9e0634659853f10620e1c77a464f9dde094c779855f0bb2384c2c385ff099a20c4a98911d1dea20bc30e85970c9e412411f8da71ca119ce8af8e4484a7157c0d182531cf9161e29e8ef684a717640d385ed19663bac2578105008a01f43d487f504a613bc77684c705511296184830d06223b8402e8ec087df32cc0468bf3094a12d47748ee5067e0fba2b3c8fb1ded11fe2a28ef688fb065c70943f19dca39f477484bb12d90f8611182211dd20fc4709431599b6394212ec5811ddd079e2ff818d1c25044e23e8ef0801b161c12e40039bf23bd40018eed001a35c40898e7d02320c547774113811601bc23f8ef10b0a19cc07d822503ce0f8486e81131966046c23e8ee483cf11fc77885850ce61dc4659811b1dca0cfc19d8ee91dc2159c422884321b220dc77784cd0ac654c440e85570c06394430e8e130886079a3b8c47f1de2161433980fb022621143be41138ce6044a23ec6f71ded003608a811105d1000e77a8003001a3bba089d0ed1c89003623f8ef10b0a19cc0068845108643b441b87b502263b9408a811b08fa35c2089c47f1de20cfc19d8ee91dc2044c6b8877123ca3baa3b8c89b1b3e187430f81e922da3942089c67302223e1c659400d8ce611fc77880fb0b52158c6b881150f363b92001c47f1de23bd42c28673001a35c4088811502263b943cd8cb31cfa11fc778867301f601a4422884121da00a4001807c8acf19cc23f879b1de1003623f8ef11dea161433980fb01ca022c0068e1300d608bc42c88410b52159c3b8400d88fe3bc477a85850ce603ec07280e301ba003473e811922e232cc772803f00fa1ec4425879bac463bda18accb3007e11fc77885850ce63832006c08b08fe3bc477a85850f3620d4014800d062a3bba3cdc67308fe3bc407d88410efb16a42b18eee8ce711fc77880e50ce63bdc2a28771a3723baa339c47f1de23bb4313c5391ded18963e086178442179e0cd8e128abb32cc77684b98a823bda257c54d1ded11fe08e812305d111f67228cb288bf51746a9440998ee2d2a10ccfdd04310e862318337065e02c44524387848646ba0a2c19302890dde23393e086cb43dc141849b23820d8c176926686873d5c7a392e2863b399c124869885df0bdc19942b983ba2c6a142cf57042909e67cf92a91c49095e80586d0803f1df404b801f2be646a2115ca5f1c5905b62fd816c83ef4a1c729416d8a623c1441788210c2d036e3dc858b012203fc6cd80db049e0a141778365062504c62cb8a7c81af248451040c98bce141a062c08f2405020e1c48377070e020c81a80c5010a0b5406480d70262167c91691670e563cb4324413181060e241c39035018a032416d837d03ee19a409894f1052e49b42804131884a07dc062877107120ddc1c3837d010640d404280c914d204c40b680d705b6095c009822b2475095e0628389070e109481a81f71f26109404180c91f0214dc1c48387084a40d416a80c905b635ba0fbc0c107120ddc1c3837d084a020c1309035018a021416a80c914d204c40b680d705b611740cd81f704ae48ec13c84bf122e1e340098e2319123b4a13cc261019229a409881a704f24edc3244279895e439c8d590690c35095e1be8425010602140648a6902620e241c3903502da08ae0e9864883ef117414986250c9105b616d826108ba05b40fb81a7068507de13081b70cd205540b28031107a4112098c37701060e241c3842504c240d404280c901ae0b6c16a845d06fa03048b38245047e090c49e8411097e36243ba84b9042a02f40aa81a7247607dc0098e1f19123b7a06bc261012a00cc07380eb2c064d0c8358503034e19a2064c2db010a0e241bb8387084a40d41be8278818b0e241c39035018a166c42a80d6818b10941c48387010640d471c4083870e0e2481a80c501060984212837d070e0ddc1c48c971d2e3a5404282db16223a743788e9f0262244c12b8e92818b020c1308425018a032466a859b01ae025404980e72af6)))) (q (q (ReplayFast.packedGroup 6 0x165c2db856f096904c677783711dda13342c48eeb08fa14742528131020a042c772828f045104c625285971dde0dc47768589099a3bac21c87ed0fae1ea402a8dc5009e01bc048800300fa32cc30b87c10672066c709812902f21a6c04980f9026208fc7748e5108de43aa34dc4a500aa3714775804f1dde0dc47768589099a10e43d4807d196618960cd84b58f3a35c2252ceef06e23bb42c484cd1dd610e442187a908fa1474037824901223bc4539810d1e3232cc31286ef0d120ce436c92c51df111f677783711dda13342c4882b087320dc777800308723bc42cb85b70abe06842ab4439906e068444d43718492166c29284d523b20dc423e832686e310e42cd852509aa0094001805506e2474430d92a32b16413c05d81b3100a35c223ec775120510e68ec859b0a4a000c02a837123a23d3430d8755148e15d21b8c59b0b6e16f429291d90c9218d46f887b90c350cb603580691c260c860cd8cb2862b157c99442bb80aa3714094847c838b14cc77b4101896e180c3ef883323d903f602a8dc5046a08ec18a8e7c814b1504050d1cd1dd9027e77b80551b8a011c00b8ec11df2027c772810301320294899834f061201540018bf301424cd42da838f0d5609942b6827f096a114410d897c81430d3c1848ec117e60284060926d2601029602a8dc5008e005c7608ef9013e3b9407e810300aa371402380171d823be404f8ee5266a16d477682650abe3bbcab89257014903f6081809917e60e241c08379129e028493689b700aa2fcc2dc8707136211b4774807f087247e2050d26d0b721c1c22b827e813f0c441a086f31a75005e02a8dc5008e005c65982db1dca027c77c83410de634ec58884a512f1027e00b8cb302060b6c772810100aa371402380030b32027c3d980a10abe16da04fc103002e32cc04f8599239a00b477685e31dea08fc328409f8206166400b8cb305b63b9408080551b8a011c5f98e5101fa0c2414e809f0f6e1eec15d87cf102a1bbc3808d1d06e2176419d85011dc215b4190877e81fb01546e28e5102561f840818599002e32cc16d8ee502020304032804700062fcc07e855f0ada02843db87cf1a3a176415d81c519550aee08180030b79071647d87010efe4b1c362842d038903f62cc869a802f040c02a8dc5008e01e407e8e451ab2157c3d387a910521f3487c8016838b08740e240179dca019402a8dc51a66206477c952d1a6e3bb415d84c7002e0cb489048198b321c1499c410390323bcc778864f00aa37140238ef11dde158c08180a10f7a212c2c085a890333bc408180551b8a011c4028cb31dde463c9874805835a39f40cd8e1304423bc402a8dc51dde158c07747f58326384a3f9c1ad1cf91e7602a8dc51c2608843ce855f01dd1ee63c589028f3b384c0a880da8a07384c8e68eed2a5e546a0a8c00323865264a8e40db844201546e2812900d607c40238091000649043eb90cb20921ed43e687ef199e054c0a8855f0aca176477580590a0652642638ef501b61e723d5d2411c251df602a912b1b891a6e00185b68c2b333c6b845f9821645922f6cf05284a46c22f3ce13025212da2f1c5fb0c06179c779420d841a3b5a2b3c0551b8a090c11c823f1c2639f472881eb11b5146ead49139150d0e1e779831b8a923bda140c04528c109762c38ef284a7193c016420fa39a3bc2106c6f11ded07ce2af825d0b51062e11387d50fc2216485d9307067211e41e7842d09163ba20b6cef906823b9207ece4501fa482a0aac8290faa146c00b817a80c7000c078833f1df22bfc774400d91f6160c0018845060e0ce407c859f1df2003406283410abe158c7708ee5265235c202ac15500aa068c73e405582aa069c65980631dd601540b684af031505b60318eeb0006157c402816d1ae1062e01680631dd617b40aa81a71966018c7758045020a01f43d487f50c16051c84084ee80ab05540d38cb300c63bac0f480551de2062c6cb8d70831707a41008e51043e069c0868cb30f5656a202ac05502aa000c0d38cb3020a094c72881f3041a083c0c587a7106a4afc81a85b50b7a3bd42ca8eef1dda157ca81418b80c63bac0aa81a7031632ca0f9c0631dd605540d38cb3008a07a40f9425380c63bac0aa81a7196601140f4820103e735c40b680a10f6e079e876818ba2063bda0b6c5651ddd01560aa80550c35055602a815524023bca0aacef300c63bac001815503763bc42a1802d02da079c776903d23b105b6324861d196656a43d3883511363bba0aacef50eba3bcc0318eeb02da39f4302815482db067c0c58cb31c26152c2fe802c82ab018c775800302da3bb477784cb0b16055465980450a96041403e940d0f4e187441a8d770aae3bc40b4c55f238505560318eeb031a409c7098ef10bfa150c016406380c63bb40b48ef303e63bd42fd815483e705a402a8ef32402018c77684db028e000c0dd8ef10a6e00b42fc85e315e906ee302903482d30154001861b037607cc0b490350f161dac395825282d3064470981a71966018c0b48eec84a7192418d91ae83e701540d18e7d0322384c0d38cb300c63bb477882a510ca180c77a8ef103e6186a0ddc1a7196601540d18e7d0322384c30d80631dda06ec77882a510ca180c77a81f383922c4477b86f70de23b9477c83550b3e4b843aa922c8377000ca4c81699dea) (q (ReplayFast.packedGroup 6 0x27e0298eef05b63b041368ee107064ca200bc00306823be42cc85bc802b41243d6877c801b002c02a8dc5001a384c00a924120921eb400b912b1965005e0068e130016005400b8eef0006036c6b8856f231616d42db83810b3205b200bc00b001a384c00a80551b8a04a4777858b044a024441684ab01fe027a00ac6030141003600680151966029477b40158142066c7798587001b003400b8ef3037a0c84005822500aa00546e241bd801601546e28e13037a32cc020810500fa1e9c54080a0837b3bbc3ce8d710ade140c0164017801a002c112801704a203fc085809f9ae23b942b7918b070216d200bc7ed0f6a005c001856f00aa37140058225001a0054659942b00b2182c69f809305c605fc99486ce802f092402a860b001a06dc6b889790422025411d801700aa37140068ec1013e12cc0bf8ee4802b0104a3090ef1bc5003602a8dc503d207c47648d7080173bd40068eef0016162477685811de2005477980551b8a474477585dd00c6090c8ec82a9207a00dc2f98ef715fa0fd40c4406380aa09240db404783ee35c200acef323a20c6c775400b801a3bcc0058ef5002a07147754015801a3bcc18d800b802a3be40de8ee904463bd4777809100aa3714001800b196601040829461043e1eb41a287f10ace23da005c0151df206f4774800d1dea092402a800303e6002c023834500c623da005c00d1de63bd477780551b8a01ac005806f1c263bb41148ef123a23bac2ee856104fd08a60378eed1de601546e291d105523bac2f985dd11d907ce77a800d0492015408680ff02163bc46b88ee5012605fc031c243036d011e77a80151df2167c0de8ee904463bbc04880551b8a000c3e087c710b21ed440a87eb008e35c4049805300c607a40f580b91ca20c2411f80f906aa4334772406384463bbc04888590fd617e4aaf8ee5051e3bc2023c22300aa37140f8847d1b3617e412783091dca125c0394015837a3ba41118ef51dde024402a8dc50daa0d3400a8eeb00c635c402380ff03e207cc10f91d11dda01bc26690db24be08a43f585f91dc9087e034821e83e70054775800d1de63bd40e2d1d10b0e3bb2031c0151dd6003477a8003038a018c0f9421fa17a51820e2c0151dd606f4774834d1dea000c8e88eed00de07140f9cef10b2e31aa0e2c2231dde0244001810d1b8242c442581e903e6496200ac1bd1dd20d34111800d1de63bbc04880551b8a136c2ee81c519660054035800b1c2607dc6b8821f04fe157c46f921d11d909fe77784cb00aa371402784ef103e209441a87d10aae054c30e81e903d63c4c728421f801a0e1a0fbc56518d900560068ef3063600520fad5b30f8100567778091001a3bcc0de8ee904460d340e28cb300aa37142ee84db1dea005408680ff02163bc46b88ee51dee0b6c6428ec10d0e17dc55140159dde0244111834d038a32cc26580551b8a177402790dd0f82497c3e7882321be1fac277855f0aca35c402988df29e207a418485f923623b9400a932905e63b820e2c0690a96041485e8280837b00341248055037a01546e2800d1de607d477585dd1dea3bbc00181c51df2243457f8d71012a1594636812b1ca1071677a8245000607142cb93030daa1b3a0facef5048a000c0e2859726063b840068ef31dde474477684cd1dee23ec29e8aff23ea3be477382651dca4bcc3798dae802f005c77b41c5801a3bcc77880031dea11f46b8809315fe3be4031810d038a3bb477784cd1dee1bc497990d9108a3f920e2c00301262bfc77c82451dde166c07c833906a63b942d786f510920f344298eeb06de1b82031cef30a8614dc77591d11dd9003677a83711dda003403186271de104c66ca94e1101d018e0068ef506e23bb403181c51dd5018e77a8597000616dc0068eef06e23bb42b78d7100c6066c3ce4063897232ca006cef500aa37140018131001a32cc020810500fa1ea43da80630b2e16dc2af856f0c29018e02a8dc51dea00346598041020a01f43d8884b0f4e1f843ea90ed02623bbc1b88eed0b1201bc0488ef108fa35c402f81f51c2604a4110817910b2018c11f82451ca23ba423c917c83eb3bd4098847d1ae2017c0498ef1005a0dc47768eef0b12133402a8dc5001a32cc020810500fa1e9c414851d0e9e1ec442590ed00de182c0488bf30486018c10f83e104463944774813b25de0fdc8ab803b04d2172c3c9406381263bbc2c484cd1052147403780910006216419c806301f23b942cf8ef9018a1b6477083150b55003609883711dda01546e2800300f2185c21c8ef108fa35c400681e903d64964728855f047e3bbc32486510c3a167c7a784a50fcd003621c847d1ae23bc408681310c2e016403c8eef06e23bb4266858900de092404881f51ca208fc0fb859f1df209fc77282291dee55c486c800c84ff0d0437a8a8483ef024c0868eef0b1201bc048800301f20ce485841f58126000c0cd805900aa06fc0fa9259017a1634a5485b920be07da0facef100aa3714709812900f23bbc2c4806f0abe15cc13f81f5094a243477483f11bee572c77041f5aae220ac3f181f484ff157c0df8ef100f23bbc266809100aa524410a845d08ae12d477c84a521b60ce41a3827f1dc112d64868ee907f60c92252ceef099a01bc0488ef904521ebc772447d80aa37140f881028873000c098819b1dde) (ReplayFast.packedGroup 6 0x37140948eed001639f4777800d0fae432c3f18307038e0ce430f8ef5047249742cf8ef906820d1c772831f1dc1003611385a300aa37140948eef1dda1624037800b1cfa0244a5e84b70bfe3bd47798239035a32cc152804100fa0fbc0c587a6801701546e28003001608940068ef108fa04346b880151dd6005c2af925903d209443f790cb00523bb405085e68053003423e8d71002a3bac00180170abe017c05e84cf0a0a5454a354017801a3bc400b806b00d2384c659819b1de6193c47a401780160034778810d1dde162c112809100aa371400b8b23005243743e090b10f421fac86590df03d207ac12a8e51008e3bb405082a51c26027c9da4047801a11f46b880151dd6000c721805f01723bc40058641099e018c70980471df246e437a80f51dca126c919851106560dda031c003001a11f46b880151dd6017c05c8309012604ec789923d00764fbc216844304d20bc47704017801a11f46b880151dd6002c778810d1dde162c11280171c26018c0508fd11df20d041a38ee51dc2029428886ef03d216b4a288250814300347788eed01760a9429b80a081773bbc26690ed21b20034778810d00aa3714942809f295e32ca031c00d08fa35c400a8eeb00be024c0058ef1021a08943208eef00aa371400187ef108a094412a903b03d207ac1b380b91c863944772831f06523c4c98593a90c51005e006847d1ae20054775800b1de2043411280171dca018c37780a51df2011c86587ef04a209540f48511068a126a023c0551b8a04a400a8eeb008e002a052c339001a11f46b880151dd6017c0018bf3069a0d1c7748ee126520c7c2b98d3d071d018e02a8dc502520054775800d00163bc40868eef0b1608942d68845108e432c3f88179096e09541e78eed092e11bc8dc82991dd1005e02a8dc502520054775800b001a3bc40868eef0b160894048839d1df2005c2d688452196011e25b8fd11dd9005e0068112802b00340058ef11dde162c11280551b8a132c2b0847f0182013c08685a9108a211c41187f109de09440a689fc801b0034775800b044a3bbc02a8dc5002a034c6b8401580c60054006800b044a3bbc02a8dc5002e3bb4052830701b6432c05d4017808e005c2ec80c700c5036e00a80551b8a0034775804f0016089477780a5060e4364876807d2a62027c65940c780062fcc15484d5004a00dc2ca91c30ae2036c3bb8205018d036e3bf85bd0f16186a023c01700c63bbc0068eeb0996002c02a8dc51ca2187c25887e50fd2432c41f881d0abe139466d8cb30336384c0a88da6802f01546e2800d1dd6013c0058eef008e394409581eb0c3e005c0a940d38aca03ba063c89d250602e2023c063002a3bbc0068eeb099601546e2804f0016162c11280910006011c2da85bd0abe1654776806f014a4374865882309de02ee9b6819b0bc61eaa052c063001a3bac777800b0b1601546e281051966066c7098ef7025214cc0804047801a3bac77780551b8a2fcc023823b298e384c09481f71ae215c40528105021632cc7728707070208143d240a580aa3714094806b0abe0054777800d1dd6132c005858b044a024441687c1106e190c2ab4047812a00540068eeb1dde002c2c582250122029402380c701a602ec659806903ce437205dc0bb1ae21bbc03180151dde002c2c582250122237c0cd87a528ba384c184837500d6427c77240d38216093477283891591031e052800d008e260205dc063002a00347758eef0016162c112809100aa371407f8565065a07d2023ceeb1dde01546e28003254648fc0f082130042049c05d8046814b003402a80c7014a562c39794e905621c0436540c7802a01546e2800d1dd6013c777800b0b1608940488cb3020a44ba052c063001a002c77780a50b3216542d886251dda3bac777858b00aa37140cd94f11c26231c72a812902023bdc35586a4814b018c00680030b6e18f42bd82052862186a031ceef001a3bac00580551b8a3bcc0528e5100c6031c18d802c818f08ec3208bf30bf64bbc7768595055214ac26a92f720823afc25340a5825607ac30f91b1002f32dc2584015801a3bac00586411dde01546e280030672005400b8cb3013e3bb42ca82a90a5600cc26a80f9014a3bcc03185f3207a177411d8e510c62187c5798b46814b005c65980150006027c77682a90672165401980f9018e394411e8ee9067e0d340528ee4818f005c659800b002a066c70980c71dde003477584cb00aa37140f58edd107620742af8150813f178c0054017801a3bac257800d00f20ce402a8eeb0016092400180171dda1654154803301f2027c0d9401780aa371402780c700fa1e9c19c8eef0b1614349228a810d12384c00b8ee501a61c1452240d384ca3bda04fceef047654fc07e4015801a3bac00a8cb3095e00b200ac0151c26005c7728339001a3bac02a8dc5013e04ac72880950476219c776802d0a62028204fc0151c26005c772809f1dc20d1c052c28f1df1027e00a8e13002e3b9419c800d1dd6002c02a8dc5012e0a3c77c834d1dd209044338eed013e17b4050c19b1de5027e02a8dc503d207c4ae58d70802f000c19f833b06823ba47708ef9012e45fa00ac0d31dde003477584cb00aa3714027800b0b1608940488129248247143eb8837002a32cc06d8d71013e3b9419d80171dc20b8c191805d0f49))) (q (ReplayFast.packedGroup 6 0x36020800d002a2b22006c0470182282c020800d1396005c52c91d5082e2d340159515058a2d245dc828305c60d8c9cf95488057010400b8a5923aa2d340608a0b092e00344e58b4b005652045a44017809e2d2c0298041085600344e580170ed5013e00689cb009e26040608a0b0e9a11cc3c282a70daa549c54e404f809e2cfa029c0410f1631fc5a6404f8ea600344e580c1141611cc8a391090f0e0a0c1b1864107422d0a023c00d1396013c564804708ce11cc2368a5912962a72027c041002b00344e580150811011e0608a0b0082011c0278a59082e126c3c283630e2e1d241da8b4b05062f7a027d091008f010400689cb0daa231c8728b4c80832d3c020867b16910106006948113950036006804f00822b24209800d94b2011c0068053169a0104564840901821ac402a8a0a808f29640608a0b00fa018c0238a9c80fb4d745a7406380822b242288053169a1e3420484270dae4dc473d405380c6014c52c80411592243c261800c80c7014c52c8063001b2d3c33d8b490cc20032031c041159222545a5805307121e3c184890f25b62424213872907be17ac3888f29167e04740d3852b15ea258c28a9557035a367411e89810f4a36da020c0c11416010452c915b00ab0f6c5a44041892e243c0208a9d074a013c39b875700a62d341b580c1082e282c24d84671a5a0ff45a5802b1692198451c926d024a4822029d1d5009f21ec5a740418082011e87b8283051249b45a440418182282a015cac90d622ee41418289139600ac52c947f153a0e9427e402b8d622ee4145828905060e4c3a8935900562a7423491b3093612741ec836d03d642a2015c9cb09fa1c7c3988363273e49c2014cb4b169a00ac4e580290cf62d3a015c0c1286e282a014cb4b0dae1d247878e4e802f00543ab8a590e922b242398c7f169a4d8446340159c9e0e142338e7b1699003606095e91415002e3a1835f187d000eac28f688003002c73e80171de2000c000804680070054775800d095e32ca000c0551b8a0034659804101023bbc2c58001002a3bac26587a7106a502c2ab4001802e3bc4000800302d1005e77780151dd6003428d8cb2802b01546e2800d1966010400084cf239a14949e18ef10afe3be400a820d1de5005600084cf002a14949e1946b001639f415d81970002166c77a800d1966473477881091df215fc34480551b8a010477780911c2608bc01480171dca0d048974029845e003465981091df201a4777809100aa371477080c5068e43b49c887c1295e214c41b86e10c86169c2ad40178002166c77a8e13045e003465981091df203d407b8069001639f4777809100aa371400b87a721da1f543f0851f071a3ba41e784ad220e122ca0b8e50802f0034659810900aa4f6c6e240158002083c77b800d1966154c016400d8002002c73e800d1de2005c7798015099e064c709879b04a5005600b8ef3001a3bc477780551b8a3bac02784cb0a8615842ee84ef002a207a00bc00b0fe500360058e7d035a00048e6800b1cfa1fd400680551b8a3bcc77585dd1dde132c02780010b2a002c73e80031dee54e447d8549002e35c42b284ef103e20943ea87d12a6a347477a8e51047232e4a4c91810f1e0dec64e857a802f237c0608bbd15fa482433d8944801b01546e28ef31dd6177477784cb009e00040058e7d000607a40c98e13238604a42af81530fa6209c77b854909dd00060058e7d0002064c7768cb3097201546e28041001a3bbcade8eec801b002c73e8001046a3bb400b8ef30bf63bd400691af1de1003677680171de600040058e7d001a064c659853f1dde16240058e7d1dde01546e280410212146c03e8eeb0f62212c2d4855f0ac6372c6b84017801639f40cb8000801b002c73e8001032e003465981e91dda3bcc2fd8ef50052002c73e8001046a005c8d78d711de2017c34240299dda3bcc2fd8ef5001a32cc7768ef30a7e00a4000813f00aa371402081e9001639f411a8eef1dda13340378091002e35c404981fd235e3944778812b0212056403e8eeb0f4e13443c98269007500a677981e9001639f400183dd037619240818a3f03fa35c200bc00b1cfa000411a91af020500360058e7d03260006776800b1cfa384c00680010bfe06b47794001801a00047778eed002e54c40058e7d035a097200bceef099a1624633400d9c263bb477780551b8a32cc020800d0aba005ca98400d996600047098eed0c063bd425c80551b8a01047778eed099a1624006802b1de1005641a84a2801b002c0148e7c800301546e28e1302523bbc7768589001639f42af80011de2003477585651ae200549b68101008f3bd4014c239235d005e417883320921ec492a94bc802b01546e281291dde16240058e7d00a6237c10181ad03d2394477982270a6217fc8d881550f95003670980011de2157c7768003001a35c4a4c8ef5045e002c73e8015196606b477985ff00aa371477794bd0fbe20cc2c39530802b3bbc0a884b90ce5003670980011de2157c0058e7d17e63b241058209001a00549c385b4802b06b469f82e2801b3b24104820b0e0e16d2000c55f00aa37140948eef1dda1334037800b1cfa024400185630ac235c4775805f1b964d0410181e904163944113800d0212043c6598ee5035a0c7c1948ef31dc23b042ff800104da4712006c22700aa) (q (ReplayFast.packedGroup 6 0x234047843481870c2413780c301960334067808d11ca247c08280a484df09543c580b103a209a60dd91f684cb239412ec435014909561038737204509461288253811a024448f862312290946046808b12721cdc3c692db0182054c30c800d057a3fda127c0910116368c6ba42498c922dd47ce405d80ba54b2121c2ff265a2ad48a586ce8483451c536423d8606517205bc0b712f6333211dc2dd08e108e679c8f5f09323a4a11ac481089108a60719122844f2174a35812083eb07d4ab341e58a5214ac01c81e4843f1ac435a8b108433030450c420fa64a2c32106c0c10211082e4cf899a84131e2c71941f7818227c20f5d0fd03d641520fac035005e17bc8b941f383a20efc87193e122961b320f3c49b21ee0d8c1419545065d05662399109093a0db40ac41e18eaa1d9c1988e388193134406441db88ae1ba20ecc0e906b1071e02983bc838b00d40ec41bd805e11620abc157239106ee33386c882ef1d4c0bb41b58d220f5a0c5c46d0e35034e5258b0d01a600b458983f5271d034e06983a50e721d5c8d584170eee4c2478f866124da482496c807d23324be42f4813f281a192473781431bae388416882cd1cc233748a88f4081a7062ca4080d283174754936828321ee21ec54a4179a4da52040b6c05d23ad05a65138e1482bf136c343415987263cc49dc914720ca164c11293ce824f29b42398ad8821304240898a190bea049a0a9c109022628641c281268227044c50d867b02a62852089c1090226104c4f2411382121e340898a170852240a089c12702260da4996411387960292084c11313ca05640529227090a27d408481270612403442f82908227044c0848a170cce057c36a82c51be5057e0ac84850f8a28320acc109142e199c8fb81268263170479841098212054c0984155824e1acca408a148263285435a89fc821304c40844153a902049a098c153143227d409881531432055473d4153a3aa054a0aac12708ce252c242415393ea27940938151a2c2231a093c12713f904c663f89e4824f049c4fa8103143204c450b89a70d72108a093c1271436109c0818a190262285c4fe86b9024e286c5068515272a003475a8a1506623e02081c15113ea049c50d91d513ca040c33091610d9505460938a1b020649b445484c32969040e0988a1713fa285435a8657024e286c33b84e9020504c60938a1b02a204c43aa878b229233fa098c151026227d44d38a192a96516c4f2415182621b8c50c86d513ea049c50d89a71e62279420b931308ce449c2424131824e31dc50d412b882e275a093c1270cf62852093d209134e198409589590262281c9368283024d04c626d875d09f24fdc09894dd07a6532a095c75d003a04aa098d3e926f904ae50c874113fa05cc84641278a124462089c87b1435042650d87610e8a2832082d0ab086610d43228273188503be3bb87751171036e1449238814b036c07780a5155e5304060900f13d903f6296946b0cc61a02052c0a501de03048ea89ed228e28ba052caad021203bc05280fd13660a742158ed281fb0414541810901fa108c5554109951e1ae407e8aaa81df0a0c93680a481b703bc55780db0212404c517410981de2abc06d8c4c81df1c24052848301dd036e06d8aaf0c16029407e860501df03bc55640db951e184455040a5951e0294557924f154102965478aa901b6029420c9197155a1afc384903d001a182c6d040a595522a3c06d91d5155a2aac0528aa081b703f4555842b01b6202c96d8aad18f6042206dc0db18f612342ed8a8e821312343588f68820b036c96d410389060032080c7550f161dac9bc8d2f099e349207ec75501fa4bb455640fda792182c30c800d151e03f40af8aa881fb4f2430c800d15422a3c698937881df2a3c4698aab0d72518c1cf8a9881b7186400c89ed0852104c9b588cb145e2aac3948aa1001a170c78386571552035e72994cb01a72a5c93640c788da2b92062c0c5133a265a062c6b50d72266205dcbb5017330bc29a8c2880c7018c4d740a9a6b64a52052c6bf09e102862e6929e801746ac005407da98a1a0a02ac9b508da26e2029c05300aa10bc31a877700fa51b431f409f84ca3ff203ec63500aa53443bb807d249a51b41828701080a1b1202ac3d300a9020604885890261015602a807d8c6a53445af86d10d9e0ae40ed872f0dce1b14a2e862901521722031ca9114ed015631a805526421dfc357843b087a18b492d872b0b9a174c0318d530af616cc65c88510a0e016403e40638c6a014c02a93210efe10f4316925b0baa173422986af0f4a414c031850f197201f603e88f70486072430d81b480fb44d492d406380aa18d43bf81150b66541a02ac6350e4a50bc3148055235e354a02ac7250c6a18a4a1791af0e4a51dc0298635227e143a029c63508aa0154a36805327aa0f94566838100c60cdc19780af05ee23dca2e870e80c718d422a80530efe4f541f28acd28da015403182f70646117a031c3810e4e11545668333234e02bc57f870a80a71dcc31a94d100a6015403e80b7016a018c653832680fb0e0402a859f0b621c32031c45524b61ccc17d919480ab18d41cd83c280a718d422a946d1aa6229c177945c809f114484c404784de295c7d6854119cd01060a6898e805718f423180b704320cd200bc039004a0aaa00aca1d01ad) (ReplayFast.packedGroup 6 0x54949908e3c808f002c1c491d50f16014c01782d901021dac39582db26120de408082cb071652043ae87390ce21bbc02e8061008e068c0c3939704ce20340eb8a04810308dca3240618e72024c5ec8a3680bb002ca40878b05b21dac16d8053005e4c241bc91d502020b2c1c5838900ba05b41338197046e0784a718a4a80bb01cc02e908280a74aec16c9036805f1864005838923aa00bc24683790f3203043c5842b18f21ca439f86830d020a0c16d81b300c2014c06091d508ce0404040914722c50206508878680c31a0ca40816d215d00be215802e808f1434023402f8f161dac20e802f00c221dc502406181824c24005838923aa14343c5876b0e5201f434182db083a00bc395837902020b2c1c594810eba19c437780bd010203f40d981752906011e070804700e628ac1488b7500c103f697781890c62531c02380e1a81a0ae2040c00b07161e2c3b5872900fa520405e80c126120e248ea850d0d021a0c16d841d005e0de408082cb030e05b485781b325de0624a9294c701020564a0680890001020628681ef242223fa030cceb0a823f02017c78b0ed61ca4340905f005e002c1bc878b0ed61ca434182db0102517403040818302091c09a81b2801752043c5870b0e2203048ea86050c1603f408e81a7293a31642158c79035a066c84e810105524d9c395872d0e5228143418681037a002c26d918b0ada12ec9ea862901c2020423281d70d8902068a1808081c312ec11c800d0cca177a040c4bb0dde01bc0008081057650345ba851501c2000a15dcf671d36388404480de810337346e48dbb1ba602046e840fd85761e2c388870b0b3247349bc80fc85771e2caf3842b0f160ba400582ea8573364467586c71f810ad6a4094b4854b1154819944f1cf2099c52884890891094679893b90b2611cc1c9849b093a451c832810b044a0942148c4d70d250a060878585032907b63a486d70d62195c66181ed0d2d09fe39495e882b3293c4be8a011d1a2be2007c00f02b109f600791c484e7003c8bb426f801e42c2078c00f01e103b600780ec84cb003c897425d801e42d212ac00f2a85094e0078e1084a3003c9e7424f801e12aa103c00f2189081600793aa8403003c6f4401b801e006a0fec00f0f2d07c600787c083a7003c42c41bb801e43720cac00f0f8d05ee007879e82ab003c8634131801e43a2082c00f213d03be93682830a120c4a068d5931715033e14c9658819b190c52d40cb81960c3c1888bfa81972f9c1868be88157223443c830f1d8d023e08f87be811b08940f880ff2309022e0458f450dee3e52045c6f10de63cf2044cf9d0d1e3dfa015ce710e3a3a22008c1470055003e044887b01162304007926d050600440468f310daa445c8a380ca801f00440078089011623043a387610d6e24bc35e808d02622262008c08b255e003e460808901161d1c3b084731e624ee4007868d27f602240608154801f02248098011001e034406680cf0dc2216c86587ff056a0f542fe817a811b02ac046808f086a022a055c08b11623cc436a80ef252a02aa077c67b011102c636986ca81570304082408b91ca022c07780ab01620222045c08b011203bc33d894081df022c077808921260304456808907ea49b487888c881df23940448e57254e5204936819507ea03ba045c08903761bbc3b086c3086202240dd867b0ec21b0c060808b039f0f6c069408b811622aa0ddc7410111022e9368283053a022c4454195a1260222077d2090cc22254aac83992316093c49740b18cf62c34462874701621aec44a892e81631d8404440ab90f60222045c08b011e0c5a044c0c1011202c4128893909061c24474892f0dae02ac4718c7d11c102ae04480c1016224e430c80ab011a022c98c92b68197030444540898112225c045808f24f203040848939085602ac49980cb0906181483c915b001a182c3948e4b285a24a2065c93323aa2302055c0ab01de21c41288873011221ac49c91d5019503be05580c110da0224435914705060a24936888481974abc44340b181560944046808b10e602c444f40898112094a058d27711b9024617f8c7508ce0dfa044c25111ca02ac04480b107862cf4483892910fe0234048808b0ad207e426d84eb028e4a8c00640ab9272094405588e5039e074c48f8ff3122902ae048808b03760804065825d0886065418188e50156115c39b8091040e07f43bf92bf01de105c7b08e9509323cea0cac0cb03a6105c0468091011639746c281cd0329080620b8091011e3c920e9c0cb0402105c0e94201819602ac47284572a9a225c499945b1181074e046809103aa3972065c0cb082e0954065808d0122022c6c28e5d040a080420681d284ab032c3ab80ab0122022c047825508ce097420b8d851e4a07f46518e9507fa126413e94c91e750976046809104b90956046809104aa097620c8e5c84ab024404782551f8a105c7924255812210647b040cb81560234048808b011e123412a80cb111e22c42398e631e56363c1028207257e235c1b58f49069e4cc2065c0cb04ab023446690ff1165074e4668c99113d073e23988c08377105c6c240ab8156022c048842b1b09041646a8c99115502ae046808f04ca02ac55a40c3848a311a058c08d011e0972055c2550f16030c0e781d3015602c40dd86cb0da20bf447b87028197))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c194801680a3007c0148019034605dc090859d23722eac2a48bb30ef207b4382835501a6219c2dd8947024602e45d093c3098e4c7c34482d9035210940ce8b9f173220045cd8051063e04a40338ba2805305dc0ca82df182604840bb82df0b3a46e40d18029003105de05c81a30242007c39c87230e421cdc356801307021c140bb8bad185606040e4417782421ce439b81a300261c1400f80190a7205dc5d840b9803e02e20d1c01f034502e616a82d3174d007e00f87790172251c71a81cf0aea0e0499a41cf803e1de405c89471c6a15d404c824e82431c8c36540b98e721cec28080190e6e08f200fc079003e006439c873b017214042af8121144615bc0dc8bcc82431ce439d85010abe007c00c85530a8230ac2b781b9179102e603c81f70171007e00c87390e461c8439d873d0612007c00b82db25120b349e285290175007e184801f0242073c10491cd049e2eac00c87370e762ed42a4861b1765093e10491cd00321cdc39d823d846e186c10f42378aaa56da10fcc250a9a30e2104c1cf003207bc8c580bb817607de0fb8883175907de2998541175507be5e68bc90a822e5a0e7c2d505be065439087230d5a1ce439b8c1700261c14365419585aa1c8c3908dbf051e1aa2090c195024205de16f8c128243065400f8177003204845d881bd9856150461a4195803e05dc184801903023794090ce3500321cdc39d861b024106063bc94f1030238d42ba418185be304416f80190a72305a0bbc7790e721cec5e5817703022f1a0bbc0190a8a2f3200fc02b01320c2400c87790e721cec0ca81bd02ee07244a38501039e07b400f8baa83db15342a28bb0839f1ce439d877901320c240158195037a05dc0e489470a020d3c00c87230e421dec39b82d505be303c2a485450d4a102c61993c50382069c2918420839300643bc87390e7630ac2a28181183d06f60ca8099037a30bc1a780d30ef2251c4338dbf2b1216ea0dec195013200643bc87390ef61cdc39d8c35185e251c2808c290a8e102c2a18bb503820a4c61c4195803214340ca80790a8205dc5114195832a068e5da82df182d065604c80190ef21ce439d85330a7205dc61181818af214020bbc72302b30a3c36540d3812e00ae39186d080531514607401f8aa6308a00cc0290032246c0ac4019805203040ac802b01a62c3400f88f502a62c2c00683cf0032056420b82c5207a00043058271115e4d1c15b84ed09c6052c0fe87fc82db11b40f340d3803205b401480c114020f3c33880d282db00a433880c1079e056409580d3114500ae0148159082e0064587816d02b2083481e860b005600320b6c01902b21cdc0b6878d18ee0af44be416d805205641068019161e2ae44bc800d23560b1481e86370eee097c3058e31028e28a4052819702d900a60ac801f18ee2ae45258019005100b6239906502ee126c9dc8f310696042c323826e80530944106401f961e00660148019003e2c4436b8749030203044f88c7f0f0a2784233894b078d00a600f8029043e2c4436b874903020c246618d230f0a1e0c143823108c21bec0368349039e0a0400790a70565006600c8029830252045864019803e060422d801902b21e3458886890e6e044c0ca8ae9005a2c2c15e958712f2434c014419596220064089815925b6182c7e6878d0e6e409431c8979005600a2016cb11098200b200fc1a302b21e2c3a4818101820e141048381118e475414d86d50dca1b9c0ca81590e6e4a0c22a82ff231a0e8c00f8571022e470c68593cc834705643a48181070a231c8ea928d0daa06561928784830305640d1818100162c443a486d71e5e425ca8684670cc24d9c33881590e6e030498480d3149649b490489e90eae105c1d28a3925f1060658681c9112206f40d18159025e26ac8ea8b11043e060436b86fb1cf634d41b681ed08ee429c0ca412f8e92195c0ff8f3126b211cc95093b9093a442409786df0dba180412741c9961a06f414481c902b247548a38a4a837b068c06089a3037a2c4410f8422837b030424b81590f16475477189e1212e1b5497d870a8347068c0de81e1803204220dec1a3037a26fa0e7c6d70e921e1437c87830462118437d834904a906f60de815903922c34069827f1211072610f84bc837b056496d93950c160064aab8974834705644db81a3161a03044f884bd0512087c8ea9420834707dc33881ce8303195c36b87490d2a163c9de417b9926199c401415982b22c3433d8b1282eb0594210417388ae11242238655039a08f20b6c46d0d310566589887b02b1058e33086810d061ce414a92a71cae15b435794cc82b32c4c0608a4b0e8e1d8c52583db02e5003e63f800e826308bc30181308203205c15540fd8756492a070d00f143102ae309800c8107197432d80738ff205ea030cab1051227ba02ec88d01560afc6be405381060a7a023cabd0775002e0e4800a805f08ac5b382911dfd002e3c5800b008e0b643b5802f11860a8c1c5930900a64a541e486c480a70ad4023c00b008e4c241bc91d502020b2c21582e6808f1e2c16d82df242900be3c5810102c600bc005842b18f21ca434182db1efe52040058389281a1e2c0298c790e52078403986ca805f4c24005837923aa0404165878b00a600bca49800b071247543c58053005e0b64040876b0716520439c8047296a) (ReplayFast.packedGroup 6 0x34e273801881a3115c1d290f3088e525ca9140cb8daa1b5c06840598c1a0062022c4e90031007e0608109003e0114051800b0196475402c8a648197011405191d5003e298c061c12f04a1007e00f8ad481472de400c87410ec618445ae40458182042400f8045014a2b541538988808b01145bb801f15aa0304007810880b351249dc404594c60e9443d8059131a1d5c051804507fe3c4c45a84488147119c02c801f12de2ddc051931312a1028e0028489090e119c00f887d074a4a5c34f9019004200dc2478e7b1315016643d80c102122de448d800d029a430c7f740518d7e0062022c4171319007e0228b790e8224ec00f40458826007e02c8045003d010e0608112803f007c0288043170219ec5be404380a2028c33d9093112a010c5bd40a380a2083400f8b7f0bea007c4ea405180a2016600f8b7880a3083402881c10506451c531405180a2299c90484f9168a46f400c4051a902058a00fd3950182054c4c4801f14c501169d7801880871aec00c401f9d1a0032002c0050241004e02c883d0a0d001602280130086007c3bd8005066e06c406980512b2e1cec39b873916aa007c5f78c392b3e19d4ae380c31849014602280130086007c3bd8005066e109420a82d702220cbcaf98309033206c40ce801901a61de439c87370e761c94acb8be318122f6c5fb881318362bfc975862b170e2d8c948404385ba004a002c013008a06c400c80d3003e1ce439b873b000a010c4ed89cd09d2565c61c8c251232030cae34043833a004c02281a50ef21dec00287a5042a109420a81b101a6028c0288107003e3024080830b25d62ffa002c013008a06940d8819d01a61de43bd821b0346032c00280a30ef6004c02281a5033a1de410d80d3008606c40d187370e7a0a2420a842512b627dc5dd92eb2b2e0402002c01f179e2f4418880048347006439b873b0e7a27343ee8bd50c1a27420cec0450356004a080c01f1836302424c8be281a7565c94740c38e721cecad840bb8a860062015c3610185004e39b873b005600646588013240230b42a083ac802732c400c802b002608dc10f4013a39a004a051d59717dd011639b873b24021cdc39d861b182900ae39b873b196248045d940138026007cae34013803200ac00f82e50e721cec02280a31756004c5d89289099e2eb429c8bb48147004c0228bb10a8a2ed2022c013008a028c61181ed1869028e0098045037a1ce439d802b003e32fc8c44045a7ce00ac05d40438e721cdc39d95ad16a900ae0218013003e1ce439b873d0056301c61a8015008a028c0ce80d305120c2c5c98bfd06d6402c2078ae081a7007c0098043005630d405182cf0ef6034c080832e8147004c609802b8086028c0158101882a402a069c7390e6e011489b40a38146007c17540518e721cdc39e805115c1028e05180430026007c1678c01059e305c02293e704ea1bdc08083090056034c1918c0d178a0cfc43741018e6e1ce45c987790e761cf4aa98ca1181e15f452a40d38e6e1ce45c98b530e7a005414187790ef643dc559844305fe277c08091fb0415028e05182cf174d028e0218bb5008a1cdc39c801f174a004c5d886f71726253439e8015021e1dec1758b9f28be0a24197900b175e0f8c1f4858117522e6c19f822d0209010e0d180d3002606bc0d486a3186a30f40218bf1059e305a021c6f506821ce439d80430a8e30a42808e350abe028c5e64043808654a43d8884b0b5d06a600980d3035106be0698bb48353288c00c41a381a6007c60540d3803e034c5d28013180e06562a9801881a7004c0ca80d30de61bdc61b86a30026019c61540d3832a004c069419d97da0b3c60940d38e721cec00c81ed0a82154c6158c2323121a8c2808e3500ca30dc2af8bcb01a62fb20cac0130e721cec5d886f7003207b429c8bab175a140471a91890d46157c5cb8065176e2e7c069c3410145011639183f504ad004e65880d3008a007c39c87230e6e006400982e5033a157c0d481a30ade1b2c35181ef032a4fb20d4c5490a9a2eca0d1cbab0aaa30920cec0d3008a007c39b873905ca004c00c8cb10e461cec280841b0d461b2a0cac01f0a8206e4602831117d5032e00f80cb17862efc1858bc082ef0d7c52240d3808a32c45da8bf11872034c0bb4181848a124a0bbc019003e1ce439d854b0a7e307c60285010ade157c3b88bc8820f006439d80ab2b49034e2ca8019237208da05dc01f05c9014614489f6808b014402282cf0e421c8c03295a10d5a1c8c05cc9370d9501a69bf86cc808b006405d8051003202e40698bb5046e087c2ca87230e420b3c02286a90a550116022819d17ba007c6058bf9067a041c0348415035e10946bd915917ca30743d38221197a074c61d858b1861034e05c80510032007c39c87370a9a004c2a480d3059e1a245d98ba1033a2e6c20a83f9035e10945cc8b9d01be2ea41b0915d092502e60288bab1852034c21280b881a71ce439187210e6e004c16786a88173006411b8c25059e06745eb801f18062fd419e8019046e30940348107082a0fe40d78d7b17a62f8460c912b197a1e9c61381cb184101460288ba7181e019460b95a11822019e2a0801880a32e9c60b80298a9a006200fc7790e721cf400c80d3003e04841aa81a3017205dc2ce93c3237200a45d581ed10ce1c142dd894700a2)) (q (ReplayFast.packedGroup 6 0xf0c1e2848312363d6411e8a74878b0f0c48d848314f10f0e377811300a216d427c8b82877f0ce411e834c877b0e6c7c943af81820eb40698676875b0bec54982fc87574dd419c40198a2600621d1c52f00310e8629c8018873f14dc00c439d8a6a00621cdc53b00310e662a38018871b153c00c438b8a7a00621c4c4df00310e1e2a28018870b14cc00c43838a9200621c0c51500310dfe30e85d6803f18ac00f437b8c5a007a1bcc62f003d0dde318801e83bb077400f41d583aa007a1bac5d3003d0dc631b801e86df18cc00f41318b1e04c20bac63b02e903fe07f910e846b114411a41d98cda13ca0e3c1c7067100ae2cf802a810312b404040e381c607621b4c5cf281109f6035827c86cb11545284361aa960ce21acc6d50dae0d62016c473005a12721afd3ad06990d66924833882db05b413843578122242a017d1af005d0d563348018844f089c00c434f872a0e4c1484133a20a04ca048c2ff08ce535419c87490f0a1b549388731012107e623383a5089a126c0df8277065207e2128d481069907fe06182b2836b11cc3a681ff04a20e4c0da878480af015cad3434d80ae2e1a065c0570195018602b8060868f015c55740c780ae031a031c05700c5015602b8054868b015c3ee433980ae2e2a19bc05728bd0cd602b8e7e8667015c480432d80ae48da195c0570ff50ca602b8aca864b015c9a8432380ae52aa190c05726ed0c7e02b88888637015c49a431780ae2dc218ac05715490c4e02b8b6a861f015c507430d80ae2a22185c05715b90c0602b8ae485fb015c4e342fb80ae282217cc05716550bde02b8ac285e7015c59d42f180ae2cc2177c05713290bae02b89a085cb015c4aa42df80ae27da16ec05713dd0b3e02b89e6857f015c52142bd80ae273215dc05713bd0ae602b89d8856f015c4dc42b580ae2e32159c05714e10a8e02b8a9a853f015c4da429380ae2aca148c05714690a3e02b8a9e8503015c4d7427f80ae29ea13bc05712e509c602b896a84cf015c4e8425f80ae26a212cc05712b5095602b8986849f015c4b2424980ae260a122c05716b508fe9e3906e847b1ad400c423788863f1210fce651f82187c7db421ba8fa007a107c5cd003d082e1d280aa80af21ec02b90a084130d5c00f41f78cce577407180f305f2233a0f7d2a3003d07b6ac4852883a31b942d885a0839f18a400f41cb9176007a0e4c36708d504161a08104838f2e0c0058b88838b139400c41c3a58600620e0d27b21ed06f67b98f6d0c3e39620d8cc870c3e33ca0d7c3ed003103160628018802343dc82a8283002106ae56980c113e6424c1fa83db147500160029022835300144af41a5800a4bd20d1c005094106760028862833300148aa4171800a32020b2c00527d5058e00283ae82a70014ab94145800a4cf209bc0052049049600291e08243001409b4103800a510a070c005272d02ae00287348153123463d802e8143467caa540578206049416d80570182028409093670cc2404414e95e5241253bc9f181c301564a94330936700ae17c405486d122f2264c9c99107028902ae09080a126ce049408194ef03860a74060866124124f8c07087a5010e579402b9011003202ac30586110152075c13381b70276224c4c240a98cc202a2055c0ab02060a0c0608019201e4e8450c4151928e16549e94125814249fc95280a1015616d408181250cfe006442e8399025f50cc8dc4125a4120282070c103014218ec9b3816529ae03849128c9081c3028408184ff02424d9c31d816529ae4e9430580ab0506030400c81250d860382092d3670c760594a6b87652749048698480a0820749b405040ab8032040c055928e82070284a4080a124da52d400280a10eba4d9cac48661261253bca5c9011272629fa027c425254e1e3c72b83890b32100ca4e9385009e5112050c67b0141028e889830b1ea5028600c80a1249e2972050c20f202501f63ab876a8087007c0219309014602843ba866100fa0f1412c832681471dd4330807d24da4d9c84e92950da20d6c13b91950076496c94981c503ba167c47b92f10c963142021c01f2a2a1ddc021866100fa49b49b3909d02e24c242279195038d010e3ba936701424a54314862f047e37e4375401f8086028c00f93950019007e5ae801f2832006200fcb2d01463b0c00f41019e120062021cad50182040408189e3014647540214103818204040818a130242516c4d241218182040409089eb0206284c184874d18fe347a090c01f08c60f3c24b81210e624584938412185fe469c1d183610d9d040e05181510202030408141018242030c08041218146298c8ea8a630242040400c80a312362d1475a8b60824304040288a6302020494090836b17720a0c00c812f001a418c5ae412f803e136c27384e9164231944e4412581461064545801e8243028c0808a630832127c24d86ff0df6043423a84770f021b5c36d815500022ee414582650c923d0416a8cdc82032dcc08080a30016003c5bb41018202298a089c6b90031041e2368364820304045b9948113a50406080810716e60064002836b01461d5c00f811311f61ae424d846708da105c0958aa7074a548c645920924da0744092411386d60c240518497082e3d0c562812b12463e8436b8248820f2ddc080d1d5014502a636880a906024c6a021c0431425) (q (ReplayFast.packedGroup 6 0x136c060810905de0ae48fd8e6d022f28941a64111818202440848111051e0a9c12441038182040c08441118122030408480a5020741540a6846d0656079a07ecc55067100f687b803d077503ee0288cae8173091418b8e05209a41840af834c815f0a0c1448216811b0e0419c4065816a15d201fc4190826246c8d5878b007e337c0468f81073a029c7ba85b50abe15bc6c6806501f63d0c0578ed301fa19fc05c40fda512134c05c40fb8b6a157c767812301ee03f2057c0fb1b19019620c803f19be02347c080a7073a3dd48d5878b0b6a1dd49a6891b015e01944a140fb86221db2032d17300ca19ac86a40afa3561e2c3ba85b5269a04aa046d1ab0f161dd420c891b016a3e4c1cc8f752372133ca3580eb011900fe8d587750832246c47d803f014e03ec66a8cd9070e02bc66940fb91f646ac3ba8419123600a40ca8f6f1ef602be2678529011b02342bc805f02564622046d1e727f2140201fd1ab0f161dd47f7860b12361064209915d0b6a46bc2af80af016a33547bf80291ed615bc6c18f79007e162c04680f701ca16647c180fd1e721bcc1a080fb06e608c4112849c81fb0e3c18481b881f70d043d1408d8b6a00a47b5856f1b063c44749808d0bca003205ac1510b6902be8d5878b0b6a157c20c915d235e23ec7f7838500ce334c66e856f1896335c05780b516ce3b6c3018f4f18e620fc0c881970f7a31846678c96816b1a2c3478ce102ee0002057ccd719ba1d5c3338689099a163c037850d0b6a157c8ae86ad0d4e0ab4164859902fe4f7c2de8cc5192e03ec2ac8225107220dc0f890d9067e14840fd8cd0814f029c03383a119b1029e1de8cde8123024402dc05b231a1f0c16c805b231a090c3e180a723ee0b34a8c40a780b61f0c12183a5252e04ec14d826880b7090c17f845512960d5c04c80fd00b6485c05780b5014e04cc9f8836303f102be1ab824300b603f41d2929705fe09a409d86d12a32040c0578111054a06ca088c2d505a21c7a081c8df040606ca02dc3a5252e0bfcaf0813500b62c6a07ec415048503be14482b881d3093c007827681cf3d741ce8f5e81c7034c9ba40dd9ce63ffc30f8ff4817f030416793b905bd02ce684861f1a2102b605f82f0807b09c40a6828e804f008c052803d004e11b418540278f0e009c450403d86420dc2013c8d10f11008e01d802701ba008c0068139037e0442013c30b01ba008c006803b004e171401e827f036a086201ec01b0cc206bc1b580ee8077007400d402781ba0e9422b80270892119c0d7801b225a00ec9898ff3062d00ee7f981aa804f06fc06e81170047006c95e80c1004618ec00d817901d206fc06e83210c420422011c2b1003605e43c8401b835e0d340118027007a0374060803b02de02b47ef831b05e204241da8a932822142c38b812d072e136c270801b243a0c8418988330c161e0c62b8606815b0d3414481088077030401d402783c203040138039015a00ee006834d035e06340844039806a00e4337803a815b0d340d781e1004e042480894568047040c0f080e10f2203740d08263145a07440f080e10f22039c22b80b3004619bc07e8305039a07cc97f9059015a05d2059c26303b20784070879101ce115c4b0815d0e5e1ccc059817301c605d2131c1e101c256243c841e180120acc1a681af22b6078212dc2cf08e60b7a123c6d7067100ee17a803a802b286419c8015084508d606082de843703041874217a4da0d320d7c35705710696060825e834713ac285413981d2037421282610952119c7f98312820718f409c81a3020603a20d1c35701c208343c8801d031f0d3415c800d031b0a24022850a827306fc06e8117801a0446190931681bb075406e40e9a25a0d5c22b80fd01d20394130881b26f60444a1980e70eb6076c058d0e30076069426880b0822350cc19c80e70e624e4c05884db09ea0efc9ba834c81d303740d0826308ae039c12d82151036085c07e80dd01d2045c08a8111031a068c0c7865302720dfc26884d50c3606ba0c7c263269210fc22b881b01ce076c0d290e318a21b2c35082e8831b115c073826304b6085c10a881b01d2115c10a8217022a12ec0c7926f101103a61ab80e704c6096c06e80f9017a08d42409393048e0da42de818d23fa064427a9189064248047f58ff907363452073d5ff004d03761b8821b01ba039c07480eb188e0f5a10dc37104360f5c1bc859f2269098e22b8303089a112c398911a84370dc41ba845701fa098c40d8ec5272600ec226821b1bf21372131d17b07ad096e12d826286eb0dd41bc435786ae075455a435781220ad417f80cb18fa0c4a048cb3d069a17d40488357129607fc084422b84563e121ebc1d506e20dea0ffc1ff06150f5607a80e501d6324a1e9c04506990f2e0229060878b346c24a8c8e84573e4430f8e5e82af0f4c1e285b522ba08ac1e59577006a04d430c815687970f148ae923f235e0f2a115c3d304561d5427d85b50c321da21e9c3c51eb20cb41a643cd841e0f2e1b781ce878b5624115c22b0672168c26d8113077e0ad427c801d05e2520417780bfa5ce0ae2027c0bf009d0f0e1418eb28457120c9ca85b50c7245747ac83c5079e0f0c32683cb078e18648d78d2b04560f221e5c3c31eb20f2c23983c487972b8c11e8ade87932d9c11e8b6c878f51cc14c85bc878b) (ReplayFast.packedGroup 6 0x42400c82a705260c54061874b052200ec3c28e7b0daa0d8201dc34d08ce11d423b803b009f0b142868c692325009e0f5849c8033002404880c6802b00641a68009003a013c0138055002a2b3c13b830105ee030416f8a930512026c63786f318f90056060800908ce0d3400a82eb04b211b454980e904e24c144964015869a005406d82b4802b11b4004846704b60b74982801480ab0024013804f08ce0d3415b805504ce0aec172847508ee11cc14080c104be4c1401dc06f067224b428c85170075013e15c8313069a00747f9836f041e51341064019815a006402780af001200740508acf26260c5a057c01d04ce02863a58ff304121e1a027c0ad004f0d3415c958906720efc1c092df0512086a00cc0ad0012013c00c83a3004e02bc1a6800927964dd419c80c10dc6552c12d402780320e8c2c1804f015a01bc1a680090cee196401382b705760b9423a8477017d009e1a69375067219f40048a93004e030412d80a105bd006600c804f001202b41a6820d152602be15b826708e60e0407e82808033013c056834d00320aec549821880330d340568009009e02bc1c4806f01720adc13382e508ea11dc00c80bf8076069205cc009069a348c37c8a9306721b543c0954b017d02be1a6867d004e0d6437c404f815a14341a6805100ce0e1402780c104320cdc285404f877e119c02780af003a1b8c1e880d914d20b4c0d0832119b902be1df80af0dc64982057c01d077e1b8c06c83d111e61c340d083210892055c67c82d71ee5013e004804e815b002404880a500120bbc18580c1054e042201dcbb9050e0a2c01d814904b9026600e94350395013e2338325082a576a011c30b00130c4c0048023009e0acc23d8ff28047008c052404f809e007406c809900460304057801d001202e4027833302120d3c05684db03de032c1d9939a8133007402780d9003a02e4199820f1922136c178856b01320a5a057c04f015e02e408182f10666034c15a856b00a219f404c83c28207013c00e80d9a866015a011c02312ae013a011c0d901720ccc06c80230196482426d80ad815a0bba06cc451001202e402780c1003a0d7c00e810905660ae4196828927960ee433c84db028e1c6410981ef0e660c8411f40cb801203041a681090566456c15c4009801202e40658333009e007406c80ff86de083c1e6958d064d036620780b9019616d406c40fb841e22f40b240d9864206847c840cb803a013c05c8639269a0b1420780cb08221d641d4943303ee059c24890b28197013c33388e729e502e644a804e81370dbc107944a80b7277400e40578c72083c19383cc809f013c00e80570a520ce421289dd077e3e041c08312809f013c19c805b02260ad202dc04f00ae14a419985b506723fa41c08d23062d013e027834d077e0ce432b85f5075d015e336801d0b9e544400e84f7077e007427b834d09b60eaa01ec0f320e90076106801d00ae029200ec01d001200f400682ef1d1a0aca02bc395076e015c01ec03d06ae0294acd803d003a0df422e832f05da47049348467037e098422e80d90eea0a12023c1131a4500f6096818e804f030419b401d803a00f410c8047004e007401e833520aa016c1494047803a00f410c8047069a007401e802705760bac8fd8244808f009c01e801d05d609147368027007a007419a8169048900f601e8047056e08340138277001a43248fd8e6d09b6045a023c20d0762009c01e8329003a415402d830c807b009c10680b9008e024401e4047804e02e4106800d1cda0c7c1728927200e0dac989822305da0c6423a80470196026c13785a50df902e60068027041a0ec414180b9257a0d3414483450386099a05cc20d004e024405c80c7865605b205cc20d001a053470a84db0d0e0f4a051c04501f500ee1b6824d093d009e06080a3007606bc05c80c7004e0a7c15e825f00aa0e5424d849d076e43dc1b3814f0fb6062c8e0812b01fe241437b91a4804f031c01d81af0172009c1478103067239ac1284103862a02bc02c904c815f54541a64027804e042423180af0145031e051803b035e031c01382fb05460bf423180af88da0c72051c03b003a0adc030c0270f22001201dc023007608d418680af21ed00ee01180b90076028c063836b093611b419182a306d6126c2368061257a0dac24d8467076a0e448c9810280c30ec41a680610345028e05c8023086e028a063c0b9018e0304008811105be10dc12f4111822204b633082af018d04ae15b81c90fee3d4a088c0c7002202e41a6811105120af415b818b00a2011433b4111a1ee031a008c0c1018e004408441038672044c21140c78046029205cc01d0432007418080230526031c08182f321ee0a0c05c410385260e541a18f5321ee536415d403b80460c9400e8103041a04ac01d812d022209fa096c103041a0c94530812c80770c0415f874d0076091c3c2412b864a0074081820d02560c0415f874d025b1e1436a86d72382434419c412b864a040c1068463004e0c72088c1c10575040e106801d05260c3400782908147030416e403b8e9a50fa00ec0c102120c2c01d8103003a0e5487b811101460af2088d0f7072a044483080a31b85044605182668077044401d80a48223007400690c905dd040e04880a5001a040c185401d861600340888045003a0d32088c111001a)))) (q (q (ReplayFast.packedGroup 6 0x3dbc7ca91b923a20a647c887811ec5012600482d1007e0b440f28014804f002402080270f724754024819b034e06b470e8dd51d2e0884094804d00960b5479e404d8012008c0208049033638740d38dd502523b3402681ad1d2e088401391d5000209ac7c2805b1ef61334076827d1ec6018630180cf1f21016e004802300020104024819b004e3e4c8ea87b9263e14ac7ca82990d1a1544536404980920b9a013c027055a0b9c0118f851d9a009c135806d0082066c0d381ad1c3a375474b8221009a04a402d80611ef6133407681fd04fa3d8c3eb860306a632d47c883cf03010186004802300b63e4c020819b1c3a069c6ea81291d9a01340d68e97010a021c7c2802704d601b430c80610d124fe406f91891ec63dbc911867509960c2403940619f2623ec043852b00bf03d40bd405b92d2009e0008049004e3e4c16a8f3d00b63dbc1c2869d1ef5016e00480231f0a1d5463c8775058a4fe402081ad1d2e042c0cd8e1d044201ac0428ecd0c32030403891eb019204947bd816324c21624029914b088a3d8c6608f2680a70de40d0822a804f0024011804905aa3cf402081ad1d2e042c0cd8e1d0442069c6ea812900d63b3402583cf23560b0465a87750fae432c3da87ef0966361c7c2805328d63dec2c4830701e23e6c19f8f951e4e3d8c9628237004d014e3ba8f3d008206b474b810b0336387411085752252237a025c10b1d9a013480581e51e4e3dec136833b10223e12024c00919b2010430c803f1f26005401481e51ede1d549fc8501231231e402f8775128d0106004903d00823e3ca358f6f07063e4a020cf8f1ef60e2c7c9402784560dea011c009084e0024013800d00464b6c30585e50bc2136c02285c316ca002402d88ca804b010400640238046083424b8025029a220201dca531b6e0e7462e40398e921d2c5b3402384c2008a012c0270019008eaab80630b6a002422e878d098a018c01182db004e31dc1be88cb014e1ca40128039236e00ea01cc1010e2a4382011c00908ba1e34262837d0012018c3c6845d097e13141a9955725b6008ca78811b034e084403f8c77012a03e4209808521ce441c7ad803919ed008e004802718ee008c2098351006300c49b1402380121e34029955700c616d422e84c5004607a401384970a024ac402480611b023a447b9804b2b9901861cc8060809333746548c9718960894024406199b23e440308e96804b0024010878d08ba12fc0b081b308265942011c009022a02f49a0802518ee16d401140639d860022030c22500f5016e394868080af00d44bf8350809f013c0ca8387074233c2027c04f19f60e8c683405580aa015c02d8061005202cc64640619f9e187c734405b832a0e1c0d8405780ae06541c38cf880af34440148fd480ab0f142df839901b9013e1cc839b1f95011e053803b802a3352013d3950011005605380151f01008e2948100803b1c24004401b80121d543079378803345740ef8910802b06547bd401194b631fc5b44009801252040084009818200241858109003200540118011003a0dbca6b820f003653dc9368da9296a07740eb86510395008e0088147257a0eea00ac0150666007400c836f041e004401183390cbe53bc99980fb02120ad400782b28047011c15a401b812a0de200cc31318fa05ac008401580b6004600c80110036029406090f7021100461a68011002a014400c8313056a3fcc060804f01de042200cc015069a0024011801d05de0c4c7f980c106de083c08482a7068e024402a4015804611cc00883bf069a014415a8c550565004600480570122008c0308027069a030401d801102120074190801526ea19dc95a8339267e051cac4860b056a107c00c4061802200ec190834d0cee1c4c3c3401180ae0024048803b0022008c1a680d305f2349c15140578182004401d83210342008c1a683ad01a6038c33e83392772018c62a82c50b6a0ccc19b8f170ad60a3437f405580ae0422027c011003a083c648836f0f2a0f341f586e5064d00ee008834d003a0bc407180ff06710046008831305720304084804f064200541a682891526142c1da838327b1009e236831480230024048802700aa0042013c04f064200540048acf201241fa008c009012200440608109009e00ec01380a51a4e0952027c0c10012007402780910212083c31c834d00af0074a2682b8809f0834052804f0012004400e820f0c720184233832500ae0de4372923d0d961054a59406180c21d2c1894061813206fc87e404f803a013c0048791003a45341958023004e015623680a4804f009c05240198012024401d801900aa0d6463e4055854e0c5201dc009159e09dc2e3830c8023006c00e86390022239c01d804f00aa14a4097806480ab0c840d0801b002a00247bf8415064a12347d8404f879a015c2cf8f1c8077004400d801d0076015c3728f1c8077006c00888e703da00540d083212b120efc7f84015802a002410681ff069900560278c5500120054030803a809f002402780150076083419c8381020e2b3a027c0150036029201dc34d041a0ae41448bb9070a142a00ac0c10046005408480090122031c08482a7002a042401d800901220d3418486ef062a015423380c305220c54027808c80ab1d2c037849b093a1e14125824d0b22041201dc009002a02441a680230182) (q (ReplayFast.packedGroup 6 0x7e0148047001e012414e800b0452007a014c00f00920a7400581e50a5600a41744049802a003c343804109b6004400a860b20c20032008c01100c5007e00e8de08023003c00893f90506030400f402d82424f7c0d9401f941a451c52d401196ce003c0058b6914b61b5c08984731ed201a47d0400f801e007c008801f00a6003c00a80390182182c0248109005a2e240518b82805b0e041e5802d170a24948e581130dae108c0a7814b228e020c34a40498092016a00fc053002a182c00f80630796016a00fc0c102120054029801f008a01b4007860b20c201145b3823d2306038c4e78e4b165204dc4c2401f94d603040848473018e1cac377804d001e4ee43208b65038e472c9398381004a0dc400f80a903aa01847af4053809a0032024c0150c160f2a00ec12300a5003e00a860b01da0074006802d018204240078066805b29bc0518a6a801f00340a68393005a028c007805a805b24c4024802d16d1019e060810921860052026c0410029010e7ba8f6b00ce334a017c3a11ed1005e0738cd0802b02b400b807b00ca030c00b806300f600bc1c08014802f005c0528043000e032405340178086001c03d8dbf002e013411c8e99071651e2026c043000e0134394815880d303248d6403d807a4b12021c07b008651ac034838d073e3e02034c07b008651ac7be83a11f31010e056807b00863dc41d18f7d0a5647642ce80c925ad010e056807b01760e7c7b5852b0192010a02cc1c50019010e1cf8f6b0b3a166c7bb401780d2005c026872b00ee1dd4056802f00f6030c02182270b6a36fc8ae91af1e2203bc05b80f70b3202840fa960505960412021c04d00d202b403b87770e5a005c021872b0eea00bc03d819f0be2023c02c80810342190c7de9001017a08f405c4081809a1cac03b8775015a00bc03d80c30102001c0548111017a02e407f823d1fd902a68ec81ce811f02b403d80c30023018c0088b66810345748d781ce80d302b403b8777009a1cb400b804318e9012e321892b16d1010e03080a501924dfc04080dd12e203f200bc04d0e5202b40218017014a032403440178086013439680770eee02b4017807b0186005c223844920164bbc119804b05c600a4047404b8a4e078a021c04d0e5202b4017807b0186030406c825705c60ba40428806802f02b4017807b0186005c0658029023e034c8a9917b008614ac05440438182064c02b8188802f02b401780c1008625fc89880c1005e005c026872b00ee1dd4056807b0186149c155827505d204640cf85290be202a481a80b2808701343948ccb05c500be08d80ad009a1cb403b877701ae045c22492ef005e111c03d83311e3e4c2468187290d02136c7298683018603041ad893701b231249628007044e010c08781b7026a4f8c066823900c600340259060821f01dc021857f000e4bbc0cf80cd022a387c7f58f0b1c6e3d446f382310692043c13940cd800e0e7c1d08e1f019a400208dd60d0099012e1c68e230095045e026872900f6030c05680c9235a1b2a08ac38d1f0100be03b807b06624c24056804d0e5a1ddc06b8d030e52030c224811125de001c49b915d005d0446088838d073e3eca088cfbf07423eba06bc04d0e52035a083c143028202aa059c0b306a9016602c800c820b062405440b3ac0a00c614a8030804702cc02280bc8033008c00c410380460f1a01fc0230781002601f800880fb01f400440a9804602a207fc023030d03f601182a48017002c00440fb80460a8207cc02328f503c60118236819f008c06740ef8046077a076c7b9001103a6011812681bf008c20340dd80460d9206dc90300110366011892281a7008c56240cb804636aa064c0230531031e83c80088187202c00440bf8046445205ec023146102e60118a328167008c3af40afa3560022056cfef0011029ea9c8008814b008ca3940a19e6a002204dc0232595026678080088123008c3cc408d8046310203fc023233501ee81e800880ef40dc00440738eae0022038c755001101b63c5800880cb008c56c406380462b3a030c0230919016e0118ad680a7008c1c740518ed60022026c76f0011012e0118a3c8093008c56d40418c320022014c0231fb5009e2158008802b008c56d8ad7147a2b64028874d1bb1001e0048007007e002401180291ef6005479e804b0092000419e80070eae0f3c01380410336069c70e823b080237540948131074a41ec7c84029800e0f3c0248001004e01047c280151e7a0cf4025802919b2066c0d381ad1c3a08ec6ea8e9702520f9c11082070b163e42014c009000e01e401f40078012008c02480010082005402680290336069c0d68e1d1baa3a5c00386890eaa1ee406f8c791ec61dd4246805b033a1ccc220805280b700243aa86ab288e48b2003c023008200a40cd8e1d035a3a5c1108f93002a3cf4025804d009200042958f851ef61624347891d00c2001a014c01500920ba200ac0090092009c020861905b633647c9801500523dbca3584cf00364a22026c0230afe3cf402682991ec50136025804900020cf40368041009a074c0dd87a7030638740cd8191032e33646ea912b1d2d0136020822d044638740cb8e9680970104360810b035a3a5a003c04900020cf4020820502aa001c2a8826503363362024c023004e0b4466c8049058a3e4c00a802900ee) (ReplayFast.packedGroup 5 0x54643654017800a004c00194a300f9004e0498087002a06b4042819b29e21e94367863d000601cc009827b19460e940ed80b101a1004e00180732a3229041fd820b02a500160438015035a069c042819b24da000c03980c700820014184805d0026001c00b80190045005e04b8085002a066c00180730041004e0018073018e16d400e801e800b49b40018073018e005402086cf002e0614002801312f5001600b8015035a069c0018073018e01040038579004603540024023818204244a4800d112605340788e84802f025c0438015035a069c042819b000601cc0638041002e007400f80218042328c3e483a9013900860018073002a01041d281250aed007e0018073018e08a48ae801f074a0494163807c803f000c03980df0289007606a80e126ca3c742de401981aa01f200bc501002e01644e2401780060f3c70b8dcf1b024944748400f8eea453a005ce931d36180c70140038006002c0074003802e014c010822900060ba400f801c8007000c00a802122ba06240209173027a4e342da8103235e08a400c802d002e065c0c892ef00a6030417482e700ae0234a428029007600fc1bb80c5043d00860018019005a014c0234019802e01c48e98003002a064403880510eea4bbc0cb8777042a005c00d804100a600bc0248dff031203d401040178006005c1ae8090802f00c403880150006065c0c892ef00a601443ba8777042a005c6ff8189003203d40238021a37201541bd401780060054018807100a21ddc0208053006a008401b813d027e4f940cc80ab0cbe45cc0218023002d00c6001805303ca00c40c48035059608a40234031802a010402980f322ba0b2c00380312c0a013a029c00303360052024c037027e45cc8e7805506ed00be001801503220aa401b8018803f0a7400f402d8a5214ac01b80f5031100a622a809a803f4fe42e840118a56039402f40038092003c005800300e2036c32f801b0eea0b0c16880110b6a457405a909d269a02640168da88023003c008800301b6197c340801f23a21dd40388049002a46e407585231b52041c1bd850d0c16215a00fc00f0006012400d82d1008d000e00780490022002c00a801f05b60b440d68331005208a4003805b000200bc2c280028053007c00a800f009206b416882db002200040148007005e161402d800380a60e040018e191d16060c100405380920a0c060805280b7012400f82d10506003c00580c1019246b404f805384820422017c02f019e01367ce83a11efd00be00a800f0092007c0d682d105b6002c026803d013e0194074802f04710136024801f05a200047b3808901d100a60058a452529))) (q (ReplayFast.packedGroup 4 0x119c01c8784800b005498f800300e6031c0cd800500160b045228007009a1bb407a807d2bc21dd4936808500fe037c1ff94b3039e0e9c26c84db00963b6a005c00300e6031c171951914820fec815820b01ea02fa002c00300e6031c11d82d1235a5464520817101f500060018073018e00541e780050022066c11d82d1035a021ca8c8a410002082c07d852b0b7a027c0038b6704f2002c526834b021a055411282211c4100460048002800b000c002800906c6000c039801503360b54a8c8a4107f6082c23380fb0a56027c24d8064800b000c03980c7002a49b40028ce11e8a3e7c0cd81a7035a38946ed8e9f0252042c03e8fa10eea0044813852909aa02a4045864316d100460018e251f3e0f3c7c182790262018c1b383c8800b49b4001800519ba0b84662801107e61e046684011800601cc0638015008231cc00880130a56200c1ea40138006334c1178593079e040466a85b50992180c2af817d0fae20dc2ac8cd6802308bc03583410b26000c1e7946b0a023354301817d219637bc0dd8c4b0ade1b02002c0050026005c38f83090126021c00a81a7010a066c0018073018e004400c807d0eea007400385b522ba1f6441e80df24660e9c0d4401d803a168c00f821d04a63d0c1d08f38803f168403a401d80d601bc70c40198006) (q (ReplayFast.packedGroup 3 0x3040208011001a004c0038999029a287a003c0150082003402280150002066c02080070016000c05782c5010a021c80e88eb0eea546430490d500562b448c481bd06f1004e00080ed002a0104008800d0016182c5c280450bc9004600a80010082002c30580c10212003405180251c61002e9fc82d10035001e0008003237600540d681a70082001c04a80330126224c43492b10aee21d2003c001000b000c03982c5010a056a000c003000201e40044001800600240008641000a119c01c8786800b0054000819b010a000c03980c7007a22dc1ff883d074d00060018001001200540cd800300e61b5400283a507fe) (ReplayFast.packedGroup 1 0x9c001800900020054002819b034e06b400180af058a23ac0078609241a03e48864005800e0004076811d0b7a16640758004800f000400580ed002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36838 : (runProg 6 (evenMask 217) (s36838,get4 s36838 0) p36838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h100 h101 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z7849 u116 116),(R u1 Z3 1)⟩,⟨Z683,(R Z5358 u100 100),Z683,Z683⟩,⟨Z1391,(R Z6494 u28 28),Z1391,Z1391⟩,⟨Z2202,(R Z7182 u101 101),Z2202,Z2202⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4096 u48 48) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z859,(R Z5512 u107 107),Z859,Z859⟩,⟨Z1581,(R Z6762 u116 116),Z1581,Z1581⟩,⟨(R (R Z2607 u116 116) u118 118),Z7418,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4508 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1759 u100 100),Z6864,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2912,Z7605,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5014 u48 48) u112 112),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1221 84),Z5835,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1981 7),(R Z6993 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z3231 63),(R (R Z7752 u28 28) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),Z5406,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1435 84),(R Z6606 u101 101),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7254 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z269,(R Z4266 u100 100),Z269,Z269⟩,⟨(R u84 Z905 84),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1633,Z6788,Z1633,Z1633⟩,⟨Z2657,Z7454,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4624 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1107,Z5709,Z1107,Z1107⟩,⟨Z1791,Z6885,Z1791,Z1791⟩,⟨(R u121 Z2949 121),Z7636,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z584 76),Z5054,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1270 121),Z5978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2024 u101 101),(R Z7023 u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z3326,(R (R Z7768 u28 28) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),Z5438,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,Z6714,Z1485,Z1485⟩,⟨Z2401,(R Z7297 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z298,(R (R Z4343 u48 48) u112 112),Z298,Z298⟩,⟨(R u84 Z948 84),Z5598,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1656,(R Z6823 u101 101),Z1656,Z1656⟩,⟨Z2680,(R Z7491 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),Z4683,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R Z5759 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1828,Z6902,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7694 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z609,(R Z5252 u100 100),Z609,Z609⟩,⟨Z1322,Z6054,Z1322,Z1322⟩,⟨Z2083,Z7075,Z2083,Z2083⟩,⟨Z3384,(R Z7794 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z796 76),(R Z5479 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1545 126),(R Z6738 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7359 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4435 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z5641,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1718,(R Z6847 u28 28),Z1718,Z1718⟩,⟨(R Z2848 u53 53),(R Z7568 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4959 u48 48) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),(R Z5793 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1925,Z6939,Z1925,Z1925⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7735 u28 28) u101 101),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z647,(R Z5315 u100 100),Z647,Z647⟩,⟨Z1370,Z6318,Z1370,Z1370⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7145,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z7819 u101 101),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z692,Z5371,Z692,Z692⟩,⟨(R u84 Z1422 84),Z6518,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2212 u171 171),(R Z7196 u101 101),(R Z2212 u171 171),(R Z2212 u171 171)⟩⟩,⟨⟨Z194,Z4113,Z194,Z194⟩,⟨Z882,Z5519,Z882,Z882⟩,⟨Z1591,Z6772,Z1591,Z1591⟩,⟨Z2613,(R Z7432 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4528 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R (R Z5678 u100 100) u107 107),Z1076,Z1076⟩,⟨Z1763,(R Z6869 u101 101),Z1763,Z1763⟩,⟨(R (R Z2925 u116 116) u118 118),Z7613,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5029 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1226 84),(R (R Z5844 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1990 7),(R Z6997 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7756 u28 28) u101 101),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),(R Z5419 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1439 76),(R Z6622 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7259 u101 101),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4288 u48 48) u112 112),Z286,Z286⟩,⟨Z910,(R (R Z5566 u48 48) u112 112),Z910,Z910⟩,⟨Z1638,(R Z6796 u28 28),Z1638,Z1638⟩,⟨(R Z2661 u116 116),(R Z7459 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4651 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1114,Z1114⟩,⟨(R (R Z1815 u100 100) u107 107),Z6889,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z588 76),Z5206,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1277 121),Z5994,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z7031,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,(R Z7774 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z5445 u100 100) u107 107),Z758,Z758⟩,⟨(R Z1496 u125 125),Z6720,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7302,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4359,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z961,(R (R Z5610 u48 48) u112 112),Z961,Z961⟩,⟨(R u1 Z1663 1),(R Z6833 u101 101),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2758 117),(R Z7522 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z446,Z4702,Z446,Z446⟩,⟨(R u7 Z1146 7),(R (R Z5768 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1832,Z6916,Z1832,Z1832⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7699 u101 101),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z623,Z5269,Z623,Z623⟩,⟨Z1338,Z6074,Z1338,Z1338⟩,⟨(R u57 Z2097 57),(R Z7118 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,Z5486,Z811,Z811⟩,⟨Z1554,Z6743,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z7372,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4459,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5656 u48 48) u100 100) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1726,Z6852,Z1726,Z1726⟩,⟨(R u117 Z2863 117),(R Z7588 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4972 u48 48) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1196,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1196,Z1196⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6944 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z3118 u116 116),(R (R Z7739 u28 28) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z652,(R Z5328 u100 100),Z652,Z652⟩,⟨Z1375,Z6358,Z1375,Z1375⟩,⟨Z2171,Z7155,Z2171,Z2171⟩,⟨Z3449,(R Z7825 u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z699,(R (R Z5390 u48 48) u112 112),Z699,Z699⟩,⟨(R u76 Z1426 76),(R Z6542 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2250,(R Z7205 u28 28),Z2250,Z2250⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4205 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z5526 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1603 u127 127),Z6780,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2626,(R Z7445 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z361 71),(R Z4590 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R (R (R Z5690 u48 48) u100 100) u112 112),Z1088,Z1088⟩,⟨Z1768,Z6875,Z1768,Z1768⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7618 u101 101),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5037 u48 48) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1235,Z5855,Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z7006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7760 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),Z5425,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6666 u101 101) u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2347 u101 101) u125 125),Z7265,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩⟩,⟨⟨Z290,Z4315,Z290,Z290⟩,⟨Z935,Z5575,Z935,Z935⟩,⟨Z1642,(R Z6804 u116 116),Z1642,Z1642⟩,⟨Z2667,Z7469,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4661 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1125 u118 118),(R (R Z5736 u48 48) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1820,Z6893,Z1820,Z1820⟩,⟨(R u121 Z2962 121),Z7668,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5223 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1288,Z6010,Z1288,Z1288⟩,⟨Z2059,(R Z7058 u28 28),Z2059,Z2059⟩,⟨Z3359,Z7779,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5451 u100 100),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u126 Z1530 126),Z6727,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7322 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4388 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z999 84),(R Z5620 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1694 65),(R Z6839 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125),(R Z7528 u28 28),(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4929,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1161 71),Z5774,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1836,Z6924,Z1836,Z1836⟩,⟨(R u57 Z3033 57),Z7714,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,(R Z5283 u107 107),Z631,Z631⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,⟨(R u121 Z2119 121),(R Z7130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R (R Z7806 u101 101) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),(R (R Z5492 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1559,Z6749,Z1559,Z1559⟩,⟨Z2560,(R Z7381 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4480 u100 100) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R (R Z5663 u100 100) u107 107),Z1044,Z1044⟩,⟨Z1735,Z6856,Z1735,Z1735⟩,⟨Z2884,(R Z7592 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z485,(R (R Z4984 u48 48) u112 112),Z485,Z485⟩,⟨(R Z1205 u20 20),(R Z5814 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1965,(R Z6961 u28 28),Z1965,Z1965⟩,⟨(R Z3123 u116 116),(R Z7744 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z663,(R Z5340 u100 100),Z663,Z663⟩,⟨Z1379,(R Z6394 u116 116),Z1379,Z1379⟩,⟨Z2185,(R Z7165 u116 116),Z2185,Z2185⟩,⟨Z3472,(R Z7830 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z703,(R (R Z5400 u48 48) u112 112),Z703,Z703⟩,⟨(R u76 Z1430 76),Z6570,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2284 76),(R Z7250 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R u84 Z901 84),(R (R Z5535 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,Z6784,Z1614,Z1614⟩,⟨Z2651,(R Z7449 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),(R Z4602 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5696 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1782,Z6880,Z1782,Z1782⟩,⟨(R u57 Z2945 57),(R Z7625 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z580 76),Z5044,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1245 57),Z5958,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2013 71),Z7017,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,(R (R Z7764 u28 28) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),Z5433,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1476,(R Z6694 u116 116),Z1476,Z1476⟩,⟨(R u126 Z2391 126),(R Z7276 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨(R Z942 u20 20),(R (R (R Z5591 u48 48) u100 100) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1652,(R Z6812 u101 101),Z1652,Z1652⟩,⟨Z2672,(R Z7478 u101 101),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4667 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨Z1824,Z6897,Z1824,Z1824⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z5245,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6030,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2079 u100 100),Z7063,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3376,Z7787,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z785 76),(R (R Z5466 u48 48) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1539 126),Z6731,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2515 57),(R Z7354 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1007 84),(R (R Z5633 u48 48) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1706 u101 101),(R Z6843 u28 28),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2832,Z7548,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4945 u48 48) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1169 71),Z5781,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1894 u53 53),Z6935,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3059 121),(R Z7728 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,(R (R Z5296 u48 48) u112 112),Z638,Z638⟩,⟨(R (R Z1364 u28 28) u155 155),Z6206,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2136,(R (R Z7135 u28 28) u116 116),Z2136,Z2136⟩,⟨Z3425,Z7812,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,(R Z4086 u107 107),Z141,Z141⟩,⟨(R u65 Z847 65),Z5500,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1564,(R Z6758 u101 101),Z1564,Z1564⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7404,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1053 117),(R Z5667 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7596 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4995 u48 48) u100 100) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1215 84),(R (R Z5821 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6972 u28 28),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u126 Z3205 126),(R (R Z7748 u28 28) u101 101),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5354 u100 100) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1387,(R Z6442 u116 116),Z1387,Z1387⟩,⟨Z2191,Z7173,Z2191,Z2191⟩,⟨Z3495,Z7843,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7851 u116 116),(R u1 Z4 1)⟩,⟨Z684,(R Z5360 u100 100),Z684,Z684⟩,⟨Z1392,Z6502,Z1392,Z1392⟩,⟨Z2207,(R Z7192 u28 28),Z2207,Z2207⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4098,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z864,(R (R Z5514 u48 48) u112 112),Z864,Z864⟩,⟨Z1582,Z6764,Z1582,Z1582⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7421 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1064 117),(R (R Z5674 u100 100) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1760 u100 100),Z6865,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2913,Z7607,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z522 76),Z5019,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1222,(R (R Z5838 u48 48) u112 112),Z1222,Z1222⟩,⟨(R u7 Z1984 7),(R Z6994 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7753 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1436 76),Z6610,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z7255 u28 28) u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩⟩,⟨⟨Z270,(R Z4268 u100 100),Z270,Z270⟩,⟨(R u84 Z906 84),(R Z5554 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1634,Z6790,Z1634,Z1634⟩,⟨Z2658,(R Z7455 u101 101),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z5712,Z1108,Z1108⟩,⟨Z1803,Z6886,Z1803,Z1803⟩,⟨(R u121 Z2951 121),(R Z7645 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5196 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R (R Z7025 u101 101) u116 116),Z2030,Z2030⟩,⟨Z3327,Z7769,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z5441,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,Z6715,Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z7298,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4344 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z950 84),Z5606,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1657,Z6824,Z1657,Z1657⟩,⟨Z2683,Z7494,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z431 65),Z4684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R (R Z5761 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1829,Z6908,Z1829,Z1829⟩,⟨(R u57 Z3020 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z5256 u100 100),Z615,Z615⟩,⟨Z1331,Z6058,Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z7077,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R Z7796 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z798,(R (R Z5481 u48 48) u112 112),Z798,Z798⟩,⟨(R u126 Z1546 126),Z6740,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z7364 u101 101),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4439,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5644,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1720,Z6848,Z1720,Z1720⟩,⟨(R u117 Z2852 117),Z7571,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z478 76),Z4960,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1182,(R Z5794 u107 107),Z1182,Z1182⟩,⟨Z1928,(R Z6940 u101 101),Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7736 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z649,Z5319,Z649,Z649⟩,⟨Z1372,Z6334,Z1372,Z1372⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7150 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R (R Z7821 u101 101) u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z693,(R (R Z5375 u48 48) u112 112),Z693,Z693⟩,⟨(R u76 Z1423 76),(R Z6526 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2242,Z7197,Z2242,Z2242⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4191,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z884,(R Z5521 u100 100),Z884,Z884⟩,⟨Z1600,(R Z6773 u101 101),Z1600,Z1600⟩,⟨Z2619,Z7437,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z4558,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1077,Z1077⟩,⟨(R Z1764 u100 100),(R Z6870 u101 101),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7614,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z573 76),Z5031,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1227 84),(R (R Z5845 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1992 7),(R Z6998 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3301 126),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z720 7),Z5421,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6634,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2344 u125 125),Z7260,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z287,Z4291,Z287,Z287⟩,⟨Z915,(R (R Z5567 u48 48) u112 112),Z915,Z915⟩,⟨Z1639,Z6798,Z1639,Z1639⟩,⟨(R Z2662 u116 116),Z7460,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4652 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1116,(R Z5723 u107 107),Z1116,Z1116⟩,⟨(R (R Z1816 u100 100) u107 107),Z6890,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),(R Z7654 u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5210 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z7032 u116 116),Z2053,Z2053⟩,⟨Z3353,(R Z7776 u101 101),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z761,(R (R (R Z5447 u48 48) u100 100) u112 112),Z761,Z761⟩,⟨(R Z1497 u125 125),(R Z6721 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7305 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z307 7),Z4364,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z969,Z5615,Z969,Z969⟩,⟨(R u1 Z1666 1),Z6834,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125),(R Z7524 u28 28),(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4704,Z450,Z450⟩,⟨(R u7 Z1148 7),(R (R Z5769 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1833,Z6917,Z1833,Z1833⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7705,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z625,(R (R Z5270 u48 48) u112 112),Z625,Z625⟩,⟨Z1339,Z6082,Z1339,Z1339⟩,⟨(R u57 Z2099 57),(R Z7126 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R Z7801 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5488 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1555,Z6744,Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R Z7375 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4464,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5658 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1729,Z6853,Z1729,Z1729⟩,⟨(R u117 Z2864 117),(R Z7589 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z482 76),Z4977,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1197,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1197,Z1197⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6945,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z3119 u116 116),(R Z7741 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z653,Z5332,Z653,Z653⟩,⟨Z1376,Z6374,Z1376,Z1376⟩,⟨Z2173,(R Z7156 u116 116),Z2173,Z2173⟩,⟨Z3469,Z7827,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z700,Z5394,Z700,Z700⟩,⟨Z1427,(R Z6550 u28 28),Z1427,Z1427⟩,⟨Z2256,(R Z7217 u28 28),Z2256,Z2256⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R Z5529 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1604 u127 127),Z6781,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,(R Z7446 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5691 u48 48) u100 100) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1770,(R Z6876 u116 116),Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R (R Z7621 u101 101) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5039 u48 48) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1239 57),Z5860,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z7007 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R (R Z7761 u28 28) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z733 71),Z5426,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6674,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),(R Z7270 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z291,Z4319,Z291,Z291⟩,⟨(R Z938 u20 20),Z5584,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1644,(R Z6808 u28 28),Z1644,Z1644⟩,⟨Z2668,Z7470,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4663 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1126 u118 118),Z5738,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1821,Z6894,Z1821,Z1821⟩,⟨(R u121 Z2963 121),(R Z7671 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5228 u48 48) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6014,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2072,Z7059,Z2072,Z2072⟩,⟨Z3372,(R Z7780 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z781 u12 12) u48 48),(R Z5452 u100 100),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u126 Z1533 126),Z6728,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7325,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4396 u48 48) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1001 84),(R Z5623 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1695 65),(R Z6840 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 (R Z2771 u101 101) 117) u125 125),(R (R Z7529 u28 28) u116 116),(R (R u117 (R Z2771 u101 101) 117) u125 125),(R (R u117 (R Z2771 u101 101) 117) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4930 u48 48) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1163 71),Z5776,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1837,Z6925,Z1837,Z1837⟩,⟨(R u57 Z3034 57),(R Z7716 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,(R (R Z5285 u48 48) u112 112),Z632,Z632⟩,⟨Z1358,Z6138,Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R (R Z7131 u28 28) u101 101),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3420,Z7808,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z828 1),Z5494,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u63 Z1560 63),(R Z6754 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2570,(R Z7390 u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z330 71),(R Z4482 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1046 u53 53),(R Z5664 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1743,(R Z6857 u101 101),Z1743,Z1743⟩,⟨Z2885,(R Z7593 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z486,Z4989,Z486,Z486⟩,⟨(R Z1207 u20 20),(R (R Z5817 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1968,Z6964,Z1968,Z1968⟩,⟨(R u126 Z3200 126),(R Z7745 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5343 u107 107),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1384,(R Z6410 u28 28),Z1384,Z1384⟩,⟨Z2186,(R Z7168 u116 116),Z2186,Z2186⟩,⟨Z3475,(R Z7832 u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z704,(R (R Z5401 u48 48) u112 112),Z704,Z704⟩,⟨(R u84 Z1431 84),Z6586,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z7251 u28 28) u101 101),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩⟩,⟨⟨Z263,Z4246,Z263,Z263⟩,⟨(R u84 Z902 84),Z5540,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,(R Z7450 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),(R Z4616 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z5699 u100 100),Z1103,Z1103⟩,⟨Z1787,(R Z6881 u116 116),Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R Z7628 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),Z5045,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1248 57),Z5962,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),Z7018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7765 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z742 71),(R Z5434 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1478,(R Z6702 u116 116),Z1478,Z1478⟩,⟨(R u126 Z2393 126),(R Z7285 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z295,(R Z4334 u107 107),Z295,Z295⟩,⟨Z943,(R Z5592 u100 100),Z943,Z943⟩,⟨Z1653,Z6813,Z1653,Z1653⟩,⟨Z2674,(R Z7481 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4668 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z5750,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1825,Z6898,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7691 u28 28) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5249 u100 100) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6038,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2080 u112 112),(R Z7072 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3378,(R Z7789 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z787,(R (R (R Z5474 u48 48) u107 107) u112 112),Z787,Z787⟩,⟨(R u126 Z1541 126),Z6732,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2521 57),(R Z7355 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4422 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),(R (R Z5635 u48 48) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1712,(R Z6844 u28 28),Z1712,Z1712⟩,⟨(R u63 Z2833 63),(R Z7550 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z472,Z4950,Z472,Z472⟩,⟨(R u71 Z1171 71),Z5786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1895 u53 53),(R Z6936 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7729,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z641,Z5301,Z641,Z641⟩,⟨(R (R Z1366 u28 28) u155 155),Z6218,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2145,(R Z7136 u28 28),Z2145,Z2145⟩,⟨Z3427,(R Z7813 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4088 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z849 65),Z5506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u63 Z1566 63),Z6759,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7409 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,(R Z4492 u100 100),Z334,Z334⟩,⟨Z1054,(R Z5669 u100 100),Z1054,Z1054⟩,⟨Z1756,(R Z6861 u116 116),Z1756,Z1756⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7598,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4996 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1217,Z5823,Z1217,Z1217⟩,⟨(R (R Z1975 u101 101) u118 118),Z6975,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R u126 Z3206 126),(R Z7749 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z679,(R Z5355 u100 100),Z679,Z679⟩,⟨Z1388,Z6450,Z1388,Z1388⟩,⟨Z2194,(R Z7178 u28 28),Z2194,Z2194⟩,⟨Z3498,(R Z7844 u116 116),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z686,(R Z5361 u100 100),Z686,Z686⟩,⟨Z1393,Z6506,Z1393,Z1393⟩,⟨Z2209,Z7193,Z2209,Z2209⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4099,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z869,Z5515,Z869,Z869⟩,⟨Z1585,(R Z6769 u28 28),Z1585,Z1585⟩,⟨(R Z2611 u118 118),Z7427,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4524,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1067 117),(R (R Z5675 u100 100) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1761 u100 100),Z6866,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2914,(R Z7610 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1223,(R (R Z5840 u48 48) u112 112),Z1223,Z1223⟩,⟨(R u7 Z1986 7),(R (R Z6995 u28 28) u101 101),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7754 u28 28) u101 101),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6614,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2325,(R Z7256 u28 28),Z2325,Z2325⟩⟩,⟨⟨Z272,(R (R Z4285 u48 48) u112 112),Z272,Z272⟩,⟨Z908,(R Z5557 u107 107),Z908,Z908⟩,⟨Z1635,(R Z6791 u116 116),Z1635,Z1635⟩,⟨Z2659,Z7456,Z2659,Z2659⟩⟩,⟨⟨Z386,(R (R Z4649 u48 48) u112 112),Z386,Z386⟩,⟨Z1110,Z5714,Z1110,Z1110⟩,⟨(R (R Z1813 u100 100) u107 107),Z6887,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2952 121),(R (R Z7646 u28 28) u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z586 76),Z5200,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1274 121),Z5986,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z7028,Z2033,Z2033⟩,⟨Z3328,Z7771,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R Z5443 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1490,Z6716,Z1490,Z1490⟩,⟨(R u63 Z2415 63),Z7299,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4347,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),(R Z5608 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1658,(R Z6829 u28 28),Z1658,Z1658⟩,⟨(R Z2689 u20 20),(R Z7502 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨(R u7 Z1143 7),Z5765,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1830,Z6910,Z1830,Z1830⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R (R Z5261 u48 48) u112 112),Z620,Z620⟩,⟨Z1336,(R Z6062 u28 28),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R Z7097 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7797 u101 101),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z801 76),Z5482,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1547,Z6741,Z1547,Z1547⟩,⟨(R u121 Z2542 121),(R Z7368 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4443 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5650,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1723,Z6849,Z1723,Z1723⟩,⟨(R u117 Z2854 117),(R Z7578 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4964,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1184,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1184,Z1184⟩,⟨Z1931,Z6941,Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7737 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z650,(R (R Z5320 u48 48) u112 112),Z650,Z650⟩,⟨Z1373,(R Z6342 u116 116),Z1373,Z1373⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7153,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7823,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z695,(R (R (R Z5383 u48 48) u107 107) u112 112),Z695,Z695⟩,⟨Z1424,(R Z6534 u28 28),Z1424,Z1424⟩,⟨Z2244,(R Z7200 u116 116),Z2244,Z2244⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5523 u100 100) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1601 u127 127),Z6774,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2620,(R Z7442 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4562 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1079,Z1079⟩,⟨Z1765,(R (R Z6872 u101 101) u116 116),Z1765,Z1765⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7616 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z574 76),Z5034,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1228,(R (R Z5850 u48 48) u112 112),Z1228,Z1228⟩,⟨(R u7 Z1993 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R (R Z7758 u28 28) u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z722 7),(R Z5422 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1447,Z6638,Z1447,Z1447⟩,⟨(R (R Z2345 u101 101) u125 125),Z7261,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩⟩,⟨⟨Z288,Z4303,Z288,Z288⟩,⟨Z917,(R (R Z5569 u48 48) u112 112),Z917,Z917⟩,⟨Z1640,(R Z6800 u101 101),Z1640,Z1640⟩,⟨(R Z2663 u116 116),Z7461,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4654 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1119,(R (R Z5725 u48 48) u112 112),Z1119,Z1119⟩,⟨(R Z1817 u107 107),(R Z6891 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z7660,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5215 u48 48) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2054 u48 48),(R Z7034 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3355,Z7777,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z772,(R Z5448 u100 100),Z772,Z772⟩,⟨(R Z1498 u125 125),Z6724,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7310 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4371,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R Z5617 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1672 1),Z6835,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7526 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4721,Z459,Z459⟩,⟨(R u7 Z1149 7),(R (R Z5771 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1834,(R Z6922 u28 28),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7710 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z628,Z5275,Z628,Z628⟩,⟨Z1340,(R Z6094 u116 116),Z1340,Z1340⟩,⟨(R u121 Z2115 121),(R Z7128 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,Z7802,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5489 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u63 Z1557 63),Z6745,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7377 u101 101),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4473 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,(R Z5660 u100 100),Z1023,Z1023⟩,⟨Z1732,(R Z6854 u116 116),Z1732,Z1732⟩,⟨(R Z2876 u127 127),(R Z7590 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z483,(R Z4979 u100 100),Z483,Z483⟩,⟨Z1202,(R Z5804 u107 107),Z1202,Z1202⟩,⟨Z1961,(R Z6949 u28 28),Z1961,Z1961⟩,⟨Z3120,(R (R Z7742 u28 28) u101 101),Z3120,Z3120⟩⟩,⟨⟨Z654,(R (R Z5333 u48 48) u112 112),Z654,Z654⟩,⟨Z1377,Z6382,Z1377,Z1377⟩,⟨Z2177,(R Z7158 u101 101),Z2177,Z2177⟩,⟨Z3470,(R Z7828 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z701,(R (R Z5397 u48 48) u112 112),Z701,Z701⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6554 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7220,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),(R Z5530 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1605 u127 127),Z6782,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2634 u179 179),(R (R Z7447 u28 28) u101 101),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5693 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1773,Z6878,Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z7622 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5040 u48 48) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1242 57),Z5866,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),Z7009,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,(R Z7762 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z5429,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6682 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2382 126),Z7273,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z292,Z4320,Z292,Z292⟩,⟨(R Z940 u20 20),(R Z5588 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1646,Z6810,Z1646,Z1646⟩,⟨Z2669,(R Z7472 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4665 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1127 u118 118),Z5740,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1822,(R Z6895 u101 101),Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u125 125),Z7672,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z594 76),Z5233,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6022 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7060,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3373,Z7781,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z5454,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u126 Z1535 126),(R Z6729 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z7336,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1002 84),(R (R Z5625 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1700 65),(R Z6841 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7535,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1838,Z6927,Z1838,Z1838⟩,⟨(R u121 Z3046 121),Z7723,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨(R (R Z1362 u28 28) u155 155),Z6154,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u121 Z2128 121),(R Z7132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),Z5496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u63 Z1562 63),Z6756,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2576,Z7392,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4485 u48 48) u100 100) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5665 u48 48) u100 100) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1744,Z6858,Z1744,Z1744⟩,⟨Z2888,(R Z7594 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z491,(R Z4991 u100 100),Z491,Z491⟩,⟨(R u84 Z1209 84),(R (R Z5818 u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6965 u101 101),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u126 Z3202 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5345 u48 48) u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1385,Z6418,Z1385,Z1385⟩,⟨Z2187,(R Z7170 u116 116),Z2187,Z2187⟩,⟨Z3489,(R (R Z7835 u101 101) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z705,Z5403,Z705,Z705⟩,⟨(R u76 Z1432 76),(R Z6594 u116 116),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2295,(R Z7252 u28 28),Z2295,Z2295⟩⟩,⟨⟨Z267,Z4254,Z267,Z267⟩,⟨(R u84 Z903 84),(R (R Z5544 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6786,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,(R (R Z7451 u28 28) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4622 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1104,(R Z5700 u100 100),Z1104,Z1104⟩,⟨Z1788,(R Z6883 u116 116),Z1788,Z1788⟩,⟨(R u57 Z2947 57),(R Z7630 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),Z5048,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1265 121),Z5970,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2022 71),(R Z7020 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R (R Z7766 u28 28) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨(R u71 Z745 71),(R (R Z5436 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1481,(R Z6710 u116 116),Z1481,Z1481⟩,⟨(R u126 Z2394 126),(R Z7288 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R u84 Z945 84),(R Z5595 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1654,Z6814,Z1654,Z1654⟩,⟨Z2677,Z7482,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),(R Z5753 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1826,(R Z6899 u116 116),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z5250 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1319,Z6042,Z1319,Z1319⟩,⟨(R (R Z2081 u100 100) u112 112),Z7073,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3380,Z7791,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z790 76),(R Z5475 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1542 126),Z6733,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2522 57),(R (R Z7356 u28 28) u101 101),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),(R (R Z5636 u48 48) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1713,(R Z6845 u28 28),Z1713,Z1713⟩,⟨(R u63 Z2842 63),(R Z7559 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z473,Z4952,Z473,Z473⟩,⟨(R u71 Z1172 71),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1897 u53 53),Z6937,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,(R Z7733 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z644,Z5305,Z644,Z644⟩,⟨Z1368,(R Z6226 u116 116),Z1368,Z1368⟩,⟨Z2151,Z7142,Z2151,Z2151⟩,⟨Z3428,(R Z7815 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4092,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z854 65),(R Z5509 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1574,Z6760,Z1574,Z1574⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7413 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4496 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1056 117),(R Z5670 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1757,Z6862,Z1757,Z1757⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7603 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4997 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1219 84),Z5825,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1976 u118 118),(R Z6982 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7750 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z680,(R (R (R Z5356 u48 48) u100 100) u112 112),Z680,Z680⟩,⟨Z1389,Z6474,Z1389,Z1389⟩,⟨Z2196,Z7179,Z2196,Z2196⟩,⟨Z3500,Z7845,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z687,(R (R Z5366 u48 48) u112 112),Z687,Z687⟩,⟨Z1421,Z6514,Z1421,Z1421⟩,⟨(R Z2210 u171 171),Z7195,(R Z2210 u171 171),(R Z2210 u171 171)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4111,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z873,Z5516,Z873,Z873⟩,⟨Z1590,Z6771,Z1590,Z1590⟩,⟨(R (R Z2612 u116 116) u118 118),Z7429,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4527 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R (R Z5677 u100 100) u107 107),Z1070,Z1070⟩,⟨(R Z1762 u100 100),(R Z6867 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2924,(R Z7612 u101 101),Z2924,Z2924⟩⟩,⟨⟨Z531,(R Z5027 u107 107),Z531,Z531⟩,⟨(R u84 Z1225 84),(R (R Z5841 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1987 7),(R Z6996 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7755 u28 28) u101 101),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z716 7),Z5415,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),Z6618,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z7258,Z2334,Z2334⟩⟩,⟨⟨Z285,(R (R Z4287 u48 48) u112 112),Z285,Z285⟩,⟨Z909,Z5561,Z909,Z909⟩,⟨Z1637,Z6792,Z1637,Z1637⟩,⟨(R Z2660 u116 116),Z7458,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4650 u48 48) u112 112),Z387,Z387⟩,⟨Z1113,Z5715,Z1113,Z1113⟩,⟨(R Z1814 u100 100),Z6888,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2953 121),(R Z7647 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5201 u48 48) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),(R Z5990 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,(R Z7029 u116 116),Z2042,Z2042⟩,⟨Z3351,Z7772,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,(R Z5444 u100 100),Z754,Z754⟩,⟨(R Z1495 u125 125),Z6718,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u63 Z2418 63),Z7300,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4350,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z958,Z5609,Z958,Z958⟩,⟨Z1659,Z6831,Z1659,Z1659⟩,⟨(R Z2692 u20 20),(R Z7512 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z440,Z4688,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5766,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1831,(R Z6915 u116 116),Z1831,Z1831⟩,⟨(R u57 Z3022 57),Z7698,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨Z1337,Z6070,Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R Z7105 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z808 u112 112),Z5485,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1553,(R Z6742 u101 101),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7370,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4450,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5654 u100 100) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1724,Z6851,Z1724,Z1724⟩,⟨(R u117 Z2855 117),Z7587,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z480 76),Z4966,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1191,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1191,Z1191⟩,⟨Z1937,Z6943,Z1937,Z1937⟩,⟨Z3107,(R Z7738 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z651,Z5325,Z651,Z651⟩,⟨Z1374,Z6354,Z1374,Z1374⟩,⟨Z2164,Z7154,Z2164,Z2164⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z696,(R Z5388 u107 107),Z696,Z696⟩,⟨(R u84 Z1425 84),(R Z6538 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2245,Z7201,Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z887 u20 20),(R (R (R Z5525 u48 48) u100 100) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1602 u127 127),(R Z6777 u116 116),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2623,(R Z7444 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4564 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R (R (R Z5688 u48 48) u100 100) u112 112),Z1082,Z1082⟩,⟨Z1767,Z6874,Z1767,Z1767⟩,⟨(R Z2928 u118 118),Z7617,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5036 u48 48) u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1232,Z5854,Z1232,Z1232⟩,⟨(R u7 Z1995 7),(R Z7003 u101 101),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),(R Z7759 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),(R (R Z5424 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1461,(R Z6646 u116 116),Z1461,Z1461⟩,⟨(R (R Z2346 u101 101) u125 125),Z7262,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨Z928,(R (R Z5570 u48 48) u112 112),Z928,Z928⟩,⟨Z1641,Z6801,Z1641,Z1641⟩,⟨(R Z2664 u116 116),(R Z7466 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4655 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1124 u118 118),(R (R Z5732 u48 48) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1819,Z6892,Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R Z7667 u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z591 76),Z5220,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1282,(R Z6006 u101 101),Z1282,Z1282⟩,⟨(R Z2055 u48 48),(R Z7051 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z779 u12 12),(R Z5449 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1499 u125 125),(R Z6725 u101 101),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7313,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4384,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1689 65),(R Z6837 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125),(R Z7527 u28 28),(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4925 u100 100),Z460,Z460⟩,⟨(R u71 Z1158 71),(R (R Z5772 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1835,Z6923,Z1835,Z1835⟩,⟨(R u57 Z3032 57),Z7713,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,(R (R (R Z5278 u48 48) u107 107) u112 112),Z629,Z629⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z7129 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7803 u101 101),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5491 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1558,(R Z6746 u116 116),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1024,(R Z5661 u100 100),Z1024,Z1024⟩,⟨Z1734,Z6855,Z1734,Z1734⟩,⟨Z2878,(R (R Z7591 u28 28) u101 101),Z2878,Z2878⟩⟩,⟨⟨Z484,Z4983,Z484,Z484⟩,⟨(R Z1203 u20 20),(R Z5809 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1963,Z6954,Z1963,Z1963⟩,⟨(R Z3121 u116 116),(R Z7743 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z657,Z5338,Z657,Z657⟩,⟨Z1378,Z6386,Z1378,Z1378⟩,⟨Z2183,(R (R Z7161 u101 101) u116 116),Z2183,Z2183⟩,⟨Z3471,Z7829,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z702,(R (R Z5398 u48 48) u112 112),Z702,Z702⟩,⟨(R u84 Z1429 84),(R (R Z6562 u28 28) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7249 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4227 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,Z5532,Z899,Z899⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,⟨(R Z2635 u179 179),(R Z7448 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5695 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1779,(R Z6879 u116 116),Z1779,Z1779⟩,⟨(R u57 Z2941 57),Z7624,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z579 76),Z5042,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1244 57),Z5954,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),(R Z7016 u101 101),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z7763 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R Z5431 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6686,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2384 126),Z7274,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z293,(R Z4322 u100 100),Z293,Z293⟩,⟨(R Z941 u20 20),(R (R Z5589 u100 100) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1649,Z6811,Z1649,Z1649⟩,⟨Z2671,(R Z7474 u101 101),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4666 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1128 u118 118),Z5741,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1823,Z6896,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7685 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5235 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6026,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7061,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3375,(R (R Z7785 u101 101) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R Z5457 u48 48) u112 112),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u126 Z1536 126),Z6730,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R Z7343 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4411,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1004 84),(R (R Z5632 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1701 65),(R (R Z6842 u28 28) u101 101),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2830 63),Z7547,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4940 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1167 71),Z5780,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1893,Z6934,Z1893,Z1893⟩,⟨(R u121 Z3048 121),(R Z7725 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z637,(R (R Z5292 u48 48) u112 112),Z637,Z637⟩,⟨(R (R Z1363 u28 28) u155 155),Z6202,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2131 u107 107),(R Z7134 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,(R Z7810 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),Z5497,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 Z1563 63),Z6757,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7395 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R Z5666 u100 100),Z1051,Z1051⟩,⟨Z1746,Z6859,Z1746,Z1746⟩,⟨Z2897,(R (R Z7595 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨Z512,(R Z4992 u100 100),Z512,Z512⟩,⟨(R u84 Z1213 84),(R (R Z5820 u48 48) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z6969 u116 116),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u126 Z3203 126),(R Z7747 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5350,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1386,Z6434,Z1386,Z1386⟩,⟨Z2188,(R Z7172 u116 116),Z2188,Z2188⟩,⟨Z3491,(R (R Z7838 u101 101) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z707 7),Z5405,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6602,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2310,(R Z7253 u28 28),Z2310,Z2310⟩⟩,⟨⟨Z268,Z4263,Z268,Z268⟩,⟨(R u84 Z904 84),Z5549,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6787 u101 101),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z7452 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4623 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,(R Z5705 u100 100),Z1105,Z1105⟩,⟨Z1790,Z6884,Z1790,Z1790⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7633 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z583 76),Z5049,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1268 121),Z5974,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2023 71),Z7021,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7767 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),Z5437,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1484,Z6713,Z1484,Z1484⟩,⟨(R Z2396 u112 112),(R Z7290 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z297,(R (R Z4342 u48 48) u112 112),Z297,Z297⟩,⟨(R u84 Z947 84),(R Z5596 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1655,(R Z6816 u116 116),Z1655,Z1655⟩,⟨Z2678,Z7483,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1827,Z6900,Z1827,Z1827⟩,⟨Z3018,(R Z7693 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R (R Z5251 u48 48) u100 100) u112 112),Z599,Z599⟩,⟨Z1320,Z6046,Z1320,Z1320⟩,⟨(R (R Z2082 u100 100) u112 112),Z7074,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3382,(R Z7792 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z795 76),(R Z5476 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1544 126),Z6735,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4434 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),Z5640,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1715,(R (R Z6846 u28 28) u116 116),Z1715,Z1715⟩,⟨(R u63 Z2843 63),(R Z7562 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z476,Z4953,Z476,Z476⟩,⟨(R u71 Z1174 71),(R Z5791 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1924,Z6938,Z1924,Z1924⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7734 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z646,Z5310,Z646,Z646⟩,⟨Z1369,Z6234,Z1369,Z1369⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7143 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R Z7817 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4095 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z856 65),Z5511,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1580,Z6761,Z1580,Z1580⟩,⟨Z2596,Z7416,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),(R Z4504 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1058 117),(R (R Z5672 u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1758,(R Z6863 u101 101),Z1758,Z1758⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7604,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z519,(R (R Z5005 u48 48) u112 112),Z519,Z519⟩,⟨(R u84 Z1220 84),Z5826,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,Z6985,Z1977,Z1977⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7751 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z681,(R Z5357 u100 100),Z681,Z681⟩,⟨Z1390,Z6478,Z1390,Z1390⟩,⟨Z2198,Z7181,Z2198,Z2198⟩,⟨Z3501,(R Z7846 u116 116),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36838 ok36838)
