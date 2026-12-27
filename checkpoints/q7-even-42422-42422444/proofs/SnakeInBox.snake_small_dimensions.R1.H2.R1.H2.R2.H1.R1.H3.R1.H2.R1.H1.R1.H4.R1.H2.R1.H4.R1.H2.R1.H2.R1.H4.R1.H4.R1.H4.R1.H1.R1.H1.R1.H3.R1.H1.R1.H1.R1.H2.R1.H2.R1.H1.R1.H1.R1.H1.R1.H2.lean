import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643440647) (lf 57349) (lf 57349)) (node (lf 10625756967207516225552) (lf 1103500669249847366) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 55531042054213) (lf 1108016365720617126)) (node (node (lf 352267) (lf 136354743484427) (lf 352267) (lf 352267)) (node (lf 101166211170440) (lf 855758702970912776) (lf 101166211170440) (lf 101166211170440)) (lf 1053955576127045770) (lf 62129789796400)) (node (node (lf 1812127763) (lf 1117019163908161594) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 972878684514615316) (lf 132504104607919) (lf 132504104607919)) (lf 46734747664404) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 1117019166055645274) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 101166210596902) (lf 12953559227) (lf 12953559227)) (lf 53332690018337) (lf 3211591))) (node (node (node (lf 1597573) (lf 128649974579211) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 828743704423596040) (lf 1335331) (lf 1335331)) (lf 47834058006599) (lf 131407546245291)) (node (node (lf 385041) (lf 1116998271173656604) (lf 385041) (lf 385041)) (node (lf 11879669925) (lf 972852293282758664) (lf 11879669925) (lf 11879669925)) (lf 5302214727) (lf 2007267)) (node (node (lf 46732801122309) (lf 981901273039798344) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 7305631311597431685142) (lf 12550840499) (lf 12550840499)) (lf 47834326425623) (lf 3227925)) (node (node (lf 18143888236565) (lf 1103469878763061256) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 936845486496284720) (lf 34638576148527) (lf 34638576148527)) (lf 6913040483) (lf 3227993))) (node (node (node (lf 2483134469) (lf 1035944469373550603) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 6125012661583527231496) (lf 12148056227) (lf 12148056227)) (lf 48933703852103) (lf 1941733)) (node (node (lf 1302663) (lf 1116998272784269364) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 7969660049559096819724) (lf 1433647) (lf 1433647)) (lf 62127843418185) (lf 7986798647)) (node (node (lf 10256777031044682629126) (lf 136354877718600) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424645268) (lf 828753601236353050) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136354476007636) (lf 3211553)) (node (node (lf 103914654638221) (lf 1103500666028621846) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362469408) (lf 12348883038) (lf 4362469408) (lf 4362469408)) (lf 57731139264549) (lf 3342703))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 828755799051681800) (lf 15503515811) (lf 15503515811)) (lf 3246987285079943315464) (lf 16175194319)) (node (node (lf 5436088337) (lf 16643702838) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 7305658327697637818380) (lf 12819226795) (lf 12819226795)) (lf 1728595) (lf 16577847487)) (node (node (lf 12416360585) (lf 8486529211176512684116) (lf 12416360585) (lf 12416360585)) (node (lf 32439015923739) (lf 7969885240535582031904) (lf 32439015923739) (lf 32439015923739)) (lf 14832853149) (lf 3260715)) (node (node (lf 4228112407) (lf 1103500667773452336) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 909835983359918150) (lf 13356277955) (lf 13356277955)) (lf 56631493189671) (lf 85770967367708)))) (node (node (node (node (lf 548869) (lf 981886979388424203) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 134704133898320) (lf 15100813471) (lf 15100813471)) (lf 97926681079912863791333380) (lf 62129454227529)) (node (node (lf 1400971) (lf 136354877988966) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 882780300064096264) (lf 58827831894059) (lf 58827831894059)) (lf 44535388921869) (lf 132507191877809)) (node (node (lf 14161191059) (lf 136352327368768) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 7674728321559367811092) (lf 12953460881) (lf 12953460881)) (lf 121510330671253) (lf 3195149)) (node (node (lf 102814874558611) (lf 1117019166458298464) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559221) (lf 7674737338654227218470) (lf 12953559221) (lf 12953559221)) (lf 53332622901280) (lf 3342663))) (node (node (node (lf 1335435) (lf 116557292929100) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 7969660047360073564168) (lf 11208532131) (lf 11208532131)) (lf 98531217821735768226848774) (lf 131407411765419)) (node (node (lf 385055) (lf 1117009266290098204) (lf 385055) (lf 385055)) (node (lf 11476967565) (lf 5682263784414951669772) (lf 11476967565) (lf 11476967565)) (lf 7449731143) (lf 2023635)) (node (node (lf 12147925139) (lf 1080980466318344264) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 101165136936982) (lf 12550824083) (lf 12550824083)) (lf 1777753) (lf 3211543)) (node (node (lf 144131132739452940) (lf 1103489669972656136) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115691405471) (lf 972885284000301124) (lf 106115691405471) (lf 106115691405471)) (lf 6913024035) (lf 3211615))) (node (node (node (lf 4630814725) (lf 136353669611531) (lf 4630814725) (lf 4630814725)) (node (lf 1351813) (lf 7305631303900850290696) (lf 1351813) (lf 1351813)) (lf 48933166964745) (lf 62129856929839)) (node (node (lf 1695903) (lf 136351522144308) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 7305586270103599759372) (lf 7449485359) (lf 7449485359)) (lf 101553310987325458780586000) (lf 2023655)) (node (node (lf 10805764245) (lf 16643702860) (lf 10805764245) (lf 10805764245)) (node (lf 531458844581576726) (lf 882790196339834906) (lf 531458844581576726) (lf 531458844581576726)) (lf 51683154083866) (lf 3195173)) (node (node (lf 8117414157133615939732) (lf 1103490771094913056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389089) (lf 7674737351848366751806) (lf 106115691389089) (lf 106115691389089)) (lf 55531914428452) (lf 9060319243))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 7674638242969750470664) (lf 12416508069) (lf 12416508069)) (lf 50032947060803) (lf 131407411994799)) (node (node (lf 11879456909) (lf 1035953265466703926) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 7305766414088694906892) (lf 16040583343) (lf 16040583343)) (lf 5839151171) (lf 1949886)) (node (node (lf 14563942537) (lf 1117024663211212884) (lf 14563942537) (lf 14563942537)) (node (lf 32438948806682) (lf 7305766427282834440228) (lf 32438948806682) (lf 32438948806682)) (lf 1008927827197329564) (lf 3244337)) (node (node (lf 10805829783) (lf 134704134553680) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 972886378143219782) (lf 13624729795) (lf 13624729795)) (lf 4353927054535982596134) (lf 136349911932956)))) (node (node (node (node (lf 286739) (lf 954868679756480523) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 5460866824533992112136) (lf 15100813469) (lf 15100813469)) (lf 116561454579844) (lf 1925227)) (node (node (lf 81000833945388945089052676) (lf 136355146186759) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 7969885227341442498568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 43985633099788) (lf 1085498367919390896)) (node (node (lf 12013756563) (lf 1117015865775882304) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 7969885233938512265236) (lf 16174817457) (lf 16174817457)) (lf 9003002017000365523092) (lf 3162383)) (node (node (lf 120409073901723) (lf 1117021365750022244) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 972868785957175334) (lf 12685058205) (lf 12685058205)) (lf 123709890896033) (lf 3260747))) (node (node (node (lf 1597603) (lf 126450682920971) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 6124994647185017716744) (lf 15235113123) (lf 15235113123)) (lf 1035941177349128326) (lf 1071986469458493610)) (node (node (lf 1187979) (lf 1117015863359963164) (lf 1187979) (lf 1187979)) (node (lf 15906250893) (lf 6272559594774731063308) (lf 15906250893) (lf 15906250893)) (lf 16040730831) (lf 1728691)) (node (node (lf 14295474325) (lf 16643702856) (lf 14295474325) (lf 14295474325)) (node (lf 3557179412) (lf 891795195900248086) (lf 3557179412) (lf 3557179412)) (lf 53332287332425) (lf 3326231)) (node (node (lf 17594132365324) (lf 1103500665089097736) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819325103) (lf 972886383511928902) (lf 12819325103) (lf 12819325103)) (lf 15772459235) (lf 3342687))) (node (node (node (lf 11074117765) (lf 126452897726550) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 828753600028393480) (lf 15369281669) (lf 15369281669)) (lf 44535120437257) (lf 110620845065368920025317422)) (node (node (lf 1140957193) (lf 1117019163505508404) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 828747003226963980) (lf 4228243495) (lf 4228243495)) (lf 132506252353743) (lf 1121531563521802424)) (node (node (lf 12416458903) (lf 136354877718604) (lf 12416458903) (lf 12416458903)) (node (lf 1515701) (lf 7305658338692754096160) (lf 1515701) (lf 1515701)) (lf 120410684874907) (lf 3211559)) (node (node (lf 1302559) (lf 134701181108260) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 7969885260326791331908) (lf 869299194305118368) (lf 869299194305118368)) (lf 1099004218327990436) (lf 126452897726475))) (node (node (node (lf 9740205138888510980100) (lf 136354475016199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 909828288926007304) (lf 12416508041) (lf 12416508041)) (lf 99739700883462732043010058) (lf 16040911023)) (node (node (lf 14026940553) (lf 136355548889142) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 7674737324360576057356) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14295916691) (lf 3195139)) (node (node (lf 972865490509791368) (lf 1053965465221333078) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399583387) (lf 828755801064947750) (lf 103916399583387) (lf 103916399583387)) (lf 52232909938767) (lf 3162431)) (node (node (lf 12819095703) (lf 1103490773510832196) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 118754235891800) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 954862082686615563)))) (node (node (node (node (lf 1106053) (lf 9060319304) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 7231754255613330292744) (lf 15100813457) (lf 15100813457)) (lf 125358554259588) (lf 60480320978986)) (node (node (lf 10537246853) (lf 136355549110384) (lf 10537246853) (lf 10537246853)) (node (lf 15771984035) (lf 7969930263337716285448) (lf 15771984035) (lf 15771984035)) (lf 5436465227) (lf 811059)) (node (node (lf 29139004465171) (lf 1117024661869035584) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 7969930269934786052116) (lf 3691421747) (lf 3691421747)) (lf 65427317923927) (lf 3293455)) (node (node (lf 8043618172539944263818) (lf 1117024664687607914) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 882802290967740464) (lf 35738356244527) (lf 35738356244527)) (lf 123709823778976) (lf 3244369))) (node (node (node (lf 1409359877) (lf 116557292945492) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 7969669054559328321544) (lf 55528894275589) (lf 55528894275589)) (lf 44535120453701) (lf 15906726117)) (node (node (lf 1695889) (lf 1117021360918183964) (lf 1695889) (lf 1695889)) (node (lf 1062946280492531852) (lf 7231790286609372577804) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 1712209) (lf 2007253)) (node (node (lf 117108525670533) (lf 136354475016264) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 82470352175126) (lf 99517816152213) (lf 99517816152213)) (lf 1549291054346960968) (lf 3277083)) (node (node (lf 103914386186389) (lf 134699570495500) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 972891881070067792) (lf 35738356162593) (lf 35738356162593)) (lf 15504007331) (lf 3244399))) (node (node (node (lf 13221798021) (lf 16643702795) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 7674593206973476683784) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 57730333810761) (lf 132507192090855)) (node (node (lf 2214731785) (lf 136352327270454) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 7305631306099873546252) (lf 11879702695) (lf 11879702695)) (lf 131955422773392) (lf 1941725)) (node (node (lf 14564139159) (lf 136353669627988) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 7305766425083811184672) (lf 16711688377) (lf 16711688377)) (lf 990912328639266970) (lf 3326247)) (node (node (lf 6375612447) (lf 1103500667102363686) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 972885277960503364) (lf 1597507) (lf 1597507)) (lf 65428391796839) (lf 85770967285788))) (node (node (node (lf 1187977) (lf 1035953265466703883) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 101164197412872) (lf 12416589961) (lf 12416589961)) (lf 129206509461699) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 1117009268303364154) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 828747003763834900) (lf 12953460911) (lf 12953460911)) (lf 46734814781461) (lf 3318163)) (node (node (lf 972878685320413320) (lf 136355146186838) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844221098) (lf 891813892429758502) (lf 855787295844221098) (lf 855787295844221098)) (lf 12913153249393488019486) (lf 3195205)) (node (node (lf 53330676293661) (lf 134703328510020) (lf 53330676293661) (lf 53330676293661)) (lf 55530505150531) (lf 1108016365720846534) (lf 136351521865739))))) (node (node (node (node (node (lf 90117) (lf 16644137014) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 134703462809670) (lf 10805829789) (lf 10805829789)) (lf 55530236715013) (lf 62129454243941)) (node (node (lf 614411) (lf 136354743804004) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 7305793433487435923464) (lf 101166882275464) (lf 101166882275464)) (lf 1053962173398212746) (lf 62129789599792)) (node (node (lf 10134659219) (lf 1117021362931449914) (lf 10134659219) (lf 10134659219)) (node (lf 1581233) (lf 101165002719252) (lf 1581233) (lf 1581233)) (lf 48384216432660) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 1117021365078933594) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 101166210678822) (lf 12685107381) (lf 12685107381)) (lf 53332689952801) (lf 3227975))) (node (node (node (lf 1204359) (lf 16643588103) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 7231790284410349322248) (lf 2617548835) (lf 2617548835)) (lf 56630687899719) (lf 130307900137643)) (node (node (lf 647185) (lf 1008892084880998428) (lf 647185) (lf 647185)) (node (lf 12685025451) (lf 8781623031379431981064) (lf 12685025451) (lf 12685025451)) (lf 6375989323) (lf 2007251)) (node (node (lf 10182836931262867980292) (lf 1026937269984591944) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 720658410730946582) (lf 12148170915) (lf 12148170915)) (lf 65427317907527) (lf 3293461)) (node (node (lf 18143888236557) (lf 1103473177297993736) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 972874283515314224) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7181475939) (lf 3277145))) (node (node (node (lf 4630618117) (lf 1053958868151468043) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 7305604282303086018568) (lf 15369281699) (lf 15369281699)) (lf 57729796874311) (lf 1957999)) (node (node (lf 1433735) (lf 136351522029620) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 666609716973174796) (lf 3288719403) (lf 3288719403)) (lf 62128917192781) (lf 7986667575)) (node (node (lf 10256777044239291965446) (lf 136355146186824) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 7453250302382673575962) (lf 30239992635415) (lf 30239992635415)) (lf 1794139) (lf 3244321)) (node (node (lf 121506840682637) (lf 134700241584150) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421881) (lf 130854232637544) (lf 106115691421881) (lf 106115691421881)) (lf 57731139018789) (lf 3252619))) (node (node (node (lf 581639) (lf 1053962166686400523) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 7305676339897124077576) (lf 15503581351) (lf 15503581351)) (lf 1663051) (lf 16175194287)) (node (node (lf 5436219409) (lf 136354072313910) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 7305676342096147333132) (lf 16040452267) (lf 16040452267)) (lf 5839167571) (lf 2015470)) (node (node (lf 14563844233) (lf 1117018066141347924) (lf 14563844233) (lf 14563844233)) (node (lf 34088820293674) (lf 891800694129475616) (lf 34088820293674) (lf 34088820293674)) (lf 15101305045) (lf 3309867)) (node (node (lf 6375596055) (lf 134701986414640) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7969930297422576746566) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 85767678558219)))) (node (node (node (node (lf 155659) (lf 1035930175722176523) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 134704670769240) (lf 123708011454623) (lf 123708011454623)) (lf 125908377182403) (lf 13282160193960349040712)) (node (node (lf 1663115) (lf 136354877718539) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 882780300735184904) (lf 58827831861283) (lf 58827831861283)) (lf 42336231399437) (lf 132507057660081)) (node (node (lf 10403111059) (lf 1117009268706017344) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 7969876226739257507860) (lf 16174817457) (lf 16174817457)) (lf 9003002018649834406084) (lf 3244301)) (node (node (lf 120407060603027) (lf 1117021365481586784) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581245) (lf 7969885243834116915238) (lf 1581245) (lf 1581245)) (lf 53332622835744) (lf 3162443))) (node (node (node (lf 1597579) (lf 9060401228) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 666607517949919240) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 129207851638955)) (node (node (lf 647199) (lf 136349911531548) (lf 647199) (lf 647199)) (node (lf 15906201741) (lf 5903624713299868942348) (lf 15906201741) (lf 15906201741)) (lf 7449862223) (lf 2023603)) (node (node (lf 14295408787) (lf 136353669611592) (lf 14295408787) (lf 14295408787)) (node (lf 837768498751226002) (lf 882787997316579350) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332287348821) (lf 3227927)) (node (node (lf 17594132414484) (lf 1103490769484300296) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575611) (lf 107764488323140) (lf 12953575611) (lf 12953575611)) (lf 7181459523) (lf 3244383))) (node (node (node (lf 9463472261) (lf 136353670062164) (lf 9463472261) (lf 9463472261)) (node (lf 1876133) (lf 7674566185375712411656) (lf 1876133) (lf 1876133)) (lf 57729259986953) (lf 62129856897071)) (node (node (lf 1695919) (lf 1117012566435643444) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 675616916899020812) (lf 3154468903) (lf 3154468903)) (lf 101553901283135817486237712) (lf 136905708437720)) (node (node (lf 10134659209) (lf 136354072313932) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 7674737332057157451802) (lf 12953526453) (lf 12953526453)) (lf 50033282596890) (lf 3227941)) (node (node (lf 8117414157133615939724) (lf 1103500666699710496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691323553) (lf 891817186803892286) (lf 106115691323553) (lf 106115691323553)) (lf 130307497435301) (lf 116557292929035))) (node (node (node (lf 1630343) (lf 1035951066443415563) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 792708308187611144) (lf 11208532105) (lf 11208532105)) (lf 58829040083011) (lf 16040943823)) (node (node (lf 14026940557) (lf 136354743484470) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 7453340366678639755276) (lf 1450033) (lf 1450033)) (lf 5839151123) (lf 16510730430)) (node (node (lf 14564139169) (lf 1035947767908483158) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559987) (lf 7453340379872779288612) (lf 105016045559987) (lf 105016045559987)) (lf 53332690034775) (lf 3260721)) (node (node (lf 12819112095) (lf 16443179112) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 108858631241798) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 136349911056395)))) (node (node (node (node (lf 548883) (lf 1035933474257109003) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 5534653800828964536328) (lf 123705863938193) (lf 123705863938193)) (lf 125357547602052) (lf 61030076604459)) (node (node (lf 9887797105876965343236) (lf 136355146186763) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 891787499318853640) (lf 12550791339) (lf 12550791339)) (lf 42336164282380) (lf 132507124760752)) (node (node (lf 14161240211) (lf 1117018064799170624) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 891794096388620308) (lf 16174686353) (lf 16174686353)) (lf 9003002018649834291348) (lf 3211535)) (node (node (lf 120409073868947) (lf 1117024664284954724) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548445) (lf 7305703380186586021930) (lf 1548445) (lf 1548445)) (lf 123709622460577) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 128649974611979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 7231799291609604079624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 126457193447558) (lf 1062978719843958954)) (node (node (lf 1187975) (lf 8486529180390187106332) (lf 1187975) (lf 1187975)) (node (lf 15906152589) (lf 6493920523659648335884) (lf 15906152589) (lf 15906152589)) (lf 13893198023) (lf 1108019663920054450)) (node (node (lf 12147925125) (lf 1008926169741606984) (lf 12147925125) (lf 12147925125)) (node (lf 29140413874196) (lf 891795196571336726) (lf 29140413874196) (lf 29140413874196)) (lf 12691792317210438565960) (lf 3162395)) (node (node (lf 88521223397525) (lf 134699302060040) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 108863999950918) (lf 12819325087) (lf 12819325087)) (lf 15369789635) (lf 3228009))) (node (node (node (lf 13221601413) (lf 126450683002891) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 7231871349203642138632) (lf 15369412773) (lf 15369412773)) (lf 57730333745221) (lf 13503521126143666798638)) (node (node (lf 2214731789) (lf 1117021362528796724) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 7305604284502109274124) (lf 7449468967) (lf 7449468967)) (lf 132506252353681) (lf 2007277)) (node (node (lf 14563942551) (lf 136355146186828) (lf 14563942551) (lf 14563942551)) (node (lf 16711622837) (lf 7305676353091263610912) (lf 16711622837) (lf 16711622837)) (lf 120960977617098) (lf 3227943)) (node (node (lf 2214846491) (lf 134702523793446) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 891820485338775620) (lf 869299194305052832) (lf 869299194305052832)) (lf 9003074083391570215076) (lf 810733698323546123))) (node (node (node (lf 9740205138888510980100) (lf 136354475335776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 936849886690279432) (lf 12416589989) (lf 12416589989)) (lf 99740291179273090748661770) (lf 8855513644349823500462)) (node (node (lf 11879587985) (lf 1116998273186922554) (lf 11879587985) (lf 11879587985)) (node (lf 1369155862660497424) (lf 891789699013197836) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 14698569923) (lf 3227907)) (node (node (lf 972878685320429716) (lf 136354475016278) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911276715) (lf 828759099599880230) (lf 105015911276715) (lf 105015911276715)) (lf 105784551419033653416149022) (lf 3244351)) (node (node (lf 1318945) (lf 1103492972534120516) (lf 1318945) (lf 1318945)) (lf 8338874188302428700867) (lf 135805726941351) (lf 981883680853491723)))) (node (node (node (node (lf 1138821) (lf 9060401224) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 7305541231908302716936) (lf 15101075617) (lf 15101075617)) (lf 1630279) (lf 60480320782378)) (node (node (lf 702640716170477700) (lf 1116991674103791644) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15772115115) (lf 936823495592640520) (lf 15772115115) (lf 15772115115)) (lf 5436465223) (lf 679987)) (node (node (lf 46732801122323) (lf 116553870311496) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 936830093333495828) (lf 3959857203) (lf 3959857203)) (lf 52232775720983) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 1103458883646619656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244511) (lf 7674737344151785357360) (lf 35738356244511) (lf 35738356244511)) (lf 123709555343520) (lf 3260753))) (node (node (node (lf 2483101701) (lf 116554004594699) (lf 2483101701) (lf 2483101701)) (node (lf 1315079680977813508) (lf 675614717204676616) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 48933166964805) (lf 1941739)) (node (node (lf 1302667) (lf 1117024659453116444) (lf 1302667) (lf 1302667)) (node (lf 1062952877965000844) (lf 7305577262904345001996) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 53331750412361) (lf 2007221)) (node (node (lf 117110136348821) (lf 136354743484488) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 828750302701420570) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101272277) (lf 3293467)) (node (node (lf 103914386186381) (lf 1103489670777962516) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362584112) (lf 114361558171728) (lf 4362584112) (lf 4362584112)) (lf 15772442819) (lf 3260783))) (node (node (node (lf 1105927) (lf 16644137046) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 7969741112153366380552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48933703852041) (lf 16175194347)) (node (node (lf 3288473609) (lf 16643588150) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 7010501415318493364236) (lf 12819243183) (lf 12819243183)) (lf 1080987069898670224) (lf 1941693)) (node (node (lf 10805747849) (lf 1117012568583127124) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 7305793446681575456800) (lf 2039993) (lf 2039993)) (lf 120410617757850) (lf 3162411)) (node (node (lf 2080595991) (lf 134701315325990) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 972885278631592004) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 85767007469579))) (node (node (node (lf 1138699) (lf 1053967664244621323) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 1071957875511640072) (lf 828759099600830600) (lf 828759099600830600)) (lf 129207314800843) (lf 62129856716849)) (node (node (lf 1204243) (lf 136351924797498) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 828750302298767380) (lf 16174686383) (lf 16174686383)) (lf 48933972254741) (lf 3178761)) (node (node (lf 1269787) (lf 136355548889174) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 909828290939273254) (lf 855787295844221082) (lf 855787295844221082)) (lf 12913148743045081579550) (lf 3227973)) (node (node (lf 53330676293649) (lf 134703328591940) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021443) (lf 1108016365720846502) (lf 136351522578484))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 1103512763877933126) (lf 123705863954589) (lf 123705863954589)) (lf 55531042086981) (lf 57731273498697)) (node (node (lf 1155211) (lf 1053968763756265483) (lf 1155211) (lf 1155211)) (node (lf 101166882259080) (lf 7674728314962298044424) (lf 101166882259080) (lf 101166882259080)) (lf 8634058124478159274122) (lf 62129386946608)) (node (node (lf 10403094675) (lf 1117024661466382394) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 7305793440084505690132) (lf 1450129) (lf 1450129)) (lf 119311307530437) (lf 3326217)) (node (node (lf 102815008792731) (lf 1117024663613866074) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548475) (lf 1071957877524906022) (lf 1548475) (lf 1548475)) (lf 53332287299617) (lf 3260743))) (node (node (node (lf 1597575) (lf 16644104264) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 7305577260705321746440) (lf 2885984291) (lf 2885984291)) (lf 98530627489893313900199942) (lf 131407411962059)) (node (node (lf 385035) (lf 136349911416860) (lf 385035) (lf 385035)) (node (lf 11879669901) (lf 74773770780680) (lf 11879669901) (lf 11879669901)) (lf 7449731147) (lf 2007219)) (node (node (lf 10182981046450943836164) (lf 1035944469373550664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 828753600967917590) (lf 12148170899) (lf 12148170899)) (lf 52232641372183) (lf 3326229)) (node (node (lf 15944730714125) (lf 1103475376321282056) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 104465953521726) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6778806339) (lf 3342681))) (node (node (node (lf 2483200005) (lf 136353669611527) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 7969687068957837836296) (lf 15369281699) (lf 15369281699)) (lf 44535120453641) (lf 62129856929895)) (node (node (lf 1695879) (lf 136351522062388) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 666609717644263436) (lf 3288719399) (lf 3288719399)) (lf 62128917192777) (lf 2040055)) (node (node (lf 84023517546408279781031942) (lf 136355548889160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 7453277323980437848090) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3277089)) (node (node (lf 6936696433977169445004) (lf 1103489671180615706) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 7305793463174249873470) (lf 106115691421857) (lf 106115691421857)) (lf 57181383442500) (lf 3187075))) (node (node (node (lf 1122439) (lf 136354072313867) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 7231916385199915925512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 50033081294923) (lf 16040943847)) (node (node (lf 9731940489) (lf 1053965465221333046) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 7453250294686092181516) (lf 12819226791) (lf 12819226791)) (lf 6107603027) (lf 16510730430)) (node (node (lf 14564139157) (lf 1117019165652992084) (lf 14564139157) (lf 14564139157)) (node (lf 34088820293658) (lf 936836690403262496) (lf 34088820293658) (lf 34088820293658)) (lf 15101304989) (lf 3178801)) (node (node (lf 6375858207) (lf 134703329247300) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 936857581124190278) (lf 14161584323) (lf 14161584323)) (lf 65427854647335) (lf 1035913683047514123)))) (node (node (node (node (lf 286731) (lf 136351924568075) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 16442523742) (lf 10805813393) (lf 10805813393)) (lf 125908377182341) (lf 1621353597059760200)) (node (node (lf 1155085) (lf 136354878021734) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 7453376393276635529224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 44535388872717) (lf 132507124990160)) (node (node (lf 12013723795) (lf 136352327450688) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 882786897804951572) (lf 16174686353) (lf 16174686353)) (lf 9003002018649834406036) (lf 3260685)) (node (node (lf 120409073885339) (lf 1117024664016519264) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 891803992664358950) (lf 12953559197) (lf 12953559197)) (lf 53332220182560) (lf 3195211))) (node (node (node (lf 1335443) (lf 125353386082380) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 666607518621007880) (lf 11476983971) (lf 11476983971)) (lf 127007486173379) (lf 1071986469458690250)) (node (node (lf 647215) (lf 1117012564825030684) (lf 647215) (lf 647215)) (node (lf 11879620749) (lf 6051198665889813790732) (lf 11879620749) (lf 11879620749)) (lf 14027448523) (lf 1859795)) (node (node (lf 10537312389) (lf 123151745466440) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 7674737329858134196246) (lf 1482805) (lf 1482805)) (lf 48934106603593) (lf 3277079)) (node (node (lf 17594132414476) (lf 1103492968507588616) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575599) (lf 107764488405060) (lf 12953575599) (lf 12953575599)) (lf 7181459491) (lf 3277151))) (node (node (node (lf 13221568645) (lf 123154362794070) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 720650714149552136) (lf 12148056197) (lf 12148056197)) (lf 48933703852101) (lf 61030076833839)) (node (node (lf 7600842271574581133446) (lf 1117015864970575924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 6125012663782550487052) (lf 4228243499) (lf 4228243499)) (lf 101553901350691461298487312) (lf 136905708437688)) (node (node (lf 14563860629) (lf 136354475016268) (lf 14563860629) (lf 14563860629)) (node (lf 12953526453) (lf 7305649331493499338784) (lf 12953526453) (lf 12953526453)) (lf 121510733439179) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 134700912672800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 7453376426261984362564) (lf 106115557105825) (lf 106115557105825)) (lf 1099008066820260036) (lf 9060401163))) (node (node (node (lf 1122313) (lf 1053965465221333003) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 882806691161735176) (lf 12416589991) (lf 12416589991)) (lf 58829979623499) (lf 16040943791)) (node (node (lf 10805715081) (lf 136354877718582) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 7305793435686459179020) (lf 62126769446959) (lf 62126769446959)) (lf 14698586323) (lf 3162371)) (node (node (lf 14564139145) (lf 136354072313942) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 7674737337554715590692) (lf 105016045559979) (lf 105016045559979)) (lf 53332690034767) (lf 3309873)) (node (node (lf 10671579287) (lf 1103489673596534846) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1071965570348154950) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 136349911965724)))) (node (node (node (node (lf 548899) (lf 136352327270411) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 5682227753418909384712) (lf 123708011454621) (lf 123708011454621)) (lf 1026937276495052932) (lf 58830516477995)) (node (node (lf 9887797112474236461066) (lf 136355146457194) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15772016811) (lf 891787499989942280) (lf 15772016811) (lf 15772016811)) (lf 43985633050636) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 1117019164310814784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 891794097059708948) (lf 132504104607889) (lf 132504104607889)) (lf 52232775721043) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 1117021365884239974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 7674737340853250474026) (lf 1564735) (lf 1564735)) (lf 123709823844560) (lf 3178833))) (node (node (node (lf 1089541) (lf 16643620871) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7305586267904576503816) (lf 1351717) (lf 1351717)) (lf 126457663250566) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 1117018062383251484) (lf 1302673) (lf 1302673)) (node (lf 846773498378748044) (lf 828743704692031500) (lf 846773498378748044) (lf 846773498378748044)) (lf 16040714443) (lf 2040053)) (node (node (lf 14295408773) (lf 136354072313928) (lf 14295408773) (lf 14295408773)) (node (lf 3557064724) (lf 936831192845123606) (lf 3557064724) (lf 3557064724)) (lf 1549287205854937160) (lf 3195163)) (node (node (lf 88521223397517) (lf 1103463281961631756) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 108864000032838) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789603) (lf 3309929))) (node (node (node (lf 11074183301) (lf 16643702791) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 7305658325498614562824) (lf 15369281669) (lf 15369281669)) (lf 48933166948361) (lf 13503521126143398363182)) (node (node (lf 3288473613) (lf 1117024661063729204) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 7453178237092054122508) (lf 7449600047) (lf 7449600047)) (lf 131956429430990) (lf 2007261)) (node (node (lf 12416376969) (lf 136355548889164) (lf 12416376969) (lf 12416376969)) (node (lf 16711622837) (lf 7305703374689027883040) (lf 16711622837) (lf 16711622837)) (lf 120960977617050) (lf 3260711)) (node (node (lf 2214846487) (lf 1103489671985922086) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 7969930296323065118788) (lf 869299194036617376) (lf 869299194036617376)) (lf 1099008066820014244) (lf 837755296490422283))) (node (node (node (lf 1188989884648439812) (lf 136354475016203) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879620745) (lf 972878683709308936) (lf 11879620745) (lf 11879620745)) (lf 99740291233317385788735498) (lf 1974385)) (node (node (lf 14027071633) (lf 136351924682810) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 936825694615896076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14698569875) (lf 3252619)) (node (node (lf 972878684649324680) (lf 136354743484502) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276699) (lf 855785095410728998) (lf 105015911276699) (lf 105015911276699)) (lf 12913153249393756520478) (lf 3350935)) (node (node (lf 53330676293663) (lf 1103496271069052996) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 131407143297191) (lf 1035926877187244043)))) (node (node (node (node (lf 1204357) (lf 123154362794056) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 7969624018563054534664) (lf 123708011454609) (lf 123708011454609)) (lf 47833655337027) (lf 58830449360938)) (node (node (lf 139275) (lf 136349911269404) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 936823496263729160) (lf 129205167055019) (lf 129205167055019)) (lf 6376005711) (lf 64877763379250)) (node (node (lf 29139004465157) (lf 123151745384520) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 972858890352525332) (lf 3557187603) (lf 3557187603)) (lf 48934106488855) (lf 3178773)) (node (node (lf 8043618172539877081226) (lf 1103463281693196296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 7969885249331675054128) (lf 35738356211759) (lf 35738356211759)) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 4630585349) (lf 981901273039798283) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 675614717875765256) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 57729259987013) (lf 16175177957)) (node (node (lf 1433739) (lf 136351521882164) (lf 1433739) (lf 1433739)) (node (lf 1062952877562298508) (lf 7453151215494289850380) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 62127843434569) (lf 2023543)) (node (node (lf 7822230220957683957892) (lf 1053968763756265544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 7305631313796454940698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16711885013) (lf 3326235)) (node (node (lf 121506572230797) (lf 1103500665894404116) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362584096) (lf 118759604600920) (lf 4362584096) (lf 4362584096)) (lf 15772442787) (lf 3285391))) (node (node (node (lf 73735) (lf 1008926169741606923) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 747672311242735624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 57729796874249) (lf 132507192090831)) (node (node (lf 5435957257) (lf 16643620918) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7674584201973245181964) (lf 16040468655) (lf 16040468655)) (lf 1080987069898670224) (lf 1810621)) (node (node (lf 12416458901) (lf 8634085149367948017748) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 882793494874718240) (lf 1531963) (lf 1531963)) (lf 15101305051) (lf 3195179)) (node (node (lf 4228112411) (lf 1103512761730449446) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 107759119614020) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 954848891969896476))) (node (node (node (lf 106507) (lf 1080989262411497483) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 7231979435594699227144) (lf 101166882275492) (lf 101166882275492)) (lf 129207314768067) (lf 62129454063665)) (node (node (lf 1543675923) (lf 1117015865373229114) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 828753600833699860) (lf 12953460911) (lf 12953460911)) (lf 48384216547396) (lf 3211529)) (node (node (lf 32437673631771) (lf 1117015867520712794) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844155546) (lf 936849888703545382) (lf 855787295844155546) (lf 855787295844155546)) (lf 1843297) (lf 3342661)) (node (node (lf 10625612834976808796176) (lf 1103512763743715396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 46734412161093) (lf 1071983720075411622) (lf 105557411676171))))) (node (node (node (node (node (lf 286725) (lf 954865381221548043) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 134703731245130) (lf 12953329823) (lf 12953329823)) (lf 97926090784102505085681668) (lf 62129454243913)) (node (node (lf 1269899) (lf 1080990361923141643) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 7969876220142187741192) (lf 1400875) (lf 1400875)) (lf 44535388921925) (lf 132507192107217)) (node (node (lf 12013707411) (lf 136352327336000) (lf 12013707411) (lf 12013707411)) (node (lf 1974449) (lf 7453367392674450538516) (lf 1974449) (lf 1974449)) (lf 119311307415701) (lf 3178765)) (node (node (lf 120407194837147) (lf 1117018066946654304) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 7674728331454972461094) (lf 12685107357) (lf 12685107357)) (lf 53332622901328) (lf 3293511))) (node (node (node (lf 1204363) (lf 16644137032) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 7674512142180183867400) (lf 2886000675) (lf 2886000675)) (lf 98531217785703672605851654) (lf 131407411962027)) (node (node (lf 385031) (lf 136349911449628) (lf 385031) (lf 385031)) (node (lf 12684976293) (lf 5534689831825006821388) (lf 12684976293) (lf 12684976293)) (lf 6375989319) (lf 2023651)) (node (node (lf 10537312403) (lf 1053958868151468104) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 882806692101259286) (lf 12550824099) (lf 12550824099)) (lf 4353854988144777773126) (lf 3162391)) (node (node (lf 18143888187405) (lf 134702523547656) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 891820490707484740) (lf 106115691405487) (lf 106115691405487)) (lf 7181492323) (lf 3162463))) (node (node (node (lf 4630683653) (lf 136353670029396) (lf 4630683653) (lf 4630683653)) (node (lf 1482917) (lf 7231844327605877866504) (lf 1482917) (lf 1482917)) (lf 57730333745223) (lf 62129856929871)) (node (node (lf 1433759) (lf 1117009267900710964) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8781316788803793485836) (lf 4228259887) (lf 4228259887)) (lf 53331750363153) (lf 16712130791)) (node (node (lf 86871553228934) (lf 136353669611596) (lf 86871553228934) (lf 86871553228934)) (node (lf 531458844581576742) (lf 101165405372442) (lf 531458844581576742) (lf 531458844581576742)) (lf 51683154083914) (lf 3326241)) (node (node (lf 8117288054694580748428) (lf 1103489671583268896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 882809987549134910) (lf 106115691389105) (lf 106115691389105)) (lf 57181383442468) (lf 3219847))) (node (node (node (lf 1237127) (lf 136354072715354) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 7305703361494888349704) (lf 11879637157) (lf 11879637157)) (lf 58829174317131) (lf 131407411994831)) (node (node (lf 10805715085) (lf 136354475016246) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 7231979437793722482700) (lf 16040452263) (lf 16040452263)) (lf 6107619411) (lf 2015422)) (node (node (lf 12416458889) (lf 1117021364676280404) (lf 12416458889) (lf 12416458889)) (node (lf 34088820228122) (lf 828753601907441700) (lf 34088820228122) (lf 34088820228122)) (lf 14832803997) (lf 3211569)) (node (node (lf 10805829787) (lf 134703463465030) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 972886377472131142) (lf 15235326147) (lf 15235326147)) (lf 4353927054535982596166) (lf 136349911056391)))) (node (node (node (node (lf 548875) (lf 136351925231674) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 134706147213416) (lf 12953329821) (lf 12953329821)) (lf 125358554259650) (lf 1621357445551800392)) (node (node (lf 9887580933094851559428) (lf 1080992560946429963) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 7674737322161552801800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 43985633099844) (lf 132507124990128)) (node (node (lf 14161207443) (lf 1117012567240949824) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 7674737328758622568468) (lf 12953460881) (lf 12953460881)) (lf 9002984002601856041108) (lf 3326221)) (node (node (lf 120407194820755) (lf 1117019166726733924) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548469) (lf 936839988938145830) (lf 1548469) (lf 1548469)) (lf 123709890961617) (lf 3244363))) (node (node (node (lf 1597587) (lf 125351037075467) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 5903633718300100444168) (lf 12013887651) (lf 12013887651)) (lf 113263053914246) (lf 1071986469458690218)) (node (node (lf 81605370723245044590002182) (lf 8634085118581622439964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12685025421) (lf 6124985642184786214924) (lf 12685025421) (lf 12685025421)) (lf 14027448519) (lf 1859763)) (node (node (lf 12147990677) (lf 128649974693960) (lf 12147990677) (lf 12147990677)) (node (lf 3557179428) (lf 7969885235038023893014) (lf 3557179428) (lf 3557179428)) (lf 53332287348809) (lf 3293463)) (node (node (lf 15944663597068) (lf 1103496267042521096) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575583) (lf 936857586492899398) (lf 12953575583) (lf 12953575583)) (lf 15504023779) (lf 3318163))) (node (node (node (lf 10000375941) (lf 123151745466379) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 7305649318299359805448) (lf 15369412773) (lf 15369412773)) (lf 57729796874309) (lf 13503521126143666995246)) (node (node (lf 1187857) (lf 1117018063993864244) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 6272586616372495335436) (lf 7449468971) (lf 7449468971)) (lf 101553901350691461298454544) (lf 1121531563521802424)) (node (node (lf 10805764233) (lf 136354743484492) (lf 10805764233) (lf 10805764233)) (node (lf 136902151184565) (lf 828753601639006240) (lf 136902151184565) (lf 136902151184565)) (lf 121510733373595) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 1103500666968145956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118384) (lf 7674737355146901635140) (lf 869299194305118384) (lf 869299194305118384)) (lf 1099008066820260004) (lf 123154362793995))) (node (node (node (lf 1188959098322862084) (lf 1080987064931844192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 891813890416492552) (lf 11879637129) (lf 11879637129)) (lf 58829174300739) (lf 16040911055)) (node (node (lf 11879456905) (lf 136355146186806) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 882782499758440460) (lf 62126769446929) (lf 62126769446929)) (lf 14295916739) (lf 3187075)) (node (node (lf 828750302433935496) (lf 1035951066443415638) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105016045559963) (lf 936838889426518052) (lf 105016045559963) (lf 105016045559963)) (lf 53332690001951) (lf 3326257)) (node (node (lf 12819095707) (lf 1103500668712976446) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 972891875701358672) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352327884864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 5903588682303826657288) (lf 12953329809) (lf 12953329809)) (lf 1026937276495052932) (lf 60480320979018)) (node (node (lf 10537279629) (lf 136355549077616) (lf 10537279629) (lf 10537279629)) (node (lf 12550758563) (lf 7674755336560062316552) (lf 12550758563) (lf 12550758563)) (lf 1695823) (lf 811091)) (node (node (lf 1220629) (lf 1117021363334103104) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7674755343157132083220) (lf 1466419) (lf 1466419)) (lf 52232775721031) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 1117024664419172454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 7305766433879904206896) (lf 35738356244535) (lf 35738356244535)) (lf 123709823844512) (lf 3211601))) (node (node (node (lf 872488965) (lf 16644137036) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 7674521149379438624776) (lf 55528894275619) (lf 55528894275619)) (lf 1035941177349128326) (lf 16175177963)) (node (node (lf 1433745) (lf 1117019161894895644) (lf 1433745) (lf 1433745)) (node (lf 1062952877965000868) (lf 7010429357724455305228) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 16040714439) (lf 2007269)) (node (node (lf 14295670933) (lf 1053965465221333064) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740197) (lf 972859989864153110) (lf 101716973740197) (lf 101716973740197)) (lf 1549291054346977352) (lf 3244315)) (node (node (lf 86322065875085) (lf 1103490769752735756) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1071965575314260038) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3162479))) (node (node (node (lf 13221666949) (lf 16644104278) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7453232278088559411208) (lf 1368103) (lf 1368103)) (lf 57729259970569) (lf 13503516619794991923246)) (node (node (lf 5435957261) (lf 136351924568118) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 828750301761896460) (lf 11879702699) (lf 11879702699)) (lf 123159329751184) (lf 2007229)) (node (node (lf 14563860617) (lf 1053958868151484500) (lf 14563860617) (lf 14563860617)) (node (lf 1581241) (lf 891813892027105312) (lf 1581241) (lf 1581241)) (lf 120960977551514) (lf 3309863)) (node (node (lf 4228128799) (lf 1103490771497566246) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 936856481612562500) (lf 869298094524989600) (lf 869298094524989600)) (lf 1892455) (lf 85766739034123))) (node (node (node (lf 1188989885118226438) (lf 136354475368544) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416491657) (lf 101164197330952) (lf 12416491657) (lf 12416491657)) (lf 120410416439491) (lf 62129856913489)) (node (node (lf 14027202705) (lf 136351924715578) (lf 14027202705) (lf 14027202705)) (node (lf 1450159) (lf 936825695286984716) (lf 1450159) (lf 1450159)) (lf 1744981) (lf 3260675)) (node (node (lf 972878685320429704) (lf 136354877718614) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911211163) (lf 882806693175001126) (lf 105015911211163) (lf 105015911211163)) (lf 12913153249393756454942) (lf 3178821)) (node (node (lf 53328528777233) (lf 1103500669115629636) (lf 53328528777233) (lf 53328528777233)) (lf 42336097181763) (lf 135805189808295) (lf 136351521865735)))) (node (node (node (node (lf 1335429) (lf 125353386082376) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 630578721601978376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56629748359235) (lf 131407546245323)) (node (node (lf 253969) (lf 1116994972638724124) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 972852292611670024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449747535) (lf 2023669)) (node (node (lf 46732801187861) (lf 16643620936) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 81370840547348) (lf 3959873587) (lf 3959873587)) (lf 52232641470535) (lf 3195157)) (node (node (lf 1286173) (lf 1103464381204840456) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 891809490222497840) (lf 35738356211743) (lf 35738356211743)) (lf 1859683) (lf 3178841))) (node (node (node (lf 1409392645) (lf 1026937272333533268) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 5903651732698609958920) (lf 1351843) (lf 1351843)) (lf 40136939708425) (lf 1974509)) (node (node (lf 1695883) (lf 1116994974249336884) (lf 1695883) (lf 1695883)) (node (lf 1062952877964951692) (lf 7674512144379207122956) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 53331750395977) (lf 7986798679)) (node (node (lf 10256632915856606773254) (lf 1080990361923141704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857884217955877012) (lf 7453223280784909303834) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16711950553) (lf 3178785)) (node (node (lf 88521223348365) (lf 134700107366420) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738289045536) (lf 118759604682840) (lf 35738289045536) (lf 35738289045536)) (lf 1876069) (lf 3309935))) (node (node (node (lf 188423) (lf 1026940568519524363) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 747672311913824264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 57730333745161) (lf 16175194343)) (node (node (lf 3288604689) (lf 136353669611574) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 828753600296828940) (lf 11745452199) (lf 11745452199)) (lf 131956429430928) (lf 134156258083004)) (node (node (lf 14563942549) (lf 1117015867118059604) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 7674737335355692335136) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3244331)) (node (node (lf 6375596059) (lf 1103489672657010736) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7969903275824812474438) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 954848888546885643))) (node (node (node (lf 221195) (lf 136354743771236) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 7305766411889671651336) (lf 96768164659336) (lf 96768164659336)) (lf 981897982089117834) (lf 62129789796432)) (node (node (lf 1812111379) (lf 1117018064396517434) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 891813891221798932) (lf 16174686383) (lf 16174686383)) (lf 48384216547348) (lf 3227913)) (node (node (lf 50031738724379) (lf 1117018066544001114) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 972878685722574886) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332690018385) (lf 3162439)) (node (node (lf 10625756950164884652048) (lf 1103496271203270726) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55530505183301) (lf 1108012517094375590) (lf 123151745204235))))))
set_option maxRecDepth 524288 in
private def p28038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6020c1c07f0305109e0318426811f01f40474473810611ca212c063084910ae031842a8853018c214425f80c2097a12ec06104b9051602f81448283017c0a0414380be050a09fc05f027d11c60418470812301f4048409580fa02523dec4c3091d0a46040829088eb020c23a46f38f861bca3d9c7c30f651e863e187a08e971f0c3a547218f861c823dbc7c519551bb63e286ec8f6b1f143db478b8f8a1e2a3bac7750f811ec63ba87b08f4b1dd43d2479d8eea1e723bec7750ef91ebe3d787be8f5b1ebc3da474d8f5e1d323d1c7bd0f591de63de87a28e8b1ef43a246f18f8e1bc23a4c7c70ef11bde3e38748802f1bdc00b46f38de6005a378c6f1002d1bb6376801680df036402e806e99a301846684c638202017c63146d18d6a1b42603c06b180d11fe045847e8b9f1adc2e7433f8d760cfa600c06918011206045848084cb01a4132429f81120a7a286c6b90a19051e03381468137021404d45cd8d6e17322eac6b70ba9174635b85d08ba71adc2e945138d72144a287c6b90a1d142e35c850a8a231ae4288433d8d760cf21a0c6bb06810cee35d833a8d9f1ad43674bff810e2ffa0cbc087032d065604381948337021c0cd443380d610ca21ac06b0869306635d8c18982b0fa460a4bf980d22fe264dc2e919111d6e3ad828e99331b0434e406f993201ba636c5bb0065071e06d8c6c838b071c36e81c48ecf0b1c06f83b905e11d763b3875c992b07740308345192910de03584368ee71cac3b94c4d8cb61ba23abcc9b0ead1e4e3ba87928e671f143994c27984e3132675c07d01aa01040474ce981fa04fa673c02f082d339618d869c990b07a40664c4b990a0a4238bc0d51895096e030825a815f1c5c0574ce380c20d143c14ce181ee12bc0664cdf89ce301266ec2fd0199336e1dc81fc99b31dfc37d4cd78e6a1e0266ac00519a701740374cb187be32c23c1c783015d33461658c4c999f03dc3884ccd8f021e363e3878c8e23022416b80cc8907022c241407380ba02bc38887c50df601cc0038c4e99970c340664cb580ba32d2637c0af18de050265accb5084912160458484999301a416c80cc998f11442644cc583ba01fc6624c5b868a316a662c101068a31fa661c6c30d39330637f875e997f036c2508cac9977126402e83df197532f602e8cbb888a109a65cc0db094e177c6564cb78f2a132a65ac00900e11c6e38d80ae996701740a04cb18c2611d2607c583181d32be37f8798995b112c37ac05d0de932ae38880ae8a3f147c34e4c4f989e096a63bc34518ed329602e8ca499531bfc3b44ca781b201de02e8076994b00ec0374ca380ba3192646c05d191932861dc82f4993f160c2674c7785a2316e02e8c770f5e1d5c12c8011000e316a63bc05d0e061cbc63b47838f06097264ec72b0e6d317e00b80af18be1bc23b1c7af0ec51dee3e1877a8f131dd43c44c9b8f5e1cea389c713015d303e05784cf181e1c4264ccc8103f9325e37f870a992b040409f454989ce15ac2a4428d81020a32649c79d0eea1c3a623c0af188e01c238cc719015d324618d8330984b03ac34a475b8eb630941784c8f86ae0f3a646c457007a01ca645c31b06c9322625880cc990f0c6c1974c85815e317c3ae4c838f8a1d6a3a9c7c30ea532063a186ff8f861bfa636c06118d931fe02f80af18de051263dc75d0ece0bca636c03900dd1c263e38708989331241794c698f8e1d723c1cc6d0ea51d3e10a83d68df3018463d46ef8e9e1d5c37786f90df61e1c63447158e2a02ba37ac0af0e221c5437786f50df61e0c634cc6900e531f63e1878298f7089c12d4c7987be14942154c7780de001409f4c75811e0bc438487678f8e1d9a639c08b18e312b40664c6b98d602ba395c7c30e5531be3958c6d8f861c52635c717183604fa3b6c6f90ed931a600484268e4f1f143934c6780be00ec06c8c6580de02bc623cc470df51ce63de8738984f309c1784c5798ae1d3a631c1db027d31863e2874e8e6b1f1c39a477f8f8a1dfa62fc7c70e25317639f81fe8333021c0cc472d8e5a1ef43aa4c5b827e01bc62cc72718af1f1437d4c558e821c7e3e3871e98a71be43ab4c518b46185a627c757015e1be438c419d810e0672626c22704b10676085819c98970bc4624c0af0eca311e3e28710988b021c0ce4c438cbe1b92620c6c50d9b1ad41ac86cc987f0bac1dd4c3d89c613fa293c6bf0846149a61dc6b50d991b2e1c186ca987307e41de46cb86a21ae4190813706790c5635a86ca86030c5418080cc89bf0e3436f44d589aa02e426f4c378a5a30d627184fc98670074017841098630eac1bd4c0d87d23032617c08b09660fa42424c2d8d760d2c1c4833a985730ac54c8443152130ae60f8a9d088e2a3a614c2f3184f1d3c612c7c50ec9308e1c2837e8ee31f143b84c2187161b7a60fc45908822a52217c06b085d30763c28c1b8f7a1cb260cc38306420cea60bc0bf018a00ca60ac06b096610ba368c6c70da11e9e3e287a698271ad436286ce982313243bf8c0f8f8a1e52606c08b096611fa605c5910dbd302604583e3181110c6257806b07c210c2604c4ad08fd301e257842e980b11b42a34c0388da152a600c5f517f12ffe089819697fb13bc278803297f70c7c1cb836297f308b416f826497ef15ac273854697eb2434488852f120d2fce26084c51299) (q (ReplayFast.packedGroup 6 0x2064200882c903f10141fe881e9be712242438ab89acb35942124df181ea039c55f4def893611146b284289bdb184c6364deb806e12240484de98a8a11c26f3c5f504c937962728c049a17011c68546538c26194a6f1c08905c203326f0c0fd02022aa26efc1111889377637886fc98df017c6374cc199820a326edc2270519376602c80328ebb0b0c178875d0519375e1618225051d375625485db084d374e0f6810b028d36be2598dae9ba307bc1bb82e10769373e26c85989b9b121c2c34dcb8a7e304a6e4c4e30a5613fa6e3c5a10d3937162d085c69b870c0c1eb4dc186a60cf26dfc359182536f6123833a9b77158c36f4db98ac6142a6dbc105032936d61fa84fc9b6713b42854db18c6e1b7a6d7c3e9086d36b6271852d09fd106631e8694881f103c01084189b570f8c2084da9862a1a9c2e74da78d5e174a6d1c55f09da14326d0c32106fd366e27685109b2706340e64d8b86221a3a6c3c6ad0b9e173402c83e5082135ee14d8c22999716c4316488b842a0f42443c5611b5122161fa850a90d701fc0418d8290c30c441eb48538b6a16cc019484189da154a418c6a90aa5204e17d8cca90170e1436f47d18cc6198406682050c43134c2cc42138cc60332102c213040a033219fc13b067d0d9e098850c835b0d9c435880b0106020440988611062214c2ab85530d461aa437386e30c8621040f782e906ce21ac3e8807b010601f4040866b019a06b43108ae501d621e66bd8598835b0e541b381ad10d5214e418836710d6214c6c986e70dc60e5430f888b0d6a06b60d686de8fcb047c0d741ad80fe020c03e84911b4612e43f2859903e606b2429c083010222144298d930dc5214e321861a9083186c442481380fe020c2a584e710a5202e03f80830aba158c6d047f5853618ba1b3c7f5110a364c03f80830102202c30d861d0c861a5c372854b06ce218440985611b4d202e3fa88851b0e364c03f80830102186c30e8d970c861a6443c86e506d21adc1b3880b0dbe362c40947f59b0e366c4208861110e204c3fa880b1b161b7c3518d8d0fca36a60c685549b3f05940e447f59b3e1fd436f4da79b1a1f923fac07f01020da46c6831b0fca0e443fa4d9f80fe020435d8d9e9083366c6c38da70fca01fc0418da90dbe1ae46c188409b5301fc0418da90a950d9e03f8081072a0d9c1d5880a9b5301fc040869b06d2363440583811025369e6cd8d871b2601fc0418d8310821ae437386df072a368a6d2c29b06f1368e03f8081070e0d9c4054d9b80fe020c6cd8da30fc9366e4438d8d1025221e6c98d9b10160eac4434da38ace15846d0c8411b0621826cdcd9300fe02041b38395110f1b9432d8d9b110d367e3fa8d9d86360da26c3cd9b1b0e221a6cdc8311b33020c03e8d8e9b2f020c0408d849b2b0d2c1a04d938d8a222a6c8c303079d363e26184909b1b01fc03e8d889b1701fc03e83870fca36260fc81ac9b0f020c040863d0c6e21e44428d858b4618726c1c4e50a953606030878718fa314c6bfc715001a096a6bec083094a1eda6bdc08501ce03326bcc053013535de38487809aeb0f7c2258d669ae7017c2928c1f183a05126b8c1a7011d35be01e80db08ae01c26b6c5b70c5935ae2b281ce9ad300f421f8d67884e359666c80709ac70b743448d61896219ca695c08f1a5607fa6afc11106420652037c3b903ae01ba6aec1e1068a04fa6adc10503ce06cc0ca4d278c72349a63dc1950332044c2a94c6d844a31ea2f8c5bd18d917ae2f585f10d6535662eb84349aaf159c36f43ed87da0fac3594c4b81020b341af8c4a98af315c12d4c95868a3254396825899a30d1407e8cd10e5a04fa6aacced08210f361e686de9aa7070c0e086de9aa319843714d4f89ca151a6a6c49d0f6d352e0f583b49a9300dc228848d00e2325e64b80909a8f19ac3714d458032026a6a1c5b10b9935061e383b49a7f196c3184c8580ce3212345c68b0dbd34f606584d69a77150c0c14d39809e026a69bc3930c7e0af21d4c3a9019934d62db86329a670f6c2124d318206051a64dc1f100ce326a697c02f085d34b60ff80911a571c243a04d29802a1092693c5b10c653496390870a9a4732040ff4d21895e345a68fc48d012134760a08c1b002d346e25784d69a330c6c1b14d1787c210ba68ac3e10821344e01884129a230c7c1b24c29858a177433c8c2904b5343e0a087270e393436292814498bb1edc62e4cb78f6e32da685c4fb024932760a08c9d0301341668283b49a130d741da4d078dfe01c2682c2e90dc5340e1ed84269a0312bc21b4cff8096026a67ec2e9057312dc06642b585721b6c15a4c7b858631ec1474cfb811e33e63858cf78dfe334a67ac3e1082933ce6608cd299e318ec15d475b810208943ad4cef98b2334a676c3e707ca1aca674c1df0f6d33866698c5918c5331e18c832e98eb03540208c74998b03d426b4cbf8982123a613c061184d1d6e161875a98eb01f463a471780fa1c5a627c061189d1e0e0308782997b020c65f4cb9858a32e2377c0630ddd319e0ea8c66996703746634c9f893a327a650c2c7194132c60418cb0995712ac2bd4c7985a2331260fc4a318f11f1e0ea8ce88f8b01ac67047c383aa32ca3e0c49b19791efe22d8c1e80eb017403a407180ba01c212cc06104b1024e03e8092851f0204147418180fe) (ReplayFast.packedGroup 6 0x112459b882910a22a8c58c844b08922e443e68ba2972301a45c84b19954601ac0338b19165f2cbc22f8b32973b2e7422f8b9e963320a47648ea91632146c774c35b10ad2c660358b1916213b567618bd88f9b129c02d81e30a4a1f3466ac0db058a1edc63786fb19a93b3e37d8cd29d933b3c551c06b00ca3b247548b1915452c76223845315052c660ae8596954701ac0328b1890a301ac032885115462c665128a29088e28b2551c8511546112c2248b1c954701ac588845f1629296e0358a5b15462c4422d8b0e954711242228b1894b701ac0328ed5144921464148a2b00d6214476680c5016605742cb84d690a30314059806b00ce0194774815d0b2e13743448851152228d4524851b0b022132428c06900d617f403380651dd628e452d8aa30a4a2142775c0650a2e111c426858114993ba603580651d9329bc53a844714f1380e0358ee91c0611242228bb89c072ec422d8bae97d301ac0328ef51dd52f665ec8bd108be2f4a5ecc45517d128065de8a0108aa27c25dec43f089611245ed4bb380d6019c0328a491522380c51a851b109928ae035806514561efc5d98eed151d2ece2238449153928ae5158ef31dd928ae035806518562a82414ca2b10522ecc777843f08922ef453b8bd8977b28ac764882917663bbc2248bbd0b2d3bde1138c4e977b05745de4ef588923bce225844517dd3bbe4148eef17651be616586f89d8703140598ec309b1211e29688469de30a1c5fd4eef80d62f9c22f8bea9ddb01ac58f4eeb98562a8403580651856110454e4ee980d601945378a75088229ca5d9c82917653b9e54a843b15153b9605980191c223b8e31f86de9dc32a44543843d15413b7e01280190d721adc20a4bb380d6019454f8a93088e2a9253bc025003220fe2848410905328ac0328bb302ca29da40cc81910520ffc41f4bb3976610fc22b806b17d52ece5d98a2a9dbb11745e94bb380d63b740b28bb29dbb112c76e850717b93b765ee80250032104276dca79087a29b25f4c45717d13b267648ed99d4621ca58fcb1f08b611745f44b1f97c6117c5f24b1388ba2c52515ca2b00d62c4a515ca2b08962c7a76aca290882289a515c06514553b267518ec91da93b5e21e8a849dab3ab42c34ed38b5e173a300c351027917f630086a70bf93b4601b8c6495ff2bfc2258b029d9f01ac766cecd08be11245da4ecd9762112c5df4ecb9d96115c21f8bb49d972e9c2258bac9a4b003c2154b3d834e3492569cad3167a069456c4ad3834e06845694ec98a5e215a763c2231d393b1675185409d87009400c863d082538260ed8e08947f139427e4a1787320d8a50aca15142e069451f4a15834e068450a4d25812234940924ec18c6e120275fc7cd18dd3af6035806514de110c53c4ebb80d6019451684431449359e00a80071acd3ae6035806700ca28f42218a349d6f01ac0328a4d0886292275ac3191c9d3a9e1c38ea69d6718f42e64eb1871621826bbcd7701213abe3208c209d5b01ac0328ead17d611745494ead888a110c5524d698c821b7a40ec3db1ad1206e40e852b0a62206a40ec81d0a5a2132551c06b00ca2a8c2f18a909d5732a417947498e92101a0a2c25f0e5a0512754c0c50166135a753c561031a0722752c5610dbd369e32082531b4e0cea751c6c506b630ea750c06b00d216bc2ff4e9f8d7e371a65ac7010f0a111465a462b8c5218ac2fc4e9d858a313a377c6ef04b53a6e35686b104653a661c2837a9d2f0f6c21d84249d2b088c749c2d304b53a462648d079a0e1e62747c021004a00ac0188bfd0a1d3a3625b84369d170f8c23f4e898a8a060a1d2c1e505aa0e92743c1db02020512742c05f03c61c62741c3f10d653a06165825e9cff043c0a34e7d8d6639ee25a862507e2120273cc2051ce139de36283149ceb1004739c5a30b8939c62b285989cdf07ac6f14e6d8b5e1732735c6051cd316842e24dab8b9e173402c8daa9ccf16c414a862e9ccb19142d3861699cf00746734e638a76368a69ac08b011234d2730ca5116ee10fc5bc4e5f96e22dec3098b849cbb0214044864104a60af272dc08501120c0c12382b49cb3091c1a04e578d921b9a62bcc5700e1395632f8e538d921b8a728c3571b95393e36085a70d39310e1ca86c9188539361c4833a9c97045c27f4e49898219fa723c08b010e15842ab4e458d8a30ea721c4c30b0d390610d83d69c7f086c1e84e3d880a171271dc40509f938e631e86de9c6f11b45fb4d3f8c861ba257dc6371a7d2be657d8af903462ad2717c55d1c5d38d612582b49c670e2c042808906163882234c31906611196232846918bd38c62d185c69c5f022c04385569c5b11b430b4e2b8116021c2af8e249c53045c1984e2788da1872712c4ed0ab1388e18182b49c4318fc15d4e1f87ea17126bac4a11ae934fe04580891a7d387613a83d69c37021404385650422072a70cc3970779385e1c58dc29c2b323462c813e845f08bc11886b29c27020416187189c230e4c04d4ccd89420f7c2158ccd08e9383e07b84da9c1b018411186ec9c1712941ef85e3085538260808c6e9c0f020c25187b69c0b0b440f287149c0716042c28a9a9c0304cc1a04dff8afe15e26fec1ef06ee06526fdc0f31bf307ac0664df7896e10d26fac1eb05b60f2c1da482d8b46172240fcde3019a021c1bf4819903e))) (q (q (ReplayFast.packedGroup 6 0x115c5f249c9804a00643208412907301ac76a8b1e8b2301ac08b80c50166009400c816b163e2f6426b84110826164428686ad105309cc2e743f788ae27c21b8c2b30a1201ac1b88b5710522d541fb8b6300d6272406280b308be11745b08b5f10ae135a1fbc06b00ce2c8407e806916a200e402d802500322b6403e80d1145620e4385809104e62d3465282230dfa1bc438f83f7024a2d6c524c4f7082120e60358ad901a220e2515c06b15b203440338b2100d22d4401c819f15a628ac5ac81e118ed28ae01180c1032a0d740358dfd16a601a40358b51044e0b2c0688cf3051920a628482b306e201ac0338b2101fa01a45a881c70df61c9c6ae87030eda0b1406d83bd05e112f627b812486e30dc43e782b308ba12f428480d900722924035806716650dc625e8371056614240358baf00ce01ac59681d501fa036401c8a2b19a6289c37e857d0e3e049427b8828897b0dc4159850901b20304035806900ce008c0cf81a7034212f45c48b2d15e22d2c0ea819506ba295415682a516da2e5465282230596330252ac023018206541ae806700d62cb40348b89173629540e38c5b0df62f246418dfd1bb62e5225ec509033e0acc22e81a700d612f45794a5580d6008c16282d105962e5c6fe8b929493075451340c3818603041b783b4936f142408b806700ca05ba1b8c37103aa019c03581d916610dc606280b306e2135a41cc03919ed0dc6159850901b200e441c837090af163c53b483999ee1d0a1b8c57d0566142406c80c100d601a4033802303fe067c0d3883915c22b4c564819510ae0dbc1b88ae919a22b8a42bc0c1033e008c0358509056620e456981970aba069c42b8ec315da115c579485780d626dc36f4839833e12f60598d44856701ac032850900ce26ac5378a3501fa215c1598a91107229240ea81410e561d0c25e8a55151e163c53380d314c5299e2c7857d00ca01ac0338a3503aa26ac0ff81a714c729dc50d4a558afa01940358067146a075407e81410e561d0c059801901c207fc0cf81a70136286a25ec06500d6019c51a850914de215c41c8a4903aa03f40a0872b0e863aa454780e10f9e07fc0cf81a7097a286a3e7c5831d5912f6070806500d6019c51a81d501fa0504397876d183601a452a805b15fe298c55182a5098a12f453387cf058a02ba57fc0e100ca01ac0338a3503aa03f40a0872b0e861ca4634806914aa030401180810596089c637828d09760d740ff81950342290a551c06900d6019452a82a514ce0b1406f82f290ff069c43f4a4f8102089c378487f81a6024241cc06b00ca0acc0b58a9085670194035802500320acc27b84fb08222a0a159c06500d6019c29481170182008c41c887f14360acc5218197036a05c2159c06500d6045c41c887f143602cc00c809b00ca01ac0338a3501fa076c0a087290e3e21fc50d8529022e067c0928045149e05c4159806500d626ac6a9487f80ca01ac0338a3501fa21fc52181db1a1e2a8a43fc03f00ca01ac0338a3501fa03040118197033e049438e87210e4e1c2c0a0809f011d20e62948da31071215e032806b10fe2a3c42b87bf15212a8e01f81a50249288e39087369113009400c85630821215e42b853b10fe222244bc1a71a592226012801908221f3243fc8570afa01940358067146a26ac2848117018a009400c8a2314920754551858f0a7614fc43f84111dca2a0c50d804714b620640d380d30b9a07fc2d8874109021c24546848b012121fe0358065152a225c3038609111221fc3648ea09547288c032806702e1289601f80d31679288e032806b00ce28d42c98a930a362a4242bcea910ad21ce356851090af01940358a6f06b601940358a8f14de215c548816b14923ab42c1887290af14bc76c47cd80d6019442b87cd1505215e5198a8b08722a723e6ca8f089e2a52284c8570f9a01ac03285091db629ba284c8570a1201ac0328a2302ca289253bc0c501663b9426c4a5b818a02cc26c863d103128ce2218ed694471f3442b8a230a1128a60338065146610f451e4a239452019421e8165144528a603281651459289e6918cd290af296c22b8a271452215c0358b1494531f345144a758b263aa2536cedd179d296e03587cd144e2e9c2848165160928a60358eca944f1f340358ecb0a121f3421f844b02ca2c323e6c509018a02cc01280190f9a10442838a27088a112c5148b1a944f019401280190822141c06280b31d76289c514c53b09ad2886033806503b2078c51745798f0a1e8c2bc485182d6073a3e6c06b00ca21443e68b0f162628923e6c7cd10af059428448518a12211e7548025003220fe29d841090530d6c2a047cd804a006420880650a1201ac2838aff1441180639887b10af1142606280b3004a00643e685090c0220a441f84110ac6135a41fc06b00ca20fc5378455174d20fe224843b14d920a630087cd00d601945808a75176229dc21f8ba88c031f340128023003220fc2b285630822211c3008828908f008c00c8851027a0d54423885690a301ac0328851144a11545824851889210ec511483f9d521422414c06b00ca28a4588843f1615206e0fc858c8a131f34414806b004a00647018a5b10a205745f48bb30a122f8c228883f17a1142603580671036115422d8bcf165a142428d883890a305742cd47cd9456019c5518b190896) (ReplayFast.packedGroup 6 0x32c252cc1e5195529560318c1e904315844104a158abe28523a6c4990e9921fe01f887e949718ec7334a478c063712522c2e71bcd28ee0758e1094730e0461849b7864226da51bc639199528be1c78e5c8c3718ec30d4a298bc61bba513c6970a9520860c685568c37186c4104a21831a21f62aa86b106fd208643e8820943f01fc0408d9c911f169c30e487d8c8218fc6cb887c905f04c428848218c7e223a30dc63b0c3620844174a1d8d560de2509c21b0b2d2086041807d1426208250cc2151ce128560c687c68c37020c040861b1cca190c72981ac905f1904417863b1b2e20ca509c4c109211b3636386cc93930eac37249b787060de244bc5b10c72173a437cc5900e121a601c806e90af34c40bc484d896a0b8c31486728ddf359c3774847844e3a0202ac055027920fe202882c9057158c28648198c12181c4c747e1888a28aa3ecc7d918551f76150837e8f7f1f6454e87bf15411f6677a8b1e8f9f259420289508f97180c30489408a1300dc28447c981ca33fa3e3c4ed0aa91d361ee848708e114260688cfa883f012422785c3081110761c78da686ab0d5461d43438aca0e4c77142b3845209920e3c29b056d05d618c869c818b178c749401980ce0acc00c80c502ea11242258b3682eb019c0328a39088e28f2062c17500ce019400c82b3018a02cc0e3834309ae28da1a1c0191d71071e033844508963aa459a417580320acc2848175038e112c2c98067068610740ec8b38883b019c59143438896164c0338b23089610fc033841d1656019c1a18aca883b036401c857d034e289a0e3c17500ce019400c82b3133e071c25e87c71426019c032801902ea164c51d8a21145e15f4284803f01a6069c69541c79d8628a20bac06700ca00640ba8eb9146d05d6159801900ce11142258b34818700fc44b405b8ea2096a00cc05b004a00643f0883f056614240ba87e1038e016c061841d02d63adc159850902ea1f840e3805b018610743e78ed8883b211c0b580fd00d2019454b8a59149612841ef81d5083a050439887890856177c54e441d80ca149454d40c380b6071c3f0817502d6142407e82b3018a01a403280250032211c20884810a76030c52c8a4b03aa107453482c501be2a6c25385251d7d107600c805b004a104c06284810b6218e4414817481870acc061882b0a4a3ab2061c06b00d212fc260884d10de108c43486590bf9016e0e387e102ea142415980c50166107c3a684d702d61f2420e805b01fa14ec3e5881901861adc52d84bc818702cc00c8e1101851f2e0ea806900ca294c5328a89058a037c29284a718dd12f62c786de80b703f4032805b0fba10f43e580ad0156028c25e8857136e1f6452649b780ca29aa42bc06515011f6606280b307721f623eec0fd018a02cc034806500b6294c5238a6514fa0b140ea80df077212f43ecc2010f9b15f426b47cb80ca10f4526843d00ca29ac21e806900ca297c06f81d501fa019402d82c518d60d1454043c383aa037c63740c38786030c08b8065142a07143ee83fd0fb11f263e680c50166019426b87c90a76215c3e583fd13511f3603e8065143210f450f47c781660064708474d838e1f32391c28d0ec6384a25ec7430e7e1cac3db84210281107e0e387cd060e031405984d8883b0194523843d1499071e0e387e1108e1074159844b087e1f840ba816b16b910760e382b3089610fc28487e1018a02cc26b80d9007203f401280190afa14ec20f841103aa03f420e872b0e8607fc0d38aee883f03641a18cef083b16445ee43439dbe1d320e3c2b30a1200e43f0817502d6107c06c8343038e334c222843f00d22e1c01c80fd0dfa1c7c25e41c7838e112c222843f007203f45eb8b6f04461c8a0e3c05b038e111422582731741071e0ea80d901fa071c16286fb0dfe1c9c63087c3084610846bf4343888a112c20e8af7089611140348b8f046a036401c8342883b03642258445007203f4034805b0f8e2e3c20e8b6e8f8f03642228add194a1bec393859115e90d0e66981a7007203f402d86fb0dfa1c9c38f87c702460d0c197441d80fa107220fc44508962d9220ec223083e329420e8ddc883f088c03e80d1194a1bec3938c611c1a050420f80a904b51f8615987e102ea26dc159844b08922fc24dbc5251dd11f8615987e10a3a3ba40ba4889877a20e61ca86e68fc3142408b806700ca05c41598be90566142406280b309ae03f406080b300ca008c00c857d153e078c25385250b221cc410887b10fc215cc2a18197148a069404d8a1c82eb019441c81751d7a29ca0bac509022e0314059806700ca135c4db859302e91d3676180c50166006426b8e1111121b7a391c0250032104c25e85bf0e461d3411e48398566112c22280c5016601ac7668bbb139226da2c8c1e306e314940a042b390720acc035859106e203140598bb508ba2ebc4e4c59309ad20e6159806b1d9a16461b882b30a1201ac2c889c9173a272441c850914aa0aca25ec0b3004a006404d8411033e12f252aca5501b6045c035806900b62c7c53a8a7708be2e345f082c5038e1bec5318bea94ef036c035806900b62e2c5ef82c5038e1bec5318be694eb009400c8a6d9812299e6d1841094c7078c7034a5580d6019c59749c982d60dc241cc371056601ac0b58bd88b231644035883914ea2724515ca6d08a2)) (q (ReplayFast.packedGroup 6 0x168c30c42b980d60ae2712c567031a389277fc57f091d3bf618c8efb89ce330a1a9c3531c893be62028e729deb032426b434f869e3912779c71f0f012e8e5d18a3e9ddf11b47324d9f82d6367a776c31719813bae1fe8c369dd30fd451f4ee5844a1bcc3af828c9dc718f47694edf8c7a175276ec4e518053b6e00f803108213b66026827e9daf11b42474ed59186233429888c696173b5c5858ed49daf257c49c852d12e53b564ac852f12553b3629e8e769d033a044654ecb89063b2625a8c249d87169c32286189d7f11b43de4ebd864e0ca40194ebb810e02140e6496192c23ada75cc2e30dc931560928c5503fd3ade1d586e69c731adc71c4e9387c61202714c5671d251a6e270869b1c510c56354850506293ab62ff85fb1d5312dc2174e299c521442749c53d1d253a8632186829acf16bc2e84cd18986206a589c3811626359a012c02519a13a4e09885129d2314f46df4e89822e14f46d14e838c7e202a740ce37119139f613785fc97cf2fdc4ba482f8ace20ba2e4c6af06f10cce1998be70b9139b61fa85109cd7144408b84689ccf16d412285ce9cbb157c276850b1b460f8c02b84129c2712d43744be787ea045c28840258c7e00942af8be69c2314a42864e0d8c7a2d5a702c6051c61380e27389589bff0ffc2e24dfb8dba15940cb837e9bdf13946d3c4e312d933466688482804b18fc0128da699a318fc6684de78a5213f26eec2111ce1376e25684829b8b100427e4da799a2120a20ac059082935fe1fe8531147d2d2e20285008c2f2d2c30b4d738d561abc2fc40258c7e00926b8c5251585359e1d58a1c832306441d985551ab71aa43734d45919e18144684d1f872a30fa677c5510d650fc61c3818d07e12e6e5cd83329943181473a4c258d8a1b8a51cc46911b9288664a86e290f315841c38a208fb30fbc74143f18aaa1a8c36f43bf896a03320d8c6a90aa90146028809a804b0e140458ca107e235140d883bf0fb212040128813019a309415d43bf816a032424080210136312a0d8c1b1070a32841f88d45143a28e41d98879118e22a448583bf12bd153618c8cc0877f0e140fc83bf07820c5c175854d065d22ce18382b6836332840d888b311a52e1e17582b683630e141f88ca11a8a28741d9887903620e5472a84631a46226c45a88a7116e22742d1840518a21714360831919dd21e6045855d170e120401280cd1026134c43c82ba83630fc41c28a3908c6348c1c28d1f023e06c46a9c46911cd352625685949a8b02dc06582fb09020aec696c021013534ae612809a9a470c1c64c43bf83f20e14611837902f60e546c483bf011a0bac15d4cf7880a33ce08f8af683630e140d8891319e624220d8c38503f2347c08f8b1b036205ec046837d05760e5467b4d1f919e2314679c405092633cc4164d0f860e33fe15b82bb0d2a092467dc0eb013533de17583be99e708d404682bc8a9b08d415b43f187e21532677c5dd068d0fc6183869109020fc46d54cd1895a12d43464ccb872a0eea660c235065d1a4625684b50d212f6627a81930aa92bb62318d8494730eac57686e70a9e25863558a3891d312b4240488f89721a522a6c28719420e14231854d17b2223c6c289671b0a22ce45c8b5311dd223e72a8bd9132222cc44789609167223c4598b5311d1153635a86c5161e2d9437183730a9a39f257bcaf70a0132de0fc8cb5897e1632658c4e31c7532ae1f484b3090132861c28561031a155443e84f507de0a5c2408c17193f026409681cc9933092c15b4a1d943a1b9a64ac64318a1312e18382ba90c701fc03e87e49087218c6c18842986318244a14c2b8a7a1432442c5291109307e29d859697e3356c2cb4be9803220925f3c6b910152f8608b8c9097bf2fdc4bb4bd991a636144674bc9840603325dec17f1b392ece08f8c90976312d41718bb0944f289c30e4b5787e22e52118c23116ad2ec614f803109092ea6296897897470fd42e64ba183da042c0cb4b9d87ea39b25cdc69b09fd2e5e07a84dc972b0f8c2e64b1387562c4a5c9c5a102e92e462d086030b892e3e2728500971b0c0c5954b8b8b422e2618c8c988fb31b146a847bf8fb21efa5c3cb611aa12dbe0fc858896db038c65b4b658d6a1b7a5b0c69f0dbd215e42b81768a4f14bc29345e78846179a5afc5a70d7e1a725adc401186d2d6608f8dc896af08ac2e74b558a6214ac4974b53823e11a25a8c11f09fd2d3612a85d296971a6419846978d2e13f259ec8bb023e25a259cc1e701992cde08f8330966b190c3474b33823e0cd2598c24b0ba92cbe200882c965b092c2e74b2b84960afa590c6091ce92c7e0fc84c50b192c6e0fc81aa92af14bc4ab4b19845a0b7c14f4b138dd21b9c364884c96230c0c1c58c8e961f1b143734b0d83f22462585c5310a5624c2281c11f0a052c161cb8c8a9603079c10f4aff860e1a5257bc69b06612bd629888c295e30c7c2718e4e95db1b7c34f86e695d303747484ae381a634aa570c1dd1895030e06980c295bb037465a4ad987fe39aa569c0611c092b2e06c81fe959312746ff4aa381ba37ba54fc1e31ae52a6e1688c948fc312e43f041c78c76071a54bc0410125293e0308a4e9467112c5194a89977a2f6253bc1df1d1129d606b8d1e94d70b6c6fd4a69807e35c2532c0d71a91298e0708c9e94bf037c6504a5b8942) (ReplayFast.packedGroup 6 0x280a822c44514051a6634c832ea0871dfc3cf504180ea336666c8fbea07f03ac81ec4ad09b140ee10a8596a07327ec02c9022a06f11544fd5035858a096a819c6b90d6e103a818c44913e3103c4f844db8afa136a6bbc0d71f7e12246bb4add81ba2b72817c48915d140b649588c32057047c45250298412165a813c8b1023e257a80cc4d32031409635a86b91615408e35b86b919e9408635b86b50d72258c4b4860312c9407e11a8c86a03b22dc30188baa0371ad435c86bb1192256408f901b11550bfe17f86630d1d406e35a85290daa1ae458582110b2d406610c859ca02f16dc3174ba597062ca41a28ba4a02b0eac5874b87872e2fec1dd8287170d404e3218f00a023025c15f4d578d720e4c6ab500f8cca16dc36485faa01b0eac1e7500b852e308a804c6650bf1344e00f8d12a00f092c802c6410b9d179e30385e6946b017402f8063146932a66548ca4a0071ae42af86de9ff714ec2894c5581fa075462a4f8b8aba15940cb4cef99de0dfa7b4c6411f152cee2db8f6895a33fec59d8ad08b4b005400487510e121bdc54b823d0b4a0fe42e24109820a04242aa50018ace14427ffc6591ad93ff636b86d503913fee0d38ad0959b069c0d08acc84bb0b4412e4ff98bbe3f72514c4a914513fde06880709feb0b8c14f4ff3895e10d27f8cf7f0dcd2b5e2ca80f50b2d2b4656b81a115a12cee0d28b3a8ed71d143b54fef820205027f6c10103012a4e5498545151932a665482f09fd703dc26c4fe987be12842134fe7816a032426c4c1f8ac6307a7f2c4ad1d253f8e2b18fe29fc300747f04fe38a761672567c08100fe2b3a3aec2250eb9016e165805a8eb72acc556875b15613f8601784129fbf00c4017832b19d91df63be870e9fbb36042138fdb801e00546274fb78c723eda527c4ab0cad016e527805a9b230e2c6c84fd98aba15526a4cd490aa53aae06d8eab00e13f5e24c84ca9b1718dc6c54fd59e9a00cc094833c8f531ab42aa45738ae6060439a87a89fa70a1c68c4c8f8622323a1acc6cd06b23f465fc827c9f9f0e2c18583d29f9b01647ae4fcb8a8a2d027e4c5e30bba2ed2638c1e7010e03d46384fc783ce065200bc3dd0092005a623c05d188d3f1601c80ff034203640c08f7900e13f0e0f1851b1eb53a5e2538e969f83022416f80cc9f7f12841ef84249f7b03fc0e981809f7716040ec8aca878b0f1436f4d0d83c634327dcc0eb095a026c010847e9f6f16c43174fb58cb61a3a7d9c4c30b153ec632d862e8f8f157c3e34faf8c7e30821ccc39907753eb62db87f49f571aa44434fa9831a0e1c1bd4fa788c618b21b3c56706cd3e9631484809f4705fc2a44fa1887e2f5a26fc56709bd3e7e1ab81769f3b2de42928b809f37196c51b4f998c7e362a6d2c3851b4921ce32088730ba53e5e3fa829b0b911fd631d87f4971b0e2c5c64f698c6e3da27a2c3911e893cc62b08f30976318a45d84f958c822cc20e3c385038d2a5e06a8a9694d3034c5344f3d8ac23cf27c9c6411ccd3d861c18f609b67157c6d9446581061192635c05f18d5309e1448c269acb07547ad4add88a200f403847c395ba111460d87c3002600146b24e0980fe38227c8c659090133761848cdc9f1f15742cc4f8d8d8a1b8c1748b0e9f17092c7694dbd871e36f26e5cdcb06b623ba7c4cd630dd1372e6e588ee9f0f0e3c36f4f8580ae10427c1c6e505c63ae41be8111032d087610e8f7e9f0314ec41542138cc2084a7bfc3af075a0332509c53b14250be615f82bd05f20a7a770ca891dc13df61cb83ba9ef71aa435581148b6717542e785b308213de639a86fc9eef17cc3594f7582ca058c1414f7389da13c46224f7183d607127b7c2bd057e0bec14f4f6d8422307a7b5c3871e8d3da632c862e9ecf021c044837e9ecb18f42e74f5d81163d7279ec18b1e793bd605a8ef49ec701642e64a75808629d27b0c32106793d7e0f78c449ebb0f8c01946918d2211fa7adc0fd02813d66170829e87df0fbc23f4f578a4a3822701c4f50ac23d042aa84810316305a6d3ce031b4e256a7aac1870aa93d2e34a8f4b0d1d3d4e01c80709ea3043c3594f4f888611745374f4d86460c940194f4b8962135a7a4ca3d0a4a2a5266ac06119a908c6118829e9e8f159436f41cd839e07341018c449e8b04bc1a04f438422166a083c10702121aca428c56710a214325e4c20d17913d062b085529e7f16c431d8b2c95c3089c5704f3b897e3cea79ec4f50aa90ea61c9829b075206342b0887c9e770ff42988bd49e73320c39f4b95812e0aea1d4c29b0b6218ec319862f096a2e5423f43a7874e0ea279bc63b0aca308279ac393012e0c2415d4f3389e61202798c18d0ab120b611a882c9e5f08442ce4f2d87c210ca795c4d109a6207a794c8d50c12230a793c605132d3c96786833a9e4703640384f1d880a3c722f3c6450bcd3c861c383b3030a0dea78fc3b10cc61b9278ec401123d3c6e2b287d10dc53c662d181749e2f14fc73b4e0389ca380a75cc3b11d720de278ac5670a193c4e2d3861891a73a8c4694f118d62221a787ce290a913c36120824d00653c2e04684929e131e2c38346eb8c861baa391c2c30e452bd657a84e309fa3c1e20288c49e0b02bc3d1857299870c646614e2982f60722615c52b19610c562b38e29062a30aa781c4c30b1930ae0988c2a9e03)))) (q (q (q (ReplayFast.packedGroup 6 0x2afc06780b50076175c04089b521422aec5518e21059e2b1c2f685f31ea2428e6b88aa69ea3051c0868f509c43017463387b71c422a9a850c0f7157e02e401d8ac508ba41e42eb82350df61c0c63087ad21422abc2fa8ac7158a117433b860b1a2e2902850c2250596096a84fcabd1b5e2aea84ec52520fd420e0f181d9154e2aac0a790831421426e3bf8c0117f22aec2eb84292133112c5624c0f893a303a6a0cd411569425e55a8269155934d6308829e828701943a8875518d21bdc60d814302820d1400281011bc22ad455b827703de378c5568d351561425682f8aac8f0f1e143c38c1b18a60504008825aa127019407780cc83af075c16387b6a1230204166871482a3054455a4ccf858a0b2c5598ccf1561423e1f68c069bb30fa46034ced99da3762846c1d502ae2a9a845c44315894226553908782ae2b02842c5df1589420e6668ab301c600ec03886fb0efe3d5456384b515862af47df85250a2e2a9c0a98ac0a10303b46f88a11199a00ec83c507f828e2a9a83ec4a7158541ee0088258a0f30374038507782ce2ad283acab320e709e455a507181c619f4267506f8c1e2b12666c445088228440b48ac089070b8c25a8629109a120424180310a9e3a0c14f478f8bb60f7c3098a5b199a1e3c292851718fa2a9c5608dd50896055c5084ef781023bda836cab11ba22aa2835c5e3095231f43a98427002b005406250699582419e0b68ab4a0cb3f9455c465181762b12327c5dd0df21d643ba864f0c26194455e464f8cf21774162864ea0c719e4830800d185141861628061189119460e880ab20b612e43288df1155607645614651896601ac33c85dd058a378c55886f90eb21dd432886111955417e13b8ab4a0b719e42ee80ab03a20b1455f860f157601ac25983e920ba2adc82d8de315621be43ac87750ca21844240505d83ca2b0a82dcabf0c1e2aec259806b05d619e4162825720b62aa40e981db15562a9c07681510505416e2ee80ab1586078c0ec8aa71556042c82d8dfd15621be43ac87750ca9416e05b80bb1791315e001800d18ad416624c9009982a2af2715c0771421316e62d8aa68f7338ac55a460f8cf60b242ed849b0c1e1ee432a460f8cf6176c22187b30c1d3d5655982c901c611145148aaf1eaa3f5e1348ab49eab2acc56285db088a19ec0718aad007601c438187ad0c1d38d655a815502b228442248ac09c5738840a88aaa9c43074c6e98aa89b43031455d4d3782aa2ad269ac2250476322c1464d078726025c0e74c3f9aa203325c6cb8d150e11145ea4b8d887210fc54c4af995a22be25b5c2b3050907f606c81fc951b0e145464b699216228408f88c0962f15847aa4b099be62c2257dcafb162e122c55f4afb891a121c55e4a0581ba341c5024aeb8936161422084ce95cf283c50185e313b52b6e35b86b907c6105a502c4871fad277606e845b1a0e133a4ebc9d70bba177c50249d793ba176c4eb44cb9926132a329c2cf0ca52a4e0098424951b308c0f7837894e304440ca4a6f888a10e45454a619b56103a52ec5a71c5928be1888284943704ec1c885671d75205e3208b8c900702140448d36851713945a540bb851602ea32fc63f07070c1c347428b817e00ac21740bb94360d4405e8a1b017600a4132865f00da091c14040bb94360d4c50d80bb0bfa35cc0428089048e29bc6de40bb8cbe286c4018383101e175c19680bd0176022c04280890c86396c1c78247145e205c1da82b5057a220c1cb83070c76226444a860914c229741458f0094c3220c045808515d62b6c82e85c315cd297606880371fee1bf437b823b16d235d45b54a57846a0ad250dca571d46286c3fd8803010a022452e854d0569297640b82eb199629c252bcea31436205c401880f072e30fc3fd80850112407c15a4a53810a02247104a1b9c660d5c5888ea31c2e0f2c44c8a1b1526220a515c44b145528c625e86948cbf197c7b4865f0c8228c482780bf017a02ec0428089010e2e3480383070d5e1a9c3398c23076a1b92518c65f143702140448e348cbf286c5298883010a0224518888d104e182444c865f0bfa09bc13582b494a739dc0b68e4494832ab42e18ab8946318144134a1b94c2286c51885df1d462232518c027017602f401482651482051c5184a41817a00a41328a5d010e29040ed808b14ae0f7c250802b003614942a2857b0f5631f4212843d0826294a53dc1a303fd29c60448087070a0df2530ca43151a391444a808b011229845388afb0c2629ea57dca8d1c8a2bec44143838112021c1c18da0951b0d6c5464cd794aa335c53b4a8d91062a3457dc65f11322a4e3048826951b021404485fd04d229be13682b494871b242db90089437022c0438a8d1486286c751888315f61b6469a88951526219c7158a6f10952bee0438a4301164162537c83720ba416a50dca6f1d46021450d808b151a220c301889915f6225482e8a83091620da82ec02b003620dc20b846d1c56219a82dc405150541662ab8a9310cd29be446835b14dd415e36d8afea0ab00c4017832aa0a7091c7a250518b6200bc14d83290fea349c61184b5032611fa827c0890116349a5a6c641081a2d32826c29b070a071c825c2bd01d2026a18ec31d02320cc2822c9b3208a2822783cf07118d40e622284512071412610d8540a08f1b4c34a5039a072) (ReplayFast.packedGroup 6 0x175c2fa87c1157531661338aac9893127c16a8714883f0b1483b8aab01be12dc0ea80611892175c21b8daf07b20f8455e8ac31572381c6f98777083e2b12624c2c501be088c12d8c5315861274742808320112b265578223157603143aa875918361e245648ac30a2e14948444ac98952178c215842900262b0c2c88aa702ae2b042238ac490df0b74644425d8c86106c2fe40098eb231843c486fb084e002403a4145810231220a1c155154d030669b8aa680172b0c0a18abf0016284483b8aab0b06127449680c1155e01840e88145154e07c40f68ab715520b4403f80af0e8a21ba0a2c143157e12740a28abb01922b240f78ab71ab20972564c00b142203045578ac9058a41d2564caa902862afc24e800b142224b4704851b20d1002e0058143157e051455d80c908a23b3a005c143157e002c24c8abd028a01ce60a8aba8017050c55f81d100e62adc0f881ef154e3784561800b1582146c0a087310f622b22005c00b20ce2842039c143157e24b40058a1100e6316455580c1155e01840e882d1015e1d14561858310df08041dc907484bb03045578143157e24b403981d105a2338a039c145157603240418abd07d210ba005c143157e24b40608aaf00e601fc001800b155207b40f78aa7156e21bc6ae407398b22aac0a18abf125a09740608aaf03a201cc56182d1058a160c03b87010e8a0eec1004c5982862afc496825d01822abc0e8907703ce07ac5088aa9156e01fc1688072925b0374070906e8f8741dc555425d8bae051455d80c9086905160a18abf028a2a9c0f48aab01c2126c0f68aa900fe07440608aaf00c207c455b82d11586160c12e8a11088a02bc3d180c90aee150c2a28abd188e3a2c01e8ab884bb0514553815704b91cbe21c8d3284bb050c55f8145154e07a45558ac30b062b042cd84410a2e24b20a2cd7102862afc12e8aab01c2126c0608aaf00c207440a28ab703de2aa403f8c590e5e1c5463e908b08511cbe0608aaf058a2acc0a18abf04ba2aac24d80e10f861cba62cc0c1210a2aba0a2c143157e0974555849b01c2030455782d1210a051212ec143157e126c0608aaf20ee079c0f58a1115522b0c55b80dd0a4a31e20a1c14315660974397d0731421050e7f3867501822abc12e8a11158a417c556822305d609f483b8aab01be0b1403081d1019202d40b6815515822a9c397876914be2adc0f78aa9158601fc28d8715028641f4251825b15762a6e55e85d71b5d1cbe0608aaf058a03243a9825b0bae177c1b8c4351575097656280c1155e0dc406c8aab03d2079c0f58aa715522adc1a28c6315361cbc60d800718a61c0485585d704b9137634484dc86e33e440608aaf03a23a7455d85df08963f741688ab706e2316403b4e9d982a2af404180c1155e2b0c7c881d101923a7456390a9191a3b3a854c08301822abc03081d1019202d437d87010dfe1c9c3998e070e8a2b4c16582c5156e2acc0f581f103de42a43448aab154e2aa426e8de10a8a15f40c18bfb040108be117829e9f23032405a90a5158e2b0c25384a315762af41f48daf1f22136269dc29f090a0d7469d50a38db21a52060ce6f0182428606f80db20df2aac83b8a1081832ad413880c1156e0b1c50890af0e061db456186ff00ba428c399872721422aac85882f08183428c39381d103e207bc1b88aa71bc22aec0608141158e41bc52250b183a207a40f381eb18c62a9c5548de1156e0e741cb814100fe060c2b8871486e307440f881ef154e37841b88ac2a1471bec85790a29d0f0b2474350af958a39bc06480db1ade01dc55c844b215b345c55d50ab99a601d406e845708962afc55c84311575318e0f481e718c542a60f881ef18c7318c55345798a2e15e474b50a78f461e12852c4a9094a402455d4ca38a4a10a2060cca303d6030455550a398fe2842651cc7f194601fc55481e721422aaa651ca11156e0b548508aab03ce2aa456184ab214600ec55682671946036c55950a3958612ac16a805f03a2319406d8e6f84da2aca060cc7f158612ac0f78aa900fe07440648a1101b2030473750a184da32a2631cc63155132a65598a11156e0ee416380d91fae32a4556426d84da2ad2743c67905e9328e03f81d11d0e328a737cf5721422aea060c0c9016a030416782d505922ac455b8ab31cde07c4136816ea14301fc651803d1d9f345c55c4e9d80ba0b4c2ee8de3989e193e3db80071d9d097e03580bb019a378c17282db15622abc5598081044e097c06d864f1d39423616984970ca941be84685f520dd42360188e8d20df35c455d4e93889602b405082c107be3a4c2eb8265056600b4556803b00e21bec3bf842521463d460f881469d2702846ba8e878076425a710c4c304020e741dd4c8581e63212239c49907ba11ca67ec26f20de2aca63fc27115692db622b843707c22ae212fc0bb0bbe177455d8cfd158d05160f0805f068a051438a8c7f0ea6004412f4145801600340a24aa384be1cb47434a418cf62db23b7c0810bea2aec0318ac5019e02e405a80b70162290450880f101da424c55f8aab1566126c33e82c318920bcc3b7879d211a2bac5604a41844a08d42fa8abb158a175c06780b90076112c0388d750df61bf455e8c8315461bdc5598dd7047a18447498a40954703dc55f8aa30936127c55d85f5158d2a8e0798aab01ee)) (q (ReplayFast.packedGroup 6 0x2c00a80cd019e17b4557810b15520c4c2f184a903ed09760ee8ac7004e008c0058015019a033c2f68aaf02162aa418984a504ba2aec2f181f785ea2aac0e981f685eb033c83b8df1199a28a4508425d802a34ba0fbce351fb9077601380230016005406680cf03ba2adc2f68aaf00c2042c554807f021e043418980fb005e00b44da86e10d662b0c0ef81f7157a128c7038545015e1c6c3b287390f2629dc1ae825d053e2ac477b85d70ce60ed433a83b706020bd4559425d8c2216dc52c41f78c4a120200ac5ed155e07dc00a8ab1044e125c0858aa900fe0c4c12e8abb096e2b0c56381df0fba313a12ec5f7157e17b455781f7002a2ac4113849700c2042c554807f062603ec12e8ac7096a2b0c55e81df211602bc38a8c4f0e7231f42f085e514ee3efc1b0851e84bb125c0858aa9062609722fbc1f7002a2ac424b80b903ba2adc2f68aaf02162aa41898027095e326c55d8ac704bb2b0c2f181df1ded07de2f68aaf02162aa4087892d0dea2afc56384af095a2aec561855b157a178c2a281f71422036455581531582145c12e896a83ef2b1c83b8aab01be2acc4968abf095e09d45648aac802b1ee424b85ed155e01840858aa900fe0c4c05787190e2a1c6c39c8c5318fa1e4c0fb8ac70bee12cc2568abb157e178c00a8497084e1f042209087142117de0858aa900fe0c4c24b85ed155e018405787390e361e4c0fb80fb005a2af42fb829f06ba29dc56145f7957a125c03f831300c21c6c3c98611146e17dc2a28ac28bef125c017801d08ea0f742098ab883ef125c07d802d096e12d455d8ac3157a151453b83df0f8507762f68aaf00c2042c554807f021a0c4c07d802d072a07740fb86f50ec21ce42fb8497096e12d438d8abb15862af43c9854514ee0f7c1af87a308e917de3b0873903ee1bd40858aa9072a17b4557810f021a00b44da87bb0bae17ac55d8a4f0bee2ac2527c1dd062603ec017822706be3bdc37c818309421d442a18abd18d2121430882908bef19942fb47bb83ee1bd40858aa900fe0c4c0ee85ed155e0184017810d0f761c6c3c987610e720e5407d802d1586293c55e854514ee0d7c55885f70c22296623a83df0f21293e554848100c218443148ae115611eee56184a70f233a3455d4761805e043408781f702162aa40ee807f062617b455780610dea02bc56189b5094e2aec2f58e8c8deb008c013800b019e24b406684b1157d07de0858aa903ba0e542f68aaf021a0c4c07d8023004e00b40058ac70dea033c49680cd157e12bc2568abb15862af42f185450ec2145c56081f70f761e445278a5b0f4718442fb8ab083ef24b455f8ac3095a2af42a280a30e721e8c0c0857703ee054c55547619c16429c52c46f5958e1d840858aa900fe0c4c0ee85ed155e01843c787190f5e2b0c37a87dd8bba2b1237ac313149e184437a478f8952129484f47618d921d8237ac10b155207741ca85ed155e01840868313005a1bd23b0c5d7158e042c55481dd072a17b45578061021e0434189802d136a1acc2db86f58bee2ac4113835f0dea0a443098abd1dee1cf6017849709011bd603f831301f61d8463487390e26060c25484a50a862aec6178abc8bef3a6414f45ed821e043401689b504ca17b455d85ef8bde17dc35945ed936a043c086802d04ca17b456385d702162aa4189873d18fe28443c7836d0de91e3e25480fb005a24b455f84ad157a2b0c56283df0a8a112c213878f0f022ac439a878d14ee1f0e23a835d1a691bd64da85ed18fe284456384a90bae01fc37a473d936a043c086802d04ca17b45638023004e002c066873d142233f40788abe8e7b009c011800b019a033c4da810f021a00b413285ed158e12a42eb810b155201fc189836d0deb426437a436d83be2b0a189c2c106261cf4563802d06da1994132476f957e03c4508844b00ed1cf639e836c86270db41898ac70e7b0b24737431386da0b0401682650cde0db41608023004e00b400580cd0e7a0a7c55882c315660c4c3b7909686270c4c339473d804e0b04011836d005e007401689b51d7a1cf413285ed8bda3dda39ec02f06ba0db416080fb005a043c27a8113154e12145548abd04ca175c2fa8abb19ae2b0a1b6c0a1058203ec017801d0046009c0058aaf05a60b4416282cb158e2adc5598ab10f86424c5088de106ba3af41bb836d15521cf43ee8813155a19cc01d8ac30dc235d427a8485157a32947bc8a769aeb175c05089b50d6617ac55d8ac51aea39ec55e473d95862abc1658ab105a62b1c3148abd0c220b4455b8de106ee2aa41ae80ad01f600bc2a28a770e7a1e4c23a83df1d522aea6f0caaf058a2acc005802705821f0c1688ab70046033418483b48f872abc1698ac7096a2af425b8abb07be2b0c0118ccf157e0b2c55882c515660b4455b80ad0152029c05282c101f600b4335829f05420d741bb8aad1552088c2a28a770e6e1cf437987b1007615dc50885830f85333e1698ac7001612c466746278dc2189c3594d598dc61a9c3164d3783c607645538c0f82a22aaa3bac1d9181d1d662ee82d304b61d643ba908c99c700b4005907f0bae338c1308aae99c731e449682210052002c1698ce30102020c5588abd05ae08ac2598aad2126284412d8c610df63292671c2d3093e24b41108c4e98f3078c5614aa385a614942f18aa298c7) (ReplayFast.packedGroup 6 0x2ec0668cc905ce2acc5638679094a194a088c1d91c0d031607b886e804731dc557401582222aec83e8ac300462abc00a8aa703c6044455d8525062609b45598ab5214209c413480c514222ab401d80710e0a0a4462387890bae3492062c271158a112c508402380462aac17a8ab302222aec0c98ac70bc600545538313156a031406c836c818b078c292811480470bd455981111576064c56385e3018a0054553800b004609ac12e83451a822ada062c1111576005455380fb05ae0b6c5588ab7068a0964686402383262b1c17a8ab302222aec00a8aa701f60d7401182db156e0d141d287731a19008e0888abb03262b1c2f18015154e078c29280c515520c4c011826b125a2afc6388abd0f0e29520c9c2f51566005455381e302222aec292831301f60b7437a8c6f018a2aa4017802d0102020c558819315790db613c8a10860318a47fa42f5a14209ae00a8aa703c6044455d85250626421408a4193896a18a414f8193090904566c08fdb0855031608a80c5158e0054553807f02222aec1898023004e002c16e86f504d6033407b8abf09363d5c561426b818a2b1c00a8aa703b601fc0888abb00be0c4c24b84b509621c6c55e8ac3157e1e2417a4115818a2b1c00a8aa703b601fc0888abb00be0c4c55990a1022a1c6c3c4826b096a12c455e8ac3157e0bd61ef852521161092135cab32142005455381db062601fc02f81150e361ec4561811115760054553852503b600bc2bd85430a8a11fc55e4115822241f455d40c5822a2abc00a8aa703b6044455d83130bc612a406282f515664284135834506da2ada17ac0c502222aec08a8aaf002a2a9c16b82db15622adc113834515462b0a062c1111576045455785e3002a2a9c07d8023004e002c06280cf125a428412e80cd157e2acc1a284ad156e2ad45618abd078e342466b40c582222aec2548115155e005455381db00fe017c189871918a60c0455982f5018a193c5084301802a2a9c08a8aaf156a044455d84a903b60c4c03f805f0e32314c2f182731d2a2ab2135c111157612a400a8aa703b60c4c03f8115155e178c3c1425d82222aec00a8aa701f6008c013800b019e24b40668abf095a2b0c54f8abc822b00b408a825d21422acc12fc2d904c9097608a825f002a2a9c0ed807f02222aec189825d158e2ad41388ac51422176c656425d822a00b412e425f82222aec01684a9158e09761738264822b05ec00a8111022a09ac55f817b04ba0b9412f8015154e076c03f81111576017c1898023004e002c2588ac5019a1dbc37d907d0f6d09ae0bd825d05ca097c2eb8015154e076c03f81111576017c189849b0e361e24562844319462b0a12fc111002a1bd408a425d958a05ec0888abb002a008c013800b022a0b9c12e84970936033455f8df101ee03c46548aaa84bb0054088817b022a0b9c37a85d7002a2a9c0ed807f02222aec1898ab504e232b450841159ef635cc2fc86ad0229044600a8aa700be0c4c4da826b0bae0c0412e8aaf0bea2b1c5628111155201fc0ed825f0e321ebc1368ab30bc319e432a425f84d6097455782630046009c00580cf125a03342578abe8223044408985ee84bb00545538c79004e0054553825f068a2adc189826b0bae0c041b6800b156a097455983c70f8a2afc4968ef715623744554807f189e147e11182a1155909760178ea921420c0412e8ac686db0b6c1708ab31562428477b435f98fe2aba180c02f092e10ba148c31317f22ac40408c4684d700bc219425f9a5e2b0c00a8aa7092e078c2578abf125a03ec18984b3157a020c63542598e5a211a0fbc26d155d043e1a28258802b00bc12f8ac7021e1e4400a825f158e0b9c55782e31562089c18981f7210a096a0fbc01504be2b1c1738aaf00c2042c55482e9156e0b8c558835f044e0b7455990a103ee032c03f831301f600bc3a8875318d21cd438a829103061284308826a821f005412f8ac705ce2abc1718ab1044e0b7455990a105d22adc065810b1552043c0868313136a175c2f58abb149e1d5c12d425f802a097c55982d705b22ac455783010ea20db42eb86f886db0c043a8801504be2acc16c8aaf05ae2ac41138da1002a032c01784368603042c554801504be2acc16d8ab705ae2ac41af82d9155e089c0fb80cb062603ec0178c690e6a0a440c186110c2609ae2a184851579097e1358abb04be2abc00a80cb005e098c21b426b84be2abc1358a1100ba042c554801505ca2adc85081f700fe0c4c25487190eda0c041dc8c0e860342847438ac484d7042c554801504be2abc1728ab705be2ac41af8ab720ee2aac1dc90a10eba09ac55642f5a142178c763909484bf00bc12f849f09522afc6038aba84bf42840fb806102162aa403f83130e2a0054065802f085e2aec71a906a84bb418c56241f782160db455441dd8016097c56240158046009c00585ed155e005406681dd158e097455e81f7155603d46428ab305ea416c56242f5804e008c0058015019a07dc5558df103ba2b1c6428ab30cf6127c06785ed155e042c554807f20c107de12e8abd03ba2b1c2f681f70f1e403c39e41f782162aa40e981f704ba2af40ee8ac7004e008c0058015019a033c2f68aaf00c201fc18980fb005e00b405787190e721ebc77b86571562184469d41f783ee2aec12e8a9a83ef077456380270046))) (q (q (ReplayFast.packedGroup 6 0x39bc00480cf00ca284405e8aa7156e078401180bd154e2adc0f080651422017400480cf001e1edc37d806b157201bc01a803b00eb2ab41148009016e02cc05880651422005413285d700663d741f08abd157632f4562406f817a2a9c55b81e100ca284402e8009019e003c632406b80ca284401e806a801f2adc05e8aa7000600340078aad00d61bec630810f1fae2aba035c009019e01946698a10801f0bac032823504fe002455b806b155637c40408ab117f2175c0328a11001e00240678ca50df61dfc3da8c63158e1784562406b80ca284403f8aa9000602f455381e10012033c00a800b077201bc652819f0df606543b8835d074500260048067817a31e4553400980d62afc0608075157600240338aaf058a019450890a1022a2ae401e8451188e315c0418a9a822b01d455d83e100ea2aec2178075157612cc55e80830866175c09f406b818201d455d806b0012019c55782c500ca2844850805d001612bc08a8ac5017603341718ab10102050c38a8ef70dfe175c6b784311571050e08a8075157601ac257800b158a02ec06682e920ba2ada09fc0c10012019c55782c500ca2844850805d1bc50456033800b00122b1c08a8ab7155e0b140328a11214200540a3826a822b01d455d84af018201940ee8a1081832b0c0048067155e0b148508065142202f41358ab700ea2aec035800b093a12ac2518abf158e2af41748c72817b0054005814680eb02f40558074817b019450880092142019c55782c5210a096456240758012019c55782c500ca284485080750bae2b1483e825880eb00240338aaf00ca284456285df035a32e4561406780120bac0328a1100ce0b9c56380c1157e01d47aa8aba80eb019c1738ac70012030455f82e5156e0b7c55882c1214201945088ac508ba01d41318aad1b5e02f203ac08100ba00ec11280710df61c0c641876d1bae0a3403a82f10736191c3db40c180ce0b7c55882e7158e0024850806514222b1433c8fd7155a31b403a86110c261da455e86ff1fca35bc55c40bd845200240328a1100ce0b7c55882e7158e032c05e8069002a2af430981151ade2ae402c803307c20f9c55d86350896176c131893c80cf01a40058067157e31cc55e813f01822aea09fc067157e01a400584af027d03060608ac2827f194406640c180ce2afc0348ac500120194508800b017603342588ac70bb60b2469b8cbc80cf01a400482eb00162b1405d80cd00ce0b5c55d860f028a0992033c06514222b1400490a1002a002c0608abb0bea12cc5638ac3157a09840a38067052103062eb80651422117400490a10c1e2b1c25a814280eb0b0c179406783c62a9a004cab3158a07dc00480bb001617742ef8ac715760b7415c4009801201ac0328a111576112c0338aa71586129c09f8ca28013095c56380bb00ca002c03a8aaf02a21c440668ab100120b6c04086f9156e1d4c8528ad3158501d60608257158e02ec0328a110016332416c8abb08960b4c55f84ad157a0f7c0c987890e0a099c556803b00e90b4e49682d318b10b6624b82d90176005400587c5096610b455f8ac3157a0bd401a8ce3182d0bd6041806514220b6405d800b0f8a2afc22e8677125a01744da9079140a1c0c38286ff15721eb43ce860b14c6133c2df8aab0afe103c56085050bde054c55381e3188e31241678ab715620f2c1b983b4818303040fb42d380ca2844225803b092e005400580710df61dfc561909d0851030612b8ac701760194508800b05a6054438880cd1562002437c8c610df6030455d84a904b103060328a1116da03020a8c2d301760194508800b0196125c0a8825915761f1455f86770eb2089c28f8ab084b3112c377415180ca284412c815084af02ec0328a110016031416e8abf019a24b422e84b7096a2aec0a1cabd19761e2438280c19c56019683a905f00ca2b1c556835f158a42841118c2880cb2b1405d806501822afc078800b04ae12bc06690a105d641dc55582e705c60ba45578ab1156e0ee482f8aad04fa1d6c3ae8c27068a050a12bc0c1157e03c456280bb20ee2aac032800b1576095c17a8ac70962033417382e305d22abc5588ab70df21d4c3b4876685eb417c5568c7f1591095e0788ac50176019400585df0bb62abc56382e7191103061af80c1058a428456290771556075412b8abb0936110c7fc4257a0ee2aac0ea8ac52142416455a906304ee2b1c20f8aac845b126c21c8d02828b0bac56384b5157a2b0c84583df0106018c496849704ae08a41168aad15620b0c84181450e321c5433e876318fa375c21284270c2a148c2f442d7956619f485084b709662b1c55e8265045208b45568ded15610a4622e805d01060b2424b8a41188e37cc01a83e1182d09ae55381e118b509762d885d284b30364607415195862a9c05d90a1156624b455f800b00da00243e28abb0896028c09f8259194601a42ef8aae827f112c3c2878918361c142c8800500e9002650890a11566028c16e82d905ae2b1c5578ab10bba1be409f8abb0896002209fca1101b22aac0a88aa721422acc16c8aaf05b62adc1a282dd158e177416b8ab10df2318437d8755183624b455f809f027e001403a84571a422ae212cc00b019e24b455f80bb21422acc4378ac70f8a033455d84ad03260f7c55e41938896375208ac00b00d23f0455886fb0f6a) (ReplayFast.packedGroup 6 0xe1444f838f17c2226a293c393008a0e3c44d8385113e0c6c45588b90a4e227477d88ad09da14ec5f0882a8d0b05ec3e345278b46169c45a8f69116d14661fa869a8a2b1b6c598446187260e1444f838b11421b6c2cf85a3117219943178ef111390116022839311620e3c44d8385113e0c6c45588a708c222d429388bb09863c0c2c585150a32371c34e88b70b46394c33288b88a4f0e4c2938e55116d149e1c9838f11360e1444f831b11561afc6e390570972163428a858a88c30e4c1c588a1071e226c1c2889f063622ac36e8f69116e1afc803859f0d3a139c45687a902f62c1444e404588c20e4c0228e55117501161c988b11ed222d445384c3071e0e4c44d8385113e0e2c45081fb03ea13dc18d87e70662321c11a80450a4e1a140a282eb05da0ee46458d1901fe0a1c09282b50e3a02346be8d8e8a4f18244524461872622dc230838f07261d6444d4461872622c44558527072622ac08b8da3114a108c36e84ed0a220fd429488a7097e125428484608a4f22c445684e70ad6149c45247578db61d5a3acc3851922227a3abc3070496225c3ab868e80e71314039475787261b6c1258b3108323e4c189475588d2235a3a9c08d14ad1d46231873d8cca35b2397c59f07ea1742396c3f5046a174238dc4b508fd1c6612583071dbe1a3c7c9889708320c4e2f483128e0707ac13546f9805e008409e42f1847e0924019420181be0bc43b582008def0e5c68842d183f23862166c2d1059a2dc237ac98d161a22ea377ce7b0aa51b3e1258ede8d331aac35286b1045d04360868f508caf1b6431644a59d52394a09ac12b026a00ca1dfc1d309490e8e2af83be81eb03d41d1465583a63f1212cc03d04b1194e0708aea8ca3110c537407781b601da327c55d1a91169601685a488e7121c239406181ee018231cc49b0e5d18ae1a890528c2b00dc7fb46138a2e3a5a307c1a11f79182e31b8fb08bef157c42045f38c72350a2f7c6371ffd17b603e8ace833b07b40ce45e981d635e22f2c3b11f05178e2b287d085f30e2c17c45e18c7e3dba2d2c01d1c0515ee2b28f6c8a4704c4428451f8aba37ea26ec6411a450fc62b083f089532dac14144a581a629ea218c1db1fdd10ae395875320f63572214c05307c6104a1f2c04d0f92092c209840f07ca0d9a05ec0bd171a1124220843b150902f605e842908aa11345474429979e116c54140bd817a2f42213c4e5147e37342a3441f85da192c34043e78ac23a0a1e5c63f1aad0f263548eb6878f045c71443c58aca40ea1dfcdb31fca21021d2c6b71ad10e8e25880228737158c50943718d7236ea05ec0bd17c50db6320838b06063262060c38b01810d7e56b84d90b290d261138bf906f106ae08f81aa867f01f402e80d11da1018625884dc8083088c030804100fa1d442d287090dee1bc4675831d04750cee6a38ff086270afc15a83851fe90bd62c98cc4844f0b94132405b844e016a171c33b0d561b3a16fc5a11c790b6e1ca8d1085b3130c342425d8c72097216bc38120190b4e02184070efa0242165c6990b8d0ae60ea81fe85231b2433786e284e7154c0cd40ab87da10ba051c5330f3e1e843bf8743084a02ac05181fe84db129c2c08517084a410c299426b9a0a1b9a12dc7810dfa1094051807084b311547dd8c811e45095e2518de883fb072c02781c883ef0e2c31f900283bb013c67d41938c66054625a8e8a8013002440c89930b7e206479341478c760a6c1c282bc828b130c33f41438c7e0c2c34a413f8712365208ac393039101a6045806905ce0efa087c6db079d03e61c6888a81830c2c1e740bd971a114454840b38c7e1362056cd512032033203ac6bb1f0d01ce32286070cfd01be1c8833e80d7146c1a440678632330444b40658202327201ac63b053618ca011c2e91bf100561c683d2801f07bc7b8400b81c23532004c93b0f962512003c007002a2abc0048ab7058e39ba004c015155e09b400a8aaf00ca28440078007015a00240678ab301f20b24161800b158e2ac455d8ac517f23a4c2eb85f3157a20743159064802b2ad400382cb15620b4455b80090166333c55f82c5156602f455380651422003c55580ad0152033c1e38015155a00ec65287010e0a1d143ce8ac508ba37445618aa90b06298c6708e2115d1005600382c504e62aca007c007001203cc55982c315620b2456382c5155e02b405e8aa700ca28440058abb001e1bec6b8909a801f00240798ab300162aec00382c5155e420484b400b800e0b0c55882c9158e0b146008aae800f001c0058abd20fa01ca005c4a31585001e033800f000e2abc0058023156600240678065142201746328035007a00ec03a8ab88017002405b8015001626d4040808300fe2ac455e8aa906ee37f458c8c450c76153c68383c50769001e00780bd154e002406780651422017403583b7000e1bec380806f0e8a2aac0ea81fd0f6e01fc0d740078012033c0328a1119a6019c001800680df0f2455a406b801e02f4553806b18f2001e0378ab3017a2a9c00480cf01720194508805d0f6e1c546328cd50df61d4c003807704b6108c2eb837080df003c55a83c7004601ae040807f20d9008e05e8aa7001203cc55581d501ee2afc06780b900ca284402e87b718ca1bec01e807715721114856400f817a2a9c00480cf00ca284455b81e10046)) (q (ReplayFast.packedGroup 6 0x2b1600c8cdc957b00647bf421d8032087255dc01918e12ace00c8fd4842700641094ab180322f221d3c019074d2a6e00c8f4c952300647954a6b80323af2388c0190e21207e00c881e9487006453548138032204a102c0190409178e00c85e2819b00640664033803200ca49fc01917f921f632d86e28bb3196c1afc7f50d4e1b8a03ac93b00ea2c2c55d893080eb3c5c1af80750bb112e623488da80eb01d443c893109c6140408b887c86bf24ec1af8075070e386c108893f1bde247c43c8565148613f408b85291ad6167404684b90f61290e43c8500927f00642b28fab03223c6a1afc35f1d4624aa1afcea306bd208619083511b7911862f887f486bf2084498807506be24ec2718461128a21e45c889410a02290c816435f86be1594559487d86a23d82410c541161620821afc35f1565208626a840f128a247c43c893f12710d7e49d835f12621186271887908c2379c55e4461926a251448f8879128611b45588e7286bf0d7c23085d99262138c43c88c315221402230cac512750d7e03a838706be3eac0c6888710422a6c43e435f926224ec2308291157614a41af446180ea0e1c56484e3081e002443c89fb0dbe13f42948461126a176448f4ac980ea29ec207800910f227ec53745d98bb2250a562c075158a290e19086bb0d920a440558a42958b002443c8e6912812aee658891e80eb3a8c03a4ab99fb23ccc2ab4075925601d4559cabb12750d8632d8c4d0dc61aa435385551ba2182a03acab906c2157403a8ac51566230c18d8b3711492b1e41886e2958b0d8455c8ac50ac218fc1c986df081e2c2c2a0887913ed2b1655c83610686006471786a30d3e2c5c78d4ac38cb61b8c3128c4d0d52182c6e88fd8958331ec2ab4ab99d462ae255fc21b1f1d2af62ae8abc95732ae44954abd953e0d7c354864e957324ec55c8abb923e24e461589309573251449d83610aba247c43c8b9112821b2454f8529196224c255bc0190d920a447f84ab39d4623d249fc4c317a924a614f8ff505c21b92490c8a51f4624c21b0cea3123e24d447a8921127624a44958e5509ca24fc4a18361128117662368ddb1fe6337c28b8bcc86c3168c236861d18a2300c1b085d90d3924fe2028ef91cd224f2494c92b1276101449086370cb61a3425c892508c6123a492c6370cb63562491c30712c12486751891f127e2acc4908927124611b44948925156b1b2451049299cca24a2559c945126a24fc49d840515661f442368ab195623142559c4051ce6250a558c677091d24fe7518a5b123e24ac004893b1562101449f4ab1880a2abe5c88940955b1aa46a383ee927f39a449f4aab880a2e422e4c29b0b9200d2554c6b11e612a9e1c38ea490f324ac78e893a8c4b157435686a70aa61894371462390420fc4311887895470e1c6c945f1803217c254fc0191c5e1e3c3714a9b89e61dac3714a91a05624aa53dc6651f5929de00c8f2492c318dc7da44839d6e1a7c35483ab1cae1ba41c08a1d12c215742414a718cb6362a537c63b0dbd1e8e00c8879110e0a5c3d14a5b8cca394a0ccc3770331179e2d385e694b30d341c48e3e94af094c15f474f871a1d3a52ac63b0c5d1a6e190869a949f15746d84a418abe366a212c49b084928a62a1847e942719046ab4a11849e225a502c13b0fb921be0e48a3b0389209632288d2803321bc00c835b104926d641c83ba92d736d42f9492d813e01c2241c4830aa5222e0ec81fe90df39145f440758c7e01d2428c6450cfd211e2768bfe908324e4304898c90333e8c4bf46518ca22a747d08be48fc3118c5fb46518fc2194454a47e9826e0d343b647dd8ace144a3e8c991186226623e1c08716711f061f080b9085d1eee03e808315a91ee61c283788127126424484c91926024a3dacbfd0a211ec620284948f5f1acc3d1c4f50f451eb6108856502291e8e27980328f2723c448c839712091e461a683d4893f127c33d84ce8f1f1b9c2cb80f50b291e1e01a84b50fe91d9e05a80b7076a1ba2215c98d12f614ac4b44345868a1d9c163842b0ed11e0e3078f790a4d1df67a48aa48ee718ec2de82990c5d1dc603886150072001a3b7c385053633c23b6c38f1cb1147e28f85988ed712d47d2476180fe33a23aec51b08611d6e0f7837514e11d6605b80cb1b9d1a6e1d5838106f11a460ec81e31645105e02684168bdf07140e785611ebd149e01c80d919a5145604082c30e29118636c8f2e85470eac00a406f8d6213bc2788f0d00dd01161c988ab008a22a4271838f11360e1444f831b054622dc35f8461116a1a742d38f3f117111861c988ab054622dc35f80451152138c1c7889b070a227c18d8dc685470e4c02288a91156138c1c7889b054622d42308cc311390a8e1c28393113e0e3c44d86db0327407c7694045871e0e4c44d8385113e0c6c3f487ed0dba229c02285151176229434d85110d5a13b42778193054622dc56c88b50ba22d341228bfc832722b4455819311710a8e36d8b3b0bde0a8c3484515872622941c98515116a011445388ab07fe18242608527116e108c5eb8ff317a5149e1c98515116a182445383ff08c2171228ac0450a29064e2738e5516be22da022c393113a0e4c455804509ce150c293838f11360e1444f831b0716228436d86c30d3a2fec2cf8287032618ba022c393008a22b4731869b8726) (ReplayFast.packedGroup 6 0xb9c3724019803221ca5f1c3f509291ea62ae859684ab15840c687a88033095400c4bdd8112021415e413b9abe04ea5e9c63f011202146254bcf85d63262401c803102640440664bcd9b2e31446c282cf1dc91a662738b88861b18fc05b830d0d320ada5e5cf69049619047e882b695d72fe413d43918d760e423d1ce2f15d5082e2ae820a893f391c3d140e381c6127a53bc6ab14ed06660f781989547158455145c9870a17222d2c02f0b491eee03f87ba8bcb031c2f2457383be15ca0ebc0df03ad002e0ec800a8af3129c2bc4bc988ba40e25d6c63b2099005e04180168bcf1afc2f34aa5975a2ed421c8bba95372f745f5843f15492a065e58a81087e2f1a541c2bf057a0bde17b829e94ef1ac45418fd8943719bc564406f943601ba40fc3b30762207a381c7030dcd09861a88a9b14ed08ce1308232956704c42b3811494ef2acc0168a7695d70a44729867115d52f06017848082f305dc0bc8f5090af0d4410d8a5910ae07c47cf4baf8962394a09fc24d026604fa119c29704652db6364866696d73e241e944df87160c0c26f4b3b89621b8a423c847184505e60bc810302ed1d6e3ad81ef027736dc19e406f827601ba105c20b0b311c6631f87188ddf1574377493b92760ada377c6a70ddd2a3e07382ba95071d6c3734a3381d60aea515ca2b14662a0c2278a8e94e73d3c539844b175d2c6658c818704d52ce6720830f156d01461c2863f151a0adc15d86a506860142377c6ad0dde1b8a598c393074913763ab84dc96473a343714b039562073a54fc4e31c95090e12882430065175649f85d494af190452b439187223d1a2eac1351f010c4e7c985d5112e0c4a49dc0510575050e2f4869281833e640a180f5018124862ae86de905705fc6014621819a3e2c31048238db21a3a365c0591db1066e082819a8d370e5458846698432008a333c55d153d17062a98a1908ee11ec474456d870a3e5a26fc3571c8112e631f8393116508560f9811480df01bc2864015842a00521f9c40f07e502b633386690199003e751800e80eb139c74f400f801e02b434d84b9127223d4056800f00ea07dc1e58921126912e6056800f00ea1ae42b18fae862b1ae426f40ad8972003c03a856d118602b431f8385200624d448f89391262176458140ad904e0c54056456d8d9612e2056c5630a763e0435480ac897312e4007807507962cc225cc0750a7615ec5a388a5126a23d40bf8b6b120d02b68148f1f0159003e03a84b91d2201d425c800f114a236c1ab8d91072a0eac47a8d1102f605fc3e3893489732cec73b8907167639dc4a28bc112762ce45b6835d167601d425c80091e52208c46d8cc708d2170411b811714f6368c3e88935105621040fc8c3907820e7c177867d0cf2162c780856d0e4520ae4158b23126112e625c893918720e5448f8d3f028912e62b186b911b624c446186c3097213844058f190c76250a5e0cb6d0d971b2c03a4b6d967639dc4838b3b1cee2db25c6c93f0a192db60078b3b166201d45a3800f114a23d449a817f16d71bdc46d478f8f1e1b8a5afce530d921e3a5a3c56309da368c5f88fd8967701d459d853d120d2cee03a853d128a01d429d8b390a5224e40fc8f03123d2ce600788a495ab13b47ec4337866e2b52598c907127222941518c3896530bdc18280cc854723d4483839711b5096e6a586e8843f14ec10f400f84b6003c594830305452ca6107800e8a47159c6d1850d09e2073212dc0750262003c1c680750ace1ae436f825b0d5240041078115039e0264158842908260f4c01785f71ebd096e594800f071a01d42b386b90a4613b4800820f039e026412d4523801e0e3403a85670d721b7c1078115039e0ac41e983d7075e3d7c7b9802f0a452ca600787e900e92c8e2708cc2801f003c73b853d00e92abe06682051a0d0d9e2b5858a801f251403a800f070e15ec2b381311d761ae450a8aaf0a520d9c3ee86a90d6213c42778d1308262b540298147161b247c49c893512622c0e71b8942955f01d42bd891f127224d44988a358ad6390a25cc50d062b045c25c400f80ea0c54007425b9fbe104a007c82700ea04c455786a9001e13bc356825b00123ab41308099127d096e03a8131155e1aa400784ef04b62c343ee425b8c5601d455784ed0ace230c12d84ef09e204c41c981cd013224fc1c981cd05e2098474d8287054a28d40e48d9f02d209ea51ac17b1b3a23d212dc0750ace2abc27784f109da04c412d87dd0826014c1c981cc84b713bc219850509e213b409885670726073404c893f04422c8c0e48d9f168e05a40a98bc1176a2c0c5d6807f01fe29e45948a3507b6149402386f104b52c8e27884ed0d522c667af86e6955f18ac55780750d7204c42b385110d923f7c20986c900a6003a557c0750ace24ec098851107ea2abc4a245238262159c28883930a462c360298412801f09ac00786e6960b2bac10280cd01d635aa34dc3810756323a16bc3210d360d3461682a105ad1ed605b84d881f30d5c07c40759d4624ac7518074803300643da47c380321f0a3d7c0190f5d1e3e00c878e80df006403742f180320bc209ac019026903d600c80f48677006419d4aeb803239e2056c01901592b8600c8c7295ab00646764ad380323f32062c0190189008e00c8022959f006461f48538032214a564c0191fe1))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc236899086a72a340cb435191fa23e429588fa869f19b433580cc864718fc401432188c6349a17dc63f016e0bec170893a84cf099c4a6430d861a238435f88ec861b1b04361897685cb25e44c5852b12cd0b5e4c388b503f2244a133c52b1291097e2ae8f8f02d61652123c8b1115214ac455422f875e065209bc95f080a2532099c82102660d5409b8133045e3da472a82fc845f18ac09983511b7a01e43b6811714ee04dc123822f11f1091e7b4819b05ad04de1a881370ed908be46f8267121504ce31581328447088c007413386a204cc1908dbc8337098443c413386a60b941a7813702660d44123838f1b7a08bc191830d05fa0c3453b819b04bd0d364b3895312f230ac4c542e586a236f4355887d069a0b94609434d869a0d3c09b8247112e0bf21a6c34f06a236f453b819b0646091c09b8a1104bf103c1a687c904bd0d36007826106990906120895487130e5c475434d80122bbc1c48b4903462d740af815b069a04ba1e8c4b50dc50f3e4bb89650a56262217ec40f001e2c2c2a084d505f9086e0b4821a871322ac4548b5b11690d3e1a8876c869b3fcc103422784ca089c372434b86f22a4428f434197823f1a19ec66b0c59013e5d6804f028d0ce6103800e864b250c48f846d12690c3e2578fea85fb0f3c1308bd485ef37dc7f9868c85cf2a041738a7d08962f12173c457087a29fa126c6050b8908be12682470c82098c6de83230d561ac417b822e85cb36f4191876d048e058c12f4263a0960ada130c26104c6258a171c7c915d50b5e6f7850084cf1bdc4ad817f115109361268e0084bf0a1412f828084c70ff4200894e84c30ffc2008946842f2fcc10b424f8cd61ba2120c40512d1086e20782e2827712f426a412f825e04ec22f845308b22a12103cee115122c7416b417995f62c24583412f827604bc22a844d153904be545845b17ad01e60bc8857069605e403c812f0e9e09d47a2412f80f2081c097834b02f201e41c48341067a09d4192820f07aa3d440b9417982f201e2103c7e90a8101be103806f081d04ee09d821b089e1144550421b9532115c5f74217928a247c2618938840f159c2074179841e04bc1e8413f957a2daa03cc7e900f103060608eb082530d34528407986960e24123834100f2056c6e1410f821e17742ef8bb6821f2de42ed8b8480f301e41a58303050901e603c8a710482093c09f834b00f20e24094828302f2194472d8217040e0984017821b021e098c2548bf905ce0c42131c0ad04c635b423c80cc843716ec1728227019a02b421684790bf21aa41f941798d9a0d3a094c24f027e0e24751812902f2086c1038b0b1cb6098426a800f061e1efc2cd8f2d00121d6a0bcc34b02f204a61278ea305fa099c1878241027e01e41c486bb0a8241241e8840f02520ce472d8261001e17c41f6841d05f230546fb86570b3110762f884d9096211e431843ed8be20fb4354841d05f230542f58631854218d220ec4d91fce1f1425885fc879f2fcc4aa89691e7626321a6cb79088a2df20bcc38902f10c463178631011617c2171c2f9001d04ee5ed8bd508ba2a1a03cc13b07120d3418882e3069a0e2413a8aa507ae0f3c03c833d040e396c355841d04261a4a20ec0f50dc50c461a6813b145e04ec1a683890622090472a834e87a30d341c4841d07a111de23b855a818338cc06042e38682056c430413b85c604ec1c4834d10ae1e444978e4104ea1f4242bc34d0712304c61d81630d563702171c34b02760e243c882e314b2086c20e8117125e215a3c8c34b02760e244938ea30f221f461a0811710ad1e4609d89271d46150412787d10f2108be320822e90af24dc4bc417982f20f423c8c34b177d1d6e5ed8aa11dc211447f98bee8ca30d341c48e410f2215040bc459b85fa099c066842d0bfa01843df43ed87da17fa117c3410266306435d8a57056e026c05b822e87db0fb460b80aa883b0cf4086816e800f00e401b8006869f0a0c11383ce85f328ac32842d795123b9a111ca7305ad0106111804120690b5e53c8bbb088a2ed2129c55d157104ee17c813b07120d34720821b10ae09d472686ab1cb62ce42cd8d630dc504ee17c8389069a390409d8253001d04ee1c48a59075e0d3416b813b069e14a41718e410436094c20e875b10b62ce23adc6c905220ebc729895d0eb6138c4b88b21116925c656884fe8eb7212c562441d801210744ac8e7512e9107620e864508462f0c6fb8bb4883b259473a898e869f14a41718a5907120d34720821b117625ec3ad896884a70c2412942e387120d34720853f05c609d442b42f9869e10742a08b0b069a0e2417c8bb912e224e45f9898c92e325c426284c3123d0be65d782f892e31504585834d128a13545dc84bf897e255220ec34d0a822c2c16b84d51772107449c898912e6179c4c6441d883a131447a89311256250457888da883b265c478897b12d22bc448242f99c1e2e5c1eb425385ae0d3420e864104a63b6c6bc82f892bb02140748a1a92af2edc5c285df178524de61e8966925f250c5d48966924f255c49789270a5624da4abc95716aa14b44b8495792ae25723adca9f1ec20d043ad82ad15f12a960ad8e1c8d8f29cc552469788021a5c2e243558d8e0d5250bc56107491786017819485130a2450b430d861a026c2f048738d6e19041c98f468dcb) (q (ReplayFast.packedGroup 6 0x1ef4046846d053a26044b28aa3022e2bda0a3c37900822544127899713120e44480888d07ce00d40a3893687cf118c3de437986f21b044c7437980822624127899712a2130c125839112020f9c1bc8287132a12444c0818d0f8e1b32248c46d1dae1cbc30e437983ee124448a8ccb06f112461c889010c820e1c5e7437980822544127839112020f9c4cb899513120e1c4db837906fa2344357818d11da2604663846d0e5a1ef21f3c3910752240214ec3911202118c2368e251301093e0208989072224041e58965049e263c35b863d154e25444c084e5053a2654602856b12ed0a761c88901049e0ea44c7424f872224042ec83911202093c79083cb12ca0e1c44689950c7e0a7434f8eb9159e02e44018941046a2cba14ec041132a26241c88901079625941f389510f9e0a72127c04113120e4448083cb12ca1a944a887cf049e26541f3829d930213946028a3f08da3bfa127c6af189a0dcc3054041942e01042488981072a25dc273839112020e1c44688ed063213fc1bd83791e4205ec33c829d0662045c1278b048cf32654601895089ff01041ca86ab0dcd12461ca839112020d1e7888fa8808307dc48a8565072224041c3804113020634199c3bd03e607f424f404180820ccc4cb404192a213fc4c780410d261ae44b287cf09ca38ec5c786e5203501060fb8915077618ec4ca846d18a219ec33c8491059623b4186804106320d1a349c3911ed6240227fc39112020e1c35b86411e8d0e461c8839303ee2454476813311a213fc36c85c9990e08d45c344ff83ee245409988d1072223b41cb83cf87260da41de4391916e07dc48a88ed0266234437b817b02fe26043e38bb312c90e0e270882a86d307cc1e34215822e0852199c36903ee24541998901072e23b21b4c63f07060da44b28391116e04cc4688b5311d90e461c883850c7e22343498f210bc50e4631f8901079e0e4c2b2839111a208441e343cf86d2259445b8a17176624021b4c63f0d72158c4058901026623441a188b7191605ec0bf8ad513010cce31f838506e21b320fbc1f71621083e58985c883ef07dc1d5890083ef1a6c09988d1041e22dc0fb864111da0c7c1c58c8b02fe26048018b3712c9083e0fb8641062a25941c586b71e8e262428f898112a235fc4a041f7871a22dc0fb898102fe04cc468869b191507de1078965071607dc31d9002841f285c0fb863b071623b444683330ac230845b086a31a8e2c5c56284690716223408b820f07a6341c55e433389ee16ec26f897709c613dc1e784fe83ef26544c785a311da0c7c19981f712ca138c4bb4333861a1a720fbc98f132a07dc4c0813311a2168c4768efd12ed07de4c781f7026623444cb899509da157c2fb8463073625442d188ed063e262430e82870666363c11a808d1c4507de50b81f7130218fc18588ed063e0c5445b817f19160da41ca82870ee916262b5858903e63c3a50dc2870642152a50bc13311a1212e06c8c5c8fdb227408f88de82f30c1c8518594804f006c01387ed106e1fec425813d023e05e2429c173024f014c04285e9024e04c42078853200d2846514818092e31c3453448178192135c1a18fe6897f12fc46744018a8a15ca171cf6906da205c181824b08020b8a4a2cea312890fb61d483ed04b924c67518930888b11143b8468f98121652318c56309da36cc3d48b4715ae16542fb864f07c6082406688e9069e18c2133c267128d0a86150868e800f001c669495d989a38344ae47759f9e0e2c3ba495d9c26120249fc0630106128438a493b870a0eac1a949379af61abc01a45f9822e17e2418c8310ccd24be1ab8e16924f02342484879891a30441164861816e02d41da451581aa1452306c44b0c19216e24c84871965215e1ba8dde90431c9c3bf8525094e2a4c2c847e99f8e3f623ecc68918491f463ec88e88f7f1f6423f45d3816e34f219bc6bb066d102e5bc84a7170104d6285840b026916d632085b5048a174a3c8c6ad169a24fa3baca8f12751db617882b48eb70a1c76146e5928214b44b245d58ac614ec2ea893f0816142a219cdaf08660fac2a946cd928225dc4b28eeb12a1180e27081171f0117c645c811f12cd16ee4b2811f116d051e2dd81890be20bc404c8146897f235430188d0842f085c4c684bf1289108e4a4842312a11b064a083ff12a10aee0448085057504e604c81388d271a947a345c18d5217020e4c189024e07221d3cf35074d0e3618181cd871a0d5c0e643c799220f1c6454651862e08d4328466b87562c421ebc6ad07ad195e2118bd08ca3369431acd1f038d18c61d886e88c572b6400740c186ae03022edc0f109b116e62df85da846716e4119447789e611da310c0870c41014605a80508627190418945f99d762c0a193c0e10ee908ce19382328bc3178447445eb8ce61b9c25a86a91e8106c60d886e286a70a6c50e404f85362eb41f6804f003a008452085df0d5e0d4c6bd45df806a1e1c23f45dd86e62a422edc3ff001d166e82a87d88a3f0e4c50b4501819a08640b844798dc63584738409381ae024a216ce49197e190c7d3441d89c633921ebcaad0c59073610783d68273159c00e8139039910061c983031795080616383b904010fce36e82be87db2eb4029814687ab337c4a74207a09e0d3a097c00f040e3404097800e871f12c43744355929e) (ReplayFast.packedGroup 6 0x10e0bb804300cb034c3b5404382ee010c5bf84cb164a058c0cf857d14a229945be8593169e019415c44cb80861cb2218c1ff00cb132c3a1404380862c942188065168205dc2be84550c2a1c043a283bf02922d3a218c043164a07b4698406582962942021c0650a3a2de40bb8043033e15f421880910e1a1d1415c876b84222d3a218c48d09162df46ec8b7a80cb010c0cf84310f0a1c343a48a7501222de45be848b16f630342a1876b1682076c032476b9956303425781770002274c0dc8a4f09b110c60cf81770afa306c3a2843105722d040d98b4e8e93184c5c0472f8c2a034464b472d829a2dfa366c0011a711a960a48b248c1703842c188210e7e0ae20fbcd3915bd05de0fb817689971bfc6468b8282ef05dc6098b0b16fd07de0bb8ec483532e0c292844b1261015e02b8d1482ef045c27b81f716fa132c5bf860b164a192c3528a510d9a04c40bb88a303e61b94299879f0ef21c9c38084310c2a06a2372c51b17011b360fb8b7d0996145628a8b7e8d832b74382879d10b61b32352c1f716fa132c5bf864b02b62d3c2c28c131271182e2658b7f03ee2df4305864b88b22e0a305c4cb16fe07dc5be860b16f22e042bf8131182a2dec5c085f712662e847e5460b89962dfc0fb8b7d0882111c49845bb888e185438087790a2a14ca29ac585169d14562bf8b808997141c5bb81f716fa13dc28a8b7902c630545288b7b08a200f456e848707ba132a28ac50716ee07dc5be84f7000210e41ed813102c634e45288adf007a2b7424684cb8e921bf20fbc00103ee2ddc68d8b791702132c0b18e61126214940a68b2489972e045bc8b7f0876145c49844478a2e2e02193d0430a6907de0008d1b0a0e135c2588b83182617f408781f685a7112466c861484af111c5c1422b855a0a020ceca430505066606b84cb012103be2278b8281d3054c59240e7893a2e02072c48d05a5038e6e98b2481531e9c2bb40958caa2d02005c101001501de28e800b82962c92000c0010c162df45c08583169e03b4079828280032e040008b7900ee2b7c04a8b4f01da002c3728b7a801703b452880370016182c5be849d0d4a2ba40798b7301da29443058b7d093a1a9405c848d01d22ddc5b883e30902184405480e70ebd02a61618063051e375c1108b6715a6039c28a81df03c62d040858b24812b01f4031860b16fa127435280cf03b20254193871501ca294407780a916e50256005860b16fa127435280e314a203bc5b982c705862dd45b886c10f321e5c63e878d0e1202545bd83df09123efc12b84710a4a2d042a18b2506ee067204ac60b16fa033c0748a9716ce08ac180837703320252074c48d0ed60f8c5bb40e383b2182c5be849d0d4a033c05c80e50f321eac2648489091a2dec0748b768017182c5be849d0d4a033c5c280e316e603bc528800b16f6122426480e50f31002e5c280e316e603bc52880f3169e018c352860b16fa002c2dd872d14c516ee0718b7301e62d3c0ec80ef14a2182c5be849d0d4a033c05c864b10f22ddc07287ab01d315dc2a18e8a81cb1a94073400b969e01f43058b7d0d4a002c37d85ba81c701f4031860b16fa1a94164867b01c60c9c3cc8b4f0dfe03b42dd40a98cfa2e0a03bc0e901ca0a0a000cb81000201dc5bd83e901522b7c074872e81532e04000807716f60fa40548a5101de1cbe5b982c905862e143b58b708e5b1e64073c6ff0c2902a603b8b7b0152182c5be849d01ce1bec3d38c0d0a8615da0ccc1a31681039e352861480ef182c5be849d0d4a039c3cc87970dfe1e34384807716e603a407785bb15bd01de3058b7d058e0b0c5ba8b7100ee2b7c0cc87c116ed06663a68a750a8615140cf8199168101de35280e500ee2942073c6a50c162df406784c909122b7c074872d16e500063058b7d17021274352800115be039407480e716e61cb45288b4f0c162df435280cf00ba1e643ca86ff0016000c03846c18d4a182c3968b7c8003182c5be8b81093a1a9406780b900fa0004592805f03c61edc3ca84c9091a1b02000c60b16fa2e0424e86a5019e02e405b80b100022d3c0768c8514a22dcc01b80710e0a1e74396d07117051b9652880370c162df424e86a5205d000603e860b16fa2e0424e86a50dca002c0008c1501262dea372c6a50c162df4067879509921224366cc1516f51a963058b7d01721a945c1844f0d83345c5bb46a58c162df45bc869b88862e0a349c15716491a165288b790cf3112c5c1463188ae2e0a30ec45f1705182e07880f7050516ee30a8a5089ff26fc36f4491805e3f84520847e87232cf446a4379840e19ca127c91711de0e5c4814041942e01040fb824e853b01040fb8965131e04cc46885bb0f9e2bda0fbc6b9072224041c2813311a20a744c081f70ac629bc1d28977132a263c27385a3198623b20fbc37903ee265a1bcc989053a26041c8890112a217644ca846d17bd07de4a881f7122a010445b898903f20a744c084c306ce25da149c2930ce50a760fb8915008222dc446829d0a52368c318811713121a1458d429d92a20e4448086b90abe3a0c4cb8041116e07dc48a829d19a214ec4c4429d8722240435c855f1d06265c4a8804103ee245445b888d0c6233444c4424f8b7611a447641478ac63fea020c13311a2093c4cb804113120e44480895106f2130c0a38995092a))) (q (q (ReplayFast.packedGroup 6 0x2df406b800515fa00fc0db8b79182a2dec244849901221c3c3ce81db099907de2c18b8083b72df45c0858303a705a45a741bf891a10e40cc41b780ae055c5928169169e2df434d8b7d0c162e0202bc67516fa001457e803f14a2015c30a872f0df61c14244879d16f630545bc8b8114c620840748b4e80af2df402b8a508353027c17a8b4e80cb001457e81a70b0601920d2cb25025607540028afd03462ddc24580c30afa06020d1cb251a423e720c0c0011a363e72095c00515fa359460d897081c73594592409f96f212b400089d30256038c52884d909ae2e0404f8adf06861f22071c12b16f2001457e806d01b2052c37d87010e8a06040cf81a715be17a47308b811042038a0c0c4ad0002135c0bbcb810afa222a0a5c0050a4e2bf2095cb7903e6001457e8b4101fe06840e9812b14a200e406c81770e861d0437f873500e206040a58e6082ef07cc5bc812b14a203640028afd1682074c0d084ad00021f340ff412b968212b4002800109ae2e042c7812b15be012c437809a82830b741748b7302822dd20a6c3e3009a29b20a5c543181105266ec8b788283037c66d40d581fa14943008590813f129c256857d0116001457e8001011a00fc0a08b4f0b26079c3e18b7f0582145c06a809f03ca078c5ba8b2505c2008c521810b16e22dcc0a4808f033e06541ae814f14a211243b886fb19061dfc694828c82932dc45bf80050e161c1c63e8c830c262ddc1f18c091fca368c3088fb71bae10545b340d596fe01f4256808b000a00040a480d101aa29445b980c50e2215e45bb83e318123f946d18fb7082d052628b84a700c61c547828c7d0a86184c6048b76828301f42538063000a2bf400081d901a6069c62e81ff05821d0c570872b03da2c942928f5a8257001457e803f0afa077c0d2812716fe164c5718b4e824f001457e80ff094e145c2b9854318122ddc082c6131de6342a080cfd9086e1aa42fd40fb964a03f42c8405f968203fc2a28180806f145c292869316fd002e00583e1094a3cb2005cb7d16ee00dc005805f01ce2e0c5be8a5115ba1c143ce857d08a232cc838848d16e608ac56f405f83a22ddc2be8b7d000a2bf460a8b7b090e05a45a780c315be39c43e4400b806e2ddc2be8b7d00be2e0424e800b02d22942005c00108a22b7406e80770e0a2dec3ce808b1b5e133c5c1800b1955017e01b8b770afa2df45a780fb182a1a4c5bb8b7d16f6121c24c808301c215f40028afd0002017c0ea80c315be02143e4819f057231743a0874705821e343ce80cd08e6133425b8649170903ee3608a5080ef2b74657885a806f2ddc5be8b7f089a001457e84fb182a2dec243891a801719dc0568b84800b001403b8b25006e2ddc0058b7f0296294422a80fa800b000400281771a722b7c380874500ee2c942be8149169e0efc6e98b4080ef00dc5bb800b16fe01dc2298b8281f7001407d40779702002c5bf851b126101264108b80806f002c5bf8005006e2de40248b7d0bd22b7c0808b7b00ee294422382d280ef041401b8b79001601dc5bf4105806e2de4005810384ae2dfa080c00b00922df41f18fe51812022c7c28e5d0256090c44b4049806e01247c2800502661be207dc6150d9a2b7a024c4f716f203ec528800b16fe110402485bb15bd03ee5bc800b16fe110403bc077126100de0058b7f006e29440a58b250dca34845be80938c9624c201bc0371a422df201bc04915be01b401b809309122dec04583e105e20a02049c00b16fe116c30a87050f3a03440bb857d01ce132201bc005000207dc0818b25020a2d040ed80fb00162dfc0bb857d0dca05043958c1b0e861c041df8b4f02b6294430e8614801700dc5bd8c15001500de0808b7d02ee058c528804915be00dc2be8057012504060008177000a058c528804915be00dc005857d13a6164c2c784af169e2e0405981d915c6202c0d18b41182a301c08283eb04e5012600080051a71002e5bc816314a22e040a681a916490016080812716ee001456f81bf169e06dc5a081d302ee067c2be800b14a20364218400b82ee00044e9800b095e0d0c26c400b96f2049c5bb83db02c62dfc031800515be06fc5a781b71682074c03f819f02ee141c15682a516ce2dc45c08049044a184c3c0800b0de1141e2be8b7301be07fc3a18c7d0e91049e0028adf024e04060028adf037e05dc2b2810114a2058c2ce4101800a2b7c0df8b4f036e2d040e981770afa067c5be80e103fe1d0c37f8ca716fa015e22e8b82800b05dc02b80051ce1019606886150e02010e5c08745111500160328b410372015c5a7800514a203440218b7702ee15940cf857d000204045bf850717020764690840f03fe2de42df8e390e8613645c187b30962043c3064101833e34845bc84490c2a1c043a28fbb1701019602b8b4f000a29440218b7702ee15f41df87430dfe1cac30a80650c3a2dfa032c5071f0a2e040a683e1164a2de4080859080af00140218b77033e05dc0d98b410d4a076c02b859317022dfc3ae87290e6a3fb42a1854518122dea02bca510afa2df45c181db006e034422e872f0c2a122437d870516f61ccc3ce8fed0a863a2c0a88497170a19dc267400580862ddc098800500ae2de2002c14b164a067c0bb857d00ca056c5a782b90e861cac0ea816316fe14740a0800515c5132e5c282c916e5) (ReplayFast.packedGroup 6 0x26c5a08a51003a2b740548196818f02b45a780a316fa03840248b7700022e0424e81d90b0601940ff819f0f92026c528802115ba11fc054c6fb0a8602a2032c06500922ddc3a186ff15ba294463e8b81006e18e2056c057015a12b417a40ad80922ddc02b808b00022df40568a5100ba037456e86fb0e6603440728b7909660fa45c18153164a031c06687c303a207ac5c08b411c2a2dd424e876105aa0b341d08b850c52060c2a18484818f022c02b8b7d015a03945bc84b302a62c940248b7714a22b7437f80c716fa294406e805d000206745ba81e10506039c388909116e1039602b80e900ae03440248b77015a294456e86fb0e4e035e2c88b8081a3001457e80fd01d102b60b480568123164429287310f1234ca024c057000a2bf40488adf182a2de40518b7d0016035c0d38b4f02d2294409487710df6054c0248b248147015c60a84ad03510246029800101360f8c2088a130851015e00280ad15be015c02580a30122048c5bb409181a2067c05183e9096602445a08b8103be001457e80ff16fe342c38e8733142103460568adf00ae012c000809a814702b456f80570096000404d8b8116fe2de428b840b00ae001457e8091168203fc0cf810516ee05345be857f0ae6150c5c18151021e17f47a1896e80af2e040488b41015a2b7c5bf84630002274c52880570202036c06c8b7d16e62d3c2568c1516f21124051819f03860704093868b09b5028e28b800515fa17a45bb84fb064e184a048c091170102561a78460812303445be80ad15be2dfc231800515fa15fc0808149033206d45a781d9014603840ff87430e561e847e18b2503da042c04880950116000406680e5090106660568adf08c603445be87c9020105260568adf08c603445be81010283067c3e4410194a2037402b40d1815a2b7c231800113a612b45c080d10a9e04040cf87c90136294402b802101b603642408b73169e18ec1e682af18162c02080c0d10aa202b456f8b8116fe040458b81e70f9217a45a78a5104b22dda080c0d10a9e00146d18001015a2b7c2568b7f15fa2b84080809b0bd200740108b77032a120427d88a9070a18ec5b2410181a202b456f8b81095a2dfc0458463036a3cf45a781d9014612040728a5101b2015a072c6110582012c019829504421dcc5b8828f1e720502051c581000a2bf41ec83e307d22ddc5bc84fb0876145c05140d1815a2b7c5c084ad16fe001457e8fb91d16303423f81b516ee2de41ec8b4f09f610ec13640ad815a2d3c0688b80815b039423180ad1701039660a800502022ddc0a680e482032dfc0a78b2516f2001457e8b811f86307430940e596f22dfc0028afd16fa053c5928b810afe126c0f180d481a3118c056800515fa2dfc06981d9034e160400581ff029a1d0c5bb8c7d0c260522056ca5101a2015e02b8b7a812b15fc5bd84b30129015e5bf805716fa15fc528845b000a2bf401c80710e021de460a809596f2145c29b408f800a2bf40f481ed012a2d3a02bc001095a135c2568b7f0116001457e8a510072000466986fb0efe1c9c7e18b2500ae2ddc3098b79195630341f48daf0a8616dc6e98b4102021e0c0568209169d015e256800507c630247f28da300ae3b0453085b1081d015e000903c80871a247f3403f8896004e6908b78802300dc5c0400b802600440028afd001603f4592804316fa2e0c13a8b730cfa25140ab845916fd00465c1828116ce001457e800b01fa2c940088b7d01ae00fc047870b0e961e8411d811b02ae2dfc22c814f0a6a14e2009c50914a1002e0058b7d000a2bf401f801316fe015c1f1809101ca294430a86fd0e3e049427b828100b21042072c057182a0392091c3e314ce3032072cb7d00262dfc02b8091000a2bf401f8b7901ca049439287a51702145c2bf853281cb2de40098b7f088e2df4009805700160f8c27b85151706105c07286770cfa2e145b984b5090209d444b40e596fa2de424d801316fe015c04880d7099e1e643d0853681231104032cc1516f1015e0098b7f16fa035c0028afd007e2dec24480910e161c84092864b0016001457e803f16fa2dfc5bd848900ae294402684f701ae0244387879d093213242958d771a2a2de202bc45b0e5d004e5be80d7000a2bf401f801314a2015c5bd8cf91bd5015e0098a5116fa035c002808d182a2de409484450df61c9c02b8b4f17021644074405796fa01945c040138a52002c1fa8b7d01ae001457e804d02d22d3c0ab8b2500262de402b8b7b07c6039401f8a4918a903960fb8b7c80af035c01f848901222894385872b1aca148427e401382d22d3c0ab8b2503aa2df40028afd170230542c18b7b0912030a005cb7d16ee03bc5be8b7714ea1c1c3c5870b0e422994528848d000a2bf401f805716fe004c27b80e5024606645bc800b182a24c45bd874d123a15ac5c0419994ea1c2c3bd8c7d0e0e123403e8063036e0f6c11684090dda08dc52340e5800a2bf407e8692802729d4385872101ae00fc07280130249015e53a870b0e42035c27d8d0b00260392021c05716fe19d45be800515fa00fc0218b7b0912126432581988087305402b8b7f0cea2df406b800515fa00fc5bc8043169e2df45bc849b16fe110433a8b810afe27742678a510f2a20840dfc14f1649010e06b85850ca6010c3cd41b7893606fa02bc0570cea)) (q (ReplayFast.packedGroup 6 0x2d3c0b480111a42002c5a781bf0002001457e8b7f16ee13ec0248b7b07ba011c5c184530f922b7c24584070eee1c9c7e18b80800300440058b4f0002084468d401180162d3c008814f16f2294433c800515fa00e4009804916f641045bc401396f2004c2238b7e8027002c5a7815300232de40058b4f164a0044009851d02d22dfa009c011164a01245bd8b7900263efc0058b4f02d2040a00bc3771eb1004e0028afd01fa1e1460d80d680232c945bc804916f6001457e8a510072004c34280111f7d004e7ce8b2480231e143c48c1b0e0a24b47ad400b800a2bf40008b8103b2004c5be800b01c2160c56f801716ee35e40cf81ff0e861cac01b8b79002203ea01bc01300162b7c00b8b7700a60f842098f691e5900460098b7d16f20044094844100c900460248b7b07be1bfc63e801316fa03840028afd084a00447a98a50802f004c0058adf17022df42c1804916f6128c0ec848700ee294407780e109921e6c3a2814103fd004e025801700262ddc5c081d900922dec0028afd007e00dc56f80d3091621fc048870b0e0e15ac39581111aca028a01bc04b002e004c5c081d900922dec0028afd00c22de402f893f00ae1cac01b4057802e001457e801316ee011c5c081d900922dec02f893f18fa1bfc038403f807e005c0248b7b00262ddc1ee800515fa011c5c084a303b2018c56f806116f2017c49f805718fa1bfc3c6847107fa01c60388fbf00222942030c00113a60182031c3dd091621fc784847080c3301c01084af0166346c04d8a3b1e8d015e00b804916f62e0425181d90106018c02f8712807f001457e801316ee011c5c0804916f6015c5a080ff0342151401f812480af012c0098b77170207640248b7b000a2bf44e980570afa024456f806101be2dcc15882af0979018602b804b00c22c940ab808e8123122c061408f8096163c2be8017000a2bf40098b77008e01245bd8b81094607640418a5100ba212c38a819f0dfe2e8403885531cc213cc603406180ae15f400b800515fa004c5bb804700922dec5c084a303b2020c00080fd18aa02b4637819f15be14945bc8d2d180d015e02b84d4806f39840ab803701c5017e025801316ee01245bd8b810946001457e80d914a2055c5928b8301fa10f40484057813e12c432f404b80922dec0098b771702001457e8b7f00962d046e980c6809703fc0d085451a1600fe511860e802f004c5bb8b8100922dec0028afd00020b0400b803f14a200445bc84af180e10d401583eb019a012c5bf80c71d1e1b4427d81ed1682156c2a2895a809700fc5288017000200445bc8c07058212bc01580cd00922dec0ab804b168206940f78adf16ea0b1c16682a516e5012e01f8a511702005c0ab8b25014201245bd800515fa06842a2860f0e661cfc0bb8180807f004c5bb8631002601b4160800516ee2e040f9800100962de42578c070056033401f816e8097001457e8047014201c437d82c100922dec25180010836207441085d7164a012c5b9803f00ae12c43448379001d015e0878b82807f01245bd81ed1f96023a00bc01316ee005c52886311261005e01f8b2500962dcc160801316ee001457e801701fe2d0404381ed0f8a2de4498843b00c9005e01f8b2500962dcc13a8b67014e02840098b77170207640248b7b000a2bf4000805716e20b34167822516ea2e1400b8c9b00c21d1404380850afa2b340ff4057807e2c940258b730582004c5bb8b81000a2bf40448057170a0b545ba81f10f8a2de402f810500cb055c5bf405f800a2bf40d382a515bd015e0248b7b1702128c0028afd018a01840f6857d16820684200404b80020b1c16182c916ea2dc45c28089193500fe053804916f6004c5bb83dd000a2bf40238b8103b2020c07e8d651a3a00fc528812b15be012c5b982c316e20aa413e404b84ea2d9c1128056807f306c380814a802700fc592800515fa2e040098d650e561d0c064804b01420ae42be800109aa135c18384b10995012e5c0803f164a004c0028afd01fa01245bd84a303b207cc04189d318de0f0c06980d916e62b7c528804b1476214c15883070275004e2928012807f017c0328a51007e2e0a032c01302ae2dfc12b805f8192017c5bf80d11682021c06e81ed00ca01245bd8b81094607640028afd0002017401c80d900e21bec380877f0f1604443a282c103fe033425884af170a2de41ef8fbf1fd215ac326847481bb068c49840d180be2dfc5c0804916f6001457e80ff0a8a19543078a510e6e1cac0ab8b250b22004a02fc0c9170207640f9800515fa00044e985290b020344528804d02e6017c0ff80d301be2b7c5b985e907ca0c1c40b80e509aa042c3d6405f81922e040ec804916f6001457e87410e6a017c3a0870901ba17a400089d3000a2bf45c081d9019216040688a51102e013429483e503e605cc08580e5810a01245c1827d018a2ca415882a5095e0c4472f8e7d021e24f206ec00515fa29a456f40d180723c8c6408aca8193001457e819f034e17a456f40c7800a07cc0b940ad89162892054ca5f03ae1d9204fc00109ad015e1528b708017001457e81a70015012660a804915be02b45a7800515fa069c005809f00ad028e02e8b2500cb055c5284049815a2d3c0248b77000a2bf400080a316fa038406380c9092e2e0403281d90b0607fc0cf81a10f92) (ReplayFast.packedGroup 6 0x373c05b86730c3e36aa005ce2f005e00747c780c5014e0054373800b015a0334075876f076902ce00e8f8f014e1a9c31280ac814305bc0788dce805f1ba4012801d005e3a9c79e80a1072617ba050c6e30d523f642ae8f8f014e06ec0508b60805f007437480150dc61aa47ec8dd103de15742a986a71f1e02cc1da8195005e02d42ae86a90aa63e3c0538b611d821d6205ac6db0c5e23a2059c0251cc6007437480150dc61aa47ec8dd103de374c2ae85531b5e1aac7c7857d0a862f641d8836f06962b8481f80cf01e20e94612800f0012103c54d869101661eac37f872b000e1df45268a3d1aca28b2059c5770aea10842558bec814f157425684b1158d009600e8f8f016a12c409980b3016a009400e8f8f014e07742ae801506c204243d4853b1b9e04f402a8fe701ee007c5608301056902ce2ae80b5014e00747c78e2f0322031433687a902c602ca05ac015014e189437186e90d523f646e88a548167059425440ad801619cc37140a7804a1574084801d1f1e029c37184b10146094a053cf8f0f52157435485530266027e04f88e881470074373800b0dc607bc3108672813f14ec37c4025803a3e3c2ae80250d523eac2a98fd9095a06e45b0809f014200747c7855d0d52154c2568b171c5e1b842f187b50bd5028600a87670165027e7c784ad002a15741b0861f0ece373a04dc9b300d3280c21f89fa804b1b9c00a802503de06341354025803a3e3c37184b100161b9c00a802308f2188c430855d0dc600747c784b11b9e008e00a8ac304a50076717855d003a008c0d98fd90aae1aa41e880108047157400e8109002a008c38186a90fd1008e00e81330aba04240ad8e2f0322008c35485531fb200942ca8ad702ba2aec1d886e901360d3c03483a300aa09ea012c15f0039008e00e815f0ccd007600e8023004a008c00e8e2f0cc219a2012c1eb02660054561855d0dc61aa42a98fd9004a0ed4065802504220d02011c133002a00745618e2f0aba1b9c37486a90cc2198c2a98fd9040a00941a0401d803a38bc2ae80230dce1ba435485531fb236bc25a81e704320d3c04f85931fca176c19c409f961e1ba437386a91fb2079c717834f0aba154c0348dd30b2a003c004809f02d62e9204fc0411b9623c42f388e08047086400e8e2f0aba027c01180f5096e165412f81690445027e0f5801d013e032c1d886e30d523f642ae85531b5e007473182111f8e02840b485db0b29028601780a10b26339c09740a1801e339c17c409f8aba1b8c35485531b5e0054717825b019a2b847d5864f043e086a04dc0f30aba1b9c37486a905ba154c25a80a0803b157400e83a5070a37d437482dd003615741088209013612d404f409b8aae154c56086a90dce0dbc1d2401d8d6e07cc00a855d003a17dc41885570aa6164c0bd81e70d521ac427986e704d62c8c0c6836f124214fc099816b02d2029c76d85cb06920a0200ec0150aba026c37186e90d523f646e88fb7003a028c55d825f0951029e363892b118606ac45240a38422032c1d88340803b08440f581690b2a2aec1d8801c8137006c25a809b013f027c33940a19c5e1f0c0118d5b1fb1027e10c8209040d026e00d884d096a1574005866d05d21aa43558fd916621ee41a040158906157404d8015013e154c05084ad157d02862ae84830136005404f85531c5e0e2c0508a6f0d3e1b9c371833b043a18a41848f8f01d633c200ac09b071638bc1e28a19030e00541d680a3160a2b140b2874e814715742e08b3a81431574241809b013e154c1c58481005e06547e380b504162adc09f409f8d5213d411786e6813715747ec855703621a8c27984b5011e120200ac015071e2b12049c82511a9023e1c58a6e80cb1d4c6c4406189a2094c00e902909a2094c00e81ef0dd21a1c36f8e550d12074400d840f001e15f429485930a7e0a740cd804500c23514302850312c501865e38b9904022d7200ec5e118f5006e00d801d0aba18f40308552803718f45ab801a80c313b46c3401b803a157400d806111d2166200ec63d003a1a9c596401d8c7a01942e6801d0a76026c208802b18663b6c2e7808f066e007431e80650b9a023c373853b013610446c3863d0d6e1acc82a836b105228c2047c6b7003a18f429d8d8700ca023c00d85cd186604cc2e7809b0822024c02a816f0dce043435940938c7a1adc7b58fde80cb21cc00e853b0b5e167c29f85290266369c186806500e205d45a888de804304cc461401d8c7a024c04d80210d4e006c2cb801d0ac6023c04f8edf1f0a05c47a886e6813f0944049409b9ec6173a049c63d0036165c2b1824b0b65023e00d863d0d6e092c2e78edf0d5e1a9c0268c1f1aa901c646188c5118e3bac46440659156226c4568efd1139018e2698212804f1fb445e401b849618f400d853f1b51006e09980650422018c37386e31aa219a40bc801b00560214045853b0822009a032c21100c63b8c03086e31ac60c4a031c6a71ec901864b08f9b0b6218f482788970b9a25745308371054e3edc32e868914863f8a02fc63705423eda02bc63f07e1012e554837e8093072c07580b2807f092c1f640398112022c31d8632806f18ec19e40139d46257a008c20500171b8c002c2e90dcd00060008fc912ad00060058b4f00022df40028b7f029e2c943728092800b002c0e940018016)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec15d8d91075a0ebc25480ed069e1dcc13280011b5e3562087c5630a761a3c6dc410d86122b22085c6bf0839018607f80608213037c07fc3850c82401c35786a71ece03fc37383b3103e204c20c80eb165503160628022820b3a8c48540ff8cc203fa080ccc7119503fe59d868c80ab196c02a40a9973a30d2001c003015103ee0018c5e815f000c05740f380061eda078c0030de503be0018c6681d305fc50d8d9c81cf010456c893081cb1e4409a850c81c7239c470852f11b50386298869681bf18f426e82ff046102961d5820e81473a8c49a409f870a0d4a04ec4e31b6a3aca041c81912e902061fa8b8e80ff359c020407d9cca003203dcb370ca22cca00bc6eb0d0500367b480408007005c7668133000601fc041800d0fe6360c03d400d810200340018863107a03ec009400d9e2e005a001c00d0006038409980070fa61fbc6c68022801b0034070807f00fa027404f8805070a03bc3f28810813f02746c68017013e0274003846916a63a24009409f800e1ffc04e80e11b1a1ff204ec00d00061f541c280ef0103000c3ef87db01e21f8a006c003001a04cc50f87d2801b00340998007143e008a006cd8d001901ee09987f0801b0384099800c802f03fc070881500061fac03f807d035e363408b88751cc621243f280e68007000c00b807b0c460204449407b800601ea040c003020101ee03d8864802f000c00b880c80f7000c0794017800604cc50f87f880073c5c001400d943e1fba001c6b5010601f40408003001a005c03d8ae50f762c3c6128f8d1ebe027c01681130c4e0a7a03dcec9001a000c35a807b0bda1b14587809f0f7d01ee00b800d1762309200bc00300fa020c03d808115ca0a5c14d87bb002e2c3a03dc07b05360034765407b801a000c2f6809d00f63b2a04ec09f1d921ad436287be80f701ec3b7829b0ada17b425a8185165100361c986b501bd000e1c986b501be000c09980e307261ad403f8083010200342b38d5714de0aac7658b42801b01fc040800d10d620246ce87f2801b01fc04080e9100d000e071809701320e4c04e800d0006029403d807f0106020407c81051d962d0c15482a501ca2cfc0518b450b7e06b411e874b0ed20bcc76188331b3221b2072c07b01c604141c98099012e03e403f80830102039442f8a2710f5041604c849e82070df41d880cc81cb01ec1c98099012e03e403f808301023b2c5a182ab1aae039207ccd7b05360ca41be83b30129039603f80830102361442140e3837a0e4c35a861b0dbd03860708e5101ce186c072838101c5039607280e100fe020c36f89210ac621946c1884881cb1b4c35c86d7109203943f580e100fe020c03e87e51b061fe443286bb12410396070807b00fe020407c81330ff204044498f370d4203943c3863b05360e9a080c1011b2e2202080c07f0106020428f8a2710c903e607c80e081ff2194079c07f0106152c273885881c303cc07080ff10ca020c5fb885881ff04cc07f87f3202a287c40440ff9b7e14f407dc07f0106360c5fb883a81e7038403f808310ba213c273854a81e33bac3eb40ef8c36400a074cd9d0fe1039e09987f881cb367440640e1826631043fc80e101c7287c40640e182660e041e480e1110e1faa070c7f900fe01f430d90030fca212206fc61b1d4902b635684f109da13bc06a85df015a00ca06ec0b3004503666a9802281af229c48481f912990356018863b0b7a0352068c08901a1035614c80d081a700cc535900a81a318bc38d8632809b144c0268b8c819f159c2c5858703e614a40e787dd019702345f140c9a03a22d2063c63f15fd0316643800a8187322c0d08c908097063402540b7872629ba05ac54d038d02ce1dd8c8705d608d47e982b6815b0e4c09c40a7870e0722051c5af2009028611f8232813f07bc42b406387260c8a00cc5b50031018631e8e6704961b3c26e8757060e2a0c7fa814280bf407c44b405580be225a017cdff07fe167c216402586060db4125835880473a8c466401d98a219fc24385c4802b1adc75740118dea0f0448c400b9d4623f2003c0071cae394c3388a5b05221b2400a8e2f0aba094c0f78dd1019a09ac0058bd90022154c279802301d61db2008c0070522296c1298e570d92004400a81ef04d60dbc7178e530ce203340058dd10dde29dc677801d0da628ca008c025000e0a4436480151c5e3cf40088ea7005e1ac458c8fd8805f00bc00387a3004a394c3388a5b1cae0a443648e2f04a61f440f786d7160900be01280070d9238bc14880111d4e3cf400a855d1632155a012c55d021204cc0038e530ce2395c5b682910d920054717815f0a763e3c012855703de3744066826b018a03ac0c68055056900960038b6d02be3e3c52d86c9004a1a8c35887d0804b04cc0038a5b1cae2db436480151fb207bc1358887013d008e0038e570522394c717801d8cd23e3a005c0f301ee3e3a003c007003a14fc3d44007803a3e3c0038fe70aba001c0c880251cc604cc00e8f8f014e00545618023030e063c051869f00c1001e017801d1f1e38bc0318e2f005e00747c780c50aba1ea421980251cc6029c2a180b300161aa437085531fb240fc6e980ad001e0024050816d0afa373c20780cf05ce2a6c0f28007162a2e7c5b18af3152a069c4344007894e15dc3d586ff000e28b406a8a3c815b) (ReplayFast.packedGroup 6 0xf4002803915b61b4c3198295008e26cc15489b913b600ac4f182c51406281c25080f5141a27340ec833e808f0aa425883f520421aec35b86b5097e1b5436b8cf315ee17e4064400580860024134869f0d42016481185ff0d6a010401e84b1000a19ca01ec9d715cd0026007809b0086003c03e8009136604ac0948269007a05644e1802b13c6276c16280db00ba05ac66989cd0df607540798a0d09463054503400980fa010c007802b0d6e1ad422b800908a6029413485d71362268c0ac899f1eea05ac4ce89a101fa075426a80470afa3aa460a83d9135a016c04889a50552266a03ec04300fa26a2052c6b70d421a7c35a800904d217ea03ec2690056277c4ea82c5001e04ac4fb805d01b63dd40b589bb138e149c37d89f9182a04444f940438086269c4f2805913d6408c4f3844b001d01b634f82268087269c4f58457001d00ae007802b00da04d416e807d014a12dc68b80bf1352038402187c4814b04e403e81350d6e1a8434f86b50bfe002434480a5026a1adc35a807d00121a24036800f088604244d7413580da04d409e86b70d6a1b4c09d8279027e0bdc00489ea827f04f435a807d13ae010203ec07d027504f6350869f027217ea09dc06d00ef1adc35a86b900ed04e603681358d6e1ad435c826f00ef103c0cd89a880db1adc35c840f026a3054036800f0d6a04ac09485410afa0c1c187807708ba03844fa4077940e282403b89fa826b003c35b86b9025f103c034c06d024e01a2095c45f206d04a64fb84571415026e04d8127824e0fdc4d54127887a112c4d4410984f227a2072c9ff08962822070c457089e26ba05fc6b70d72103c00786b504f202c613089e4814b003c35b86b913fe113c4f8407d84f227aa03cc40f13e9015635c86b70d6a066a015c0bf005610bc36980bb0162003c36b830717ba136413a90448043158c072400f9d46003a00ec5a30039003e010800f014a229403c89070726190402a88f5054602ca02ac055128a029445283a912860384192807c81c3029445280550ac2063450a80e11272085c46d8b0b08d208542c640e1814a21cc45240a581c2250c007805f01490386052831b00f2241c02a89450c222cdc4958331022e247c070893919a214a46d18b0c81c3029418d8b3712560cc408b891f000e3e041c18934814b23d446d800f070a0c6459b892b033e209c32080a51272158c29d80e5003e0a5c1228262814b19041c28079120e01544a281f9065e08d41e083ed05d6250c7b480e1056d01e603c88c300aa04244a1800f014a017c47a410980aa251400780f99ed20db4070c75b008101560078055021102562d3810a810f021c7518966810f3a8c09988d30be222e40438cf30b860cd2043c13311a616fc04380e1001d021e4578b5311c9021614d83870c76021415e876f060a09240438937011603e2043c29b070e18ec04282bd04921dbc1828087012902161c38085012e026407c80958312061404a412580ce21f2049c3070c7e0e4c5ca8ace80cf1b14049813300ce23244628eeb1185024e0498125112e092c092c1250d8a019c007819b186d0496362809d000e369c36480410d7a23845c9897481271b1436480410126019c0998125119e234c65088c2824b1b1404e80930d92010403381251b9623ac65088da8127027400d800702661b1436480411b4e024c4cc88d51d6a23c2049c09d000e1b143648041003604cc09388cb0126234c52e88c4824f027400386c50d9201040928dcb11c63bbc46e4125813a001c3628da70d92010403383191c9e254c4bc8eeb1285019e04e800702661b14364804112b6231c4ac88df00ce259c076c5a71df9019e07686c511be04cc03388c681db027400381330d8a1b2435e80411b4e231c46f8b9312c5039e2b280b6813b1b14076809d11be237436280e707fa236a073c6c5186a238204ec6c50d9201043538125013a251c097862b12c5027609280e701da1a9c04e80e7025604d436286c90082138c0938319025210147278952826b04ac09286c90d4e196c31b862d1b5e1b14364804101da1504207800f03362f4456c842282571b140738127024a0c64364804101da1a9c095865b0c6e18b46d78541081e003c0cd86568257138c0208e4f13210496362812505f9048e35386ab024504a60768c3481cf049c18c81290d8a1b2402080ed0d4e25644a480e707ea10144ba812b09f2174411a8b9a81cf1b144a486c50d92140c455851f01ce25d2094c1270d8a1b2402080ed1b4e04a44ac88e1063213f4095c94907ea10144ba85f31c9e25e2094c6c51b4e03b409488df11ce238c46e856b09fa0fd420288eb0be6301447741298d7a1b143648041024e369c5c9812b0d8a03b4353812912b6258c4a3856b1c8625a4097c24b1ec904a6362812901463bac4a541298256049c18c86c51b4e1b2402080ed0d7a1a9c2b5812f129e04a409a865b0c6e1f8431641359c86264a094c1290d3904be362812702560c646d380ed025e1b143648041026a18f47278953146a266209ac6a7174504be3628da701da25aa095c1270d8a1b24020897d1dfa16842d3898713161b144be801301da3ba42f941298b42169c4c841278d8a04cc01188c9118e049457a88ce824b1a9c80341239b4a1b843fa411392f217c46e440ed8d8a2c2a000ca5b06ae3914020838b0606)) (q (ReplayFast.packedGroup 6 0x1bc4b3840509ca0b9427e40978ac201644cc8895000e0e1c04d85610322169404b81f312a6262c50a82e51e05025e2b0818d070e07f40e580d3012e0aac23b8102819f01bc08889991316254c2618009070e0d344bc856b0262033a088c13311a62664477806f112a15944a98469022e042c14887cb00820b7c5c88b8b0a32259a085c565070e042c1d983b1155d042e50e86e91cae0a4a084c903077a07cc1c980b30db20f1a083cf3d00110346276800880d300ec3c3803507de0e1401a829b00d102b627684ef0d5a18ec06880ac8203290400440e78aa6002206dc7c70011020e176839880fb0ff4007406f929e039c4c3808300fa067c06d8567026200244ba84e70ad630144c8808511fe0e4c037858881fb14a465b800e80fb01f407382d7130e253c4ba800f0a5e32d207ac6d9107202ca073c0e7116a03d409988cf12c6047c23488ea81eb001c07385630a7600244ba84e7116a01f448980f511fe05fc37b88ea81eb04cc4678883070a028c47589910632393c5af804081cf15ec041c975129e258c775800e80fb19ac03e84df130d01f609988cf11fe0c6c03e80f501b622d404180e681eb0024079835517cd03ce000892e81df019c371407d8cd60c2c4b08133119e23fc03e899112ea395402085a701de042c4b140ef92ea157c2b18009130e15ac4c883d512e9039e59b896281b7036c47f838d12260e2409988cf01b623fc1c689130ac20f3a06dc38d122615840c68387068e0e54199406f916a14a403788cf008a2f8406d40e58d521e3a06dc88306ba159c6d18f150a26148c05683f5011a0d54249406f80de2812041c993129e020c06d80e188c617da06dc133119e1ef41fa8be11481035641c8c8a819b0b5c78140bd817a003a064c3850bc902fe36c83f281773a8c48640b7800e0022001c00301cd02c6001859a811f000c04740ab800602da052c003211d028e0018a6e8137000c752409180063d1a03ec0031f5d01e600187ae80ef000c0554069800633ba02ec0031ed5016e001810680b3000c74140478006202a01ec0030dbd00ee00186b2805f008c44d88bf1f462322004cea300110086303800e801300bc0518009004225fc01d89848013252c010897f07fe08d400483930c7e0c1c15f808d111e1252017c8e302660402010c009005e0ea407f89850042260a017c24b007a184401080df130900867b480410496190400483930c8a3c4c14382b705d61a0430380a28013002402e80a28013016402d802f12fe219c004853b004100be02c805b008e261431d894b01461824017405980b2016c4718319115a00244c18b3712b601a44bf896d0d8601b623486031e3101a6004805b115a01644718319166e256c4338469022e051c2068f930ba90196260800e80bb016c4b688ad00b2256c6d3852d16a1016e78b800880b304cc0048f171195011e72a800900363c5c023897e8043035401040558a760082004cea30011011e02a80a280130024023897f0146395402ac04115b2252a023c7190011010e262852f0b1900f644b898280133a8c004402b870a1ee41be831702f601941974009801200ac487897d130a028c58f852f12d900ae75188ac8013028c751802b12fe002401dc60912960ffc56c8e730082296c4c1402b86ae0b8a004cea301822612002cc430081000e00280030daa1b5c369800f02da058400489bd09fe114c01d4009800a000c023816d00121b54015803d0b2e409201ec6b90d6a1adc4b189cf1416170c021402b800a000c02386d300561b5c1ab8271056e05840aa816d0012003c36a86b70d6a1ae4351803d139627844e089d9068a27bc6e885970aaa3ff416b8da71b89011e13b8002808740cc4fb403ba06626ea004c00502ce000a002c6b70d6a1ae4007840f0161000e35b86b900ee003c0018005081e2802002c003001e01dc002812b02510016690800880071ae435b840f001200ec0218077000a015435a86b90a82011c00184ab094627f44f98daf0cb232aa001c16b138e011c26884d30056277c02e867500b227f44fd80bb000627b417480cd03de271460a89f30a8a1e0c0b289ba80b300ac3698b34808f01a4007404380ee283400786b70d72115c20789f8807b14b480d403b80ee1adc35c840f001e279422b89ea801300140159046800b003c01d802b04fe1adc35c8009007a26a400289af082a0f844d58443136500f60028009135e113c4d94009800a002401e89f501c2282201ec0050012039435b86b9007600ac3658cf480132f24004803b80762fe401e802b0dae1b4c15b403d845201b401dc043007a001402c80470bea2824507803b13a209a44f5403b8d6e1ae401d8451081e27ea01dc03b0cf60b247554047800a00f40234059807a26ca023d045001d010e01e802b13c500f601e80050d6e1ae400780e108ba01e201ec0050d6e1ae400780e1008500e627d8c90800b00e4002800f2066049c257802b0dae1b4c26c80eb057d00e602389b3141600e401e404780b228344d98047000a00ac4f189d1139a0a145078159059212ac07789c280b326cc00284b1001e00ac35b86b904fe04bc2fa8a45006210da023c6b50d72164c2a04043881e26a201ec00f0d6e1ae422a9030807312bc0078d1702550026015827e800b1a7c3738043001209a434f86a100b2408c2ff86b50082) (ReplayFast.packedGroup 6 0x600988d5000e000401280d1007e023c46980e700361b2437180e70cde0282012c8c50026235405b802309860edc00388bf11361fdc46380670dc61b9c32188bd072a0514341831f1a220d8c161817d012e234c012805100de1ec462884670e2d014605b864100a1009600988d5004a12fa04bca5b002623543718643028a3cfc25f4001918a001c45f889b02fe00bc04b8563118e019c76e88d31a8e1fec45e8007117e0004033838b021a0b6c1e9409b9e7e01ba04bc007117e05fc462808f11a623242738c02805f001c017400f8a5e003a049c609001d02262a185688013155400440878aae002203cc559001101de2ad800880e711ec0044061830e002202cc47d0011012e0c68008809313cc00440478ac2002201fc55f001100a62ae8008804b009407c401d8db61b640244007807e0014462800700463a040238007004600a403788c50026235400e8f070f79007600e86c90096190c4e48013000e008c46288d50abe13b450a88c11136334444287bc809700fc002802900de3144023c01d0d92004c46a88c5000e008c01f8005070a1fec231846d0012016476a866b1182334444d82551e62158402586b1008e0aac14b8079025a2a8a02cc8c5007e001423680e10011014e0fc8fb2803b004c46a88c5007e0014014806f008212fc00e4007918a00fc002801311aa001c00480531dde0102029c8c5007e0014003800908da00a455a806e805300a400640519192231c76a80a880531904462801311aa00fc00283850c8a0144463824b00b2008c2618a5d001239947618463050e012c13182bd00a6023401440598026235401f800500af19140038a5d0011014600988d5007e0014320838506e2008c039800e807f0d7c3218a7b0c760e1401f88c50082004c46a806f097e2e440a28f0706e2008a018c6411ca601bc02087cb003b191400e402d81b2409c011402b865a2da40fc8c3907820e54175802b050e0a6c0028ec300823da40378f0100ce1baa014c7b1003f3e54037401b88c6399402040138026031c00f801b1de9007e00d85d31caa006c007801f0c7e03fc02c80291e9603ac05f82351d4601040028e0500dd00a672a8d630fb20144374401f92c2249407b8ae080273a8c00989230009004e00780131caa0c3430880df00de010400f802d063e00a46e3402d95b223da014ce55008201bc31f801f018204cc01488c90b9202ea014c06f1caa0104302801b1cea139c004809b200604141cb8060803f2b6446e40139caa0c3430880df00de010430281330182169c00f801b0dba0114014802d002622f4473880111b2038c18d881b16de1a7473485c7098e12ec2b784e909d6100c11b828901f5004e0378e55008204cc0098ad91189004e72a80410b4e2e240378e550082011418380c10036138430285a716b61b74718823500ae004c12683f50061015e36e86050b4e0b440828e1f0063142c288816302ca09ea016c6050b4e22fc46b8e751cd205d428c88f8805302ec470897305a223ea00fc63f1caa2fe417f82b30972395417f8265006200b4014801f17f20c1c695876c80373c5c72a8041000e006c09988c500ae0014004894901da2372031c9491dfa237200dcf171caa010400d806f15b2003a02bc12510fa18dc003865b07ae1a9c087862c80a3015c02883cb070a18fc687405180ae0e1431f88b300ae01441ca80c1046a0ecc1d8809d0bb2001407f8063070a2f4c049406380de018c41f806080af0c1c02b40618026041461c88a880af01441ca80c100c201dc02b806280ef003c14d80ff00de0ffc030800506e60b840448051070a18fc04380570f920ecc801840f013a2b3c6a8854101d601dc05e40878c7e20b415f40618536001407f806f0b460a1c0288395018200240308e2700c7035c1de890880c30a6c00280ff00de0b8402883b3079601840cd80b9105a018a030c3b300c1014618380510c7e01741c282fb19fe177434a4051860e006c037805900a20a1c14d80052026208a030c39314a60ec41e5809d159d010e0c58008802b28540044005802a240c002866b122d00564bc80971172021c4c580151f46002200ac04300c2001448b855f0029010e09988d3012e021c021898a814302c42404087812e001448b813311a6003c4bc839b12ce17c46d64061800a245c26f813311a6025c45c806f010e001448b88ef06322c441ca83ab12060d94026c17b02fe036a002c13311a6025c45c88ef000a2d4c4b340438226259a002c13311a623bc18c8103009a262c4bc86c3000a01644cc8979012e22e44c581f90086003a002c979012e22e40fc855f0012254c273856b1f662664030806f1872371c002404d91de042403789790d86001c00484e7012e158c09988d30632040c44a83311b8e045c02082910d9214ec7c080c9014240a473f804d0a0104262b181030c82011a081c1031316025c45c80070012240c0bf86f711dd040e04b88b903f2240c70c88ee812f0e3448b813311a6025c1278108819f07341758ea10dc5025e04b81030aca016443980ce8207025c08180cf1426019c0888eb7122d0446081813311a6025c004898b019e284c4b384e500ce19044a98999070e224441c88ef08d2331c1de89b50236048411a81f503f60bac17682bf1ed202340208d8f171216a4232410392a6025c00480ff0796))) (q (q (ReplayFast.packedGroup 6 0x660048949129a035c10b800f0b1900560048133000e001400a80b7007a00b4023846300560062027c469113900ae0048133000e004c1c8802b0fda1ef473288a9198e0fd42028041046a359c0374047801202dc0168133000e019c0098047072200ac5b487ed198e08d402980e7009e01da029c0070632002445484e11c9e22ac1238041185630d406683f51acd013e1c286d9136a1b9c1758377056d011e0998007003300646e4846911c1006623488de802b001400a80090266001c044838500320e94037402d826600b200cc01300c500560048133000e001400a864100de00f42368018807b012c51c4019992a03ba00ac385000a00f400c8014805311b40998617000d006623680ef0c86314452e8096802b004c4aa802911b9004600981330c76004400c8007070a24ec00a80470afa00e401e4047801204cc0038a7b008e01bc02787cb00b1013e0048133000e24ec00988bb123201ec4b44015801204cc0038a7b0082048c009804f046a0054034806e803303cc00888f700262414479805b11f6006400584c30ad615241b3805302f607cc559889e8033016c00988f7026622fc407890500c201bc03287550ac6045c00c83f500aa123c14c832080c3004c4828061022e051c1fa8a5b17220102030c1330eaa22fa02dc8f7026622fc008806711f2139402d800b0006020403c8b4b00dd016e47c801311ee241431d809b0077101455587bd0ea20102008cf3f00de004447b803b0082016c47c8133117e004c482803f01a2235c5c883f51cd5016e05b800b185623ea01dc63b00de004447b80b70016004c48286650d9216dc39e8773006e118c01d88f9080a1ef201dc13301a200ec195805b0921004603780b7002604cc004800714f601643e58011016a23c202cc133000e01bc1658235038e013c175801100b211a446e82d911cd016681382d9009500ce1c98032806f01cc01b4043841a080c5588207149500ce08a8d07039e010c0308207013228dc3b980590065025e006806e80fb034401f8e108097251c08f88a6809302dc024857b12d1012610885650b2e14a403e402982660074000802900960124037404b863200740258097166e229a04bc04b080a00a42be8039000a11b477c8ed70cee3142025c319005215f400e86dd0db222a40828845128e331c1988039046a08e408c8005170e168c2368e27179a0a1c1fc8f0b057901260248cc7046a1b6401a80050096251c2368e650139012e18c84e500950126099801d072204cc04788d4807300e401a806f003a012459e896904822bda024c01d0092229c4a38bb300f623da024ca5b009208dc11c8235003a184452d80410f962e4416f841f07f204dc454884500520c74078875f051e2ef447c8635013d00e6099803500de007448480391222158c0148b690516041201cc91912120074450803500de00e4479809719ee041204bc03f1f4602ea01cc90914f601043e58a4705be08d40278104806b04cc01a88c1112e011c80f88f2806b007401a8133000100d602f80390b62413c00e80970112029482883ed006a016412140a5803a00e404b889f11f2002c5ac88fa812f00e400e803f008e227c47b8905001623ec2b58052808f048c0344039808e00e42b180670052007403c80690103227c08f88f880d316c40348eed07d901e62d88331066a0c5c11a806904ba020447c40478266007400040398266007402f8000803b159c09986dd00ce025c00e88c701ea041200ec0470aca1b640048079026602440098d4f1bca118c002873d008200e4062898d046a2aac00e40398db215940238567026601e46a7846301223794002873d0082025c00984271daa321c01c8235112e01bc5c8842a812f011c2b28567001201e4048800b11f20d44213409182661b6400486dd118a23dc4848c87046a022e5c388dc810b3244645811702f6151449381c480f3159c03386e7072a04cc2b280470db2002436e80790ad6244406e800a80f31b6400486dd119223ec05980ba80bb04dc734404b9c9e0272024ca470081007644b806e802b168452388f10d3225ea004c0090af6002403386e30c8615941c38e1b0f1e024402e80b700f201bc04285a30c22004c1088ddd014e066c20784b11ea20074085837502ca38b40528ba717562c9c2928948801302140998007002602441c380150152012c0238009012e041c024808b193e034a054c06f00c7168c050897b129225cc4ac84051d7d005603c83ab072a024403780850b4604cc003801306ba005403180a1017625ec42a88e1129225cc1dd82ef198e11b41de8c51044a07d432387228143139c050846d0a8e330c2b588e68143330c46e407981420a1c0428133000e024403783870152012c023837b0d6201e2054c06f050e018e2d18d8508da018a050c38714390216042800480f32bb403c409d9da60102048c38701fe02841d48133000a001c32080911ed201042d3809d11ba1a644a440a1870e011c1d2409d88da2974322802e812f012c0238086811f11a4478407d80fa28fa028c3f507cd00be4c68bf712f5009601f80e680230bac18383030021006e068803f0a19000644d8007117e004c46a88c500022304047802319a200bc012805102f6006c0044051800223040038051117d023e05b817f00a31bdc45e402581a23b5200dc03f1da9) (ReplayFast.packedGroup 6 0x2c00880671e061b9c1ca80c2801b000c007857d000a002c004801100ce30ac03786e30c860032008c94704ce012c61e4009871a0022007c009071a004c00280070266235459e8c90801b000c26186410012001c002838b00ce0d7434182eb1f26017c494901f056d002e0038133000a019c001800900262564464894912f6130c5d980cf11550016004800b000a22ac003813311922c441ca804d19150016001800b129204cc464801312f6130c00483b7033e159c18a8b31015601bc00285a311c2331c0188643028a1a0c30c85c3058631d424a400b8006003c001857d0026085c004858d03e624ba004c003001600440068133002a2304464800f002e034400484631e0607e444d882f07ea1ef2004c00d000604cc0058011002a23240048017801e28d200ac00300160044003801705b200840498041002a01ba00bc0070636000c008800d001615f41988117002e2fd405d8a3501a204040288024802f000c003801106360cc408b800b0986003400b8101003214a47818e4319a228d40f983b9010a22aa00cc00d000e0c6c19881170a26143c36e86a901e9005e001800700220c6c19881170016130c00683f50f7a118c00b801b1dae001402f806f1722010431d873c802f0fd43de84630a5214147818e430772322c2a280248023000c2be8133000e004c46289091292085c007881b114e024400888dd12123df40034011872616340f983b9078d0036001857d001a00444a38267186a2522008c3f5003e00344a380030afa0044003831b0662005c0028c87023604844848835002616fc11b83fb01e21cdc46e86f71c3202a43074017801a0044003831b190e08d44a38b371212011431d808a801b0034001800b0986001c008831b0afa0cc408b801712b2152451a8fa306ce05ec12381f30039005e00380030022321c11a800d0016130c00b800500be01bc31d803a802f3b5c23683f5080a399403f806e801b001c0088003002e04146438235017630ac295800c802f001c0018019002e22a416888de802f006400380110636000c0058023002e3464143802703f207ec0fa87e70662321c04183bb0242046c3078235044a0bac39b873b0e720ad40788763015e0234147846f1b1d009e1de80178032000c00584c30022001c2be80171e062ecc1234023800e004400180190016130c2be8c8b002e3c0c0d58246802f0e54033800b0772005a00ec01d0229006600e80030016001c008831b00ce0cc408b801902f6021c2318d8f011a07140f988888033001c008806701a9004609980708017000c2be8133000e004c4aa88d506360cbc11a800b12d225ec2158cb1001b30d403783f504ba359c00280950081002e005813300262354003835d01b605ec3c98c8a8017000c2be813300262354003831b0662045c4aa897b005e3e8c23688bb000a007402285890a5210ac0568f148007004c001898d001601244aa400b8006004c099898d000e235444c8c91022e002c1c840038006137c008400380060044002800d00de006405b846d18a2190c32280468033242400c801d000e04cc4628019072623741cb83691c31006605b8007114e05fc37b88dc801b001c0998873001a20dc4628c91022e002c025400d800a015c00640158c82064a008c133000e008c64382350022005403786411da6008402040158022004c42040118266008c0038c871922045c0018005002600442d18e7307ea04dc4b980a10201004611a806f0c823b4c02086450031000e00a81330006008c0798911000e18ec6488117004e01bc00880410f9601745c880d1007e39b2013c1330006008c07980071922045c00a8877002616c401a8037004e010c01940278026000c00381330046324400a894d007a409a00ac0070266000c011831b01e6004c00a804112e61afc2738dc700de00d407480450749006610b80210cfd005600389110c7600463329017050e2fec473400394b6000c09980010082000c05b80f3000e04cc18d8011008a05fc79f806f002a32445c8811707ea1bdc0a38026802b02dc03a80ba802318ec00980a306e200e2005c53b0ac603947c04009807e034407340078022001c47b8013000a00240058905098600540208ec30c8a214414386830f960bac037824b1f2a032c15a4015802624140028f6900de16e40498e728013004c48280b708da399402086c91ed2288403740078cd6001400a80190266001c0048013011d002609980070012013c015846911ba00b423680291cca190c023ce53008100b609980b701b22c6c0bd80da805704cc003846911b1006600a8005022e00240998007002600640158047005a25cc47088ab0176130c07e8cc703f2006c11a83c108da3b5c1758d8f07ea023405f8512808f22ec4c6891901fa006c236802e805b002400c802b002600b401e846d09ce2fdc60181a1116100f608b80d1007e14441fa8217091e118c073402d801204cc00380190056045c1c28013005a21c448888b111ce331c1de83c1023a0c7411a839d073e0bac177803d01a200fc28883f5042e1254247808d08ce11ac15f80fb0c8208dc037403d8142337c2d585ad0ae203ea016c4c31e060d9c03e402b822e00241c280b706e211b4320806f1b0a0a1c2b1853b1f0240a43588846803304cc00383850026252446e86c300320dc4036864100dd)) (q (ReplayFast.packedGroup 1 0xe0098005001200344548003001e001c2be800b00220c6c03386e711be0e543618d11192206840358fb280270014004800d1152000c00780070afa) (ReplayFast.packedGroup 0 0x306b60002001ce450003000c09980090001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28038 : (runProg 6 (evenMask 217) (s28038,get4 s28038 0) p28038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h86 h91 h100 h102 h107 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u57 := Z2931
  have u121 := Z2932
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
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s28038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4361 u60 60) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u12 12),Z6638,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1726,(R Z2664 u116 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4687 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6854 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z1920 u102 102),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),(R Z5579 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,(R Z7133 u28 28),Z1217,Z1217⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3355⟩,⟨⟨Z621,(R Z5830 u60 60),Z621,Z621⟩,⟨(R u126 Z1530 126),(R (R Z7594 u28 28) u111 111),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2461,Z3644⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4499 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z6738 u28 28),Z811,Z811⟩,Z1770,Z2749⟩,⟨⟨(R u7 Z305 7),(R Z4989 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u86 Z1103 86),(R Z6879 u116 116),(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u7 Z1990 7),(R u121 Z2951 121)⟩,⟨⟨Z460,(R Z5664 u100 100),Z460,Z460⟩,⟨(R u121 Z1268 121),Z7195,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2204,Z3415⟩,⟨⟨Z653,Z5970,Z653,Z653⟩,⟨Z1564,(R Z7725 u116 116),Z1564,Z1564⟩,(R u57 Z2509 57),Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4571,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z6766,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1823,(R u126 (R u86 Z2816 86) 126)⟩,⟨⟨(R u71 Z327 71),(R Z5350 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z6897,Z1129,Z1129⟩,Z2042,(R u57 Z3033 57)⟩,⟨⟨(R Z515 u12 12),(R (R Z5700 u60 60) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1340,(R Z7322 u28 28),Z1340,Z1340⟩,(R (R Z2289 u100 100) u107 107),Z3470⟩,⟨⟨Z692,Z6218,Z692,Z692⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2564,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z6819 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z1840 u164 164),(R u127 Z2859 127)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5479 u60 60) u91 91) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z6964,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2083,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z586 76),Z5774,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1464,Z7470,Z1464,Z1464⟩,(R u126 Z2384 126),Z3522⟩,⟨⟨(R u7 Z722 7),Z6518,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7821 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2629,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4391,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z791 76),(R Z6682 u116 116),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1735,Z2678⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4702 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,(R Z6860 u111 111),Z1038,Z1038⟩,Z1928,Z2914⟩,⟨⟨(R u65 Z422 65),(R (R Z5606 u60 60) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u86 Z1222 86),Z7147,(R u86 Z1222 86),(R u86 Z1222 86)⟩,Z2180,Z3373⟩,⟨⟨Z631,(R Z5845 u60 60),Z631,Z631⟩,⟨(R u126 Z1539 126),Z7613,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4514 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z6744,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1790,Z2761⟩,⟨⟨(R u7 Z314 7),(R Z5019 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1108 86),Z6885,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u7 Z1996 7),(R u121 Z2956 121)⟩,⟨⟨(R u76 Z469 76),(R Z5669 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),(R (R Z7255 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2242,Z3424⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5998,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1582,(R Z7744 u28 28),Z1582,Z1582⟩,(R u57 Z2522 57),Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4583 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z6786,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,Z1827,Z2829⟩,⟨⟨(R u71 Z331 71),(R (R Z5388 u60 60) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6910,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2052,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5723 u60 60) u102 102) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7375 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3489⟩,⟨⟨Z701,Z6322,Z701,Z701⟩,⟨Z1638,Z7777,Z1638,Z1638⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),Z6834,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1876,Z2864⟩,⟨⟨(R u71 Z363 71),(R Z5494 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z7002,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2097 57),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z590 76),(R Z5786 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7532,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2396 u102 102),Z3547⟩,⟨⟨(R u71 Z736 71),(R Z6550 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z7828 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2635 u179 179),(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4431,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z6713,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R Z1760 u100 100) u102 102),Z2719⟩,⟨⟨Z269,(R Z4713 u60 60),Z269,Z269⟩,⟨Z1049,Z6865,Z1049,Z1049⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z2928 u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z5636 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z7154,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2187,Z3382⟩,⟨⟨Z641,(R Z5858 u60 60),Z641,Z641⟩,⟨(R u126 Z1545 126),(R Z7628 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2495,Z3666⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4535 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z6751,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1814 u100 100),(R Z2769 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z5040 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u86 Z1118 86),Z6889,(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R u71 Z2013 71),(R u121 Z2963 121)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7275 u111 111),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2253,Z3430⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6014,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1594 127),(R Z7750 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2538 121),Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4602 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z6808 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1831,Z2848⟩,⟨⟨(R u7 Z335 7),(R Z5410 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z6922 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2064,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z578 76),(R (R Z5745 u60 60) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7416,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2339,Z3500⟩,⟨⟨Z705,(R Z6394 u116 116),Z705,Z705⟩,⟨(R Z1655 u128 128),Z7799,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2610 u116 116),Z3955⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4665 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1004 84),(R Z6842 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1893,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z367 71),(R (R Z5506 u60 60) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z7017,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u121 Z2119 121),Z3319⟩,⟨⟨(R u76 Z594 76),(R Z5798 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1481,(R Z7568 u28 28),Z1481,Z1481⟩,Z2412,Z3606⟩,⟨⟨(R u71 Z748 71),Z6602,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z7849 u111 111) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4470 u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z802 76),Z6723,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z1764 u100 100) u102 102),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u86 Z290 86),(R Z4724 u60 60),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1056 86),Z6874,(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R u7 Z1981 7),(R u57 Z2946 57)⟩,⟨⟨Z446,(R Z5650 u60 60),Z446,Z446⟩,⟨(R u57 Z1239 57),Z7163,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2195,Z3388⟩,⟨⟨Z649,(R Z5869 u60 60),Z649,Z649⟩,⟨Z1555,(R Z7710 u116 116),Z1555,Z1555⟩,(R (R Z2504 u111 111) u128 128),Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4554 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z6760,Z884,Z884⟩,Z1819,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z322 71),(R Z5052 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u86 Z1125 86),Z6893,(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2030,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z484,(R (R Z5691 u60 60) u100 100),Z484,Z484⟩,⟨Z1322,(R (R Z7290 u111 111) u116 116),Z1322,Z1322⟩,(R (R Z2268 u12 12) u60 60),Z3446⟩,⟨⟨Z684,(R Z6094 u116 116),Z684,Z684⟩,⟨Z1614,(R Z7759 u28 28),Z1614,Z1614⟩,(R u121 Z2548 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4615 u60 60) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z6813,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1835,Z2852⟩,⟨⟨(R u7 Z339 7),(R (R Z5441 u60 60) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z6939,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2079 u100 100) u102 102),(R u126 Z3207 126)⟩,⟨⟨(R u76 Z582 76),(R (R Z5759 u60 60) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1438 84),Z7454,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2346 u125 125),Z3506⟩,⟨⟨(R u7 Z714 7),Z6434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z7812 u111 111),Z1659,Z1659⟩,Z2618,(R Z4078 u102 102)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4675,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1013 84),(R (R Z6846 u28 28) u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1909,Z2885⟩,⟨⟨Z386,(R Z5549 u60 60),Z386,Z386⟩,⟨(R u86 Z1210 86),(R Z7058 u28 28),(R u86 Z1210 86),(R u86 Z1210 86)⟩,Z2145,Z3326⟩,⟨⟨(R u76 Z598 76),(R (R Z5812 u60 60) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1495 u125 125),(R Z7590 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2426 u63 63),Z3633⟩,⟨⟨Z774,(R Z6618 u111 111),Z774,Z774⟩,Z1718,(R Z2660 u116 116),(R Z4307 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4364 u60 60) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R Z6646 u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1728,Z2667⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4688 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6856,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z1921 u102 102),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R Z5582 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u86 (R u84 Z1219 84) 86),(R (R Z7135 u28 28) u116 116),(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨Z625,(R Z5833 u60 60),Z625,Z625⟩,⟨(R u126 Z1533 126),(R (R Z7595 u28 28) u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2463,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4505 u60 60) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z6740,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1773,Z2755⟩,⟨⟨(R u7 Z306 7),(R Z4995 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1104 86),Z6880,(R u86 Z1104 86),(R u86 Z1104 86)⟩,(R u7 Z1992 7),(R u121 Z2952 121)⟩,⟨⟨(R Z461 u12 12),(R Z5666 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z7200 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2206,Z3418⟩,⟨⟨Z654,Z5978,Z654,Z654⟩,⟨(R Z1577 u63 63),(R Z7728 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z2512 57),Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z6772,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1824,Z2825⟩,⟨⟨(R u71 Z328 71),(R (R Z5361 u60 60) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z6898 u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2044,(R u57 Z3034 57)⟩,⟨⟨(R Z518 u12 12),(R (R Z5703 u60 60) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1355,Z7337,Z1355,Z1355⟩,Z2295,Z3471⟩,⟨⟨Z693,(R Z6226 u116 116),Z693,Z693⟩,⟨Z1633,(R (R Z7768 u28 28) u116 116),Z1633,Z1633⟩,Z2576,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z6822,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1871,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z344 7),(R (R Z5486 u60 60) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z6975,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2086 57),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z587 76),(R Z5777 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7472 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2386 126),Z3524⟩,⟨⟨(R u7 Z723 7),(R Z6526 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z7823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4403,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R Z6694 u116 116),Z794,Z794⟩,Z1746,(R Z2689 u20 20)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4703 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z6861 u116 116),Z1041,Z1041⟩,Z1931,Z2920⟩,⟨⟨(R u65 Z424 65),(R Z5615 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u86 Z1223 86),Z7148,(R u86 Z1223 86),(R u86 Z1223 86)⟩,Z2183,Z3375⟩,⟨⟨Z632,(R Z5848 u60 60),Z632,Z632⟩,⟨(R u126 (R u86 Z1541 86) 126),Z7614,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4518 u102 102) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z6745 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1791,Z2764⟩,⟨⟨(R u7 Z315 7),(R (R Z5027 u60 60) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u86 Z1112 86),Z6886,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u7 Z1997 7),(R u121 Z2957 121)⟩,⟨⟨(R u76 Z470 76),(R (R Z5670 u60 60) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1282 u91 91),(R Z7270 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2243,Z3425⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6002,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1583 127),(R (R Z7745 u28 28) u111 111),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z2524 57),Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4584 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z6788,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,Z1828,Z2832⟩,⟨⟨(R u71 Z332 71),(R Z5395 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z6915 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2053,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u76 Z574 76),(R (R Z5730 u60 60) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1431 84),Z7378,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3491⟩,⟨⟨Z702,Z6334,Z702,Z702⟩,⟨Z1640,(R Z7780 u116 116),Z1640,Z1640⟩,Z2605,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4655,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z6837 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1877,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5497 u60 60) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z7003,Z1182,Z1182⟩,(R u57 Z2099 57),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z591 76),(R Z5791 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1474,Z7533,Z1474,Z1474⟩,Z2402,Z3548⟩,⟨⟨(R u71 Z739 71),(R (R Z6562 u28 28) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z7830 u111 111) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,Z6714,Z799,Z799⟩,(R (R Z1761 u100 100) u102 102),Z2735⟩,⟨⟨(R Z270 u22 22),(R Z4715 u60 60),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1051 86),(R Z6866 u111 111),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5641 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),(R Z7155 u111 111),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2188,Z3384⟩,⟨⟨Z644,(R Z5860 u60 60),Z644,Z644⟩,⟨(R u126 (R u86 Z1546 86) 126),Z7636,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,Z2498,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4539 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z6756,Z859,Z859⟩,(R (R Z1815 u100 100) u107 107),(R Z2770 u125 125)⟩,⟨⟨(R u71 Z319 71),Z5042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u86 Z1121 86),Z6890,(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u71 Z2016 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z480 76),(R Z5680 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7276 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2264 u12 12),Z3441⟩,⟨⟨Z679,(R Z6022 u116 116),Z679,Z679⟩,⟨(R u127 Z1595 127),(R (R Z7751 u28 28) u111 111),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2541 121),Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4603 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z908 86),Z6810,(R u86 Z908 86),(R u86 Z908 86)⟩,Z1832,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z336 7),(R Z5413 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z6925,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2076,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z579 76),(R (R Z5748 u60 60) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1435 84),Z7427,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2342 u111 111) u125 125),Z3501⟩,⟨⟨(R u7 Z707 7),(R Z6410 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z7801 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2611,Z4059⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4666 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R Z6843 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1894,Z2874⟩,⟨⟨(R u71 Z368 71),(R Z5519 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z7020 u116 116),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,(R u121 Z2126 121),Z3321⟩,⟨⟨(R u76 Z595 76),(R (R Z5800 u60 60) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1484,(R Z7578 u28 28),Z1484,Z1484⟩,Z2423,Z3609⟩,⟨⟨Z758,Z6606,Z758,Z758⟩,Z1706,Z2657,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4478 u100 100) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z803 76),Z6724,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1765,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z295 u102 102),(R Z4950 u60 60),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1058 86),(R Z6875 u111 111),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u7 Z1984 7),(R u57 Z2947 57)⟩,⟨⟨Z450,(R (R Z5653 u100 100) u102 102),Z450,Z450⟩,⟨(R u57 Z1242 57),(R Z7165 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2196,Z3390⟩,⟨⟨Z650,Z5954,Z650,Z650⟩,⟨Z1556,Z7713,Z1556,Z1556⟩,(R (R Z2505 u111 111) u128 128),Z3692⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4555 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z6761 u111 111),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,Z1820,(R u126 (R u86 Z2807 86) 126)⟩,⟨⟨(R u71 Z324 71),(R Z5054 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u86 Z1126 86),Z6894,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2035,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z485,(R (R Z5696 u60 60) u100 100),Z485,Z485⟩,⟨Z1336,(R Z7297 u28 28),Z1336,Z1336⟩,(R u76 Z2281 76),Z3447⟩,⟨⟨Z686,Z6138,Z686,Z686⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7761 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2550 121),Z3822⟩⟩,⟨⟨⟨Z88,(R (R Z4616 u60 60) u107 107),Z88,Z88⟩,⟨(R Z940 u20 20),Z6814,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1836,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5452 u60 60) u91 91) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z6950,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2080 u102 102),(R u126 Z3208 126)⟩,⟨⟨(R u76 Z583 76),(R Z5766 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7461,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R Z2347 u111 111) u125 125),Z3517⟩,⟨⟨(R u7 Z716 7),(R Z6442 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z7813 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,(R Z4079 u102 102)⟩⟩,⟨⟨⟨Z194,Z4679,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z6847 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1911,Z2888⟩,⟨⟨Z387,(R (R Z5557 u60 60) u107 107),Z387,Z387⟩,⟨(R u86 Z1212 86),(R Z7072 u28 28),(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2151,Z3351⟩,⟨⟨Z599,(R (R Z5814 u60 60) u107 107),Z599,Z599⟩,⟨(R Z1496 u125 125),(R Z7591 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2427 u63 63),Z3635⟩,⟨⟨Z778,(R Z6622 u116 116),Z778,Z778⟩,Z1720,(R Z2661 u116 116),(R Z4308 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z6650,Z788,Z788⟩,Z1729,Z2669⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4695,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6858,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z1923,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),(R Z5584 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z7145,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,Z2164,Z3359⟩,⟨⟨Z628,(R Z5835 u60 60),Z628,Z628⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z7596 u28 28),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,Z2472,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4506 u60 60) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z6741,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1787,Z2757⟩,⟨⟨(R u7 Z309 7),(R (R Z5000 u60 60) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1105 86),(R (R Z6881 u111 111) u116 116),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u7 Z1993 7),(R u121 Z2953 121)⟩,⟨⟨(R Z462 u12 12),(R Z5667 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),(R Z7217 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2207,Z3420⟩,⟨⟨Z657,Z5982,Z657,Z657⟩,⟨(R Z1579 u63 63),(R (R Z7739 u28 28) u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2515 57),Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4581 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z897 86),Z6775,(R u86 Z897 86),(R u86 Z897 86)⟩,Z1825,Z2826⟩,⟨⟨(R u71 Z329 71),(R (R Z5371 u60 60) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z6899 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2047,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z519,(R (R Z5705 u60 60) u100 100),Z519,Z519⟩,⟨Z1358,Z7347,Z1358,Z1358⟩,Z2310,Z3472⟩,⟨⟨Z699,Z6262,Z699,Z699⟩,⟨Z1635,Z7769,Z1635,Z1635⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4643 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u91 91),Z6831,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1873,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z361 71),(R Z5490 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z6976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2089 57),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z588 76),(R Z5781 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7481 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2390 126),Z3545⟩,⟨⟨(R u7 Z725 7),(R Z6538 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z7825 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2633,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4415 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z6702 u111 111) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1758,(R (R Z2690 u20 20) u60 60)⟩,⟨⟨Z247,(R Z4704 u60 60),Z247,Z247⟩,⟨(R Z1044 u22 22),Z6863,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z1937,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5623 u60 60) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u86 Z1224 86),(R Z7150 u116 116),(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2185,Z3376⟩,⟨⟨Z635,(R Z5850 u60 60),Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z7616 u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4530 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z6746 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1803,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z5034 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1114 86),Z6887,(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u71 Z2007 71),(R u121 Z2961 121)⟩,⟨⟨(R u76 Z477 76),(R (R Z5673 u100 100) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,Z7273,Z1288,Z1288⟩,Z2244,Z3427⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6006,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1588 127),(R (R Z7746 u28 28) u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u57 Z2525 57),Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4594 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z6791 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1829,Z2838⟩,⟨⟨(R u71 Z333 71),(R Z5401 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z6919,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2054,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u76 Z576 76),(R (R Z5736 u60 60) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1432 76),Z7404,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2326,Z3495⟩,⟨⟨Z703,(R Z6342 u116 116),Z703,Z703⟩,⟨Z1646,Z7797,Z1646,Z1646⟩,(R Z2607 u116 116),(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z141,Z4659,Z141,Z141⟩,⟨(R u84 Z1001 84),(R Z6840 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1879,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z5501 u60 60) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z7009,Z1191,Z1191⟩,(R u121 Z2115 121),Z3317⟩,⟨⟨(R u76 Z592 76),(R (R Z5794 u60 60) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,Z7547,Z1475,Z1475⟩,Z2403,Z3550⟩,⟨⟨(R u71 Z742 71),Z6570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z7832 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4463 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,Z6715,Z800,Z800⟩,(R Z1762 u100 100),Z2738⟩,⟨⟨(R Z271 u22 22),(R Z4716 u60 60),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1053 86),(R Z6867 u116 116),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z436,(R Z5645 u60 60),Z436,Z436⟩,⟨Z1228,(R Z7156 u116 116),Z1228,Z1228⟩,Z2190,Z3385⟩,⟨⟨Z646,(R Z5864 u60 60),Z646,Z646⟩,⟨Z1553,Z7668,Z1553,Z1553⟩,(R (R Z2501 u111 111) u128 128),Z3689⟩⟩,⟨⟨⟨Z35,(R (R Z4545 u60 60) u102 102),Z35,Z35⟩,⟨Z864,Z6757,Z864,Z864⟩,(R (R Z1816 u100 100) u107 107),(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z5045 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u86 Z1123 86),(R Z6891 u28 28),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R u71 Z2019 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z481 76),(R (R Z5685 u60 60) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7285 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2266 u12 12) u60 60),Z3443⟩,⟨⟨Z680,Z6030,Z680,Z680⟩,⟨(R Z1600 u91 91),(R (R Z7752 u28 28) u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2542 121),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4613 u60 60) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z909 86),Z6811,(R u86 Z909 86),(R u86 Z909 86)⟩,Z1833,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z337 7),(R Z5415 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z6926,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2077 u100 100) u102 102),(R u126 Z3205 126)⟩,⟨⟨(R u76 Z580 76),(R (R Z5750 u60 60) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1436 76),Z7437,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2344 u111 111) u125 125),Z3503⟩,⟨⟨(R u7 Z710 7),Z6418,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z7808,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2612 u116 116),Z4067⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4667 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R Z6844 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1897,Z2878⟩,⟨⟨(R u71 Z369 71),(R (R Z5530 u60 60) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R Z7028 u111 111),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2128 121),Z3322⟩,⟨⟨(R u76 Z596 76),(R (R Z5805 u60 60) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1485,(R Z7588 u28 28),Z1485,Z1485⟩,(R Z2424 u63 63),Z3613⟩,⟨⟨Z768,Z6610,Z768,Z768⟩,Z1712,Z2658,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4486 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z6727,Z804,Z804⟩,Z1767,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z302 7),(R (R Z4964 u60 60) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R Z6876 u116 116),Z1064,Z1064⟩,(R u7 Z1986 7),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z457,(R (R Z5656 u100 100) u102 102),Z457,Z457⟩,⟨(R u57 Z1245 57),(R Z7168 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2198,Z3412⟩,⟨⟨Z651,Z5958,Z651,Z651⟩,⟨Z1558,Z7714,Z1558,Z1558⟩,(R Z2506 u128 128),Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z6762 u116 116),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z1821,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5325 u60 60) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u86 Z1127 86),Z6895,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2036,Z3018⟩,⟨⟨Z491,(R Z5698 u100 100),Z491,Z491⟩,⟨Z1337,Z7300,Z1337,Z1337⟩,(R u76 Z2284 76),Z3449⟩,⟨⟨Z687,Z6154,Z687,Z687⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7763 u28 28) u111 111),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2551 121),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4623,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z6815 u111 111),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1837,Z2854⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5462 u60 60) u91 91) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z6954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2081 u100 100),(R u126 Z3209 126)⟩,⟨⟨(R u76 Z584 76),Z5770,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z7466 u116 116),Z1447,Z1447⟩,(R u126 Z2377 126),Z3519⟩,⟨⟨(R u7 Z719 7),Z6446,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z7815 u111 111) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4683,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6848,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z1914,Z2897⟩,⟨⟨(R u1 Z389 1),(R Z5570 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z7097 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3352⟩,⟨⟨Z602,(R Z5821 u60 60),Z602,Z602⟩,⟨(R Z1497 u125 125),(R Z7592 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2454,Z3641⟩,⟨⟨(R Z779 u12 12),Z6626,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1723,(R Z2662 u116 116),(R Z4319 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4383,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),(R Z6666 u116 116),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1734,Z2672⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4699,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z6859,Z1023,Z1023⟩,Z1925,Z2907⟩,⟨⟨(R u65 Z421 65),(R (R Z5596 u60 60) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z7146,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,Z2177,Z3372⟩,⟨⟨Z629,(R Z5841 u60 60),Z629,Z629⟩,⟨(R u126 Z1536 126),Z7607,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4508 u60 60) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z6743,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1788,Z2758⟩,⟨⟨(R u7 Z312 7),(R (R Z5010 u60 60) u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u86 Z1107 86),Z6884,(R u86 Z1107 86),(R u86 Z1107 86)⟩,(R u7 Z1995 7),(R u121 Z2955 121)⟩,⟨⟨(R u76 Z467 76),(R Z5668 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R Z7249 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2210 u171 171),Z3422⟩,⟨⟨Z663,(R Z5990 u28 28),Z663,Z663⟩,⟨Z1581,(R Z7741 u28 28),Z1581,Z1581⟩,(R u57 Z2518 57),Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4582 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u84 Z901 84) 86),Z6785,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,Z1826,Z2828⟩,⟨⟨(R u71 Z330 71),(R Z5380 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z6900,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2048,(R u121 Z3046 121)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5715 u60 60) u102 102),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z7360 u28 28) u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3475⟩,⟨⟨Z700,Z6318,Z700,Z700⟩,⟨Z1637,(R Z7774 u116 116),Z1637,Z1637⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4644 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z6832,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1874,Z2863⟩,⟨⟨(R u71 Z362 71),(R (R Z5492 u60 60) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z7001,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2095 57),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z589 76),(R Z5784 u60 60),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7491 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u126 Z2393 126),Z3546⟩,⟨⟨(R u71 Z733 71),(R Z6542 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z7827 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2634 u179 179),(R Z4113 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4416 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z6710 u116 116),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1759 u100 100) u102 102),(R (R Z2691 u20 20) u60 60)⟩,⟨⟨(R Z268 u22 22),Z4711,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),Z6864,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5630 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z7153,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2186,Z3380⟩,⟨⟨Z638,(R Z5855 u60 60),Z638,Z638⟩,⟨(R u126 (R u86 Z1544 86) 126),(R Z7625 u116 116),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,Z2491,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4531 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z6749,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1813 u100 100) u107 107),(R Z2767 u125 125)⟩,⟨⟨(R u7 Z317 7),Z5038,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u86 Z1116 86),Z6888,(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u71 Z2010 71),(R u121 Z2962 121)⟩,⟨⟨(R u76 Z478 76),(R (R Z5676 u100 100) u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7274,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2247,Z3428⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6010,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1589 127),(R Z7749 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2535 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4595 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z6799,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1830,(R Z2847 u63 63)⟩,⟨⟨Z334,(R Z5406 u60 60),Z334,Z334⟩,⟨(R u7 Z1145 7),Z6920,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2055,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z577 76),(R (R Z5741 u60 60) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1433,(R Z7413 u28 28),Z1433,Z1433⟩,Z2330,Z3498⟩,⟨⟨Z704,Z6386,Z704,Z704⟩,⟨(R Z1654 u128 128),Z7798,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2608 u116 116),Z3947⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4662,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),(R Z6841 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1883,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z5504 u60 60) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R Z7014 u116 116),Z1202,Z1202⟩,(R u121 Z2117 121),Z3318⟩,⟨⟨(R u76 Z593 76),(R Z5797 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1476,(R Z7559 u116 116),Z1476,Z1476⟩,Z2408,Z3551⟩,⟨⟨(R u71 Z745 71),Z6586,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z7844 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4464 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z6716,(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1763 u102 102),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u86 Z287 86),(R Z4722 u60 60),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1054 86),Z6869,(R u86 Z1054 86),(R u86 Z1054 86)⟩,Z1977,(R u57 Z2945 57)⟩,⟨⟨Z440,(R Z5648 u60 60),Z440,Z440⟩,⟨Z1235,Z7158,Z1235,Z1235⟩,Z2194,Z3386⟩,⟨⟨Z647,(R Z5866 u60 60),Z647,Z647⟩,⟨Z1554,Z7698,Z1554,Z1554⟩,(R (R Z2503 u111 111) u128 128),Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4548 u60 60) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,Z6759,Z873,Z873⟩,(R Z1817 u107 107),(R u126 Z2800 126)⟩,⟨⟨(R u71 Z321 71),(R Z5049 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u86 Z1124 86),Z6892,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z482 76),(R Z5689 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1316,(R Z7288 u116 116),Z1316,Z1316⟩,(R (R Z2267 u12 12) u60 60),Z3445⟩,⟨⟨Z683,Z6074,Z683,Z683⟩,⟨Z1606,(R Z7753 u28 28),Z1606,Z1606⟩,(R u121 Z2544 121),Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4614 u60 60) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z6812,Z917,Z917⟩,Z1834,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z5429 u60 60) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z6936 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2078 u100 100) u102 102),(R u126 Z3206 126)⟩,⟨⟨(R u76 Z581 76),(R Z5757 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7446 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R Z2345 u111 111) u125 125),Z3505⟩,⟨⟨(R u7 Z713 7),Z6422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),(R Z7810 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2613,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4668 u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z6845 u28 28) u111 111),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1908,Z2884⟩,⟨⟨(R u71 Z370 71),(R (R Z5540 u60 60) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z7029 u116 116),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,Z2136,Z3323⟩,⟨⟨(R u76 Z597 76),(R (R Z5809 u60 60) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1487,(R Z7589 u28 28),Z1487,Z1487⟩,(R Z2425 u63 63),Z3632⟩,⟨⟨Z773,Z6614,Z773,Z773⟩,Z1713,Z2659,(R Z4305 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4490 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z6729 u116 116),Z808,Z808⟩,Z1768,Z2748⟩,⟨⟨(R u7 Z304 7),(R Z4977 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R Z6878 u111 111),Z1075,Z1075⟩,(R u7 Z1987 7),(R u121 Z2949 121)⟩,⟨⟨Z459,(R (R (R Z5661 u60 60) u100 100) u102 102),Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R Z7170 u111 111) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2200,Z3413⟩,⟨⟨Z652,Z5962,Z652,Z652⟩,⟨Z1559,(R Z7716 u116 116),Z1559,Z1559⟩,Z2507,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R u84 Z891 84) 86),Z6764,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,Z1822,(R u126 (R u86 Z2813 86) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5338 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 Z1128 86),Z6896,(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2041,(R u57 Z3032 57)⟩,⟨⟨(R Z514 u12 12),(R Z5699 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1339,Z7314,Z1339,Z1339⟩,(R u76 Z2287 76),Z3469⟩,⟨⟨Z689,(R Z6162 u116 116),Z689,Z689⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z7764 u28 28) u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2560,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4627,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z6816 u116 116),Z943,Z943⟩,Z1838,(R u127 Z2856 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z5471 u60 60) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z6961 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2082 u100 100) u102 102),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z585 76),(R Z5772 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z7469,Z1461,Z1461⟩,(R u126 Z2380 126),Z3521⟩,⟨⟨(R u7 Z720 7),Z6502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z7819,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4686 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6849,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z1919 u102 102),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R Z5575 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R Z7130 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3353⟩,⟨⟨Z609,(R Z5826 u60 60),Z609,Z609⟩,⟨(R Z1498 u125 125),(R Z7593 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2459,Z3642⟩,⟨⟨(R Z780 u12 12),Z6634,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1724,(R Z2663 u116 116),(R Z4343 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28038 ok28038)
