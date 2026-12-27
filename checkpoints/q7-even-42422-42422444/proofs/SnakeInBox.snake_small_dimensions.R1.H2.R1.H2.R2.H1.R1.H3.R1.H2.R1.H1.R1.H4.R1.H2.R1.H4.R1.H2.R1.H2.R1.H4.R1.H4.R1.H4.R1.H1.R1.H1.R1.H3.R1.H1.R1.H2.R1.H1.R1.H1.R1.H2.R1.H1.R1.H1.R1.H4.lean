import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30848 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116992772475125814) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 8412670162993851039802) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 882806691161735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 7453250307880231714852) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143287027277830) (lf 8412490000317058220056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436549) (lf 1026937270790029396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 7010501415318493364236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2040053) (lf 999903583229689918) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 1103473178505953306) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 7453250299084138692628) (lf 16040714443) (lf 16040714443)) (lf 3326223)) (node (node (lf 819742003801809030) (lf 112162266251316) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098977826827436180) (lf 5682227753418909384712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51683154083866) (lf 765696601867157530) (lf 51683154083866) (lf 51683154083866)) (lf 3219847))) (node (node (node (lf 1138823) (lf 1008911876090232843) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 126456722931776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144299262110) (lf 7969903241739952013320) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040960203) (lf 8191327236412815376420) (lf 16040960203) (lf 16040960203))) (node (node (lf 81000833945388945089052676) (lf 819738702581776408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 9150612001129799385178) (lf 11208532105) (lf 11208532105)) (node (lf 126457663250566) (lf 891813890684928012) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121139288) (lf 1071978769453793374) (lf 8121139288) (lf 8121139288))) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1103489671851704356) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8781559987581718446100) (lf 14295916739) (lf 14295916739)) (lf 3211553)) (node (node (lf 101715094462601) (lf 1116991671688364084) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 7231790284410349322248) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 909828290133966874) (lf 123710025195679) (lf 123710025195679)) (lf 981868290979348504))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 14630469704) (lf 3422904355) (lf 3422904355)) (node (lf 140750441873584) (lf 7969660049559096819724) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676941) (lf 7969876236634862157862) (lf 15906676941) (lf 15906676941))) (node (node (lf 139275) (lf 1035911484024619032) (lf 139275) (lf 139275)) (node (lf 1450121) (lf 1103490769484300296) (lf 1450121) (lf 1450121)) (node (lf 13893198019) (lf 8191327223218675843084) (lf 13893198019) (lf 13893198019)) (lf 7919747166)) (node (node (lf 86321931657363) (lf 819749697698054188) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 1103503965905731626) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109332) (lf 7969732112650693017622) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326251)) (node (node (lf 85232590957989897477251082) (lf 112162400469046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 693629111553441800) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 891803990382395424) (lf 1859683) (lf 1859683)) (lf 10470121500))) (node (node (node (lf 7231862348606289805445) (lf 6715317487938654404632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1026932872743518284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336097181763) (lf 828747003226963980) (lf 42336097181763) (lf 42336097181763)) (node (lf 974899) (lf 999900284157935664) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 10201464856) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 1103473178103300116) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 7453178241490100633620) (lf 15906480269) (lf 15906480269)) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 11543642156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 1103489673596534846) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601361141784) (lf 999900282413105174) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227975)) (node (node (lf 18143888236565) (lf 9150593966940080570422) (lf 18143888236565) (lf 18143888236565)) (node (lf 9150449853405433594008) (lf 7453223270889304653832) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778552356) (lf 909831583300042784) (lf 6778552356) (lf 6778552356)) (lf 94565516541963)))) (node (node (node (node (lf 155659) (lf 12482723851) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 999900281473581064) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526567) (lf 909828290805055524) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 98966247473176) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 14630649946) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 7305658327697637818380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023543) (lf 972885284000301124) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 7084369465202851627036) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 134701180551200) (lf 3288719403) (lf 3288719403)) (node (lf 15101190349) (lf 855785094202769428) (lf 15101190349) (lf 15101190349)) (lf 3162391)) (node (node (lf 13745439023113) (lf 8265096207105371308084) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 6493884492663606050824) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 882790193923620890) (lf 120410684874907) (lf 120410684874907)) (lf 136348502523915))) (node (node (node (lf 1204363) (lf 1105992) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 9150593972437638709312) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 5534689831825006821388) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040878283) (lf 7453277330577507614758) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450151) (lf 1117018059967430756) (lf 1450151) (lf 1450151)) (node (lf 48933166964745) (lf 1071957875780075532) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130777) (lf 7453376422963449479230) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1103503965503078436) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 7453178242589612261398) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227941)) (node (node (lf 119307280490633) (lf 8412553067204515938358) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 8191020976244990836744) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 7969849208440028119066) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1035911486507892760))) (node (node (node (lf 4630683653) (lf 1106032) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 917576) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 6051207673089068548108) (lf 5033746499) (lf 5033746499)) (node (lf 7584211047) (lf 8191327237512327004198) (lf 7584211047) (lf 7584211047))) (node (node (lf 90119) (lf 112160387203096) (lf 90119) (lf 90119)) (node (lf 25841543503907) (lf 1103512759717183496) (lf 25841543503907) (lf 25841543503907)) (node (lf 1679437) (lf 7231799298206673846292) (lf 1679437) (lf 1679437)) (lf 17249018081)) (node (node (lf 117108525670547) (lf 864785693971841068) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 1103490772168654896) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 6494019608349008805910) (lf 1777753) (lf 1777753)) (lf 3260721)) (node (node (lf 120407194837147) (lf 116560447045686) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 792708304429383688) (lf 12416639129) (lf 12416639129)) (node (lf 1876195) (lf 882802288551657504) (lf 1876195) (lf 1876195)) (lf 1035913685531148316))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 123159530176596) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 7453178237092054122508) (lf 46734412161093) (lf 46734412161093)) (node (lf 64877763379250) (lf 7305793455477668479024) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433735) (lf 8486529178191163850776) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1103489670777962516) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 855765297221861396) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 9150620983040286703660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1103500669115629636) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026649) (lf 7305793441184017317910) (lf 136903762026649) (lf 136903762026649)) (lf 3162443)) (node (node (lf 144131132739452940) (lf 9150620988537844842550) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820293674) (lf 7453232278088559411208) (lf 34088820293674) (lf 34088820293674)) (node (lf 15906676901) (lf 972885277557686304) (lf 15906676901) (lf 15906676901)) (lf 837768490630152203)))) (node (node (node (node (lf 548883) (lf 1008908580441292858) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 12885491776) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 7453340364479616499720) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805189808295) (lf 7231979450987862016036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 9150395792063801491480) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 15033303136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 7453250294686092181516) (lf 56630151028807) (lf 56630151028807)) (node (lf 974951) (lf 972886383511928902) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 7084387479601361141788) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 134703328296992) (lf 3154468903) (lf 3154468903)) (node (lf 13826097296) (lf 972878684514615316) (lf 13826097296) (lf 13826097296)) (lf 3293463)) (node (node (lf 48929945346057) (lf 9150539922645040398388) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 7969624018563054534664) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410617757850) (lf 7453223280784909303834) (lf 120410617757850) (lf 120410617757850)) (lf 810731504870522904))) (node (node (node (lf 1597587) (lf 1117004865827602443) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 1116998268758130752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691389105) (lf 6124985642184786214924) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857723248842) (lf 909828290939273254) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112710479093893) (lf 8486367048604578218008) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1103466580228128776) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 8191210129628363997196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956054201) (lf 8191264200311683235902) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 9150611967044938924060) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1103486373450989606) (lf 1450033) (lf 1450033)) (node (lf 48384216547348) (lf 891795194289324054) (lf 48384216547348) (lf 48384216547348)) (lf 3260711)) (node (node (lf 972878684850667668) (lf 7822284278442500816950) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 6493929528659879837704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 7969885237237047148570) (lf 53332690018337) (lf 53332690018337)) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1008926169741606923) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 136347495825480) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 7231799293808627335180) (lf 15235326147) (lf 15235326147)) (node (lf 7449927727) (lf 909828291207708714) (lf 7449927727) (lf 7449927727))) (node (node (lf 647199) (lf 8412670144302153367576) (lf 647199) (lf 647199)) (node (lf 10994520702000933650442) (lf 134702523580428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336164282380) (lf 6051225691885624573972) (lf 42336164282380) (lf 42336164282380)) (lf 3162371)) (node (node (lf 117108525703317) (lf 112161729380396) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 1103512762401538096) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 7305703369191469744150) (lf 66526426865737) (lf 66526426865737)) (lf 3277119)) (node (node (lf 120409073901723) (lf 8486457137089800208438) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703129) (lf 891787497707929608) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 104465953177632) (lf 15504007363) (lf 15504007363)) (lf 810742494416699403))) (node (node (node (lf 1368199) (lf 9150287705672744402968) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 136353669906516) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 765688905285763084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007219) (lf 7969885249331675054128) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1116976278525575192) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 1103472078725873686) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 972858889278324756) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 10256524826167014998022) (lf 9150422829054728552500) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179412) (lf 1103500669249847366) (lf 3557179412) (lf 3557179412)) (node (lf 1117015867454554264) (lf 7969885235038023893014) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3178841)) (node (node (lf 17594132365324) (lf 8412580091001303466042) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 7453250292487068925960) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808365607) (lf 999907975236206624) (lf 61029808365607) (lf 61029808365607)) (lf 954862086109429812)))) (node (node (node (node (lf 1138821) (lf 954868679756480519) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 9150503900445091135552) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 8191237149027105013768) (lf 105015911309471) (lf 105015911309471)) (node (lf 2040039) (lf 7969876235535350530084) (lf 2040039) (lf 2040039))) (node (node (lf 1663115) (lf 7822239225953552613400) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 7010555458514021908492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712130743) (lf 999910180299456586) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 954848888547246108) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 1103473179177041956) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7969849205141493235732) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 48930482233353) (lf 126455917625396) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957911) (lf 6051198663690790535176) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338127) (lf 7453277323980437848090) (lf 6510338127) (lf 6510338127)) (lf 837753102903230488))) (node (node (node (lf 872488965) (lf 116555749425159) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 14227767368) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 7010429357724455305228) (lf 106115624272048) (lf 106115624272048)) (node (lf 130857051963562) (lf 7453340380972290916390) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7526974222789667537028) (lf 954846689523990552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515685) (lf 1103478674856214536) (lf 1515685) (lf 1515685)) (node (lf 13893214411) (lf 7453376395475658784780) (lf 13893214411) (lf 13893214411)) (node (lf 2105581) (lf 7969885260326791331908) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 9150395803058917769260) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 1103500667102363686) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530389) (lf 6493992586751244533782) (lf 119311307530389) (lf 119311307530389)) (lf 3195179)) (node (node (lf 50031738724379) (lf 9150449851752004452406) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 7305586267904576503816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490649) (lf 909817289648668704) (lf 141302345490649) (lf 141302345490649)) (lf 837755301926486044))) (node (node (node (lf 13221601413) (lf 125351842578443) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 13691125836) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 693631310576697356) (lf 14161633475) (lf 14161633475)) (node (lf 925806) (lf 882806693846089776) (lf 925806) (lf 925806))) (node (node (lf 1187975) (lf 119856968712216) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 1103500665357533196) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980237) (lf 828747003763834900) (lf 13758980237) (lf 13758980237)) (lf 3252619)) (node (node (lf 99516339626117) (lf 954857686519414828) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 134703731900490) (lf 12282405043) (lf 12282405043)) (node (lf 53332287234073) (lf 882806692101259286) (lf 53332287234073) (lf 53332287234073)) (lf 3227973)) (node (node (lf 8043618172539944263818) (lf 125356540198966) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 6272631650169745866760) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 118759604551712) (lf 1876069) (lf 1876069)) (lf 954857684640038919))) (node (node (node (lf 40133852274697) (lf 7822194189957278826520) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281669) (lf 8486511196778003169364) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 891789696731185164) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859795) (lf 882809992917844030) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 6715425576528734748700) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 1103486372377247766) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827023) (lf 828753600833699860) (lf 1827023) (lf 1827023)) (lf 3211535)) (node (node (lf 100615985504407) (lf 12080185396) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1103503968992739416) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8781559988681230073878) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 10537353356) (lf 7822338323837052616762) (lf 10537353356) (lf 10537353356)) (node (lf 104466155454618) (lf 7453277314084833198088) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040911075) (lf 999917870841004064) (lf 16040911075) (lf 16040911075)) (lf 837769595577647158))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 9150539925943575281722) (lf 2214846487) (lf 2214846487)) (node (lf 4362592315) (lf 891813890416492552) (lf 4362592315) (lf 4362592315)) (node (lf 16577781959) (lf 828759099465662500) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 9150359763266782461976) (lf 9731907717) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 9150611997831264501844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 7305649320498383061004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007269) (lf 1071961177267748926) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 810733702350274588) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 1103478676064174106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 828759098391920660) (lf 14966972615) (lf 14966972615)) (lf 3178773)) (node (node (lf 819742003734659206) (lf 8412634130898297126964) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296204436) (lf 630578716770140168) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51683154018330) (lf 792718200034033690) (lf 51683154018330) (lf 51683154018330)) (lf 85771235328007))) (node (node (node (lf 1204359) (lf 1026926274868150283) (lf 1204359) (lf 1204359)) (node (lf 18144022470681) (lf 12885819456) (lf 18144022470681) (lf 18144022470681)) (node (lf 864796144030826654) (lf 8191264170624869285896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040960171) (lf 828755801064947750) (lf 16040960171) (lf 16040960171))) (node (node (lf 81000834017446539126980612) (lf 9150404799263056248856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368229) (lf 9150621008329054142554) (lf 1368229) (lf 1368229)) (node (lf 1035941177349128326) (lf 909828289194442764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991350) (lf 7305793463174249873470) (lf 991350) (lf 991350))) (node (node (lf 12013707411) (lf 8486457122796149047324) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1103490771363348516) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8191327227616722354196) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 119307280507017) (lf 837769591081353270) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669463) (lf 7305577260705321746440) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269373646) (lf 972878684917268506) (lf 123160269373646) (lf 123160269373646)) (lf 1008889888743620632))) (node (node (node (lf 2483134469) (lf 15301959780) (lf 2483134469) (lf 2483134469)) (node (lf 6644129827) (lf 15033172040) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 8191020978444014092300) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 7969885243834116915238) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 83570400493592) (lf 253969) (lf 253969)) (node (lf 1515657) (lf 1103492968507588616) (lf 1515657) (lf 1515657)) (node (lf 14698537163) (lf 5682272796012252938260) (lf 14698537163) (lf 14698537163)) (lf 7919747134)) (node (node (lf 99516071190675) (lf 9150404810258172526636) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 134702523875376) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 828753600967917590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 8486421108292781178934) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 828747002958528520) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 909818389160312864) (lf 6913040483) (lf 6913040483)) (lf 981870486713761803))) (node (node (node (lf 1105927) (lf 7084252369413516525592) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 9150611993433217990732) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 7010456379322219577356) (lf 46734143692867) (lf 46734143692867)) (node (lf 811091) (lf 1071957878195994672) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 136349643374616) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 1103478675661520916) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7969687075554907602964) (lf 130305886822541) (lf 130305886822541)) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 136350985551916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 1103492972131467326) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987383320) (lf 1071957876451164182) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260743)) (node (node (lf 18143888236557) (lf 8486529194683838267446) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 7969732104954111623176) (lf 1531963) (lf 1531963)) (node (lf 15369789637) (lf 972881979022753824) (lf 15369789637) (lf 15369789637)) (lf 1116987273641295883)))) (node (node (node (node (lf 286731) (lf 12483387450) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 1071957875511640072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 127008828350631) (lf 972878685588357156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 8412526029114077249560) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 136354072559706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839556) (lf 7453232280287582666764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 991351) (lf 999906881764573252) (lf 991351) (lf 991351))) (node (node (lf 1187977) (lf 7822239228152575868956) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 134701314785312) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 882806691967041556) (lf 15101173905) (lf 15101173905)) (lf 3211543)) (node (node (lf 48929945346069) (lf 8412670159695316156468) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 828739306377019400) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 891797393312579610) (lf 122060489244874) (lf 122060489244874)) (lf 702645113813434392))) (node (node (node (lf 1335435) (lf 1008918473160097803) (lf 1335435) (lf 1335435)) (node (lf 35736342732817) (lf 1026926275673751616) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362584112) (lf 5682263784414951669772) (lf 4362584112) (lf 4362584112)) (node (lf 16040878251) (lf 855785095410728998) (lf 16040878251) (lf 16040878251))) (node (node (lf 112710479126669) (lf 7527136356769936703512) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 1103458883646619656) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 7231979437793722482700) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130745) (lf 7969885257028256448574) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1103512761596231716) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 101165136347158) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 119309428007061) (lf 8486340043499488362550) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322663) (lf 675614713043927048) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269275294) (lf 7305793443383040573466) (lf 123160269275294) (lf 123160269275294)) (lf 83572212760600))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 16643981384) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 6272568601973985820684) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897103) (lf 828759099868315690) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253963) (lf 8412634115505134338072) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 1103463281961631756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7305586274501646270484) (lf 42336231399437) (lf 42336231399437)) (lf 17249018049)) (node (node (lf 117110136283283) (lf 9150449846254446313516) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 1103492971191943216) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 7453250300183650320406) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 102814874558611) (lf 8043735279319965663286) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 101164196823048) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 891809487940616224) (lf 15369789635) (lf 15369789635)) (lf 85769423388683))) (node (node (node (lf 581639) (lf 8412417942723020161048) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 7969687071156861091852) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 7453367408067613327408) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1026904285441196056) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 1103490770289606676) (lf 26391299309604) (lf 26391299309604)) (node (lf 6375989323) (lf 882786895388737556) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 1116987273641852972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 1103503967650562116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930329) (lf 7969876227838769135638) (lf 136904298930329) (lf 136904298930329)) (lf 3195211)) (node (node (lf 17594132414484) (lf 1116992771199991862) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 7969741112153366380552) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369543845) (lf 999906875724562464) (lf 15369543845) (lf 15369543845)) (lf 837768496066019380)))) (node (node (node (node (lf 548899) (lf 1116994970222805003) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 1116998268757803072) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 7969849198544423469064) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870067985174806694) (lf 7453340379872779288612) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 6863008534118911098904) (lf 1155211) (lf 1155211)) (node (lf 11745419427) (lf 136354475212896) (lf 11745419427) (lf 11745419427)) (node (lf 56630151012419) (lf 8191120057635816423436) (lf 56630151012419) (lf 56630151012419)) (node (lf 974903) (lf 999907981276201030) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 9150422815860589019164) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 134703462531104) (lf 4228243499) (lf 4228243499)) (node (lf 123159128408208) (lf 999900282278887444) (lf 123159128408208) (lf 123159128408208)) (lf 3162395)) (node (node (lf 18143619751945) (lf 119858847760436) (lf 18143619751945) (lf 18143619751945)) (node (lf 531458844581576742) (lf 5534689829625983565832) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 828753601236353050) (lf 1826911) (lf 1826911)) (lf 810731505138958360))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820304) (lf 13690830920) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744825) (lf 6272559594774731063308) (lf 141300197744825) (lf 141300197744825)) (node (lf 130857723248810) (lf 972878685722574886) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552835717) (lf 864774698855563288) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 134699301470216) (lf 11879620745) (lf 11879620745)) (node (lf 12175202411205714526218) (lf 7305793435686459179020) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711884985) (lf 8781560010671462629438) (lf 16711884985) (lf 16711884985))) (node (node (lf 29139004465171) (lf 9150620974244193681436) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 1103489671985922086) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734747664404) (lf 909809593067241494) (lf 46734747664404) (lf 46734747664404)) (lf 3309863)) (node (node (lf 972878684850667656) (lf 105565330604086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 828744803935240200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510329944) (lf 8191264180520473935898) (lf 6510329944) (lf 6510329944)) (lf 810733703893778460))) (node (node (node (lf 13221568645) (lf 119854284357643) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 8486457149184428113996) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 7305586270103599759372) (lf 13624729795) (lf 13624729795)) (node (lf 16040911055) (lf 972878685991010346) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 8486457120597125791768) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1103486371706159116) (lf 11745468587) (lf 11745468587)) (node (lf 5167939596) (lf 6125012668180596998164) (lf 5167939596) (lf 5167939596)) (lf 3187075)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 134702926594110) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 7453277321781414592534) (lf 48933972287513) (lf 48933972287513)) (lf 3309887)) (node (node (lf 120409073868947) (lf 954863184077553718) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 909801896485847048) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 107764488110112) (lf 15504007331) (lf 15504007331)) (lf 819749693805658123))) (node (node (node (lf 1630343) (lf 6641602569237720039448) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 8412697198885266473044) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 101164465258508) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023651) (lf 8191246178216592326704) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 6641602571436743295004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 1103473178237517846) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 828752501322055700) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 10256632915856673923078) (lf 864790089333997620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557064724) (lf 1103503967784779846) (lf 3557064724) (lf 3557064724)) (node (lf 136354006204568) (lf 8191246163922941165590) (lf 136354006204568) (lf 136354006204568)) (lf 3227993)) (node (node (lf 86322065875085) (lf 8486367067296275890234) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 828759097586614280) (lf 105015911276699) (lf 105015911276699)) (node (lf 56631493189671) (lf 972888576092618784) (lf 56631493189671) (lf 56631493189671)) (lf 98963563118603)))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 7453376393276635529224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2040037) (lf 7453376408669798318116) (lf 2040037) (lf 2040037))) (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 15435956326) (lf 15503646887) (lf 15503646887)) (node (lf 113263053914246) (lf 7453277316283856453644) (lf 113263053914246) (lf 113263053914246)) (node (lf 16577781943) (lf 1071967774337515594) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1116978477548503068) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 1103478676735262756) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8191237155624174780436) (lf 6107603027) (lf 6107603027)) (lf 3293467)) (node (node (lf 84122774184073) (lf 12080513076) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 6124985639985762959368) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087631) (lf 855785094605422618) (lf 6376087631) (lf 6376087631)) (lf 83567715745803))) (node (node (node (lf 1409359877) (lf 1117009263874179083) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 1026937269984591944) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119024) (lf 7231790286609372577804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941733) (lf 7969849215037097885734) (lf 1941733) (lf 1941733))) (node (node (lf 7527046280383705464964) (lf 10201137176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351817) (lf 134702523547656) (lf 1351817) (lf 1351817)) (node (lf 120410282221763) (lf 7969885229540465754124) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007277) (lf 8191327254005001420868) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 6863008545114027376684) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 1103503965637296166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 7231862349700968775702) (lf 117112149942421) (lf 117112149942421)) (lf 3244331)) (node (node (lf 50031738740763) (lf 12214403126) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 7453160220494521352200) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 972867685371379744) (lf 17248821471) (lf 17248821471)) (lf 864776894657298443))) (node (node (node (lf 11074183301) (lf 1117018059967332363) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 136353133035596) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 6051225687487578062860) (lf 15235375299) (lf 15235375299)) (node (lf 7584202800) (lf 891813893100847152) (lf 7584202800) (lf 7584202800))) (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (node (lf 12550791339) (lf 1103512759985618956) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 7010456383720266088468) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 117108525670533) (lf 9150539918246993887276) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 134704671424600) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 891813891356016662) (lf 66526963769369) (lf 66526963769369)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 126456051843126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 6493992579054663139336) (lf 16711688377) (lf 16711688377)) (node (lf 6778798148) (lf 122058139484192) (lf 6778798148) (lf 6778798148)) (lf 11543830572))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1008922872280514644) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 909804095509102604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859763) (lf 891817192172601406) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 7084360458003596869660) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 1103489670912180246) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 7453232284685629177876) (lf 1958095) (lf 1958095)) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 1008905279020531764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 1103512765085892696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909905947) (lf 8191327228716233981974) (lf 52232909905947) (lf 52232909905947)) (lf 3285391)) (node (node (lf 86321998758028) (lf 9150503897146556252218) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155389082) (lf 7969786148149640167432) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007367) (lf 828753601907441700) (lf 15504007367) (lf 15504007367)) (lf 864791193341919286))))) (node (node (node (node (node (lf 286725) (lf 918836583665713163) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 909828288926007304) (lf 4362592311) (lf 4362592311)) (node (lf 15503777959) (lf 7010555471708161441828) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268844169) (lf 6715425574329711493144) (lf 10268844169) (lf 10268844169)) (node (lf 56628540137507) (lf 9150621005030519259220) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 7453223273088327909388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007253) (lf 891820490707484740) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 9150395794262824747036) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 1103490770692259866) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 7231916391796985692180) (lf 16040714439) (lf 16040714439)) (lf 3195157)) (node (node (lf 1253401) (lf 9150503893848021368884) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 6051162634893771505672) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 101165404782618) (lf 122610245066907) (lf 122610245066907)) (lf 112159246352395))) (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (node (lf 860289795624386718) (lf 8781559980984648679432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906660523) (lf 7453250308979743342630) (lf 15906660523) (lf 15906660523))) (node (node (lf 81000834017453136398098442) (lf 7084387477402337886232) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589991) (lf 1117012562409291866) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 972878683977744396) (lf 48933166964805) (lf 48933166964805)) (node (lf 991320) (lf 7453367415764194721854) (lf 991320) (lf 991320))) (node (node (lf 14161191059) (lf 954848890426392604) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1103492970386636836) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 693636808134836246) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 119309428007063) (lf 7822257256844736544822) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841255) (lf 7453151213295266594824) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 999900282681540634) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1026904286984699928))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 15301640264) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 8191246172719034187814) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 1116976278525247512) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 1103500665089097736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698504387) (lf 675621310113693716) (lf 14698504387) (lf 14698504387)) (lf 7919616062)) (node (node (lf 117108257235091) (lf 7084387488397454164012) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 1103486374122078256) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 7231871356900223533078) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211569)) (node (node (lf 87421711769747) (lf 918834387058524214) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719513) (lf 7453178234893030866952) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778806339) (lf 891806189405683744) (lf 6778806339) (lf 6778806339)) (lf 1008892084880637963))) (node (node (node (lf 73735) (lf 702645109585575960) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 9150621000632472748108) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 7231817308207136849932) (lf 55530505150531) (lf 55530505150531)) (node (lf 811059) (lf 7453340386469849055280) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 9150566928849641881624) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 134702523645972) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 765693303332274196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227913)) (node (node (lf 7822230220957885309074) (lf 9150593961442522431532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 1103500668712976446) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 7453340372176197894166) (lf 136904298930389) (lf 136904298930389)) (lf 3293511)) (node (node (lf 15944730714125) (lf 1026920778115612726) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 828753600028393480) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789605) (lf 891820483057057824) (lf 15369789605) (lf 15369789605)) (lf 1116987274916986924)))) (node (node (node (node (lf 548875) (lf 981886979388424203) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 9150611983537613340730) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 7231979435594699227144) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805726941383) (lf 999900283352629284) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 8486313005409049673752) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 125359358771296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435608825923) (lf 828755799320117260) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121147495) (lf 1071964475802632260) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 100066027552796) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 134701985955872) (lf 4228259887) (lf 4228259887)) (node (lf 15034073292) (lf 891813891221798932) (lf 15034073292) (lf 15034073292)) (lf 3227927)) (node (node (lf 18143619768329) (lf 8486457135990288580660) (lf 18143619768329) (lf 18143619768329)) (node (lf 65425170161703) (lf 7305541231908302716936) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489244826) (lf 909811792090497050) (lf 122060489244826) (lf 122060489244826)) (lf 702645114081869848))) (node (node (node (lf 1597579) (lf 1026932871938015243) (lf 1597579) (lf 1597579)) (node (lf 53330676293661) (lf 9150611986836148224064) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584096) (lf 666609712812425228) (lf 4362584096) (lf 4362584096)) (node (lf 16040681643) (lf 882806693175001126) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552868493) (lf 7822284261949826400280) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515687) (lf 1103463281693196296) (lf 1515687) (lf 1515687)) (node (lf 48383411142724) (lf 7453340366678639755276) (lf 48383411142724) (lf 48383411142724)) (node (lf 17249018073) (lf 8191246185913173721150) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1103478676869480486) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 855766396733489174) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 828746454143238280) (lf 9150422830154240180278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322647) (lf 6051207670890045292552) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 7453367395972985421850) (lf 122610177917086) (lf 122610177917086)) (lf 1116976279532273688))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 1026940568519524424) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 6493929530858903093260) (lf 13624713411) (lf 13624713411)) (node (lf 7584211023) (lf 7453277332776530870314) (lf 7584211023) (lf 7584211023))) (node (node (lf 385035) (lf 9150503878454858579992) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 134699569905676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5167988804) (lf 7453160227091591118868) (lf 5167988804) (lf 5167988804)) (lf 17248821441)) (node (node (lf 86321931657349) (lf 11543314476) (lf 86321931657349) (lf 86321931657349)) (node (lf 864788446912544912) (lf 1103500667773452336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 828759098526138390) (lf 66526963769429) (lf 66526963769429)) (lf 3211583)) (node (node (lf 120407060603027) (lf 8265096208204882935862) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297241) (lf 855758700152094728) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 909823886718533664) (lf 15369789603) (lf 15369789603)) (lf 1116978477548142603))) (node (node (node (lf 1122439) (lf 8486204919017992585240) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 8191048000041778364428) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007267) (lf 7969876242132420296752) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 9150611964845915668504) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 1103503964429336596) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449731147) (lf 891794094777696276) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1237015) (lf 7822239241346715402292) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1103512763743715396) (lf 1482805) (lf 1482805)) (node (lf 136354476007636) (lf 8191237156723686408214) (lf 136354476007636) (lf 136354476007636)) (lf 3244363)) (node (node (lf 17594132414476) (lf 864793387868880954) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 6494019600652427411464) (lf 34088820228122) (lf 34088820228122)) (node (lf 9003074083391570215076) (lf 909835981346619424) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 7822338327135587500096) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 7453367386077380771848) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711999717) (lf 7969849213937586257956) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 7084369463003828371480) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 126459138850916) (lf 12282290339) (lf 12282290339)) (node (lf 12027628456416746422278) (lf 8781415867995595816972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7986798647) (lf 1071965575314260038) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 7822284264148849655836) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 134703730999328) (lf 7449468971) (lf 7449468971)) (node (lf 15034073232) (lf 1071957876316946452) (lf 15034073232) (lf 15034073232)) (lf 3195163)) (node (node (lf 48930482233365) (lf 123157382692916) (lf 48930482233365) (lf 48930482233365)) (node (lf 531458844581576726) (lf 5682263782215928414216) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690034767) (lf 7453232287984164061210) (lf 53332690034767) (lf 53332690034767)) (lf 819738704393715736))) (node (node (node (lf 7158066364012550996100) (lf 14228185172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046201075363972919787536) (lf 1035940071326974024) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 6493920523659648335884) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857723052202) (lf 999900283486847014) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112711552966797) (lf 9150449835259330035736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450149) (lf 1103472077786349576) (lf 1450149) (lf 1450149)) (node (lf 12175256455500821782538) (lf 7453367388276404027404) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9445854497302812229816) (lf 8191327250706466537534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004497941) (lf 1116978477548830748) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 1103490771497566246) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216432660) (lf 972859988789952534) (lf 48384216432660) (lf 48384216432660)) (lf 3326247)) (node (node (lf 972878684850651272) (lf 8412580088802280210486) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 7010438362724686807048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510329888) (lf 8191327230915257237530) (lf 6510329888) (lf 6510329888)) (lf 810733704162213916))) (node (node (node (lf 10000375941) (lf 1117012563684425818) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 9150539935839179931724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 7453160222693544607756) (lf 14161600707) (lf 14161600707)) (node (lf 16040911023) (lf 7453340383171314171946) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 954846691403137048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 1103489670241091596) (lf 11611234467) (lf 11611234467)) (node (lf 13758980293) (lf 6272586620770541846548) (lf 13758980293) (lf 13758980293)) (lf 3195139)) (node (node (lf 117108257235077) (lf 8265096202707324796972) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187603) (lf 134703329247300) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 7969786155846221561878) (lf 66526426865689) (lf 66526426865689)) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 9150539923744552026166) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 972852292208558088) (lf 12416622745) (lf 12416622745)) (node (lf 1859779) (lf 108863999754272) (lf 1859779) (lf 1859779)) (lf 864785690750451723))) (node (node (node (lf 1122313) (lf 6715389545532692463640) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 9150566961834990714964) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 855760899175350284) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023635) (lf 8191327243009885143088) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 1103478675795738646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 7231862348601457147924) (lf 1695947) (lf 1695947)) (lf 3326221)) (node (node (lf 10256632915856606773254) (lf 9150449850652492824628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 1103500669518282826) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007576) (lf 7969903249436533407766) (lf 136354476007576) (lf 136354476007576)) (lf 3277145)) (node (node (lf 86321998758028) (lf 9150449853951027707962) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911211163) (lf 7231916385199915925512) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 999910174259494944) (lf 61029808136231) (lf 61029808136231)) (lf 1116991671687872523)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 8265096213702441074752) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327662) (lf 7969885227341442498568) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16644882660) (lf 7969885242734605287460) (lf 16644882660) (lf 16644882660))) (node (node (lf 42334217805837) (lf 8412535036313332006936) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 855785093665898508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136356019617974) (lf 999917876880851032) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5570256915) (lf 9150503880653881835548) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 134702523777060) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 7969885233938512265236) (lf 6107586627) (lf 6107586627)) (lf 3326235)) (node (node (lf 101715094462613) (lf 136351522422836) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 6493920521460625080328) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393756454942) (lf 882806692369694746) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 954846692946640920))) (node (node (node (lf 2483101701) (lf 1117009265149542484) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 1035944469373550664) (lf 2885984291) (lf 2885984291)) (node (lf 140750441922744) (lf 7305577262904345001996) (lf 140750441922744) (lf 140750441922744)) (node (lf 1941709) (lf 7305793449980110340134) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980976582794) (lf 981868287690866712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416589961) (lf 1103486371437723656) (lf 12416589961) (lf 12416589961)) (node (lf 13758980291) (lf 8191264172823892541452) (lf 13758980291) (lf 13758980291)) (node (lf 17181868268) (lf 8781650089261079969866) (lf 17181868268) (lf 17181868268))) (node (node (lf 83417800140907063963435012) (lf 7084369473998944649260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 1103512761730449446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 7305649325995941199894) (lf 119311307415701) (lf 119311307415701)) (lf 3260715)) (node (node (lf 85231410240267290920763402) (lf 1116992771199664182) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 7969669054559328321544) (lf 12416639157) (lf 12416639157)) (node (lf 17248821465) (lf 101166210138144) (lf 17248821465) (lf 17248821465)) (lf 918820090991050763))) (node (node (node (lf 13221666949) (lf 1117018061242564708) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 9150566957436944203852) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 6125012663782550487052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925744) (lf 909828291610361904) (lf 925744) (lf 925744))) (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (node (lf 12550758563) (lf 1103464382010146836) (lf 12550758563) (lf 12550758563)) (node (lf 15906480325) (lf 7231817312605183361044) (lf 15906480325) (lf 15906480325)) (lf 3293443)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 134705074077790) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 909828289865531414) (lf 66526426767385) (lf 66526426767385)) (lf 3162439)) (node (node (lf 8043618172539877081226) (lf 12214730806) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184537) (lf 828752500516749320) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778798116) (lf 130854232637472) (lf 6778798116) (lf 6778798116)) (lf 11543863340))) (node (node (node (lf 79791760533807327459983364) (lf 8043555118842196099096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 9150593983432754987092) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 972854491231813644) (lf 125907840311429) (lf 125907840311429)) (node (lf 1728691) (lf 909831590682116158) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 810733699665920028) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 1103490770423824406) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 828755799856988180) (lf 13893198023) (lf 13893198023)) (lf 3260687)) (node (node (lf 711652314142883974) (lf 1116991671688036404) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319124) (lf 5460866824533992112136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909840411) (lf 738675003700281370) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 10537304204) (lf 116560715481146) (lf 10537304204) (lf 10537304204)) (node (lf 102816283967642) (lf 8191147077034557440008) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577847527) (lf 7453232293481722200100) (lf 16577847527) (lf 16577847527)) (lf 12214951990))))) (node (node (node (node (node (lf 548869) (lf 954865381221548043) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (node (lf 4362592303) (lf 972878683709308936) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 7453277329477995986980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 810731500642664472) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 1117009263874408532) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 828753600296828940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007221) (lf 909834889216999492) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 6863008536317934354460) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 1103492969715548186) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 7453277320681902964756) (lf 16040845519) (lf 16040845519)) (lf 3227925)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 6272523563778688778248) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 855768595756744730) (lf 122610245001371) (lf 122610245001371)) (lf 1105931))) (node (node (node (lf 1597575) (lf 116553870278663) (lf 1597575) (lf 1597575)) (node (lf 35736342749209) (lf 9150566950839874437184) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 8191327221019652587528) (lf 1581121) (lf 1581121)) (node (lf 15906463915) (lf 828759099599880230) (lf 15906463915) (lf 15906463915))) (node (node (lf 95117487743109) (lf 837753098406936600) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637129) (lf 9150621013826612281444) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 999900281742016524) (lf 40136939708425) (lf 40136939708425)) (node (lf 17249018103) (lf 7969876249829001691198) (lf 17249018103) (lf 17249018103))) (node (node (lf 10403111059) (lf 9150539909450900865052) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1103500666968145956) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 828747003898052630) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 101715094446217) (lf 102266795671606) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 7969660047360073564168) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 7453340374375221149722) (lf 123160269373598) (lf 123160269373598)) (lf 1026904287253135384))) (node (node (node (lf 2483200005) (lf 15436177510) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 15435874376) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 5682272791614206427148) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 8191264187117543702566) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 7822338305145354944536) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 1103503963624030216) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 828744804740546580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7382745150)) (node (node (lf 99516339626131) (lf 7822257251347178405932) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 1103489672657010736) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 7453232285785140805654) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244337)) (node (node (lf 102815008792731) (lf 9150503894947532996662) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 747672307484590088) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913024067) (lf 909820588183601184) (lf 6913024067) (lf 6913024067)) (lf 1026906486276390940))) (node (node (node (lf 188423) (lf 7822122132363240767512) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 119860995244116) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021443) (lf 7305604284502109274124) (lf 55531042021443) (lf 55531042021443)) (node (lf 679987) (lf 7969849220534656024624) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1008889886931681304) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1103486372243030036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 101165002129428) (lf 1695823) (lf 1695823)) (lf 3260681)) (node (node (lf 7822230218758660702340) (lf 9150611975841031946284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1103490773510832196) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493337) (lf 7969849206241004863510) (lf 123709622493337) (lf 123709622493337)) (lf 3342663)) (node (node (lf 18143888187405) (lf 9150611981338590085174) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 7231871349203642138632) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 909834881834975264) (lf 15906676933) (lf 15906676933)) (lf 819754097556504628)))) (node (node (node (node (lf 286739) (lf 981886982677020730) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 1116994970223247418) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 7305766411889671651336) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726941351) (lf 1071957877390688292) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 810731503327019032) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 126458870415456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 7010528436916257636364) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121147447) (lf 909835988728627270) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 9150404801462079504412) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 16443179040) (lf 7449485359) (lf 7449485359)) (node (lf 123159128408208) (lf 909828289731313684) (lf 123159128408208) (lf 123159128408208)) (lf 3277079)) (node (node (lf 48930482233367) (lf 954862084565925940) (lf 48930482233367) (lf 48930482233367)) (node (lf 65425170161687) (lf 7453115184498247565320) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060489179290) (lf 972862187813208090) (lf 122060489179290) (lf 122060489179290)) (lf 774702701744422923))) (node (node (node (lf 1335443) (lf 112157702848523) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 9150620994035402981440) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362469408) (lf 6051198665889813790732) (lf 4362469408) (lf 4362469408)) (node (lf 15235375275) (lf 891813892429758502) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293049477) (lf 8412580072309605793816) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 1103464381204840456) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 7969849200743446724620) (lf 1663051) (lf 1663051)) (node (lf 17249018041) (lf 7969903271426765963326) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 134702523793446) (lf 16040583343) (lf 16040583343)) (node (lf 48384216547396) (lf 882787994900365334) (lf 48384216547396) (lf 48384216547396)) (lf 3227943)) (node (node (lf 972861642219094152) (lf 864791188845625398) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 6124994647185017716744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 7453376403172240179226) (lf 1843297) (lf 1843297)) (lf 774704900767711243))) (node (node (node (lf 10000343173) (lf 16644137080) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1117018059967332424) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 828744804203675660) (lf 14161584323) (lf 14161584323)) (node (lf 7449927759) (lf 882806693443436586) (lf 7449927759) (lf 7449927759))) (node (node (lf 385031) (lf 116558433779736) (lf 385031) (lf 385031)) (node (lf 10994520702001000833034) (lf 1103472078054785036) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5167988748) (lf 7969669061156398088212) (lf 5167988748) (lf 5167988748)) (lf 141303889002688)) (node (node (lf 99516339658901) (lf 1116987273641525292) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1103503966308384816) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 7231916392896497319958) (lf 53332287332377) (lf 53332287332377)) (lf 3244351)) (node (node (lf 120409073885339) (lf 8412670160794827784246) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 882780298318970888) (lf 12953526453) (lf 12953526453)) (node (lf 1892579) (lf 972874282441244704) (lf 1892579) (lf 1892579)) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 702645112269930520) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 14227996756) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 8781343810401557757964) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 7453376415266868084784) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 9150620972045170425880) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 134700240994326) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 909808493555613716) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 9150404814656219037748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179428) (lf 1103492972668338246) (lf 3557179428) (lf 3557179428)) (node (lf 123159866671256) (lf 7453376400973216923670) (lf 123159866671256) (lf 123159866671256)) (lf 3342667)) (node (node (lf 15944663597068) (lf 105565599039546) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 828755799051681800) (lf 32438948806682) (lf 32438948806682)) (node (lf 1892455) (lf 972886377069330464) (lf 1892455) (lf 1892455)) (lf 918833285130780683)))) (node (node (node (node (lf 1106053) (lf 918839882200645643) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 918839884616663104) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 7969876220142187741192) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892581) (lf 7453367401470543560740) (lf 1892581) (lf 1892581))) (node (node (lf 1400971) (lf 819738699897421848) (lf 1400971) (lf 1400971)) (node (lf 12282355879) (lf 15301738596) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 828759097855049740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 972888582535184458) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 9150449837458353291292) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 134705073340448) (lf 4228243495) (lf 4228243495)) (node (lf 15034056848) (lf 7453340371076686266388) (lf 15034056848) (lf 15034056848)) (lf 3244315)) (node (node (lf 48929945329673) (lf 125356405981236) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091763) (lf 666607513789169672) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510338139) (lf 7453250302382673575962) (lf 6510338139) (lf 6510338139)) (lf 837753097467133963))) (node (node (node (lf 1089541) (lf 1026937272601968724) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972785569808) (lf 1117004865827602504) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197695665) (lf 828743704692031500) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757540335786) (lf 1071957877524906022) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 6346382602072256233604) (lf 918817891968155672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 1103473177297993736) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500754599946) (lf 7969876222341210996748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105589) (lf 7453376426261984362564) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 7822230229749414133804) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1103492970520854566) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 6272631657866327261206) (lf 119311307530437) (lf 119311307530437)) (lf 3162411)) (node (node (lf 1269787) (lf 8486367065097252634678) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 7231799291609604079624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321433) (lf 891802890870751264) (lf 15101321433) (lf 15101321433)) (lf 837755296490422283))) (node (node (node (lf 11074117765) (lf 1026943867054456843) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 125358016593996) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 7969669056758351577100) (lf 15235342531) (lf 15235342531)) (node (lf 131407076245678) (lf 8191264189316566958122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 9150539907251877609496) (lf 1187979) (lf 1187979)) (node (lf 12550774955) (lf 1103490769752735756) (lf 12550774955) (lf 12550774955)) (node (lf 15906480331) (lf 6493947549655459119124) (lf 15906480331) (lf 15906480331)) (lf 3227907)) (node (node (lf 117110136316053) (lf 8486457131592242069548) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 134703463465030) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 855785094336987158) (lf 66526963769417) (lf 66526963769417)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 123157516910646) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 999873890375434248) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 111063023042592) (lf 1859747) (lf 1859747)) (lf 918828887084204043))) (node (node (node (lf 40133852209157) (lf 6862963498122637312024) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369412773) (lf 8412724220483030745172) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 882782497342226444) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 8781623053369664536624) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 134702523662358) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 7453223277486374420500) (lf 1695943) (lf 1695943)) (lf 3162383)) (node (node (lf 100615582834835) (lf 954862082686779444) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 1103512764146368586) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454554264) (lf 8191264178321450680342) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211615)) (node (node (lf 10537353364) (lf 12482838586) (lf 10537353364) (lf 10537353364)) (node (lf 104466155454634) (lf 7305703361494888349704) (lf 104466155454634) (lf 104466155454634)) (node (lf 65427854647335) (lf 1071967769371164704) (lf 65427854647335) (lf 65427854647335)) (lf 1116991672963498036)))) (node (node (node (node (lf 1597573) (lf 981890277923356683) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 9150539929242110165056) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327646) (lf 8191246156226359771144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040960227) (lf 8191264186018032074788) (lf 16040960227) (lf 16040960227))) (node (node (lf 80999653353768227677749252) (lf 8486322012608304431128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 16643981424) (lf 12416508069) (lf 12416508069)) (node (lf 126457193447558) (lf 882806691430170636) (lf 126457193447558) (lf 126457193447558)) (node (lf 2039929) (lf 1071975470918910040) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1103486373316771876) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8191246162823429537812) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 119307280507029) (lf 9150593965840568942644) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505339063) (lf 828743704423596040) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 891813891624452122) (lf 123710025195727) (lf 123710025195727)) (lf 10201653272))) (node (node (node (lf 4630585349) (lf 14630469643) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 1117009263874179144) (lf 2886000675) (lf 2886000675)) (node (lf 140750441922736) (lf 7453151215494289850380) (lf 140750441922736) (lf 140750441922736)) (node (lf 1941677) (lf 7453367402570055188518) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980775231620) (lf 1026904284635660312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515697) (lf 1103489669972656136) (lf 1515697) (lf 1515697)) (node (lf 14698520779) (lf 8781559983183671934988) (lf 14698520779) (lf 14698520779)) (lf 7449862207)) (node (node (lf 83418980732527781374738436) (lf 100067101294636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 134702523826218) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098997070630109380) (lf 7453223278585886048278) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 7822338321638029361206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107974297) (lf 8191029983444245594120) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668568) (lf 882796790993436704) (lf 140752589668568) (lf 140752589668568)) (lf 954848891969896476))) (node (node (node (lf 13221798021) (lf 6346382606463792283672) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 8486529206778466173004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 972878686393663536) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1103472078591655956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758931085) (lf 7305604288900155785236) (lf 13758931085) (lf 13758931085)) (lf 3318163)) (node (node (lf 117110136283269) (lf 126455380754476) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 134706147819630) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210304249880) (lf 972878684648833046) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211591)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 7231862342004387381256) (lf 16711622809) (lf 16711622809)) (node (lf 55531914428452) (lf 891817184522125344) (lf 55531914428452) (lf 55531914428452)) (lf 1008900880973791243))) (node (node (node (lf 9740205138888510980100) (lf 8264916047727113371672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 8486529211176512684116) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 828752500785184780) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108019663920054450) (lf 972881985465417790) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 1103503964563554326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 7231889370199221420052) (lf 14966972619) (lf 14966972619)) (lf 3293455)) (node (node (lf 819738705199775878) (lf 7822338320538517733428) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 5534653800828964536328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51683154083914) (lf 747682203089240090) (lf 51683154083914) (lf 51683154083914)) (lf 3187075)) (node (node (lf 1302559) (lf 8265096210403906191418) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 855785093397463048) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 828755800930730020) (lf 16040911047) (lf 16040911047)) (lf 981884780365135883))))))
set_option maxRecDepth 524288 in
private def p30848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc251504b862e01a4046904b20ab0f9411f82d10e761df43978f38a097082c246cd4b20962fc2230ce391cca369c72a8c111aca32b4034830b011a08fc07f8209022e00e417282cd1f1a1cec39c873f0bde1df43c087790dae1b9437c86f3002a01fc06a80a308c21234829cea51db23aa27c5cd951b3231a46cb8069062e022c1728f8aa0a3070c827cfc705a141363598574a0973fbc6e350498c7e0c027e3cfc70e31411e0468069062e0e2c6a98bbb1a96315407f83e5047e00e417282d10e761ce439f877d0f021de437287450de601ec19d809f045234ca3a9c7790ea51d3e18b806904163fec79c872f0efa1d3a822ce3120870e2c6ae476f8eaa1dba820c77f0e2540fe04580fb05d2010c04f503d8222061c0b7503b812a08647b250398062006c2434fa79f4e0b4281bc0531da93cde17480fb1e6d40d6034828aa06701b404346fd8dfa03527f3c0691fcd40c608684f701e53d960868f3e92233d940514907920e1014488502f868603ca816c429045d40ae0478f68a05304140fe50278eba1b82812cf550ebd408e1e483b0a0430b8419d501f8992144280ec449096d406e08680f2a033001403d4f679ece035280bc3111e71405608686fa8ed71d7c3b0c7810ed51bee04b831d01e51bde06a86f70df61dfc3be86e10ec201f40038494a0270ea4212501180e20c7c079500984160234804500f89f216b2806c4f90b6e16a2805c38b0e65402608b900787163da2802c2d1001e06f2801c039014540067ce873a8e031c0406a4fff80ca06340b84ffd8dee035279dcf3b0515269e20289a69fe301947f84ffb87ca102a7fccf9d0e8d3fde2db85a28937112c24d4ff580ca02027f9c5af0b453fc601e807a9fdf063407e830b0e653fb60328f5e9e9710a419f473380ca3dcc3bc87330512003c0028f4a9ee7019437487111ee53d9e7b3828e9fd701940c681728ea31dec3a84fe986423eea7f3c1170412023c1f2838b037a3f3c7f2cf6b0e2d3d4e00a80d51ea61b527f1c7790e7d3f8608f8fdc9fbf03c428a4fdd80de08740be4fd7841602347eb47598efa1d627edc24506013f6608f8fac8ecf1d543b34fd7881606f43a987790e353d967b280d49fab1be406a4fd39f3e08ba7e8cf9d0ddd3f3e08b816e9f9b085c7e5c32108410b2e04782ca9f933dac3914fc78ef61cf27e2c09f1f871cfc3bc86f29f83024c08282f71f1d3efe7b5873a8dff1bfc06a4fbd86a60dc277ec7371dfa0cea1f7c35307dd3e2e11f8f8b1e713eee10b84249f73026c0fe4fb786ae10241f547058e0a1e043714fb586a60faa7d9c4fb01e53ec628385a89f5f040c36f4f3181b603847984fad80de086c1ce817a9f570d4c1b74fa9859a3e9e06a8f530e713e963bf87369f47063403d4fa18efa1cba7cfc7231f3b1df43724f9580d23e527cdc5af04653e660c6822e9ed3019c06a8f6902e93e5e0778424867b1ce47b7833c9f2b00ec03d46ed8f021bb279acf3506793e4e37b873701aa06ec1684f91820e3e3e02b80b69f1b023c034823f1eee3e2e166872d1f131e0439c4f679ece1cba7c3c0691eed3e1610081e301aa02847b2c6f70efe1baa36fc093009a02da369c72b0e661b4c36f86e10eca3d927c1c6fb01a93d967b2807e9f03035424b86fb1eff1df43b04f7d843601bc1ce81809ef71cac7bb4f798e661de43b24f77847e0a2a7bac44909313dce03d800302dd3dc604f833b0dda3dbe3c087449edb026427a80f29ed71df43864f698e1a3d9e3be86fa8e971b7c3a54f65800e125a7b1c77f0e113d86033803d01fa06347afc07b1e67035479986e09ebb1dec38c4f5b870a10727a3cf470e553d66104816e9eaf1dfc3954f558f021c523aec77f0eb91b6606a86fb0db21d8424a4f538f021be27a8c71f0461076604a81d89e9f035437d8f4d8db21c340b8470f8e1e1dec3984f4b82de01ec7a4c7091e8f1dfc3704f458e423d0e3c087049e830aa42204f3f89f203ca79ec6df0e653cee39980d50dbe1bfa0eec09503b93ce611f828883bb049c0ee4f3786763cd606a87431e671dfc37b4f3180aa02da797c0dd08493cb62a486a09e571a443614f29812a0772793c68d0d45107e34586c2883b107c076841c9e4b03bc210424f849a093c33f4f2386961102790c1b903d53c7e34586c49e371a1c78d4f1d866210aa78dc35906f93c6610f842101e216aa78bc6990d021b2c1e386b49e2b3bb401a4f13845a10b2788c3d51e193c3e34986c49e1b1a141ad815706f93c2e05581f88a2f0c9c16f450d8a1a037c28b4f098d2610141c94f07803600c42414f05996e0ba47364247848e09141fe4f0386ee048c0b04edf88a63b7a780c11f02c13bfe3958efd8efe1d0a77dc0db01be169277cc503043a169277bc07309353bd63b18ef38ef61c3a2fdc49d0bf6180c33f4ef186b60dea777c0e501d600d2776c247049219fa775c07309fa126a774c50701e53b9e09285289dcb047c0b14ee389f21452770c3230cad3b7e04c84fd098d3b762dd86bc9db71b3435e4ed3813211347694ed989ee169e039844b0939168e2d380ef0b453b5e27b85149dab01b408580869da7135427a84c69da313dc24d4ecf84960b7a766c6450d793b2e34586a29d9304bc0eb4ec78a42148c01a4ec5866e1972761c35708020fa2760c24b064a0a7275fc33705d5) (ReplayFast.packedGroup 6 0x61439b417f9fa601ea06ac30d00de08fc06a8fa302fd3486046830d1c4a2fa46e18c8b07ca03fc0f1803905ca3a92247c081091e1c6e6cc8e291c9a023410583e5062e08fc168873f0ef21c6c72e8dcd0e9e341c0ce874f0e6e341a3a7c08d022607840de448f8dbe02042478d971c4a2fc41058dc70852127468087370e8b067472847398baa00d239bc11f0e5f01bc0bf46f989be144224ec0ff032607847e98f94891f1b7c040849d0e6e03545e28d8d0dca33841c6c19d1b41035611f8069030a023c186806f04160f9424782d10e761ce43be87810e5e1be439087451a42067c0ce8e971bae301407e8429046a3d2c3a78f7701aa16c41c6864b0d8134861058069030a023c1868ba519de03fc21482351e9603543a78f77071a192c2cc86c08e6f0c345f48d951b8603fc10583e508523fcc67d819d1c6112760379005093a2f146c686e51ff63382372c429040a03fc11f808f061a024c0c98f950dc21b943bf877d0e6e1c8c166822f05c20b8c0ef8f911b211276037848f1ff63482247c30d011e08fc1f282d10e721e0437c873b0efa1cbc37286d7041601a40898f6f03c22f4c07f803b01aa3ddc00a807f09ce17bc221848f093a37b2690c30d011e08fc1f282d10e721e043a286f90e761df4397820b00d201bc5d28cef01fe10a406a8f771e96139c2f7864b1a42195c06e80ed1bfa05ea802c30d00de2fa46ca8dc301fe082c1f284291fe633ec7fdc11f02fd3fce0c981e10e2a08ba7e7c0ff1f29060603781809bfb043c00d83e5011e0c3404982d11ede1ce40ef8781016e1d1481046df8dbe0b0c72e46df810237f436f87189f8b0adc7004f7b8c8a0bfa36fc30d011e08fc36f8f7b18d236341728f93859a1ce43c087451ee53dee11f830d1ef6328c6eb80fb05ca078c7c94fa3821e047c7b78f9b9f36078c0f08c3e9f3731ec0f28cee9ef708fc7bd82e505c60adc6424f7b83420c3404783e505a21ce43c087450e761df43948f7318f603ec7c981e51ef6013c6774f93811e0f94168873f0ef21bcc7b78003013d3dce1868f729ef7077c63d81e519de047c0b0836d06f236e4021825e8dbf1b7c1618da08dbf08fc0478069061a082c1f282d10e721cfc3c087790df21c8438d86df1ede0704087811305860c340378d0f1bae066c0808429046605ec06a821d0b2a3a6236fc10303be1b7c17082c31ef53e3e6eb81e11a1d3dee39c87810e8a0c346eb8f73820210a419d4f6f811e082c1f2904f037937f67128d951b8610a408083e5061a37f47184715811e1c94390877b0f021cf438a90049bfb023c15b8dfd047a0b8c77e82d09e9b3dbc39c4ea59f8a0b3a1c7c6cd1d990206040838f0e19391e70982b71cf91c361618e7c871f0e3c6cc8e291c9a354c046820b07ca045c18b823f07160b4439d87390e7e1df43c087790e1a1d3438d828b1ff606f41148dcc871f090c1c78719858639421c7c30d071e34a41c5823f011e01a479c872f0efa1cec16682e308c3364415b8da0871f08fc047830d07ca0b4439d877d0e5e01a41868f3905864112145c20b00d20e2c7e74243858638c2040c461048638e47328da71caa30446b28081031a3782040c38f041203fc11f808d061601a4040828b1a2e0154104823f011a0c2c03481df1bc21c2408387188e13045c10486e10efe1c247ff471981fe124c16687390f021be439080d5094708c4273849b8b5e1452249c0ff00f600fc752809305c2137c05d428b822e03fc11f808d061601a401d8f950dc21dfc368872b1f26005414584e70886124c754807309350e3e10480ff047e023418580691bc206341c781df0103128c7c682cd0bde1cec39c877d0f021b9437c807b0102035401f849120a5128e04982e105c63e44709449b80d2123425186e10bde1dfc7bd448d80f600fc24d8ea4871f045c104808d037e1c5c3be870d1ffd0e1e0469050848712347148e2517d236546a3830d011e0f9403280ff0416045c7b99045071e0e1c38c81c30af2370c0c684290486391c7a687390f021c847f982349e9b023c18682d1047a15ee15c8dfc8487045c047857b1e9a0b4412186689f17023c04982d1059e08f41708f8f1bf93d367a6873a8e3303fc03283e5011e0c3438b87190efa1dec372873d05a200147d18dc29ee7416c10580ff00ca0f941868fcf0e121dfc3708065011e3dcc3bc873f20320b42326c59b1ed11236230809300d20c5c2469045071634a46a98bbb1a96023410580ff07ca08fc168873b0e721cfc3be87810ef21b94394872f0df21c843a2871b051603542f784e71f1615e48238d771a6610a47a5833b0c9a0b841718d791a7e195c02b80dd01da02dc2d481df1f35411e07f904a9f1703fc04681c30382043c001811303be01ec666818500aa05841b683791a7e0b8c12f448d891a2f146cc8d29041e3fbc6c6448d862e01a4046905504161234726446188c23e2c8238e291c4a2fa46ca8c8b061a023c1f280ff00720b94167873f0ef21bcc04f81e31b85412e2cd80d4a08f0e2c8238d289f1711847c58461011a082c8258e291c4a2fa46a38c8b061a0f9403282e5059e1cec3be870d1f9e416e0c68dc2a097082c0468069062e412c5fc8e4d1aa6326c1f2823f022e03dc01c82d10e761ce43be87810dae1cbc37c80150522035482cc443092617bc2738e6f20af)) (q (ReplayFast.packedGroup 6 0x3e747e74f9589c202ea74dc38d1d353e4e31f82fe8e3331ec17287189f23086c08f817a9da33b445e9433d86120cf41664df789ce192c079832f1bed005611f830905c61dd400a82cc9da30b0c6eb4e01811e109c38d82e103ee3eba6e1c32f0841351e15c8be099f718f435e4015847e1cec39487071fc601a4047801488cf0b8c2334be9805e04a41be82828b8f3bac3878ed088cf0aec7044015808e0054130813f0b8e119c2ed457b87c6109c20d42439b860404040824317d215ec64582e503c600e404f86ef1c623e74700807b19f606343bc8d468af715ec7184f8d800a38fe7ce807a8af7380467d87790af6351a3bfcf630efd15ee0c68055020215ec170870900f600fc71f8f8b820e137c05d4f858bd63bc622584869ccb015472bc107016d15ee1848101031a38e42bd4e558866107271cc23d007a0b34800807a9c03019408082010612023c0f08193022600ec03d86e10dc61b9c82087691e861c940df813f0462146c68bc5950afd1d36021823d0e8b027c7e182cc8e3310b438d46e588a2113c33f459980f63d24768438d865e108a119c35106dd0206040874d046636647268e65047e0c4c1f283850e3108ce119874d01020e3472a8e511922371c2148d9703c61334700820b070a16645f880390efa3bc40bf8d4b1a02061408f805b06f207e40b045999922371c2148d9703c63f14266c30b092703ec02182e91ee1118623584cc876f047c0be438d8e9a08fc185823301020e141c68c6905ca0b3439d8fa11dd50e3611f830b076e0b4416683e505ca32b2119c74d01020e1471c84610e9a02041c2838d1b2e39545f8808d0416371c214877d1de2352c6808745070a1df46a5811f00aa395407f830b00d239447ee8e5704660a2411d848d85723802119c4290e623cf47ab87250dfe1d0c7b9859905c208cc08381df016d0e363a6830b08c201a40408385011e08fc1c68c111b4e378407f877d04021c4c7758d651a2e1cb479e806f1f121ba437f82cd09ce0b8c7098493030a067c7fa848d1d5e12a47544493823e01545b18093092606647578fdd1d6213bc7548e7d023e01bc1d1839906f2059c29c867f1dda115c01a4493820e124a1c6c23f011e0c2c03483851dd61cb43988f3d1f121c9416882cd07ca0b845e28d8d01fe1b94214877d040a338469486ff071a047c7c281df046616647ee8db29f0b047c798817c9ef3044c7b744618e9a02041c284611c7339946cc8e4d06260f9411f871985a20ede39d8fa105110ebe1d78677076d118623087188e1b0a3c7bc849688c31d341858081070a08fc775872d1f120b4416682e30e1a0f94230474d81020e146ca8e391c4a38a41f283130e9a322c17282cf0e7a1d4477e84291b851d366ca8e390416389418983e51c5202041c28dc30852102c3a68f8905a2003c7eb81df020e3e2a249c06509251936109864c8e370c2438d4f7181163dc279bc08b1e6d244604589109e7701a479d4f6780d23d9a7bbc0f91f0917ee03985fa8da701ac3694f6184063d827b7c3131edd3d2e1868f4a9eeb024480e4f59862e402279cc4eb1ee93c0e101903c8f0301cc818477f84063ffa3bec2031fdd1dee04590028eeb0c447c6407f80ca01fa03dc06500f501f6032807c837b02340de428980d20a22051c08b01450b3604782cc837f02340df41c3811a070a24bc06b092d027e045809e89670244259449580d6125224cc06b0931070604681c0851b01a4146429180d20a42147c069051d05d6033817482e3019c0b8417380ce05ca0b7c06702dd12c604884b0896b024425a40a181160282052c08b01490b4604782d0896f024425b42cf811e0b3a36bc77d0dad1dce3be87728e531df439447078efa1c1a3b4c77f1ff91b463bf86d08eb71dfc3b447558eaa1d6a3abc77b0ee91c963bd87248dab1e0436a47278f021d5a36ec7810e4d005636e80148db71b6c00a46d78dae005236ac6d500291b46368801482ff03f4032817e9dfb0f94105831308153bc6032820101fe064c01d81e102fd3bae03490169da3045c0338f588e9f08043a74517812e145a767c05b1e053b260398ed09d83042c76b44c78132131a05fc093017d02ee04980ba86ff1a1c1bf43818d0e0e0214ec07105390b7e04b82de9d4b025c76745418d0a15020bdc06f02f5060e03781828173024c05c40b7812602da05ec093017905f6037817c8bdb1a0c2f645478d0a151a2a1c6850a8514fe342853e8a8b1a142a2437d8d0e0df21c1c68707050dee343837a8d6b1a0435a4e47812a3b220ebc09503ad075604a81d483b702540ed449f80e6127a250c07309411de60ce8fd88e7f1a1c778472b88a63baa06ac0711d81021e1978fb28103020406a8e391cca369c72a830b011a08fc6f08101010e32b417281e3059a1cfc3bc86f3013e00e40218e471821021e7328de11b4e39540438c110e26345c39b819d1cf91c6e77e82cc8e270404100823f011a0c2c03481130326078401d8f950dc21dfc36887130e56005438d874e810f021c0d08e7c810f0134081806f010d1c6e0df8f771e72171c28e83e70dbf1a54334448f8c821af206ac0810dbe123c06a871a9a43067439b449d833208c206ac30d01aa36546348d971b1a022c172823f1f2503561058d2100d203545f88c911b8e03fc01c842903c61274680817f1bfb) (ReplayFast.packedGroup 6 0xade00a846717f2119c00a82430d622fc4170804d020602ec18582b70402045c0408101011e01a438c81a91d2e3f2474c8f4f043e2d6427384e11ca9119e00a8466856f1ac4121801503be07847d782e1056e2fc45fcc1030e32066c6ae4bf184020c2c11f82cd0e763dac76842b79a1e0056040801517e238a46cc8e4d193602346e6820101f20adc5fc90010072352c68387791cde354a6a5d0011a950ade64d8e29062236646e681e301f21d3415b8e068e9b0b9c3a64745807203dc3a24d4b83ca044c01c80f7047e0c4403d86e10dc63e947a182cd05a20b9c7e24bf1802a0204121830b1b2a04045f88d9718d208fc17282cd0e763e746808ce10ef234a41618bc50072063403d4d018202079c0208dc697e32fc47f78c911f86064c0c68d010ef2352a7e1c03903c6080408083ff02fe01ec37086e320823d0c7e18d010ef2352c08b877d1d8606f27e1c1131f853fbe185823f1fde00e47124fef8e2630fc3bc8c55031a3fbc15c8c849cd713dc8024c21831a01ec3bfc77f0dc12fc661082c317e130868048e6b202e39ac01b8185047e04041858187031e0b0c5c78ba518420b940f1874d008a0b345f08c151fc60de429e86f302ce029401884c9090540268048e6b202f0b0c5c78bbb00821de45d25009847e0c2c03482c3022e02340808b8f05ca078c2d282cc9cd708fc1858e2505862e3a712c10103c6371e17287449b2b36343588dc6848736541218e24802b020416180151c5236647268bf91b9a400407e8201011a0c4411f83ff1cd601ec3708f571f4a3bac7c382d106ae1a541ca808d1cdf045c8044e6b820e0c4411f8069006e00fc73584df01760b8416687750e763e242f78f9d1faa3b647fa84911cdd4026188823f00d201ec3708f570ed21b4482c8f86a003064c0c68d070ef2354a7ecc1711de61b6a246c4f70a1d00561618081002a38946cb8bf101fe3f6468087791a96082408b8dc7091a06347fecff10dc23d8c0b84fd99b2e0ffc089803b1b8e07840c98fcf0dc21b8c8208f431f871d3c09e8dad86a60fa2666c0dd01b6108200ac1071fb208fc18482c301020ffc7fe8101002a2f148008ce100aa1de4694818d0efa080c1c48eb705c202ec26f8dad007e01ec3708fa507d60b4200acffd1fb2020400a8ccd0ef240240cc818d1aea1acc80b82e31f85405e11f8309059a1dd439d85ef0e5218742ec82b91a7e00f413050098ef2015410081071fde3adc17080bb09be3f0c7f78101201200fc384807aa0130ae470b4eb78202041c11f80690612023c16687750e763e242f78f9d1faa01ec7fa84e7007e124428884df09423ada67bc03f00f5333667b8185199910ce21986bca00b112c77b500380661212800c23f0612064c7e786e11eae3e9414482d11fff0d5c1f54fc3857234fa67bc2b91fde3f0c0f08cf6999b064c0c68f7d19993ff63588d8c9f9316c41188fc902e13f661218d949c031da47a84719809a40ca233c6b10202090c11f80811c02119c38c4d478a5a04fa38cc23f06120b3439d873d1f423d7468782891fb21d3a00ac1070102090c35880150ef2040410080690612023c1618bbb022e1c640c28d471e9d3f967b581709cab3b742d54d479bee1de45dd81171586015411f83091fca0b8405b80bb03be138476786bd07c6395238cc08104861ac400a877905862eec56180550202080411f80690612023c38c818f18423ff437f8f3d1fc60a2416682d1070a0b841f18d469ffb1de45dd8117158601547fe8be106f23f9417080bb09c21af480490049fcb139c11f8fe49ffb139c11f82e31fcb1dd419e85ef0c963094732c32f0cad1c6604082430d6200543bc82c31776045c56180550202080411f80690612023c6fb871903be3b3c1f185a5059a0b846a3c0bb09c23ff238cc08104861ac400a82c31bee2b0c02a8e64802b351c0c280150e313dee2ca81711fca06fa2d2c2010e7a3e247ae87251faa06fc11884e70af216542d78c23043e169200ac185020208fc1848e010342005416682d105c60f8c15b8d3f1eb6171a00ac2010e763dac7bd81e1022600540b882bb1a7d3dee6668ed1822e05c26fbc385073a171c5dd4d47847e0c246a38df7059a0b8c7688ba5030e3df45dd4ed1856e33dc0c38f7d1a7d37de11f83090e763e84144838505862e940c390011775351e1618719974a078408980151a8d1ac6121823f011e02041ff8ed101fe1ac438c4cef847e3d5c7d2828905a20e1458ac3e308351ac66eb81070102090c7688fff200633bc0c287791a66082408b81911be637dc077900900aa2c540408f7b202e02ec27086bd0d6216f4802815d0aed405e05a85109bef1de46998117041237dc804c3851dd63f1e3988ef302e937de3bc8d33012603fc7bd81df1bee0b8c7e3500588661ac41f04df7822e082411f80690612023c3ba82cd0e360cf439e8f89084e3d747ea81bd1bee0f8c074841a9ef7015458a8e65816e02e47328f7aa00706140c48d331efa375a800c21b03013ffe7688dd71fde3f1e15c8db89d9f06f47e382d09ccb399476782fb07fa3ff672a86bc9ff73bb41414ff38a0a169a7f7c0ff06120b8c71c4fd9870a3f5e1f1841c9fa71a1c34083e09f8708fc1848fc305c633dc0898fcf00761b843718fa51e860b447e2cfab02793f0e07f823f061238e41668cf70e76))) (q (q (ReplayFast.packedGroup 6 0x43c39d8fa11dd60e14821819b0e5d08ae7128015183608ac7f78b8e886f1d4477e422b802a389408e8c2107f608ac1608c04845703d474d82f9018a0af45618c1117a60a2c1f2822b033a229421b86bc9843389400a8c212002389411f801518420af46088f7917490a2e11f8c1117760f941458fbf05a130867c782bd178b2e940f08bd28e9b146c2bf46b183be02dc170837104bd047608e8e071ca114760d28fdc87cf08ec7f88f47051105b61ac837a823b389400a811d02da0f9c28e8c6900720c4411f807b0dc23e94709451d87ce368408284310562364419083111d3238e21f3c3e7040207fc1908311047e147463d803900f61b847ab8fa51dd60b441c283e3084914761f38093041a08045e28df500de365a1f3c51d07ce0ffc1988ca31bae10ac35843e7847e0c441f382d107c60c842188c23056208fc18883e7059a308404780690e9a1b84373876919de1c9410f8db91c2e34fc7048e1e984300f41738c5518f6045c610474d9fe201ec01c8c848a3b0c443a686e1047e3e9416682e105a20f8c37387251eae3bac1c282bf1bae3ba428e8d0e9dd3041402a80b703be08bc213841c9c5301bc10d80f29c1308c408b8f7a8e9b3fc415f82b51c1105b60b6874d0029384e16682e71b220ac46d0474d857e36820b6c11d1c4a00540b681051c5232b46f081e306221d3470982b11cf939367e880a09c533adc188823f07ca0f9c1684e17990a078c6dc4cb5843a05ea0b6ceb71c4a0474188823f011e01a40b683e705a20f94656803900f61b8437186e70ed21bb439284e71bc2078c0508231099216962d7851287cf0c4404780690e763e247ce8fa11faa01ec7fa8f8709ce00fc01c84910bde32d42d38cb882db0054712811d0b4a385c73e8e1702da0f9c77c4e1b8c7a18da1f3c311047e3fc43708f571f4a3bac7c382d10d2a0f9c1ca451d862208fc0478069022600ec0f0807b0dc21b9c82086d10e4a06fc118851d1c99385e188823f011e01a41f28e2905a2077c39d8f891f823e747d08fd51fe201ec7fa8f8709ce00fc24885ef1c2e169c70d45a5862208fc7748d6507ca38a416881df0e763e747f8807b1a7e00e42d24ee986223ba4399838b1cfa045c7fe8ef98562384a2d2cfc118a904767128015023a1654188823f0b4a036c0848105171e2f4c0f182011df22eec602877918462e941f181131d9d3be61008321062208fc08b8ecf07c610842188c048b4b0c4411f82c10b4a2eec6028d178ef2308c5d283e305a21cf47ae874f17a5169660283110b4a2e3c5e981e30e9a0ac45f045a58862045c1908311047e023c0348bd31a2e16941668e9985c20d3268bc11704120c4411f8e9b05c20b347f2873a984b3d8c7a84c2384360c84218839d08352f1610082091a65047600a810d002a04742cac59517891c560348f030e223cf47754595857a368208ece25062208fc0478069002a165475b8c1b184630445e983e51ede1c54168811d04621cf47c48f5d1faa345c0e04c2386221d3415982bd1c11306e04d8311047e077c0f18f9b17a6378402783e505a21cec7b58729051634cc7d1819b056605846dc836d00860b9c12f45959c4a0c4411f808f00d2005474c8eb71f8630445c78bd307ca3f9c049871505a22eec118873d1f1201bc2d78f5d1faa070427385790b2a308c10e8ef901e6306c19184f118493f0e71280151f860c4411f83e51ede3f9c168810f02261cec7d09009057a343c0cd90199dd6405e1c2872ea0130af46ae50019cfa08fc7b781131a1d3a6600a8e25062208fc04780691d323adc1608c11171e0f940498e9b05a20be439d8f891ed63f5414584e7177601bc079821d184613cc6a58c249fdf0af46514fc3857a39f2774c20b0412359274cce25002a0c8c74c8b8f1d360be431a4e99862208fc74c8cad1f360f9402782d10e763dac1458c55033640ca74cc1df1d313ade10582011bc13a6e0ef8faf016e2f4c02a81e117493a661a08fae9d2f170c2ef4e6f81ee00e403d4e55862a3e0a726c0651a2e1da2714ce290dc201ec00180051edd38a61f2831320823e94714800f05a138a61f2820b037938967188e07857e00526e6c4210846371e1b083fc9b3310440794d978642087c7b24d95843e0cf26a9c16302d6048c1bd4d4b8cae341e2e786368103111424a4015802a020472e4cf7823e060a043c21b00de021a64dc17d17f300c477b47458462028438dc6ed0e41020600a80811ca11c2637284868d6300e40f1817e8c97141c73244a38a06415a19ec32f1dd10ade28184a08487172431b40a58e0e1bba040c0151b4202940c28243047e0c2c04082e5002a1ac40f18e250e8a011460290371d0d029600a8da1048608fc185808105ca0b347f186f30e7a1c9407d808f00d20054358820103c608c437f8745014a16bc27384c9180a042c2874081802a368400a8ca30d62090c00a8081056e301419e8185032606346878d5d08cf086c1db433d8402119c3848d5d020e086c02a8101011e0c2c034833d016e02ec0ef84df1d0e00fc03d86e10dce1da439284a2867b08fc047830b00d20b84166871b067a1dd439d8f89084e3e847ea8eeb0c960e1474d4bf19f3e08c2384c10708ce015410081011d6e0b8405d84df0e1233dc743471988961c4e2818ef688cf1c4c68742b78206013415b81852065) (ReplayFast.packedGroup 6 0x1e4e3c987a78ff20f641e787990fd60d4483a87b9026a0dc23c9d0750f8200a41ec8019079e058417090730132024c04b802b012a31c463a8cd119aa311c62c81870f26067414187a704b6316a63ac3d9079e00a400c816118e2038c070809307ca109463a4cd585ca0b9c0f38d83056235f2668c093012a30ac17282e719ae0ac46684c5d8126025462e8ce899330b9c1718c98990332041728e0498e3025c66a8c7103c607946724c7199aa024c04b8c3303c231c2661c099012a330a692c13b06e1330e28f859098bb31741c58cc31a4a079c62345f98bf219fa669c1b91b35317604980951afe334c0f38c5c99ab024c04b809518be36040f38cd48ff7102420187fa9b0f09bc1814ce98126025466dccdb18eb41bc67481e518e9336e66d8d86a0ef1a1c35e5075812602540fc5073805203840c150718a3614c266dccdb03ce318a837c1e103c630e2836c1e518f9203e2cb880ea0d73d240b7506980b202ea128c25104a619fa833c4e9089212643b584b6a0cb043428946d180d208ec368506389da11242fa8498a0c302442758768a0bf0c5c1098f82a0bb03ec0808b82a0b708ec12f505987a241560a98382a0a7041417980baa0a3085c1fa81d4a09f1414250504b89ee1442823c24505bd41160188fc31d8e058a821c051206540f623685e0a063146c2c05021866e10aa379c6f3092940762be84b0a033016c0b341bd8412045c0de50179c7e1bba6a3c0491a8d402604b832701e5400676f8ffd8c7a18ca7fbc0ff00f51c16255852d0e0a01f27f7c111022e30aa382c705027d3f9e0968f289e9f019c7a74fe385ca08fc1654fd780be00d27e1c5d10d3619fa7e0c3490c8a02b41804f4d86120cec7a682ca9f7f17b43208643017d3eee184823d05c60b327d3c215024e060a74cc4fd1d313e8e10b83f5064e106a7cdc69907821ad27cac09d09a53e3e1ff8f7b858e0fda17cc2f91ef3041405d4f6f881a0d841fb4f5b864210927a8cd9708813bf62e185dc9df315ac2df4ef5868a1102774c14f06f93b3e137837a9d7b055c1e8837c9d6f1b2c35e416b824207520b2c16b00360592759c08d0122160a758c32708453aa628f853e9d37159470b4e9988a6415a245c08b011e0bbe12d82ee8903120400f848a9cd313642864e39820e02ea712c05909b611342414e1f8cf617b270bc51f0a81384e1ad83fc9c13147c2a24e0788060fb26fbc08b011e0bb26fac27d070137ce1ad83809bc302d40fe4db987a20e0a6d9c68b1e5936be13b83829b4f0d4420283949b2311e42f64d8d85ae0ff26bcc5c90c6135de25f858a9aeb073c2c645838b2e160a6b2c68b0d41357619384209a7f056c2a24d338b9a172c01a4d298a3e162a68bc15d07010bb619b82ec9a1f04ec0f74cef84ee0dea670c3d90881321616b863298371a1435e4c1585ae0fda5f0c0910116133a5e2c345087507b6046808b045a07b25d2c32707ea3eea3b2c0690eca3dfc79e8f83001640d25b1c09109da1da2583c05901711d4e24b8751a04e01fa39ec0671e723bd40ba471b83ce027a38ac5cf0c61102e18684290dfe1d4c20546f3a04e01f2326c6071ce212ac7344607894e12a473645c7809a02e22cac64509c90e262c28e46870f027c38d8230848710a4102817e84570f240c141c1841e0e2c0b7419d8c76090a08ec1d503b204bc2c54015802a067400a811d07122e9208ece25062201a4047811d030a2e940e08b071b1a064c0c68da119c234a408f87791fba369c6d98205045636bc2778c1484571cbc38a8ec883832e9408e8185002a2f140e084670455088610d817c8383005408e8e25174a2f141888069011e061475b83870b2a03bc110811f038239f47588c1516c613cc2778eb31d521cbc2508ec907460e6430385c6838306145e2859501de088408f864d202e0702326c311047e37841f282d10e763e8480c4595830a0edc2ca41c1862208fc1f282d10e761cf47d0875105223bf42f782291dc207022caceb7021a0c4411f806917c20f942ca82d109ce3f8c379864d031a35dc27984ef1af235bc19187810126144462a84c90072078c050464d87ca0c4411f808f1a6619346fa43879d6e005408e8e25174a2f14642821d17c20e1c0c6821d18351ce62eb8738990b06141db8eb717c20e1c0cc818d1aea308e2db8c2189f216aa1c3c23f06220f94699811703220e1c6f985791fed08ae115818d18370afc6ae4c158dfe3cf480c460d8c0e183433f4c118af216b25f0cde1031a35925e2c2bf1a1e064c6eb41c1862208fc03483e504161654168873b0e7a3e847ae82910382166c3278ebc974b00545d282bf18092eee190834c8c9b045c1c5864d070d2e9616080148e2b0e641d186b188ae171e22a867e8b2b023c18983e51f4d047600a811d033b0afc728411d823a067400a838981fa08ae15f8dd6833b00542ca811d1c4a00540ce822b05822e3c07c8bd2845708ac1608c0500aa04c43bc8bbb022e10c41588be1047e030c06280f51bee171c1c486b11fae3b3a358c1df1d3602e417084df059a305439d804b0e521ac2145c2f91f2908ae1608ba5178a301406280c317a6044c11f8ecf07c610c468b8bbb1eb61c520cec22b1842389408e80c5002a306c602823f18220f94168873b1f420a2c08f819d2031306e15e8e7d047e03141f28f6f05a2)) (q (ReplayFast.packedGroup 6 0x10a41c284231d5512b6412845f0959347e07580d91a3d20965fe84ab210a17cc2dd882500e62d9c6f5c0d901d637aa412c0d901d6144484285f317fa16ec60c90b88f5b00e42cc45bb80e61eb470e88250b760afc7394e1d895216ec74e82bf1ce91eb607580d900e201bc03180ff0f5a129c2548e1d0b763a7475d8d7b057214447108df90992137c01e82030922330270ec5bb1c911eb60398071104a1eb42dd8e44904b16ec74947ad904a0c2c85d80ff00e61eb415c8e1c8f5b06443d68ead841e402a3d6c6c90d9a03a407380731d5a108c78f83c90f59209618590bb01fe1b2436680e901ce01cc41290bd1bde06441f383850716108c75650bd86163d847658788a17701cc03785bb1ae5209618580ff0d921b3406890bd2176209285ec6cd01d2039c03990bd1bde064480583e71d5a0e1421150bd80e601bc69850bb861603fc36680e901ce01cc03784291d5a108c1c2877d07ce06646b84ead8b763ab2412cecb104942be60783c9084537c65d98c07179606cc2fb4bfd97fa42da248c30b04760ba448880a309221bbc7d0903497fb42142f98bfd1be242bc31e8edca15f01cc0368ac51582129455f4df19832137484285f31dba2ff260fc84910360cdc3ed4c19804e005c3428683090d2ff607580d900e601b46138c09183e129460c82b91be21ae436682bf103614444248bfd09be0cdc18287da9be301b40398c1f184e129460c8ac72175347e26e85108be742142f985b70b7a03ac06c851100da2b1c67d4ae98046005c3438ae896d741dc01180171836059a574c68502cd17ce84285f315d2129c5b585670aca1524039806f0b6e35cc6f8818d215d2dce07580d909ae14425b5c4a701d60364039806f0b6e16f47498d731be22dcc0d5818d0f3a1af423685110c821e92574d0850be616dc57485490b7a2dac2b38565215d2dae07580d91a3e2dac6f5c6bd1a4718f42884d1f804e005c2438483091f1a0c2474d1d97e23fc2574c027002e2ba429e84870906346e3418641199716f435e4ae980de16dc6b6818d1bd517ce03680730be62e8c68f806f199642142db8d1d035e06443cf45f3a10a17cc25384a915d201bc03685b7199e33c40d7818d0f3d2ba65748d231a3616f485dd0b72173137435e50b781d6036428845f38be601b40378b93173e2e5c2fb8ba70d663b2c4254ba98bea0c647c18f7f093200447b483910d4117de0c7879e8be701b45d4806f035e16dc842411b8b5e421208cc30b00c63f5484086d50bee17cc08c811b0cd13dde0468f76a16b0c5c8054ae9804e005c3428683090e2ba2859c0391ebd42c66ac818d1ba5405e6af818d1bb1362e80b80a0814b079c0524c6798ce362c0f28c7898cf079c0f08c66a15f1a943d650ad80e601bc698818919d942ae25f8630a153161c2d44bdf8c3a0afc15c85ef17ea2f7c5e0c23b21012e5622484b09707146c2974b8197022e5c5be81e317292e065c08b8303ca2f025c0c1e703c22e02853c25b0bc1029605080a5027d1d4e00980050ea542962368534a14701bc0d6509580de01b484a50a1827214d284fc18d1bdd36ee7f886e1050e1da25f1cd4117c606346dd509d8d22426e32486c0a133301c0c78bb2a12b424484a8b9f00de01b484bc187176542560379091212701b45e55091a12206340c98cc6a123339c0c48d2a9f8f3f1c148508f831a376a846ce930bea3a82845c4051e1d42260e781f68f6704447a747918f661e42843c64304fa387e70f837aa10b03ac841c0d90a2942061858f3a8da71b4c81a507f86c20fe283ec445094a125283dc23b20f30c6481a506f809a040c8194543803e009c01680331d8e150a809ceef20ad3d4e28290569c0b0cac809473b89b6113426346d780860c5411e82e70dae1cec1664d9b861e03ec7c14d838b0a3ca26c0c57d038535fe104811702e9116e22d867e9afb036406b844d00ba00d24c5c5871dbd23fe1888290911711fc02d85ec8fe307e40fe81211e511efe3df87f110d604e449047f1826a04ec46847bf911623fc09b898a8f231e2c3ce813b0f211ece3f887b302721efa3f8c137026a1fc2683c69907961ad2674c3bf1e3533960fc81f700aa02ea66cc4bf09c9335e2e185da99ab0d7c0a58380995710142164c5d8132025c6834c4788762156198865a907b3a3460584a71d29202e5f28e2d094e38ba3fec7fd0911200604980970c8609f418147fd8126025c1a2826f05f91f0613783828913202c4008c5b091241d43e087930d9a317483a88330d6a15943fe483381ca038c04c80970ce61a5c3f347fd805200642b5816320e6038c0708425188d122683a88010ffa1e4c3f287cf0912026404b819d0c7a18dc2e7861c891302640498097012a20cc04e819d0912335442a448990ba20cc07180e1012600b400c8cc3107a1224212846f081232aa66ac1b918c133461748c8c98eb026404a858e98e311247a94c5d81c600ac30c829c98b7039406b851490031ff440086cb0f26038c070842508791ff63fc87fc98b3026404b819d012600b400c863d18b1213e23785da8fcf195c31c47dd8c8e1b0a3d3cce719b2078c61b479387b6213c3c987a70fce1f7262cc48709c91f9e1a287e6988f31c467483e518b91f9e049809705fa095c1e786a30d1e3eac3f347f98d1e1a8a3f5c35106e11ee6049809503f5) (ReplayFast.packedGroup 6 0x416c144836d070a0f82368c2e9013d118e108816e83830c2c07f8eac82330cdc217401780e604646ea8017057e372a013c20f2169005e03c807300de0464698811100e237046ea813115d642b407380231f9e0c2c3708fa51ec607046ef802703be005c63c8c6720a207546e283e31fc5005e03c8aeb023201cc6ea802703be01bc6988111026242b40388dc11f9e1b847b181c10dd21d2c18580ff01b2005c05b82e1085a0cea013c07300de34c40888131215a01c46e08fcf0dc21b8c7a186ed01fe00ec09f852b004e37942348463014231e415c8db70da202443c284d91bd9009e0398027002e120c26484df014231e2112c22506752126101879181fa212208cc791040601bc03982071ae62bf45758079032601b409890851dba16dc08c81af16fe1e2e0fe878a8f2303ac06c851515d601e40c980fd00761e443d2ce3f0e451e462d78aeb00f2064c07e8231023301cc03c8aeb0f22079c0378c53022201c46448ca1032603f401d81310f4a347c65984ab19761acc5b982b9197201ec6418119088e1b4437047a580de01cc56b806d0d7a16f43c4479183c2077c0c9807300da04c407380d900de008c00b80b909be2c140eb879116ce2e643c4479181b2005c05c84d900e612ac3c8866f16e21e762db858a8f23036400b80b909c2136426f80b7026201bc0368edd1732162c0d785470cfa1e443ce838108da09f43d24b0580e62c146d58b99095636c2575c07300da01e40378ac1177204445758c1d17a2061c10181711ed61c8c8428b9b01f22e325cdc5af00da01cc0378bb90406061c560823103ce2e365cc8b8c96d7079c07c80a095d701b4039806f1772062c2a481310f1306bc3cf45bb8082079409f43918e0e1c5a08dc1e70e89029602080f9014903a633c854480f303ac84180790722046c039806d0f1203a42dd8bd100da2bac15f8bc895d71acc2de8b6b00c71af4185806d050a13bc0318b7f15d62dcc82e85ef17a61d9479c45bb81d201e484940e98f1201e42dd8391023601cc036820717362aec6018c0109de11140748b9d17322e2a5cec6f501d6036403680630046022c07c80450e020c5c188851117fe2fbc26480a103be078c8288bc281d301b40398c0309de03ac0748767093217bc2fa865718152e6e03c839116d616f46f54b998b7a1af45bfc0eb01b213842884b6b80da008c00b86870d0a2ab40d5816695d703ac06c85110c821872248c0eb01b201bc0368063176e2dfc02280f90a220ae415f84c9175a12445d8478980f20e442de806d00e22adc6f5407980f20e440398789210a16f45758b570d792bae2de807316d62bac35e4b6b83562daa574c38b0ef921260c68bf100f51f6e370807a8f1303ac06c8d228c0f0ba405141198d4a1e2203cc5bb00de129c30390b10c0e129c2dd806f00f233240c68cea80f30e4484285bd216e181c03c8077030a129c2dd811b15d21f6c35e84a70b76181c0c680711b7e046c10884ef16e6379c0488449057e04646e447db899201c403780631a8a34bc1038b6b09c2314415c82bf1a7612446a74607872203ac06c85150a921e7c2b586068f0f0e147b3464d8a92181e352884a850b01bc036820704222eaa08cc30b01fe018c40d8f8300ee3dfc08c8499001e0a147b445f784760a222f9c649080a3caa2ddcd1f18320e446659084872317cc08d80eb01b201bc03185f70b7642141c884a7095219343038d551ad603fc15c8d410a2234d401e84c909be081c2488c568c0f046c1c885f30bee16ec84284a70952193425484a701d6036428888490fb6181c3c3818d1bd1193607580d900e22e6472043918be617dc2dd908501d6036403980710722390c2558b991c790e4608d85f30bee16ec07580d900e601bc03183911ae2354425580ff061635a415c85111a7a34c426a803d0332081c6b7807b20c21b821c8c5f30bee16ec84280eb01b201cc1c8864d173314443ed8848872317dc03983910322427a1c8c30b0bee03fc08d82110b761ccc1c8879f07be1a8c425478789de018c1088787103703fc18587691e9e1b84001807a8b7716ec2fbc06f00da37c484285f30236164c039806f00da17dc5fd8c1d177a13bc108881b106b1ae42df481b80da2b14424878700e22fac0378bbd00e6307403186bd1db61abc40d8bd510960ce42148ba9083d17de08d8b990be6164c039806d0bee2fdc2df80e901ce01cc03686af0d9a212c40d8bd10aba10a4857879e8bef036407585110b2601c4037806d002e13bc252878710921f6c5fa85bf0d721abc366884b1036307c5e78551067220d415c853f060a2edc5f382030bee2f7c0a886791f7d1f6e60c8d1f0572137c18287db0d7a1b34762881a973317cc08d80eb01b201cc038806f00da018c5ce8ba3173e2ab45c98b9b174e13bc108830b094a2e8468f8bfd1036144442484c909be0ce419b8b7d12220ae40218b9897fb03ac06c8edb0a2917ce037806d057e37c42ddc07300de01b42dd8e911ab606440d9879e8b7701bc03684a90366405c3cf411b97fa046c84285f30b75387611f8f3a904b096c1b945bb894e12a441285bb1bd5209660c8b68895b0c447c3411b97fa17cc0378073104a35c46f7818d01fa3a4408d84ad1d7200fc03d806f00e635c46f78203031a03f40388e4301d2039c3738725046a109c15f8e710efa)))) (q (q (q (ReplayFast.packedGroup 6 0xff475883f8a2071a445234335866a0ccc37e465b8c92196a880c31d07ed43fe35c84409adf0f640da499f88ea17b24bec68f0d1a27424bdc97b12fa267c2a5899092f725ec6b7898692f725ec2a88988a1fb025401090f6a10b43c41fb4deda1fa42122a6d0850a9a37b4538508594d2421454950fd8a9a156c53850fb82fa0eba414c01710514346868853ea1f313fc2d549938b2e264a87bc3f907f6025c87850f5812a025c1fd455b8ab6155c45d50f391b6157452150f186ce0da401a45cd8b9a0952877c4e521db041c28a4f45827e3d1411850eb82a207f2710ce210b0143a632486589ef70d847bd4a7d9d9629f2873cecb1515439606e8fdea1a715a486942f1866e0bc2871c13103ed4386323865aa1bf192486ec3370cb5436e12d8efca1b30ba41b950d780aa02da86ac5970d89434e0a88546a1a315140a885748ba71a6c2e9867ea19f165c549509f86c2427c09083fca19b19ec1fb50cb88be1512864c51f0a7e385c22690c780ba1212862c1310fd5430e1e48c1ca1830d8420b83f6a17f04045e050bd80be016c2a250bb880a10aa85cc68106c21a6433f50b788460fda857c51b151542a66b290a8a15b11bc5c14c1d85363072854d0711541427e1b083fd1f7e075a84ac699078e0ec2178c42f212a0bc278ec3ff1e3942560f38372a1271a6c1da50858aa2290a841c5890cfd41e612d8daa9d2f096c74b506d80ae02fa82fc25b0465116e22c845aa0bb0d8420683f8983b1a6c60e409d813a134282dc057017141361a88fe2a02f0a6c309500b827635c27fbc10701713f8e12b836e9f9f149c0e9858c9ae335c42994fc988de14ba6cdc44d1b353efe1b0841907ed3eb61fe8f8787ee085c0eb4f7198c631bc35f8c6c9e97184c30e4f3989ea1452795c6ad0d793c7e07784229a7f11ec69f4f0387860eba75dc12102c13ae617a82f305893ade1938ead842e1082752c1311f7939d6018801f02cd0fa620183e89ce715543504e718d02046a724c693080a1b0a722c1b703f1390e2a88d649c7f0ffc3614e3d842a049c0eb4e21836e0fe2702c51b0a6537c63598bca8dbf170c1a886de87bb0f7421e4a678b2e299a6c1c54f1b0537b62ab8a389bd704ec09c88629bd3017c2434de78b2e3c3a6f2cbeb0365377e10b81f89b971a0475b4dc9839e07e26e2c45f0a6537061a283049b7f11f413f85ec9b6f24d409d8a869b6319247954daf84ae0dca6d5c13b06e5366e13985ec9b1f04840b4454d8a9615345254d838a9622ea6c0c4031f6935e61a383049ae714c46b8c66706e135be2a5854d12f91b5e04586d6870f03e41c34d6d840e3f225f4c11f17d1326607d8f7097bf03e45ef4c81993232026b4c08b1b3535462358cd69a9f01a482f449d81fa127239ec2110e7934061848d00867b024c19e44918c7e12422ddc1130b75181e02186069a8b08346c04d41821a412a38dc0410e3534f60808f4a9a7713b425b4d2389d23dd268fc06b1e711e7e10c879e97a708645e94b6b80822daa674c21b1c09332610f838c99770f3c6d7428b820e0a2a65cc0671e051dee07b877a99670d6c1fb4c8b8c7635e25d7c219175d32260a78ce8871308641c44c83864a3a9263cc057050531ae0e7858e98a7073c628c58d0cfa0ff260fc08d011e0fba416c5070def0ca4079448b8dee2f8431d848b0c7a20b2245c48b0c7e18f43eb4c1d86c20ec23f7c6b90fdd1bde5f086f69833159435a47ef8a7e19d435a46f78c7a1fba379c6f7000200343794bfd831a42d25fbc0ff0da52fd633e83b497e30d6c1fc4beb830233dc0da4be7820e02f23a9c2e31ee51b4e3a986d291ff08fc47f4bd780b605a25e4c46f1f292f1e43388650aa221c25d1cba320da363a5dfd091180d2ede8488bb32122063c5e54a65950a11bc5324baf825e360a19ec06d02060cf25cec1a320dd171e08185c69737147c2c64b99843205aa5c6c5d300692dfe1fe842495f717fc7a9484b825e1624794479f89fe42a23c5c1271f591e2631e85d5097a18c2334c03b1fed193610d842289230b5c17f42858c921b0a075c059016d0366029903280f30d4433440638bea41e200bc0d900c6005c03c806f01d612a42538d6b00da2e3462b8131035e34d40f381930f1503ae037806d02622abc5de84a5176e347c84280eb1096046e36486bc81d701bc0368bbd0aba1e2206cd08500c6005c03c8285094e124401d85b70b7a16bc03780eb01b21af45cc8d1f1a5e35b462880fd0326081c80f811a892301bc60c8afa850b01bc03680631736005c5578ccb0b6e01bc0368bbf050a2eac0388baf1a3e2dfc248406380f2018c0c4879e80c719345ce80791736005c3cf8187209a1acc2b986850d6601c403685bd0b6e2f5c15f8bc700c62f223cfc64d0f3d2f7e020811a97a7161c0eb4ba184062e825e8c6850d0215b25e7cccb0a292eb61c28fa28c9b2e74842856b0c9a2e725d4c08b0122322a5d1c1e703c231aa5cec079173a06245cd8ba3173a005c25486a49747212c1ef879e973b01e45ce818b026201bc0368788973b01e4098806f00da2e743c44ba182023d3a5cec06d00f2061c5ea4b9b80f204c484a806d00de01e409881ad0f3d2e3607580d90df12dce1018b05822205c2575c21102e11e1626a8ed30e53385c24146d185d208ec18584930da2109c37787291f42) (ReplayFast.packedGroup 6 0x33b40f18cdea13331cc0f08c609b0b07946c247e590ba1f9412d87f69aab00f403e47498e4a1d225fdd099033206346af4bb1976206640c68d5497632ec40c78bfaa48f00bc0b05245805a12123d2c039013d094612882de823b085c1fa811c846f1e9411b524380722122920c5b7043a1504291817ca47f15e40eb523d85ca0c2419d523b84a2145a7fccff9067548e6366843ea46f1e9411a52358d7a13740868510a46700e403e52318d1e26ea917c0db01de1442911c01b244548b6018801b0c7a18ec242522b84320752914c21d0301489e047808d18bd48967aa87209e9b08f41718f4ca44700c42425221830e30da3aac4f90a211bd63aa86f4a43f18fc738519f824e467a780c04f1e0148760278166a437060439780db2433006c81952178eca125c006c00d00263cea90ad06f0589484e25f8590a423055c1c1520f80be0a0a906d17d006a050c1be520b82ba3c6a904c4ff098d46be34391aea40f16740df8f550eed481631e8dcaa4073b1c29f4dad858e36b2900c4150871311e3248c471b6147fe1a28490a3fb13142c54c4787fe311a8fdc3c5087147e61dd8f1aa3ef0eec0b651f580be333a5fbc30b17ed47ce1fc867119f547c60f981d6a3df00ec08981e101fa06fc8dc807ca0fb13bc83e51ed821601b410f8f3ea3d713a42248494a3d3044c10081be84a70b7c1298630893b16c4103849c97a7049c5e9470580761c128f3c10709ea136405c801f098d4796719838b1cfd478e0988e08a3c3173c64251df86c20ed23d6c0f70f59423e6b0908f1811477674185f51cf5476e1ec81b2a3b319ec33983b4a3af2f942fa8c02a3ab1a1433f85390701474e16b8cb2a397321416b90cc990b18fc64243dd8d960f725b9c18716e5165605a85949b7f19146df4d918c82364219ec21f0679181e07d860699b318f466c4ef98d923be238dc0f90e350f3634c86c9079a472a822c03320891b4607b86d09b7701a46dd4fe583163f92205c2050815347607e8d1ca1b31cc4373807b000a40d2028c0511e2910be86c842ea3a31a148e7c57316b547360279032a39715ac35a51c980ba120a8e3c35f06f947162b38540a387159c2df51c18c66320c30944cd9cbe382c65284cd1c6546fe049809909c946f61cf867ea1fb05dc1da4dcd812a025c07080e31b9a43f2081c103017546ee33d8673076546e67aa86e28c1f183c33f48938806224a8dbc21f084145ce23f91729bbf377c6ae518ba31600d28dac05d02cd46ce1b28f28a36300d40e590f69c9707f40fc81471c9546be1ac8fc2a12f286c2a88a10a12342445e59097173d46b623b85210a89392e04a80349bff025404b83fc99a3392c6688dfe999f026466751ab843e0fe249dc405080624ea1f5c40307d546a6610858e9b3307346cc51a78b56163a8d2c31d064618ca8d1c31d05bd144e06d8512a343382c65282e91cbd467e10a817ca33b0d6c1be519b842a049c0bd4d35842e3ca2667c44d00692ef607882de974f2ef46788ba7031a333a5ded199177a064c69a5199830e06245ea519788b2131a8cac3b504420ec28c9d0cf1515450e06d9142a32307140fb4da78d26369a8c7c403085946360e4858ca31705248c4c1cb03ed461e6af8c071cbe38cc3be8dd8a2eb1a6c8bc867ea2cf459c8ba49a38806268a879c44b22f9156e2ad90f2a30b0ed48c1c12b0cfd460672f8e0b05c6394a8bfc147006945f61ae835f006945ce23b9172a2f30d8c8bc4f8b80b23e2a8bdc94f12ca152c4ad517986ca00d28bbc4f90a1d206e034881aa2e705748b9517593ea10244dc4a6794ce29a28b9ccd507020d7401a517182ba0e0a8b7cec7006a05242a0516d829e0e0a8b5c67d0761269e20189a6a20b39fc72f84291bb1236646c88da9b07360c88246f380d61bca8b4c69d0cfd459e20284031359459634c9160a2c7048c092867ea28f1a2c8a3516186ca0ec28afc12103f1366e2018db09b33149c2c64c518b9218fc16b86331b3636640e78c5107f60cbc10f8dcc9b33366431f82d7016a09cc181515d9f4a1c7a6cdc68322b60b5c2e4863f0c6e18cc28083490a29366616b85c90c7e18dc31985011b36131a207c40f1b31456e31f8eda869302a41a48300a2b329c447185531495455e2a8855d119d45564a9855510f5454e26b86bca2a33e9c0fb514f839e16428a6c5910b59452e06e80db084545261908422a27f44d41bd4f0588de44fa4bfcf051c3125de4bf846b12ed451e34989dea28b0f4c21e514381be16b28a0c405204144fe2368a36a27b146c538513b8a1614240794b8d8ba22e32710c3ff1c41174e2e98034a27311cc2a2512784b60dcc1b781310cca449c2a251378aea150289ac26504ea00d2899c4af0afd44c63ad86eaa25f09d41c050e3836e438a896d02111052e0e2a98b82a25702c40fe51298b261b126b9c2a30769160632f85808a9f153c09c8d72a24f117c2ef512582a215a42a048d98b2e2362891c0db01de1452333c5810cce0dba890c25b223f0dbc33285dca23b05740fe511b806614a288cc46d1705445e09c87eaa22b1ac482b511383ee07e4888c05502cd44168828a38a21f38e40fc5107a20e290a87cd0f90b21371628d83810bda04c46e2510d82561cba289c0ef0a25442e1ea8ee8a2133d0c3af51078aa6236a882c559119d3f8e1a78fe29d63)) (q (ReplayFast.packedGroup 6 0xb32959cf3d11fd4abe3958c3c9fdf007c819449781de1282003c07d000e125a0bbc4ef02ee30f23a1d2b91a7230c403481ff0e8630e410b821f257e30b46158c4301fa02347f78c3d02ee30dc15f8e6b186a30ec185803f1ebd05de27984eb02ed3fbe3a18c39042e30ac0468c2d01fa087c621821b18523fbc95f8d39186207fc2778aeb10363bcc61a86e71fe24b0a3a1cfc70e8630b407e81ff01de036c21492af093608d2957c743258230a461680fd042a30ac046821d188634e4618831700d207fc38f87250ed2436427785ef257a30f23a1d2c1185230b407e82151856023410e8c431a7230c418b806903fe03bc0c292b3256e30dc35992af187a13bc3b48743057e30d469ec6591a794b0696092c5831a30b2960cd3918620e2c18b8c2d01fa2ba41f392c0a5870ad461752c1985e0ad461a52bf843630b40c68c2897fb2ff461652bd89d63a6461f52bb81fe4ae21cdc39b18714ae64f88b7ca56f31040cc8c2ca5674acc61652b5855a30c2959c18d1852086c61c821d25631afc62152afa00a3bdc2b984550a8906be27884ed035d4ab61558b7ca54703fc95152ab861e4a8a152c2a5186d4aa610d8182a54f00f414f52a5888e12ca951c2a918690aae1558c369f8f30d4148c2bf186d002e10780670716002c7c18f691f42003c148400b8012002c7e34d7f860e0c7c1908c31187208fc1c582910e1e35fa2bdc57b0469460e0949182a54330fc74c8c3c9ff310c4664457b830a06340bd8c2885970c241718ff90af60b2a94fc21f229b18b48a6429f986e0a7c6175295840a0c343b4406f80de40560d28c369e8f0c2c1888c35202a30ca4dbc4fb252906be61e872b187d05de61f8c450bfe3a62037c17702f201bc08581ae80df05e40378185070a310456589b716fa06d41d083a3073230c47a38c3d253b1ac47644f47818e034c27384a909d213c461f8c45013203cc1948c33047e0a247a38ff4a53730dc1d08c309faf1b947eb51ed89de47b46215299874230da1cdc39b186d4a5e03487011e761dbc00984b69c3b023c70e4c2383fe081c6118c42a52b16dc2d547db851e3d9c7ab80010fb54a4e2fa84f11efe3e8424b801300c53bfe77f828ea5230b8c3ba51ed89d230fc04c91ec9f3330c469cc2ad186d34ae10d8d05830233fe61b8cf5834206945be84a91881331661682011f4e30aa626c063187927c61618c36936f068461b49b58bea111427884988bfb0bdc7c545f98bfa17e24d5c0a903f91e9e1bd8f1b00b6058a232c4650f4d26a667a8cff05c634124a2c945136a10244f84945880a100c4d4493d936e101420189aa927724ec49e8409128931266ec8bcb032234aa49bc191032e066466248f581fa3e62479c8f305ce0b8c62648f398920b9469c4873943e245c09d897490bf217c43988f5027223ca439c135026e24da42fc87910be04ec439528fa16230024c1c139130529965328aa6a51b01740b4525d80b24972945c0110929248e1fe821707ed2406436892302722402449c89311294a262358f94a04b16a481280f2a34f04b40ea4e4b821647324d1c4051345361e00e8033090d08ae0ae87b8835f06d411581ae998719046614ce38126025c6c34ba39746338a661c479237d00866618021012600b401480190056058c7258166a04f024c04b9048a04b03940708099012a469a709c093012e1ae41814dc78c7e3172675c039204e33aa3fecbed0ff9337e6a5863498e337440c68d5698cf06246844bdb89d231c25c4c097012a371a5c3cc6719bd2e165c38bdb170a0b8c5c44bdb85ca0b9c5ed47e781ca038c04c80970fcd347e0f182308f27025c04a83c307f61e4a5f6c097012a384a5eccd1f204a35125c3cb8717b20ba45f640e988f203a46c8528780621494915c5912456162a942c2f306420ff410b80f283a7172401882d706d232140ce83fd0a02074c2635283812e02640ce528185ae12447e8c303020a02e21aac26f05fd04ce1aa813306e12266341866d0cd61a0430e82a90c2522162808e648ef73f443bd4861910a226409d8860a4ff1a0c340829b0c390a3611d828c86df19941b7527d8eba1dc293dc1cf20b949e681391eaa4ef136408384f50a2149d616b8f6ea4e70aa421d527185821102937c31906162d42936c23b24d70c2c81a526989be1202933c4df160d499637680a0a4c70a7416252619d962a4a92fc6b7043e16fa8bdc1af058606c24bdc6870d021a144bd868322f6096c54c525d8d061a14778525b9122096c4765259924e04e44825257933a04e44715255911221a409d88cea4a71a4c20486c2a4a3173c319524fa2c600d2926c3b1076a086c8c2817c973316445cc858aa0070074801524b81fe3fc2924c4790a7d31ae25f8c6aa357141c27f8714a2d708648d54bb980ca019c0358bb8a133019407f83090df9124e214830d09250096019802b004a00748424ff99ff23fc2841c5670a8d3d1608882031e89040e02681029b0b015c71c4cf180ba14fa2e2d08307f911966788d85213109861748013000e1cb437686dd0c0e09842e284650bb536261de816c99e3079c84c4ced862e0a3a4f9c67522d526de4f98409136d33ae07b807e98ef13dc2504c658b2e160436041e598ca07940f08c7698cb31940f38d8899bf337c61e4ce39882338c0f18cf099bb33740f18cea99bf) (ReplayFast.packedGroup 6 0x161c76941a1804600a43a180f51e7d018e7cc8c2d00c630d41558c3d034231142fa800718520a9461b843101fa0af2218c211001906861058c2d00c630d419181a1000e30a410882a5021e3d3c0c69221057b0af45be406380c64ae2205c5f50019018e95d8007185208441558c3d054a00342fa8c4500c6082e04780911866070e3168c3e80c7001c61482a50422043c9628f4e801b1d9400684988027018c0098c45004600a43a183232036004c27d8c4480c7004c62284fb186a001c6148d391862070c1c58c39070a018c0db80310036008c01487430416001c6148743036e004c6228c3500c6070c1c28d3918620e2c61c843118864aec10482a5011a019c2058fd51eaa043c3a184250c5a0f8c30744318052008c018801b084a43c494f83fc8817001c6148d391862070c1c58c39070a30d40318013188a06dc1558c3d0062006c01180290e8613a461f862d041710948788b7e838730d40318d3918620aac61e80071852070c61c820b23da2df43be8c2c841730d495d80071852082404682a5021e3da20e1c063257634e4618800718523d640038c29004600a43a184e701e6042c5be8ae91859018e95d8013188a34e46188007185208241558c3d054a043c3a180f1065e0ca461c8c3307160f94105840b038613bc2bc85ad1885004e69c8c31000e30a410482ab187a0a942fa84f10026018c61a92bb0c220e2c2fd8c3880c7004c1558c3d1a7230c42fa800718520c746bf8c3280270aac61e8d39186217d40038c29021e008c01487430c1a004c07a92bb0c1603cc61a838b09f213d461c8c37188630fc2188b1517b1004e1558c3d09e234e461885f5000e30a4104808d00ce0a9437f87011e7a1d9c0318013093118461558c3d09e2001c6148209054a023469c8c310bea3d9a306c2ab187a13c469c8c310bea001c6148209011a0a941c28f670c170aac61e80071852043c01180290e8603d407984f909ea310c39e8c3e8817001c614808d00ce0f942058c2c8bf70c841938c3518664aec70e44a398724024619439b800e30a401180290e86365c0868c3920220e2c61842ab89ee2fe214fc2031859082e38b8fa1047e04ae1c58288800f00c40958c450416128c003812b188a0c8c61a832d1862049c615832f18720ca461983e5047e4aec1528c3705862df414f818519ea3fd43708fa505a10a7e003812b188a0cb4618829f065230cc77583850e86060214fc007025631141968c31024e30ac1978c39065230cc1f2823f054a1e1a105c007025631141968c31065230cc1978c39024e30ac2f78f468257001c0958c35063a0c7c6198c3104161cb414f85ef09590a7e105872d000e04ac61a831f18620c74619823f189a001c078803120ad082e0938c2b000e04ac61a832118720c7461983e5063e30c411f82a50c2104ae0958c31024e30ac003832b18720c9461983e5041610a4616420ba5763d3414f412b80620e6c95d812b00d2049c615808d054a3e0c00380f100621d0c77b8c3d0bea4a4c7b383851a0904ae0938d451855001e095812900622b2c10580070bf630f2003c60b188a00a40118743041603cc07a800718720aac618812718560a942fa84f11a55182e105865715961d0c09381290256001c61c860b187e17bc3068f531879182e314862d0c1619fa7a9c02900461d0c10580f301ea001c61c82ab1862049c61582a509d234ae6a2808d1ece485c1c28d2a998b0e7461b460b875a2dfa304cf7f23d5082e10589f116fa03fc7e3420b800e30e41058c37073a3312105c4f5024e30ac04682a509ce0aac61880690e021dbc1058c3f09ce023415280690e021dbc645860b0afa1822305c4e70062006c25b84b5088e13242428c3a8417139c28285070a0230f46218f53187d001e1558c3100d2049c615808d054a082c00381a10c16139c28285070a021c0461e8c43187e1dbc7a9c57d1ee9182e00381a1024e30ac10582ab186202340958129054a1d0c565860b0bde183461e8f47186645343168c43187e13bc2be92969e8f0a9411f83e5095a1e1e39686119f120b42305c657000d128e7a98c3c8343008c014874301ea3eca003c02300521d0c622800701ea03cc27c92b0800f311430592b10c2200c42518c3d186e0aac61885f500d2049c615808d054a082c7c18f9d1efe1e1c9148185034233d40038b7c8f0f0aac61885f5024e30ac04682a504161e1a308c4f109da4a82305cc45055630c4034812700621d0c30586730d3606041cd8c451856082c1ff808d054a00c400d8023005e1bf47ae87250d7e310c30884ff235618e431f90f705bd18460c2820b021e1d0c2d685ab0af216bc0e18c2d080608d2305c12b02522b2c2e7867e873713c47648c3c85574a640958129005e2b2c14e82ab187a182c308867e855704ac094802f053a049c61582a5254e0aac5be92a307360834304c4f918850e6e565860905562df462284f100d602341cd8f46a54f4ab401480230e8603cc07a8acb025604a4017829d0c123114278806b024e30ac04682a5073635147a3d2a71ebd35161008c2c87371d0c0c28180854b0c1c6a28c45005e3d1c152860105390a967a382a5186a0c341cd4d45a5563d1a307cd45187d1826304860ea53f4a7c29385ac9e8f008c6188319188a1d0c27d8f46a57f0c8c7d952bd81fa066403e52b7862a))) (q (q (ReplayFast.packedGroup 6 0x7c0b0445788ae04dc09c890288af249409a898e88631ae421d440b8b2e2a421f3c36123650e8e5db8bbe874319d433e83b287371b3421e438f8b9e172430e433f8d9649cc84a432d8c8a1442188c3111c390c965fd8c48863f0d7c0a38df485a3190c2f642cba2a206b215ec63f05ae18da155c4bf1c350a9613d815f07010a7e35c82919cae139211fc18502ca4242105c12123e101c608080708387224c2028409114906ee0f38492835f0e2c65c870f19d90686191834c8187195c280863680df024c05891b0804712e4004c63d0e29001e26d9068800b3e6461b800506160afc61a400580123e6406180231852001407a80dd13e22df40038743035e30bc11d81bb0dc21b9c7d28f570e4a0a241c2806f052230d41658c330342109c616820311ea3d840ef808d041506864f88b7d0e8606bc617823b000a03d406e80c303761b847ab8289070a01bc7d28291186a0b2c6199035004630a40d08fa31b76082461541bb835e30bc4f88b7d007a008c614800501ea4b1403d41af857230da0d0c0231852001407a89f116fa023c04680cb186630ac5d687328187030c7cc416f82de3d247f840c3804630a461c820f000a03d44f88bfd16f901be0118c2913e24b145be4023800e1d0c0c1929b004630f40e180c3186a0c2c4f88b7d004630f40038743030605f4037800501ea33fc36940c3800e1d0c0c180c3198a30e2061c005000e1d0c0c1817d030a0e1407a89f116fa030c618831707ce4b0a061c0070e864a640c14023800e1d0c0be9015000e1d0c0c1817d00de06141c2800501ea037c4f88b7d1596043461681b5186a0e841ce83a3073230c461c9115061608142f787da800b068461e80c3035e30fc0d08c3d09ee1d0c0398005053e40246198d39186208fc0048fc70616001c256872d1f121d8416883e30a22132425a85790376008a002c1af187e02440d08c3d09ee00240398fc71a7230c418592bb0e860a9470e800509450a960d08c3d018717bc63b400580123f1c69c8c31061627c45be92bb00ca001c3a18f3b1ece00141c2838b1ebe030c614429f9872081461641af83424aba004c1af00110a3e2ff904e83430a3c06881a0851f34e461881c313e22df47e3830b03424aec36984a91882308c61641c38bea00220d0c1a10013002462241a19f8e34e4618830b257613c420541778a220e3c28a40d389aa1442061c18502f501c61878f82801717242f640098c8e13ec1488c35257630dc61680c302162df403282ad18620c2c15c8c2f001231040cc807101a63fd437086e91f4a1d2c7dd8d3d186630e4316864b187e005c621400982162df46178c2d001600220bac5ff0b4e2bec30e84570c7617b2004c30b2576001c3a18175185206347b08ff100121dfa005c00702ee310c005851d1851034e2ff8c3d0bde030c0858b7d052230d427d8c37055a30c41858c2d2576191c0cc80711fea2fdc37086e902ee3d5c3a580d318860a3c2138429070a332461c40c3986e4ad41488c35186e30b495d86470e8601a418582c305722df4617823b034231040cc83e71fe20e1437086e91f4a3d5c3a59035018634f42f78c390c960b2c6218c33002e070a0d0c03d061630b427d80070a2a16bc2db8c4302ee081c0d08c2915d23d843c88c39011e02340ef8c330417414461541a1800e1d0c0bac1a502f9034e32c833e8187191c1978d3d187101c625584a9187630f42ff85a680c7112c57d40239e5230aa00bc20720c1004e2148234801b043495f400b985a2df40c680c701a2034c0058071001a30c461a8c37002630e47fc83850e65004e06380d100e242d4618400b80261d0c00583231ec9004e003802b003200b404c8c3f09d230f42ff9012801b063406380d1000e1d0c0388c310efa2ba400b838518723fd466486e7084e1c942bd85af0019002e6168b7d186a002c27380131862180432b4013831a031c06880d3000e1d0c3be8ae9070a30e46648427001a16bc2bd864b0e4a17bc86c400d89ce16aa005c32d065e30c45748c38800f1d0c01480230062001c61482ab187a004c615800b09ce13c427784e9188a310c61f8587098e1e7c616913b065a0c8c1978c31186a30e44f88ae916f9002e0098c2b000e30a4152810f004600a43a180631886002c0068c450416141c079903b021630b461a8b7d031a2e82006c2ab187a0af461885f500c6310c00581a1000e30a4152829f0019002e15e8c31055630f40038c29054a0c7c0618325188a17d40058c39064e30cc25687350ece418c4da8c3f1da630ea061c0f1057a30c40318c43055630f40038c29021e030c95d8c3507360c8c18e8175188a30cc38885f525650c9615e8c31000e30a4152810f065e0ca461c8c33041e0e2c815431f857a30c40318c43002630ac0038c29054a043c2c38c3f01220c7c1928c45065e30e41079006864b004c61580631886161c61f8579057a30c41558c3d0bea419a18fc0f100c6310c0038c29021e030c95d8c35073605d4385876108610af60318c43057a0c94619808f054a0c7c61a92bb000e30a4033832b1872083c380876f086203c43a185ac8863004c61582ab187a15e42c38d23187d0af60318c430342001c614802300521d0c27c8c2d01e6080c0858b7d031a018c621801318560aac61e800718520a940878f4f0de602442538c3f1876) (ReplayFast.packedGroup 6 0x192e32583f52425192e31e84bf055618d42e7864a823b35dc6358679023935d628385aa938320a40e790891aea05644e0411d897e0aac08e858ea30b28fc7828a4ea30720a47fa91fd006945fe33f873990521ce28acc143227f20a489f4ff79052099489a85d51fed45460548f5ea29b18fc35e514588e614fa0b7c0ff02dd441e414815922fd43de8c1817ca1e70be40fe50d9856a47da865c44508e142d61e8839aa16709f418250ab8c7a28e2815d02b06f9428e3668440a0c7418c1c04d1782ba345a84cc63f0c65425e8158380a12b05742a250698af2131a833c579037d345e68b90638cfa1512830c4910841411605a84b49d7b47946af4db982ba34c62a2867d06f92fe634b86b494c72eac2538d30938319f47fa893f85ba0ff2486c2d71b1a0fec33d8361043e0e34642405187b21a1475e8db920c219f433b835f121a44d402890a2921b0f643e08ebd0cfa44e45fc90450ad2243449f8a6312ce24c48658f94927f3af433e913907b21f045fc90450ad224bc4b18a4b2512296a486c3d90f823af433e913917f23c6c831868f13b226ec4e0893f25122432831cf2d208941860ab83d11e361ff2822c1571d7a40ae33e8540a03b0a8c7a5501b8c6218dc194825097f3055c1e88f1b03ee07f47d38bf8a02b1a148b1853b1a6d1b5e22386d69327264c4ca4c7f8d6e1102171c2e318fd404e84b8a2498d3022c0488c68a0231d845bf500781c22fb42104ff99d8e15127c0c06b09e23e0222cc09908b20efa7fbc67f1feb149c292803488b311648d74ff187a210e27f5cf4d186d3f9615e850119093f1e374874b1ee53ede6c191b91f453ece31f85d705aa18ca633cc6717fd3d7e16b904894bf0624130482d812e20b2529c0ff00ca0c3c2788f5e946b28d4529846d14bd01b6036804f249d3eb66d88968911f115c437813b111d3ea68bc91bc89771b3421d40e7a34e3c8407384bb22f93e8e01d80fd032601ea7cfc08f06123e0a7ccc10d0a291dae5ca876b23d53e161de8f1a952719f42908523226a345a2acc55b11c6292c2ac8a929eeb02141624f6993e2184a7b2d2490cf236427aec01924893d6628084c69ea706e47db4b93831e2e4a7a8c02902c13d3632a871492130e841958bf480bf017c7c249079212241a131c26304e200d23a4c10106761d2411a4909880624227a4cf072519242620489089123224492c8137026a2642448c8d710e204ec448466188061b1433083ea9e8f10047ff43178c5e19fa189c3170626388a095c23b026604aa473c8e7116608b44374397872e107279fc1e1231d3cee09492a89e4304b40ed4155828a055401a4d1f8402347a5dbc201176d23d601f88f4936f087c4db412b862e04aa78ac2031fd512ee25d92869e0703ec91e4f01811e42625cac4e9172933163368cc49da3043412f4ea98d9a470a72bc6cd0b7d38760d491cc9bbb04340d04dcd83363c026ddc0f72465360e0f091e89a7300b469c4d7f8116489a0eec21503b935b608392669a9300b4822405180da01426a2c1111fc934f61b2918497d3006c5f4418b8316466269cc0191b9922ee45d91588def18c431b85050ded34de02d8f149a3f03e468f4d2b82c2059402e8ea89a47082476841a7834e392a3d2c2e50f4934161608e5e81a713d40694cff842e402267ac4350d7933260c78d6c8e1b0c643864bf58cea2fd2662c6730cf61c02614c6cb185132e67718c7189f2036c2d54c4d8aca1502625c17d079a060a624c6cd1ea20e6a622c3c30735310e0c28c3498830a6c7814c3f8c8a306a61ecc2b01aa0fda36ecc7117fd0a1e6ee8d63031a302a130c08b00ca03dc859425f89f61452008c0f7007201ec3708f630eba022c032821109de2bac7af801102e60a1c24c4133847601a4174804301161cb413086ed0dba1b5481f813304bd1c3627885f50e190efe1df920d02a63c6a61dc4bf1732149c0b1805d1873015466c4c378c6e18c4194865694731b3483b48bba2ae22ec2aa8a3894d3360c8838a68986b14f45be4b15811e3ea2479cb1511e6312a619c2dd04a930c66de8d43031a2f92617ce2307ca38aa616c2c518570cac14e43c1878205b2614c3d317f9308e1148f2097fb0dec33b86b497f7170c4274bf9820606b2005c63b00152fde2f989428deb011423886f501412e460c6818f17212f6e1018230977f06546a34bb7832647ba48ac135027224525d6c6cb228901ce03990f296ff13b49524b7d80ba39d42434b15813623cc69b82e91a912b2e04d82e519a127c63588ef6936b0074017816292030174384488d920226d409b813b111926d6469813513191dce1e8837a818f157c3b887730eba1c8c24a80d1018e08c24d9c4ef0b62125493e855e924b269c50d490389ea131a2cec4eb0b62167247ac4ab093a3e7c95e470582261c12452c4eb2039224e0fc805503ed1f6e0488bda8f2301941858f5e8f0f0b5c0e98c511f591dfe31f8dca8ba70d648d785d28ecb34cc13e82d08e8704840eb473d80aa3fda399c05501711c3e1e08f1a8e031ac424f46f3934e26ca369c6370606140439d46298b424632308c63d2155183e01982df06521e22306c1a91c95182e31f82d7060512b60ac84ac8bf745f41c045a788f615121bfc359077e054c1bf457b845210b228ec26f1b1112d63228304895b09ec6f944a38062)) (q (ReplayFast.packedGroup 6 0x4bfc15a816d0e7e0e0c7ad92dca5ff1b2c22052f989f216fa971d0432066057c1c152958d9a3c8a949c53d227311cc89c526ba5ee14fc2a08473029644be897913ea42b08ec099926aa40f19ec22e51c7a55a0df23d3d1f90f4e1a6c8b14df19be23a228c8c3d121461b341e6856b17fa0acc8ed508989ba372a7cbcf9908813cfe0788f969dcb0dec1be805b1dc937c660384a71d2136068e3838297ab11b4297c52f0cc6176a4e5cdf117a926c65c69174934b360479f8fbc933f142c05b45fb9362242c4d289cb03720faa13ec27d0c8a0e042fd867b133d17ee13e8801070217ec33d8dbe9beb09dc84442a5900209f41528df5235a11fc8be515987fa248c3a15139a25e0df26f5c47722f924566f58915115944de39790909b2303a46c8909582b60524699488f826244da22bc88f08ae2352549ca93212909b613b826c8ecb0bfc18280d524290b46397919103010a9666a876505a219ec1524455893e115429f512f8cfa4be279dc567252531a61ad9158895b2fb425649c198ea27023d2c0f70f4909b6897822b04d91f6e0468c68874f0e9c79d46d38a4244e21e3c6d30c650cfe1e3833e8da300e4368479180d61f6a2e9c0ff0f21141634385d282eb14140ba47a786b21e9a11bc0fd046d47c604991f095970834903470586622b2a2cec2070b39065e0cb8704a503040494a50f58c7e4a022aac55515391d964008764a10b43d48424051879e4b8c02852fd856a428a8e3c05d1aa545ce39b91c70e5d44be11591729af30afc82240ad8c8a02b46bc50b7924642da463c46d08d6231a4fcc46d08d627e2480c0b100c11c263438901225e1c22803c0e3200d4ad614d83b1076a086c95a52fb84ea01741c152f986ba4ab42d3917c85030f548be8280a5ef0f3c33e85231a2f148489f42cb87b20b2a140d1ed005e44fa136c15d1a2e1514140826ca5eb073c75852f3879e27b27bcd2d705ee3de2978c72f0e6e148c2a04fc983663f24954515987aa45648ce51db87aa42d46f2821b23b5416613a9058a5df0d149434fc9836a047c0d9489d913a10144574cb39aae06445ff4bf197e232cc0e382db01e52f662be8fb69387045c5ec497d83a21a3c2c7867d22d51a3e0e885908d1b45ac758465f8d42197c347868d12fa270c7e489e2a5db4bac13a826525d14bae1bd838302b245f2974d10722fa0df24dac35d13694b3696682fe84db09b476352e788ee00d2972c47706ba4ab2971c27724214b8689a8df2a5bf15742a888d0a5bb06ac21e52db81be0d3296cd16302c54b5e02b805b03f94b562918db4a5a7103421c52d19fea162a859c2771b1136d613c8267006935ee851843d1b2e16fa660c413075d309e32190b28f5b0c9446c8cc1184e35ec3d68db49bf333046da81e31bf110660bc8419075d4b3e1e2841502f20eba6e1c2171b854b3682d8300a59711fc69952c9980e34440c98dd8a58f3e2c0fe455594da155446f52c5803602ea961c2530c692e6628f8b98a5834ad41da52bf9d8e19fa95dc04f0a894ae620b841901e5352600f8d48a56b0d641ce817d023e0df2956c15f2559055695a85410a7e11cc0aa52b58a423b1c0aa847b0a8d4ace2d582190b214ac633c85d119e2121429f51e586c247941fc4cf199e21502957c21f01e54ab60a58034a557103421e52a78d360a6c1e490fd0d0e0dfc2e950fd86ca43f2951c59f0986162a950c40d0786307294fc11f07690dfe13a837ea53704840b15299898a0af294bc3d90aed4a4e1ec89eca50f0f648514cab845232aa7a2c1871e8912b61ad84ad1b1a072c8e04de78812379a521c4c50c612906520859714852a4e1158a92a25344a42df5285816a07e291ecde1247949ce1e787c0a4cf48c45254c499d96292a4f6d0751892395a4d7c6530caa03ca4d1c9a313da26ba92cc03d109127b64d1840913d9378e6b38c13031a378a8dcd1b90e2901460ab8050a46348c4351524f86820d1c07952458e7218e291ec5410a8e1484919c48500b207f26e7c15d23392ec65d88dcea44f45e41da5221a33e07da90bc2bb059548365098ec514a13da633c867d1ed1480e83781fca3fb085c91784e103f140be10b81f6936b26d41c05015869640ba05ec105017920a641490149ff320a47fc482d905220b27fac8291fe9116641484589a6f20a469b4a9390522a4a131c82904c5055641481549f5320a47d446f790521bda67fc82919fd0efe41483be989320a462445fb905217ea3b2c8290ec92e364148b8c8ba720a42e9406f905201ba7b6c8291ed93f5e4148fd6a3eb20a48fa400d905200328f8c829250945d641491749a6720a4699502590524092817c829205d47be4149202a10b20a484251ed905248328d8c8292361462e414918a999f20a4667440f9052103a8b7c82922dd45f6414917ca2e720a48b9513b905244ea8bcc82922f144d64149134a1e320a487846fb90521bea6a4c8291a91402641490089b2b20a46ca4d979052365a81dc829207503ce41480f2806b20a401a4ec790523b1a8f4c46f116d47968cf83b2a3870d6c1ea8ecea3831ce464251bd94a2284c810894ea3731cac30950e38b9e47027dad0e31f6946ce3438ecca23700bc88d46238c461af28d7c1070a2146ae2be8a40a34f1a0430e50cd85ae433415e51998c5e0ff2445c47f11161512844c3d50e7d) (ReplayFast.packedGroup 6 0x8ae5e385530aba249a028d15512b6154c44140098456002416092fe80130f3c115800900a227b485182b322e245b42b9405180a20be41e7822b001247e41c1837d05660d7c21c81fd255206c483742f9879e08ac004814f02b240cc06e80db069610e415d91f70e7e1092115c009086a12241e986cb17f20be4115856f21460e6c3fe91f9233a3fa40fb47fd801210d424482f90d962fe41e9822b0ade056497e83d30736428c8fb873f1ce23fa414581f8845708ac9498db885f3002424483d30ffa0be485183831ef207f217cc48907a61ff485190d90012056424487fd07a64bf41e9839b21461cfc73882f91fd207e23fec00909121b2c5fc84350ade1b2c1e9815d20ee36e497d90f325fd122621a80090d0e0f3c02890750d9a428c5fc857302ba36e40fe92fb1db64a4c17c40518ada01442ba4435886a229c61444758456057489c4435891200241e789ed185a10d42f5847518b64baa21acc2d001232ec1e789ed0ab2122497d861d149e45cc3fe926b25da10d41378c5788a2113c01880330d0e1e2498b85f906b6183a21ac63d064a32ec83b8c57055210d475e8ecb1145315e39f89ed1e5e10e25c8cc57172231f2244c00925e612241e7850d0c8209dc70f44898012122465dc14f1add1226244861d079e002452787fd25da1b34286912309af1ae425e878909ca02ac4d7448980124bcc0048c2d17f241dc8d9861d079e293c24492ed0c3a17441e78f9709ae13dc27d86750cfa40741bd4c2d80124bcc2864bf9829e4b72004c3cf00110a6683d9035061639da041c67d0a424ab41c040098012014414c92e301ae0d2c94a92f725fe15d42a0814b010600cc1ae913e81070024028829925c6036c1a580d70872020c06e88c517f2109415d873e97f30024028829925c60d2c06b92f7252a4bfc2ba853f08ee150434383591a9218725d6c5e111d928fe82e840d233e0eba310c63d09c90a6600486870c424bec5d6838f053233548fb837b0e7e0e0c3fe867d0cee0d7403992e5199e187451f901b0d72110430e838f0552184c3299234947f18fc1a28715147318041624299801218845d6829900a209dc51f87fd25ee150431092fb00122eb40288277147e1ff413288c5089a4bdc30e82b50d0e0ddc2fc90ff0e290a661c780510aea14f485586cd14724a541c191f924e6467465d8f5d245a099415a91f508763cfc14c4bad8c42002445383830a7a30a2310c00917f20e3c616837b001619f430e853f06f60d741c1815f23ee1ff446286770cfa1cfc0288575147218fc5d682c5234642d422e86210c2530b65fc800900a209dc51f87fd25ee14fc0048051056a428c2ba4bf9801248144538c290aca14325e4c72b24a52eb63668f40949f0a6c960448997da122251fc61d05464b0226bc50d1f2e135c27b845c946f31dc26b845c929f14fc6618ec6918b45f48e3406d8d962fe2004c009079e23141c1868706f619ec027867725b247dc39f93030ffa0d74036894f097a13062608510929f00244a783cf118a1a1c1bd867b0cee1cfc33e901b0d7249c24a7c3cf118a0e0c004868706f619ec027867725b247dc39f93030c7e4bbc6e083bb0b8d231615d800887a3026425e82808777145407284fb0f120a0214cc40f0a2e43fc31b400980120f441e78299077647dc4da8d81185a002c30e477384ee1872218c5a326290eee13b829900124bfc30e429980120f441e785cf07761dcc1bd873f07060b1433b8d530c0a0a6430080551182438c31e8431245e1092460c63f1b811dce13783d10b9e0eec30b8619117615cc1e7877321564a54240851109ee37c49188a4f123628fc4a78bc9146d1dce137827504ae0f4430c88bb0ae6173c1dd861700120f3c98486870a1a10e422083251e5e230c81e919d25b2058c33a80310242121c909829f23ce168c4604009879e0f441a582b523ee36041bd873f0706002c33b867b1aa6007c004861d185215bc8558773175900263fe834306960aa40049305215648ba461d2311189230646c8df8801314348918ed11eda002244bc8c31182192444b47739e7e14421e8c3d123ee1dcc1ae83cf20b23fc4616c6cb0c3230b282cd05907a21dcc8fb87fd22fa42248ed8458a16b1cac2ff8638a1130f441e7873f211247dc2b690b5215648bc7ad5089879e422298bc481199e386a922c51109f63db40729244a4a7413c31c44598a1a3b443c443d184de099413b83cf056a229c1c7861d087211047f883d10d72116428b8636914f0ad497f4897914e494c44b4fd18c7e18b425e8fd087a30f449698ff08187030c319531594823a72989c32905bd40f6435903d10cd4c469878ee101861754777530f8c6618d404c8738a5ff0f4c97f50ad80ba4b6245ec05d090d22de45f88b9116e42b445e52dd87a24b7421e530d81ee03f46394e599bf6321c1738e228f4f396c72c84a717e50eee1dd87a6a61700c400f81629e5f3cfc8918f2f0a293fc61e890a31fe215b47e45309a2e60d6477250238d36408a983c4f71f314c160068ec90c254b061ac869b076210541ac869b25814c0e06e80db021210947f849f18c061ac477789f08f4f1a1c3d352dd86fa0e9c0d65191807600e400250898c3231dc365919120b24b742868f970d6a039427a86750ce60a04844845ca60303f411a4c2d985a10ea96ec6cb2246))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42bc29941b9801217ec004901313fa1fe47a38a750372249a43dc48124ce10746b2916710f63a9a49dc157205523be01088710ad6499c2b3854911de095c48dcd6510f61782477c02110e215ac93385670a920e0c0988d6510f62a8a3ccc27520a9054e1c1837b02a619f433b867b0f312336262852508b9225e018802d112d23260188897898a3fd4915487190e2008444b850c918b21ec54c489784ea09941e888810baa316c8f648818c7a386c989863090f711ac2368a5490e30dec33d86770cfa00841c181530f321432434d22b01321314140480f801618ec667901a8f331a1c1e8863d20351e364788db111dd18968a386c2853b32cc73f416381da036c66141098cf21f9c7634021853a0082073c55d12c6296c7ca892e80430424004802106b61cfc8ce8ecf04ca09dc13a80e70d9218943c6816302423ac48b585be8f1b1b2435a867506b64674431873f04ae2fb4956853f228a117c19285e110d622047ca88ca8c4b00841ad919d0e7e09d408480e70aca058c09083fd0d0e1aa48b186251995039e010835b233a218c39f827504ee0024073878d02c64c2c45e81211d6203bc1928ef7117637c4461478d804246745f6873f04ca0d6c07382751d8e14fc95691451d9e1e3422f87988f43220c4668f9510e11e6643d88c91f2a21a23c6c02101ce46741ad8863064915ee48d84590af6284a073c0e70ae511669188a13080a26f2073c021021216dc8ce814b17da1cfc132827506b600242de80e72306075a073c68719f648ba010c0e700121074462802120e6025422c832503861e643c68cd30f41116607380e5003200a4004841d01ae23140b1853d0132024c310851081cf039c084845906fa19dc40788358d921ad222cc459106a09dc6c0800a906b1164985800901ce042445e880f0d92186435a849f0d1244a40e189a31be2154c492480f80121164073841d0ecb22ec765876481cf039c08486870c7e332a3fdcecb22cd039e004854908b21074084880f07060df412b826504ee09d41af80350ff61cbc30c9091038620d444b893b01ce117c73885e109c6336c435493b8e5e42440e1867b0cfa152420e8897146e39c244bc67d20da30a479088dd19b62f54433480f8d0e04243fd86c919f61fec30c87370012203c41ac41d112d203e3fd861b0c321cdc004854908b2107440786dd11ba2f54467480f928a24f42e185db1aa211b44fc89bf080228523fdc4590ae512163648bfc88b3116424287c11d9e19f40af853f04de0d74956914506be333c33d863f0c6235b4917800d114d121622c8109001215943e08737083a3b2c8b386dd11c5116622c84852055122641a8636890b042422c814b0ff614fc0af8489101e12142268451200621d449d86c9102124ee30e88110d7218dc7a682de902316fc8a18794901f4b9467747fb8cfa345a244c473225d116608480090a92159422c838306fa34c412b827706be117c397841d0d4a459c2448bac88b314f422c87a384ee002a22cc14b0f4644d41bb8265001204242b292670e6e14f429c815f0262152434387391aa619fc344869d13e2117425e87fb083a1b74483893b128a1a8494484588f4704241bd856502be0d7430e800924ce1cdc29e814b0a92319c05f879501ba043416f83cf0f461fee0e186a511e244b445a47a3883a1b7449d8b8511e6063485884a71ba91e56917851101e20b7c92241098012042406b8bed200e24c4462802120e6039407085a90f2a1b7484787fb101e20423cac7950f461e646f387a0918b41cc04980952122070c66d878c90eb43245cc4765a2ce39fa22cc9fb14ba308c50c429d821624c20edd0e50539049607892da821300240928ecf04de1f041ad810918760494767835b0cfa0d743e0815f118a354c137810900120d7c31f872f1a66186422c8764821324c48378109114d049665d82750a1a319c1be81db02c6049409092131dca00242b78c7d001210745348e4b10e931f68918eb0912f268c36e889698cf0d6c8be860f18cd2fa65f4872e8d1f1afc14341db9976099413a88c51d8e00240ed835b00623b1c63e84c50d1e30848c14895a20a3af444a4c7d8062448c0eb41db84ea002415d8d5300621cbc63e86d3212202fc0ed4d53806230a263ec0310e5e1754343837718fa19fc3448d331aa6070c46c86c49aa71aa41924d33883a15642ba8875864a070c699486f81da036c1a641d783ae3ac2431d19b1f220fe20edc1c3083a076c43a8cdb10c63b144374d499826129c7554cbb99760e0c6a9804f00121cfc61dc41d0e6e15bc5348325038634cc61d850c9a67168c46c8eb499870d349314cbb86f60e0c39f835d02be32ec06e82df18ce143265dc00906f60e0c39f835d255a31f420e8cbb0386168c46c8e8099774b8c1c186870e6e0c942ba86ad0d7a18f42864bbd89422ef45e44531a15e14c263ec4c51731319e33d89e722f930b616f80c2985313149154bf989fa18e25e3c2111b492a8e29a8a7090fb168c43e4aa18b463b2c43e4a4f8baa4c3c777865693cf12f470d487fa1f2163243ed1931d3921de5519071150921d643a887710fe379c43e4931a08640cc0278382914f18fc18247fd8c7a030a13dd2eb04d209ec974448998ce355a21ac4bd03390f4e4988aa1141a3d4c4f343cf8c0a0b1217cc687028e05641ba8d330cfd) (ReplayFast.packedGroup 6 0x2fb495692e0898300441eb84c08c4f22e48f488be8abb4c2c45e41c38bae070a242c15f23dd107e242841f1a9112167518c0d09523a9a22ec47f1bd5114629d9168883f12ac2528c0e86bf12041af926682c7241c492816303710d7e20e835f07a315cc45d8ea686bf23141af92df1ac90d7e463846b0aba1fe41af437b9552259c7628a2c86bf1a944e3435d8d42296a14ecf3909c9075e2378a3283871ce41e88097261d058e09b81c2829f060c0d6402198ea3fd42c64011829e0d6c8ce80211dd2218c00484510b5e1a1c00881630d9233ec72586c502eb452c3158510802300840a7919d028e1cfc13a8bed0e724bb4379841f06b6099461e8ee910c6002422882771b9e1a1c1ff83f907ee07cc0b186c91ce233ec3118e4b0c4e0ad40eb8c7709021b2422e86750d6a152445b829d0f4e202c21485b71bb605d45e58dd5002231ca14ec8af115a22ac5fd88b083af1144010814f06b63ba48ce8e4b10c60c942db868f211d05d65318d2e82c7053c39f82770ec9053e004841d083e00840a78ee906fa051c39780ad02c64bb406b817512621b720b1c021029e0df40ae845102c60dec13b8e710c7a12041328ecf083e17545de88cd0042053c1be845102c60dec7388ecf04ea051c31e922f0f31058e010814f06fa05740a3837b04ee3ba4004841f0e5e075c9768c5902c5075e0a38ee90d3a05741bd8277001204c413a82570d0e00b47fb8ecb08c2075c77e855483af3bf443b416382c6107415d81d7053a3b2c3c641d782c610742a486dd02c6197c3c641758f5636c43d44163a2ce1a2c8b389251ce6070a0a7c021029e008420f867b0fce4bb400f835d0cfa11440b1826f04ee0ddc2428c67098a05d46268bbd0902075a0bac41f0ee6058e010841f0cf61f9c976801f06be0d74228800922e205d490f861b18ce2ef424081d7098a3b5490f801f02c61e66794910e82eb008420f867b0fce4bb43b2800b0c7611340ba86308ecb107c30e448586ee09bc1af81fd18ce07dc05d80db1e51107e010848506b646746e786190c2e3ba439b873f17da4bb4379841f0ec9116622c91bc8ecb0aec45d8573064a23b446b88e52232230a362c1df07f207cc3b2441f804212141ad8ee9233a1cfc5f692ed1b9e186400482b505760a8c45d85730d8a452c315841f0f12144220fc3ff0c8e107a3b2cbff1ba2355c9218c9c890b0084242837d02ba3b3c1bd86171dd22fa4004841d0c320aec15188bb0ae63af4765841d22ce0a7445144858042053c3b28484829f053c90b916c8ecb00843b287c1003e00b43cacc671c7207f23b2c0210c3200240ae841d0ae61d92379c1cf0a4a13142c8462b81e23c7a228c45100422fb4976862b0f121432362c863064a2252311c62307ed18ae010845109822fb40048619081218ac27d8bf08c5739941978f1e88a30084242850d08a21e2230fc67d240d121683a92ec88eb17fc30e4451890a143401084c10c36187c97d8475090e00cc228888104de3b44822461f8c7a46fc2ca92ed0bf717542e8c60f13cd1306004850d0d0e1b3c67d44858a1a008404c84bd25d9102606e80df0cad0f4639c862b0c3e038c52741d78cfa19ec0eb42818bc211820ebc45d0fce4bb2056c6f30812269c4f74021815a2fb40108c6900620a040c181d70e7e0aec0d941d7890a0f440568bed004231a4004803106b60a040eb85250f390a0601080ad06b62fb463483d1050246748e1868701de3cc431e87890baa139461b844f0bf112161e88281015a2fb40108c690012448c018835b03ae14942c585ab0a0e1e221e8c28100421e641e84281850202b41ad868717da008463486b10c0631da140c021015a143439f82bb050215ac2424281815a00846fa8f0d0f322fb4634835b001218742e88280890b48bc6f24281890200c401982810777117491784c503ad0a067fa922f03ad054e2f08aa8815b00843cc81531d9e19ec05686170c8620048438281089a322c0bac4fb186d02b6010879902a613041378175090a02b41dd44c18042054c13781750a1a12162b5848487a7459c1c14175801200840a9826f24221f04098817523661e64709828124ce06e43c483838c8e18920bac02102a609bc90887c11d9e1e6431f8ce3050218741c1863f0cf619f41a3817509821c521c1c73d060905d62408fd102e906e64a2892510f642920bac17508b9054e0108871037217ec3cc83d118b2054c14082650baa22020dcc0210f321a1c0dc827707060dec0a1867d0cee19ec1ae880e8373008443881b907a61b242b586b50d1200244a286c50b263be2332c6c90b7d11865068aa9145a366c55343d3a4ce00843cc81b910e217ec332826507a6118442e8e43106d0f4e43487951aca0f4a332c02110e217ec3cc81b907060dec0988665106621a6500892114e63d4c4e74833a1521e562a88a9888c3232414041b9837221a4010879910e217ec24087950d92121435a825704ca19d43398833177a0a0422e84af0bc217742e18a4708c228d243dd1670aa22492434c02110e215ac3cac1b90c3917ee2b3893a83730084477893b0c321e6493385fb04ca06e4332837d0286225c14080d70f29199633e835f10d106e612b891b0bba19940dc85511e0a17822fdc00911de1864933802112761e641c1837b0262050c33e834f10d221ec0dc85511e0a)) (q (ReplayFast.packedGroup 6 0x14341e6826c86f72fb40a58ec70e7242e4039435f9dfa2a621aec0e702121dcc39f42819fea401c4f9417b80220d6477283b482bf23148c2414386ba1182084c35f0212039c008851d001205ec132827502be09b415181430d320d6434383b50762067c80385171a0e0efc39c86b908b618da136c69906b23b946b9415f82f6095c08480e7002242cc0048ecb0502299477e846082130d7c0af800901ce00440ab814b04da1ce485983590d0e0e04132810906f619fa1c0cd8900210dee34c861c86eb0a5414b8c2c86bf039c78d801086bb0d742ef86630b8614cc542435d9dfa29920f2c1e519ba00121abd0f500aa182a1aac5a30f590c7e39c85d100690be675691b70b190a9698780970e72290c01a427d82160b12137cf7501e509b607090070fce05f48dd419d854646520bdcd8900e5058e5f686f325d905762838c3682b3156c35240e7877a01ce0398277001200441eb83d50f460afc137841d01ce3b2c4788a3113d6459c5078357231e08a449a826d02ba25ac0ac82c707d1057676182c7190238940ce40e7801200441eb826f1d96459c03986170f46172413b82c3055a0afc94183d506ba039c136845d06aa0a940b140e786ba459c20e85c90c760574941827d06be309c18f90451c4a02bc2418c8b186e113c077850702f6162c79482f90ae622ec0738e3b0476385217cc69d05f10d7e8108fac84fb0d748b385c90d0e058c6138e2519161024583827d0d3a42b20b1d02112d2058c47b435da2ce36c451743558d0e1142137c0730f46117c004801107ae0f541378ecb14a223c451889eb195624d41ae826d154a2e0c543426f80220f5c039861704de3b2c1aa835f21ba00441eb80730c2e09bc765835517ee25a21afc64906bd0d56004801107ae0f5403986170f4609dc2e4835b06aa3b2c941863b145e1a44324837506ba09b45138dc5143d0dd66f9805d06b61b0c1ff83f902424b9c94d41638be6058a1afc9e9228225a21aec35b039e1a344e0426f86b6002413782d709220d0485b435598660b7414990b68323466c758821b07f1063e0c88199031e2ed20c8cbcd032234b2115c62901e501ce00883d700e618720bac53d0ab9057674c8ff30c61056631f8354810733145e4407380220b0c0ba8159010609bc0ae83810cee37cc008800907ae3b2c8b3867b0f720ab40fe80af00e60e0c309415d82b209bc0ba8083002205746bc848082b305d404192c702ba056445e8c57090105d6008808302ea371c31f85cf04de0afc1829045015249dc91789af0c6106e60868bbb22020d320bac1750b9e020c00882b9055a0e0433b81b90ca613dc30941b987021ee43ca8061016246ba0bac08300220dd41bc813100120f5c549822b07aa1a1c15f82ad02ea10742b9835d0372107a1aec603253905d60ac822b0b9e1a1c5f688631866441c2b988bb1aca0d743c488c502ea38e41c583d086bb191c31283ff07f2188c0e381f309ae23141c5422ba46211620c4c687199502fe47981891709020e0048011057202fc6f983d706be08ac04182ad20c60f4c29b8df30d0e0d7433b838086bb173c1ae861286bf36cc041435d8b9e17fc3959005237218e4078868a845700441eb83d50ae6020a0f5c0b3006902fe04180110572130400483d707aa0dd42b980bf24ce14f42a486870b9e475434481eb0456332c31f837b22ce107454f865d06ba258c23584d305d23842115c5cf23aa1a2479641eb8d0e18f466540bf80220f5404183d705720ab42b985390a7a052c0af83750d0e2fb42fc8b8d23aa180c05f41639286228c1148118817f00440a58375001230cc32f87890775020e00882ad05720afc00483d707aa020c84b80be81cf304c71d8e671c2a34646b38eaf1b523aac07f803d061604441048790817f02fc6f9926702c60d7a05fcdf3070219ec33b867d24ce058c20e85ef0d0e18f462c80bf060a02cc8be8d6d0f1217fc20f40bf8c7a406c9338163083a02fc11591570af502fe71d8e671c2a0c2c11d9035026613646574083801202fc00883d707aa130415c82ad06ea0afc0f580e7256221d4933841d090a020c01990031d96459c764841e890b025c04c80e101ca16b4244408382be33543438083255a12142fc844d0c621ae431f881081cf057c09886870b9e33ec31e8c5d0d1e095416a80e70a7617e43088ecb11c62894505892f18462a2a073c53f053e19d4395862d0c2502fe004801107ae0f5426082bf05720ab40f5815f19aa0dd45f68b8d0d4230cc765815f19aa2fb45c688630d0e020c95684850bf2113422f84910c6202fc35c85bf0b261e8436286d101ce4832368cb9117c60ba45d846c59286422c4a546a1801200441eb83d509820afc15c82ad06ea07ac0af8cd517da2e34619868f8106451495641eb83d6107493381630aba107c9858ec88af7014436e88f1204222d20f5c55d136a0dd4098868717da218c347857b0d422314917873d02ea3ac40db88bb07a239047368c171c3235ac65b8ae903d61b421c5ce4112fe35ac1c589428d431a3c2ae857b10c6124431e8edd0d8a1a84028822b0dba23c4451914111691b762a989d51956287a362cfcf1872460a350c57b26163b9c2fc871524ee1a844768bd511ad1a865f18b9117620ba44a188f71956252a2bdc57b11851a3e91891570d491a2e31f82508cbf) (ReplayFast.packedGroup 6 0x561e187ab04561e340b286990aba186419f879907fe104c3bf8517002a41bc16082af21fe030c8ec919f08ca24ac1e1878d0c32187a00ac7ab0f320f0c34c855d067e1dfc28b841508261f9c38487f1202a4a8c1e1877f04561dcc3cc8413082a1a642ae833f0a2e1f9c30c80830fe202f415a901506961e34240816503b211940eb8015001a13d48ec8638802b202c0348165189600c40878087120620f400a87b91a1633f400286d719e51ee622b86491119075e1e18f170efe1e342a487b90f82246447e813903ad1fc61e186990aba186416290ff0506030c00d817d23b11f9e3cc833f0efe33a41e1822b0f1a059484888dd078608ac3c6861903ae115c874888c8f830f0c3c68865110e22fc45c813b03ad187e30f81d68f7328ec3df907114991eb681980d925751eae902850c8f330f0c3cc47a99aba3f2c18047a7a33e07e21d0c9090741058e32181628f47054423c90828f1b1a643c6479d926643a449a426d82c20edc017879c845727b4136822b0ae51d9634287648f43095c005479d86ea3304616471587163d9496a92488def13f437b4277a59609da1e2c5e304ed0c7e64182970d321ad435c855d01861c548dd83c519e2150408f831e8f331b2c21e4795a34a4c42084c5d525320422313c69b0c4d057631f84c502ba14ca3c8c95b027623da3c6c6c918311e2e5ea88ac853b0a74286477b8b9e26bc0798bf90c25105e1db81fc86f70d8460a8d8d082e196c1bd834722a11d261db92208cb717540e5873904c602bc30543d591ee04d4441422b8d9a3bd4902822a83af3c5c2a483d50ee62f540eb853487ab3c5c2b286190d0200443a483310eca0f544a9825b131e196c4c647499e2e159419f801102ca1a642ae861924021dcc1ea89530e92145c641873c8ee71a043b2c6cd19f51d262ec848104ae096c4bb89a887ab17842ee85c307a91d1625c84fb25851cfe31e87fd06ea411c162433f86c2103419f46d389461b4a39ed16521f51c3e8cf887e88b3467c2c6426d8d9a428c38792ab068a0d0c89d845884571b348518f230e1e4aac1a182a904da1c24115437f86fe1b3495583bd08b11c5633c83750e111c3e20a843c88b31b34851839b1e460d0c20a845904d91c2634c86810cbf19e433e924c82f7467c0bd865e8de7147c65c8d768dbb34fc8c546d1871645bc23d815b0a8d192e1b2811f0c951b1600d8cf10cfa4652350c36118291a3e3958e6b09c91a3612d833712e5068620481a087ab176451a846f07a91a2e6bb86110556484c63882191059197e28f887e87071a142d383828cab11ec480464b8536424a314c05b0505189e849811f23290d761b0835c8c4b26bc7fe4623a0520d3230fc4571b622232301c2d50a6517e60598ff886773bfc19d4487803200b424391be8ba305e40d644739d8e1a1401a917f08e61e2425e904f0c3d15ee1dd8473097a0bd427243a188420e822aec02f06c60a548ca455b81f21d120aec15d0c61155625e80348a773d7c15a860a8983135c33c84c08a6736641c04141839605040fb453189ba3b6a28ec15b22551416763917e841308245e38d26841308241068d6089af12fc8a744c1897e1844635897d1ae90d261a4840e89133ed47de4485889e46c2230c7790f1607da22ec39b057e48e222cc51f045509b6672826d1e51114616b90b6889f0b74842411d897e0af486686790239110616b8c151fca3f04207441f85ae478432a90b687830d9c1e043e9982a3c7424843d78b9e45d21eac46b14790f4e46588d108d222fa1e8c8c70c4d0f1e0858510878b1504678853f244605821e0c5d718650efe23c894e877b1a1467d43bb8baa279a1c5c52122890e0e0088ffa870331d48c1411d8c960472082c10523e108ae83a92a304550d5e16b90f5028e0d5c00d801f1c120e0433d8f871b190e0615e8fe5098d0dfe342915a86f718fc16b8c85124626bc061435f999e4b421aec29518650a7e0788f2485030f1422042778cf242542a242758a8233c475d426da58a1fc2132d1611fba0eba0cec3c5214505ee10e8b9a82db18ec0b1c6831db5055e16b83c682a71dec737414b861a10a43a44147a1ea01643054143935e0a92073c17d064901ce33c863080231a1c0048ecb0022039c5f6835b00e60ef434d829b21263c6c6c48c1d2166047c10d825704ca09d41ff8417232a44fc2828b8d1e221ac414086190c26191c0a191930d8d050e89d865902be054a073c0e700220024343814300e60d6434d829b2126408c0bc900708424a9c078832f1ed1050e073801100e60d6434d92b48023050c1eb801100e60d6434c8c891f0a0f040a3819c802301cc0b1814b02ae0d740a1869906fe0d6428e83d70c360044004868702da0ed41d88265033e401c1df87091f36116c14f415780e6058c0a5817b0285052e0a1869906b20f5c0a58157232a0a8c1e0417b8d320f5c1ae817a82c7050c3878072828701cc859861c82130b5c8ac401181ce04240a1835b0e7e4674885814702c60dec008416381ce04240a18dcf0e7e09dc765835b233a04c412b910b02c609b41af855485f30cbc17c426d8a622a1477e8a82828709b408480e71d9600240088359216632247c28d890262051c12b814306f71a640ce435d85463622136c10901ce482c03941098212039c8ce835d00221cfc132827506f6))) (q (q (ReplayFast.packedGroup 6 0x3ec7cf418b87e60daa0bdcf630eba13bc9458aea82eb2e9c49b8175031606545d54175926e2e4c5cb416fa5ea16b20b6c18f1bc5057e169830282b3116c26341338942127c06f8fee821f1a6441a40e780ca01ac60140bd89e613c4749407f82b2011a037c30b0265011e02380e9070a01fc03785ef0d3618642ae85591c6621f45ad833b017a192c3138d2b06c2077c0738b7d02ce40648888e89006e382c652815f0992043c90e8c06821f0a3407b92650e59039e67880e721a102f630c855910fa344470b8891240618642ac887d0d36157430c8b5b0a1a1b3c76680bd18f2483c66c40bd9c164b241b2406f80fe011c037861d00fe011c07486990e12157405e8165021e41bc0b1d15f2439043e08786990aba02f45348e9116fa3a242228e3302ca0e140b18df10e1a3a7c1bd843105f20ebc1328458817b1a6436280bd0da21432073c17b06be3c641d740bd894605848bc929e80df02f42ac806f10f902f634c87090d6a1ae42a08a691a2202f483782c1057607f48d0830510bd02f62a08a69180e344405e85791bb23edc2868da30d16467c8ec407f808e15d434c856f01d201fc0b69203009e0524819919501ba036c1b080e682db01fc2ba8699008e03a40b68dcd009e128c913416d8aea15bc38486990d02151402990330d5a036c39e8ccd06c2465467d922280ff03a402385750ade01fc0b7816d02c505be34c855d0e121a042a29221075e47641da902f217234f40fb8f191f960f9c69491f5058901fe07480470aea01fc0b1856f0aea05b63568c3f0a19058e34c855d0c520b14437873d076e477c7e5407f80fe03a402385750e121a642ae856f0a1a1b4c2d3803522f245941da919f043636346668fdf0841043e66284a1217203c407780e788421cf203fc0e90aea1a642ae80470e1215bc28686d30b4e0e0c01a82c522ca0c84086834c80df385c688925714e1011e03780470a1901860c98dda808f0a6c30e8699052e03a415482a3208a011c2519123076e12d402a917920c20eca023c2a90546411415782e1053601842b78a691bb234449648e0b180e397c4468457008e03fc03d8fc71b61018615182af052a01fc2fc806080ff0a6c30e829508f63b1c136406f8a1a0a6c14a80e9055e0aa415180e70ade29a47058c071cbe03fc01e810f03be31dc0b18e7516fa37c44a6807f230246843708c8300de07cc82083e30752368c0de8d5e82c748846af831104063762087c165259234446ec88e70f7e217c34683370f15039e15182af052a043c76380e70a1a056c32a40e78a1a0a5476380370a3e168c291829b0c3a1a64157838508f6058c0b6853900aa1fbc8f2909f22460a7407383a920a203d446c8c091ac216646d2416d88f605b42a34163853619e415482af052e1cfa087c1630a1a0a6c30e90b9052a043c2ea86dc821f0a6c30e869921720a8c15482af052a1bcc31e8273213e18bc087862100aa0a42087c5a3070a05d423d8473021e047c0908325041223646048e611c1a05bc6b042738c3a09b631e85410d5a306a133c4fb0cad058e28681630536187414a86d102db1ab41de416381d20a6c30e8297077a18f43a286ad0cae0c7c29f92c3199a034a074cecb0786005434180e9067605b430d81630ae622ec4f68165112234420b1c3c3002a1a0c074833b02da058c94a87ac82db186c1e185750ab2143443e85c90d15058e1e1801501d20e8c30d8163147e185c1bf87650f3a05b41338279056a17942f485eb240209b47fc416d8786185c1bf8be70d060cec51f82c5068605b42e4863b185a222c923416d8d060cec2a285e719ea0ebc8cf846481d30abc07480150c360f0c0b68573117605944f682731d960f0c4f6829b0c3621f493d85c90c760dd20b6c01502da0e8e30d85750e2a1432074c0150c360f0c074857311763444352861b117615cc14d8297052a0f0c44889ed017a49ec2e4863b185a09ce286834504e64112074c3c3002a0e8c1bf80150746058c14a82a9082e0e941d58683054603a45f380610bc611fc95f406180c23fe220bc3c3002a12ec1d1c61b078615d42ac8e17154104ce09985f6817b168c05e8e9c86cb496c441433b8cea197a188cd5f180e0e141d18d110cd2044483540bd91b2264c09c8a66802b0c441e180150d36157420680bd0d9a3bd428b829b082a104c19d834b0ef50d5676588f6802b005430e433b8786428a188cc4501790766017801b050505ae71784ef1c6902f600a83c3084e15d42ac816b03be02f420a840d0c3a17bc34d829b0aba0764837841721260d940fe921d02b640cc1a582bb099907661e18dd9067638cc60381d901fa0d148d190151ca6139c188433b840608046af919f1b4507661c28749230d05ae00a85590aea0f0c213838502d641bc65281d9082610346ec80f90c3a17bc34d829b0aba38cc1aa82e1068a397c185833a86ab0f0c213838505be394c47f8fa10e8e3c0c682422b86163cda0ecc5590aea02f605e861c82d700542ac857502d618720ebcecb112105ae1e18b5b070a1a6c14d92a10aba02f420a816b1ca6145c2e7834521ee461a0b5c0bd082a0f0c14d8e332542301c1c28eeb1eae1b846ec8fa31a22192c1db816b02c234ac02a8354817b0f0c14d8e330d36157495085ef084e0e1473f8c41087233b48cf834523461cc46d184371ca5) (ReplayFast.packedGroup 6 0xccc0c98cf918620614008811f00ea0a4c716880b02d638bc01f80fd0ea20202010c075033238cc1998e35032633e4618811f01fa06140108c87007211041ac82931c5a12b40c78e2f02d6089401c8e3501fa078c1d58e3101320d8a0c7d19f1b26078c1d5818e895b047c1498e2d007201d4405872b1d92467c71884a31b26077c1d5444180ea064c67c8dfd18610f96008816686c738d41b18e2d00ba14f40b3917d0886113424a8e310ebe15f43b084b686c711146758494804301d40cc8e330666064c67c8c3101fa01940c284410e6e08546c9808d043638ac0768055012638d4103811f06c20d8c1ac917902ce110c010853d095a388c18983e5140a15f471884531c5e05ac40586d8895b3ae416f44418cf619dc2204473822e350a231ce3101224a02220cb2f030a43dc6184435851e38da199cdbd08c62f92112d19f1b25063e3958e3081eb079c6128b728147041c0858c8717ca10d47378435044a38dc0858be51b7a041c643810d1c4e03d437086e31f3a1d6c37681bd0882018c719833319f211cc71a80a31cd638b42ff8afb1d32110c71884cb09d612ca051cbe500ca00e4045880b02d614f402e9281031e38ac71180a31bf6181c81f84c903be078c7838273a0a2364a051c3350bd6132413982e1014511ce5f280631c6600e42db828f1016017428684c90c0e028c6fd82e105ca17ac1398e2280c712ac2548e2d00c638ba220c207088238d471984ab095238b422cc7191c5d0cce37387250dc61bb4370806503ce1c6c118822f0f4a0ccc711862d0b66005c7184441840e081471a89b71c5510de0cf83b6886b042c5f28dbd01b610da112c10b17ca041c64380391b7a03d411284411c6a1164405843500fa118e0c28c3103263f8467c443588b238bc27884411c6a0434713830f02162f940328107190e022c6de80f50dc210d43b482011b2511662208e35044a38b40868e27061e042c5f28065020e321c01c8dbd08b21cac71884ed09963ddc6c984351cdd1106112810d1c4e0c3c0858be500ca041c6438039011636f407a80db09e6081c6b48f9d0882202c7f684598216037c06d8185193630c2220cbe51b7a36ec21bc1851862064c21b44358dc61bb437082251c5a0434713830f02162f940328107190e00e40458dbd01ea10d494087691c56080c6a181270882132c718858717a607740ef87a508af0fd471144418146028417281df20a2388a21ac0db01ba035c27884ed1c5e38c44c5858722763bea112c10d1c4e0c3c0858be500ca041c6438039011636f407a8b2f1cd638bc27884351c6612a495e86e10dc61ba494087690dda1d2c71582070402080c71a8d931a8611046fd903f05d20892220c10b088206d48cf4441824e042c06d80d717d60e9c1d68fd70dca092477688290b0a446a21ace6b1c5e13c40868e27061e042c5f28065020e321c01c808b1b7a03d406d84351ad23e747f68fa3030a30c421bc3b719f110d66de82071c6a16dc63844318c3229e220ac0b519b210c425f86450c223ecc31a86790cf619b433982d3242610547eb88a6881b073c16b840c886307342939212885f18fc1828f93015e180a20cc21d1841105e6db89a0882b40ec2c5415798a2055a209c6bf0b6907c621781f0881b243462943f39d4a37821f3c451182a0cbc25643bd89aa3b4c069850d200612049118d7d1d350ed607e8e00876731744d743358bd61202175c4a520fa1d8c3ab85628593161c90442598de213ac04880f90e361bf4117825905920cd417543ab888e132c452913101410e9627c92ae852714f48da424d8526093485b43a3803a491a1c1c08f1ca90dfe1ec84f906fe0e6c7cc437fa0ea365a1bac2c1181617d41548be486973b2c4f542818af2168a137d01504dd0676089857d159500a6008819d01d206740088019005241d494181610502409c19f8c4508260d2c31e80e501ae14421a5c0e50132025c6a592c28503024c04a83c300220d1423287c70f6a1ec412d8ecb1dfa1f3c30c87c8833b004419f83cd25de06749418ecb102a1f947d587f6833b1b34140819d079a311420a9015001a13dc645861d0d36173c80b419d833a311420a841306950d7e27d8630867f3dbc16d92a106be0cfc1338c8a867f0cfc950861c86cb1e4449c435f86ea0aa41ba836507860d846ff905d081a0d7a1bac3c325a50d961b08dff002210341b2905d038e3dbc16d834b86963db21b2d1fb01d10d7e51f83af083238f42619014863f056c7634285843e40220abc5c91b7e1a0c08e82d7190a0af421a908521e222146c684411246107c72383d6828f190c2e48c5105ae002c0ab82ab028d06f61af831f148e06f47938a4a837b06f430d8a44837b0c7c5239103037a27dc1b28a4908060a121b2c31f220628441b2831f2206291c3658a490c923bf412d83db129a38fc5e243658d46292a0dec1bd14220c7c5238a490c9243744a68855063e291c2488257046636c44dd83ff0d4106f618f8a471dfa095c12d894d24ea06f4248435f802225e21a0cf8f05d50c7e30c8c488623044423142fb8bea13c484042f980d602442748f8285230c2c2fb428d82c607f213ccc05181215f45e14273848a0044141426d881e0fe2132cd8d0cf60af2104c63d09ae31ac3378edc837b0b5c31f8341068a030c33d90b6832b361417d8edc831f)) (q (ReplayFast.packedGroup 6 0x44246a3404f8146025c6ca8e35000633e401084fb1b7a33fc08082071b2607842be8231244a360a003c00319f2008405181bb0852052c643823505c2001c231871e808b068c64d4003800600c40b88ec91c5d000e0b88e2f028a38b40228e33000606f42558be5009e00440b4853f0a423b220bdc03f257905c60228e33028a06647164145837a39ac71780d11c6213a40018d6d190e022c035805d008a38cc0be85af004212a45f281b3206e0aec1608d43002236f46fd8e270406010c174814b070e38ac0f18d931b1e085c3a181451a52167c26483c681a3028c0694045808a03440b88e2d00ba14f42258ef123921904347417182e2028c0be8e1d17ca0344643803901ee16bc01085b71b7a38d4103817b1c6213ac22384cb0312364c0cd9301044206543b64221884e38c400184b10af21d0c10b8e2b085221bc713419b80421c8c0cacf9d1cdd06260f183aa82f71cac0224171814605f40228b2f0b7a13dc19686bc81a3028c0be8003165e435c39986451995011671780a302fa000c70e80451c5a14f419984811e92179c0c4404582fa36f42db8e35040e028c70e8be501fa05ac717806b0b5e0084253803f00fa1b843738f9d02f61c946a19301033e119c3cd8e2b080e3e0a001c0451c5a000c6438dbd03e6364c100817d03be16bc01080a3165e03445f2803f01fa08c43918f9d00fa12ac4058e3309ee14442708cca81a3000c64381f31b2601540ef817d0146034427b90330336350c28881170b5e2cbc26c84e11c623b7471a857d09d62b2a068c60d1c6601147168003190e07cc6c9817d165e38bc25280d109b213847188edd1c6a163c8d540d1808a38b4222860d1c6612940358003190e36f40f98d930402023402a81df02fa00840518b2f0176034414582f720a63b746fd8e231c6a012c11e907d13661d7c29586d5044a11ca068c5af0042028c713810104621c8c7bf907d0eaa38d2022c003190e36f40f98d93040201540ef817d0146137c735804517ca0d6416081b31c66389c2888d43020213e408b8cc91c69011671785af00422cbc07e82310e461c947ce80451bf6355492584a91c4e38cc050c28b199501167c584df165e17f417a81951c4e388c0b58f00800702846c98dbd00062f940228e2d02fa2cbc0688e330a7a332c26e85e70901034604a80f703be16bc01080a31cd638bc2548dbb0dc61b9c3768725046212741028e351c5613e467f8d971c461e9471340a181363912001c0451c5a40dc0a88003044238ba001c0451c5a06cc6a181df004205f42d780d11b7a2f6c39086ed0e463dac38f820300ce40dc0a880a306b227b4045817100060e1c05082e1099247242268e310a2213a407884fb0ed20d3471b830f1c4d011602280d181f236f2022c17d0146034471983a71a863874022845f03be16bc01080a317ca36f419d8bda874f0344719804508be05f40ef85af0042028c08f819f1fba38d470e8be51b7a081c118833b8e461c847ce86ed1b76028440582e58992412a068c45f165e15240688d4305ca0e9c5f2822503364bc419d853e874f364c0be85af004212ac6dd86e70e4a347c6de42e581a2350c08f81df014608546de82e51c5e129422283a7099638c47b683ad17ca23d471a85871e520b6c8608cf6875b066c8cf43a7808a00841bb86f517ca14ac11242e59b7a02540688d43023e01140ef817d0b5e00840518b2f07ca132405086f10e4a08c410382051c6a38ac2818fa708ce0e9c1d692b9029a44543588baf136103460be854913da01140ef82e50ec61bc406880a11c5e13241f2c4f70717028c28842e583be05f42d780210e4a2f6c6de40d1888a129402285af004212548f580d109e238c471b8dbd070e0b846ee8e2705ca18b471143779b7603dc7264363860e03ca112c11f009e066c1f2417d814605f470e822503790bae1bb8bd6844b0d8c051822482fb05f4175854d1c650bae0518ee31c6a1a7c7198dbd06c638b401080a30b620bac717872b1c62111c2758ec117ca00fc25580fd00fa290437085790eb612c4264848c86c705f41b18e330a9a0e2c71a8dbd0c3216c454890e9151d0e2e0518ee286c7143426e817d0ada2cbc795435983520362199cbe50042137c64384d51c6213a422484c91cde1b843ad84b284e7178c8b1422180ba3bc42258617093d063e93e856082fb14340c7817d1c5e0e2c764417d831e0e2c719817d044238b20becdbd031e38cc295802109aa38c4224817d03662f9425489b3083238d20d9c19b206d05f626a8e3109d2137c5d48c871b7a01ac0c78e33099214ac0518d4306660514254817c828b36f46a1820301f200840a2815103660aec1608dfb1c4e010c30382e90dde1bac4888f6b25020c246918e2b04e6388a199c449004226cc8f5876b1c6a1d8c2bc84f90b523bcc10c8d231b25063e264853d1c5a18345f2852b014636f40c782259dae202a110cec91c5e066625281bc831f03f401f802100fa1b8c39390cb08e238bc2218ec8804300846de417d81b22f92040c11f052500860c280a300422f940408d43030e473467c4081830a467c0108be5030a028c040921919f2028c6c981e1208641bc6fd8c870582389c24982211c5502060c2802117ca013c05190328043061403a8193186233e408f802101021cbc0be8627092d020603a81991c66) (ReplayFast.packedGroup 6 0x38d403d8e310122008438c8e2f00d63f5470086ed0b5e0aec09e871a82fb3ccc95e417b801e38b471a80a3165e13e47c584df065a3b74287400f813e38ac18d8205028a38cc03d8e310122052c5f2800f00d638bc22f817a814b132c052400f80f638c404881451c66027c71582050636052c5f2845f001e1294717817b9c5605147198e3500060b042a38e2708720adc21486192025003e03d8e3101220514719809f1c56081418d814b17ca003c0b5c10101e9003e03d8e310122081418d814b17ca111c0018cf90a5a01240108f831faa2d8c38387591f121c7c23884c90996321c02685c70206077c17081711a8e389c0079053256e388a0a5c065095603f4799817a813f05147198e3500f638c40018cf90146087c27c90091c46027c71680490a5a111c0a58be5036a019425580fd02f61b843718f9d0eb61c9c23884cb190e024c6ca8e37070634ec10082030af2364c6a181dd024e4ae465a414b800633e40a28e33013e38b42968e3500f638c401080a3029638dc19e8d95190e025426580a50226364a0a5c00319f2027c71680491c6a087c05184f92012388c03d8e31062a052c6cb80950126364c0fa8465190e1e0c2658f76829701ec7188e231c5a028c71382bb1bf63eec3a0876f203e2dfa04fce35013e2f9410f80a309f2402471182bb058237ec713823d000633e40518d010df2321a04fc1451c66027c2548220813f03f40018cf9007638d410f80a309f2402471181451c664af437186ed0296321c0f3809f0f4a396415a8e2682971b8c7a186e11f4a000c67c803b043e028c27c90091c4600840498f8b1ada36541d28d9705c2077c71b83071c4e4adc1678fbb001e3f120a2ce3509f216dc051851481a34acc2d1407b8e5605146438dbd000633e40f380d11c5a012403d802105ea13240b58be510160dda0a2c4d905e903de5f280f58582389a03dc00301ee321c0a5804d028a01ec71684db01e901ee0c481df028a114c27e807b1b2605f471a820d000633e408980f7190e38cc0108d470e0641040df857909b2131a0c4c0f7190e052c02680a30311051607b8c870296013405181450313136405c414582fa38d47198e2f0296000c67c807b1b26044c01081df028a08920a5c17d1c6a01ec6c980f7190e38cc0518be509ea13643958e2f095206240ef85a5029506260018cf9004235b47658e2d0a5a063c83e417d81ee321c26c800319f2066c71684ff00f6364c07b8c871c6605f400f804d098e2f942bc84ab176e36f20bec19b1c5a03dc64380a30172077c6de800319f238cc03d8d93022600846a3870702fa08740c4419b80f603dc6438003014607dc58340c780360da46c680b680f703dc64384af01462cbc26c819b1c6a031c0ef85c717ca01ec07e8dbc818f06cc2c48b2f014603dc643819b1c6a136471980c7231a171c6b68dbd17ca23d471640c78366000c70b8b2f014603dc643819b1c6a136427a8e33095e33e47b680c70b8e2f9c6b68be500f638b476580ff0a5a249c713863f1ce24192063c1b3165e028c07b8c87033638d426c8e33013212bc6cc8dbd040e031c0dd8be501fa01ea0ddc307009a040c01a82e105a608e47d98e23059a45740dd40c78b62000c67c8021088611342298e2d1c5e14b425280c683672cbc05180f7190e066c71a84d909ea38cc0018cf900421cec76f84c71c5a38bc2218dbd0a5a12944d9419b89b2161c10c82c90062007c2ea8f29017618fc6428edd1f6103de719800319f2026c0208dbd01f2079c07b8e350336364c2c38ed31c5a14b40d98d431e8a16bc3cf41b383fa2f4a0cdcdbd01ee38d40018cf903ce38cc0898201031208740be8707177e066c71687211da63d54833417d8e46078a07bc4af01ee000c67c8e33004203e410381e70b6208c40d987231c5a3dfc0be40f797ca03dc03dce311c66000c67c8be50076008403d86e10eba0344716817da0fa05f2199c00319f200ec01084f509ee38c471784a904b349e403e42219cd638ba09ecdfb05d2389c0018cf900820084160850d17ca132407b8d8a81eb11343948ede80a7080c0018cf90222019c0f380f90082024401080a316e603d43858f6b1de616bc3768f430e462dac09f813d0992132c2958e2d00a6120c8bb84431c6a096436d416b89b2088464386ef0de21bb404580f90e0e3dac39283331b261cac0b5433381f2000c67c81e7051600842dd852b1a46350c0d1856e82d705ac10c858720190bde5b98d4282d738bc035800319f200840518e3502d6081c7ea8b05060e350c10a8f6c85eb13d41c5428b804216bc2db8231040e38d211ac0031f4633e20cdc00319f2078408980211c66066c6a38be5044b06cc7164221800633e426484d916d6321a0f1c0a31eda13d40018cf90e2e1d3c0f18e270df60c8461741e3800633e408982010e2e06fc2bc80a31eda06ec71b802102e238ac19381e31c5e114c80085cf093d078e100808d00d613c403841bb80420c8c1978e2702e238aa0d9c44d00a61e120cdc00319f203f424e81971c6a38b438c8ed31c5e15e42548bb6831308040018cf90226350c0c48be501fa35140cb87171c5a06fc0cac5791da5062600185490362350c67c8113004240dc7168d470e063d8c5b9417d8e5638ba0b8c1012059052e0018cf9022613bc0108acb0af23b4c7168145a0fa)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc1038bc0819f19841f58e070b36090458a40c584b60bc201dc03b028d02962a48bd48147245447d40a19272256c1b28d70813f0e643974095a142021e23481bc8103172c2f6407d833e020203dc73705a1018e4d791e080a704dc09a896c809f07e44498049820e0122026d06f051901162c48e468077172415e826b04fe074c2628034805b015409081f302c10086019801f0505005e0578300801f475c605400794fa001c00b8a1c800f109c0108a7d001e29e400880071311008630c8a7c802f29ec365843107b6311a007c61b14ed001e53d8a1d223e095c12d8955000e27346cd89ff06c20fa2003d11f04ba096c12b83510d2a1fac00389ff08023ffc215842d072a0ce40f08f44800f25541f484910cf60cc48708c84800736f4027802d000e38b4007807b1c62000c67c8021009a321c07c84cb16d61bbc37586ed1ed6005c01d8b7300ca38bc6a18be509ee0854022404d809e00b4003800f040e01ec718800319f20134717805305f201f47b5806310150136026804e80fb00b4007820700f638c4029860905f101360518b2f1d92007c27b8bcf009313841968e38807700b403d8e31001e13ac103809100d6014c7ea4021804201ec71880071c5a111c007800319f2364c2be8d830e3a1dbc45284c9099611a46438bb717ca07dc2e34021800633e40038e2d0092003c03d8e31004201346c9811303c215f401d813e809b013c0038e2d001e081c03d8e31000633e40108b2f010e16bc04f8c8700fa03f40808be51c4e0134050407d8042000c67c807b1c62003c10380071c5a021c2d7809f190e013c04a8d43173a01f204fc4cb17bd01f62d7802d000633e40038e2d009201ec718800f09d6081c2c9809100422f9403283b51f06077c7ce8e3d00fa162c40585251d910256016800319f201ec718800f09d6081c04880210f65021e027802d00f638c40038e2d088e000c67c8049001e13ac10380910146143428a84c909ee38bc03580531f063f547b587590dda11c45b5880b190e018e5ce82f680a703f408080f6809f00b403d8e31000e38b400784eb040e0244719814b17ca06f42528e2f1d8238cc0038e2d00f638c40018cf90a5a003c0278d93012213ac103802d02962f9403180530af238f42a381bd094a38bc27b81df0b62008405189ed0582144471385950202380441c8819066e1f62029ce33010e1dc40018cf900f638c400780071c5a13ac29685b1088e0084051859d0abe1ddc252876100a5021e03d8e31000e38b400784eb088e028c3ae875b20fa014e25882e51c5d013e08981e10afa2efc01dc3911b0500b6062800319f2001c716804900f638c4010803b1a86013c5f2802d1c5e202c12c402d860e028c27b8ec9094200b47148e2b0bfe0c6c71b404f8076350c07a80a3061a0c241878e2b1c4638dc04b80868077033c03d8e31000e38b4223800319f2012400784eb040e0244010811116e63f64385876100762f940298c87012a013c7134095809a01ec71882b31bf608f47119053099212ca027c07b1c62028c1868309061e38ac7118e37009e13ec24d403b9de61b9c11a4007800633e40038d4316e63bcc373803b1f462f9201dc0071a86000c67c8b731ed61c8c04f8021007603145ed85af00f638c40298c8709be143201dc00f000e350c0018cf9022201ec71884eb040e02440108f4f174203f407b4007813e01ec718800f09d6081c048800319f200840038be5007603f40528d93012a08540b58e33028a15e40ee8fed012a028c18380f309f638dc18d831508ae38aa0b5c0fd00ca01ec718800f09d6081c0488021014616c41998363076905167358e2f000e2f9407e800319f2027c03d8e311f461b84373875b0e4a2e54145813d89921432052cbe5000633e403d8e3117b2003a003c09f00f638c400784eb000633e481b81a31c6616c4003819d1b25001e04a8221001e40dc0d18e330b62027c03d8e3109d6081c0488021014601ac15d82c11bf6389c08080071c0238ac18780871c6d027e0018cf903be079c6b68c86801f01ec718800f09d238bc276843480c7000c67c8e330a5a01ec71880211a8606c4088906f014a321a007c00f1c6e0514719813d00c62f940b5809f1c56081471a807b1c62024400180a302e238b481b81b1043a1c644168e2f1c460c4c03586ff0e960aec1608dfb0ea6389a0b8c00f1c6e0514719813d094a0a3c717413d801e38dc04f8e2b040a05147198e3500f638c4048800319f2028c0b88be5007603f495e817d0dc61b9c18683130dda1c94713882d027a08646438d9305e607840cb8f8b1c5905c604f8e2b02d605ec0b8830d01e905ee0a28e3500d638bc719800319f21c647648e2d0a8614b441341719c6a003c71b8507013e38ac102807b1c6202440018cf901463f5437f87690dda1d2c38f813d190e024c026817103be078405b8d9305c2086407983231ee6389a0b8c20500f638c404887690e3e00840b880f4827b08140018cf90042079c38d8171045e0b8471384271bb9003e04f8e2b040a05147198e3500f638c4048800319f20084323831b001e38b40bd8c87008203e40f3813d02fa1c64717806b08923e045b183750e3e05c4713417d80ca05f209ec00f1c5a05147198e35027a2f942548458827b05ec643800319f2079c07c800f1c5a027c715831b040a) (ReplayFast.packedGroup 6 0x14a485c40898162462402e405980ba00b416e83610d321a040448059231600c428240598196022402c80570016434c0cb40cb80ba02c406485a3005a024404581fb07ea0f2c6518ca7193a18b435f8ca88163017406480b107960234048808b1b42328c0e3820a8163017401682dd06c21a6406486810112116c31790b922c60c7c294402d80ba000406483cb06c20ff40e586990d020244045808f1ca2323422d802d019602c448140cb811e1a041b086990122394422d808902d600d2016c08f012239440458c8d00ae00b2064c05d0002052c06080c917c21f5a064c0910116023c17684cf105d030602e80c1103e052c5f0881681833acc41040b58796368202ec8090196023404783ec805b136471c4001805a02d400087db011602440478c91018201746568ccd19fd01760488001011602d402e8cbf02b6033a02ec0b50116024400080c10fb6370c0a1402d818202d4000808b012203c43ed8ead028500060ad80c1000202d402e80f101de1084016405d818202d402e80c91afe022c0478dc30196323a064c0b51afe03040648fcd2091032604580b5011e32540ad814c80bb056c0608001016a017434c841d0059017606080010c5a1a0402e8d5d01923f9c42583168193056c05a808d01163dc202ec15b018218b405a808d011603246ef8f710f123ecc31f80db016a02240e281fd006a01740b040c982b6030400080b50d02131c0ac803102ba34d4016c15f019200b4410415f811632c44208597107d05760ad80c1016a02340458c6d18de1afc631839718c1056e00085a2829b324c35f8c8e819f1afc65e40c1816a030404482d71fca196c6bf40c181123d7c16b8d7f038e493a000c0b51b92000405a80c103920224048808b011e12fc20a8c91065213ec00682d501e631c411a40c1897e1f6a000c0b5011a022c04780cf0002317c6ef8c6317c209fa016c403140d00060008c7101be18fc0e6802d016a02240ad858b098a053406082d5068e08d2060c303018207f20a6c58b098a18fc34081fd029a14cc11082d51f663b84132830282b702d40e4863f0f5202440458589028732b4065c81d08062022000c0b5039218fc048808b011e000433c8589192218c416983b304cd000604480b5019600040a681fc819718fc0e681c90222032c01a822105aa3ecc8d283b30185032e31f81cd02220724019814302b9000631f81cd039200b405a81df01121c3c0fe819d0002406496b80c104d20e0415284c502f5000600080cb01120234048808b02be03cc2618c550b1631ec5c78593031a05fc3308796818340641bc827a805b02d4044851f224a07e40e481cd0182162c26284c302b64474016415b818207e40e680dd1356147c2c584c50c7e1a040ad838102220b5418180c304cb1a5c69b402d8c7e03cc0fe815b005a04448d240c18c7e07e40e6851f0f3e03442838fb303fa056c15240b5811a023c05a80c1019209cc41040c1818239a413240b5818202d4135427f88062012135ce690a2646a2067c08d011e200c1f780110fd9030613586b91cd203040e481cd015202bc08886310c6e0b544168532819b02340478e0681830b8413f80c1019302340478eb3103e381c40640c18182032406580cd011a208442880cf140d09fe734826b0d7202bc0e5827582220af2139ce07140d082605480af016a10340e381cb05ae1244031820902221e52135c68122990906008824084bb186c41142598c36216204ec09d109a0024120c48b1ce104de09b8888847b3f9431f82d706910276420809d1d6620fa04ec23d013a1f34120814b17c220c2120c01104821fd204ec09d00221fd204ec08d011609643f18d0f107607bc04e91e284b3024404584cf10620234047811d07de204a120cc1f1025027622f80910116023c177885b013a11e4418423d8022122c6e54235885e4b5c299422f86b60f9a00cc0191ea1089604b809901c6039466f4161816a0a72016c15b029200b40b082219fb60c12104c0330c7e175c16a8208841b02642aa42098c663d6431b4161806a41d40b042019cb639ec2148dd483e72b9435e41e387aa24e20f0cecb12c5074e1c482748387147c807406d87b601b20dac8891f7a22a2029c86100a6242c09c88f880db01b40da8011133506d60da806d0c362a5a0dac06d036a3c5c0e181d3104a2502036c1e100da192442a41e18d9601b432486b50d1238fc365843a83bb137428641c3836a1faa036c06d03863c5c0da87eb13b5074e3658ef4838701b40dfc011133106d60df86cb0d6a04c433a806d036a150453641b58d961ad433b813106fa01b40df8999027206d446f41bf8d9606fc35a867702620df433a85410d96261c30d8a6f14d636c41ff8bc521b6254a0dfc6cb0d6a19dc098837d037e43a44cd41bf827206d40ddd0e911c106d63658f1707ba49c47e441b3802205120d8c1391ae10676008828c808f1a7c1e5861b008d066e00883e0832f0f2c008807e831f10ac7d5833104ae36b417f418b8b2e1b1a0c4c05d0946058413990c682fb101485d842d067203d20bdc50701a100ee941803a825b04b40c5415f8c7e057a0b8c6450af505ae2eb835c813f04a404f412382460baa0a5c2090981051676589a08047194c011413f84760a62089c055133d04462e781c281ef17c41c940f586a2392484582331e12)) (q (ReplayFast.packedGroup 6 0x2dc08a85110902041c0e081c980962ae42558b46822b1aec08a868e838305642558ab7242a2aaa0bfcae1242a00120accb33242a2b5208ad2770d7619b431840b7809600fc2ff86050bde2b145a68b6516f62ce403280ff061a41ec90a872d1f422b643b0810724ee49748258b7516d2132422384ed096205640a6857916f207fc807405f837a1a140e6897a807f1a0c8d34039830a012c0d581a5155a2b8c5708ae703822b72010c2b9054600fc5aa8abb00ca012c5a180ff0d061a1434380030616017c19a8de916ae132426a81b900422d6401c82e109d2054c4888b0f0446089c64c403f957600fc05b8b5f00962d0c34086850546000c08a81bd09562d6c395856d0ae62d642db818509da2d74587820702fd0456341866d0cd61a0480e40b781222aec5ab8097894e06f2048c6830d0211d2025c1f3057e06f40e484ab00961aec048868f24ba1cac05b85950d0e0d1404b84f7249e19c417989231d9200c4342801f02d201d434081170ba2107408a40b780961aec048868f1d92026c3418687004202da0e4c04b0d760244347925d057e2d52048cd4100970afc5ab81bd094e0afc03a804b012e2264006922f099202440a981b996aa137c56841178d024742048c1850121012e15a82e104420b040258ec90e5639ac63b801f0bde02dc5558ab5157e2b0c71c84c905520a3c55b8ac920f6404439640b7809639ac08b8ec9003e00c408686810d0a1aec15f82a91a824c1c34780b70372061445d91ce8373077c2d78b0f021a19ac3388681046e212421381b910de2eec76583b122ce060c57c4117807e00f4590404b8582043404b81bd0d061adc3408685057e2264191800d1bba13ec768922f087a16bc6bd8e29081e085c2b981ad0bf6061445e804b15ae2aac2538ad480971a0c342922f0bf622f45dc81ff037a19b493b8f311102077c11c804b15822c8c589925915f9012e1188ab5157e2abc55884450096045c0e44231894e2c8468e8b1084430884170809b058208c418e80970d761a3c917878084630c7404b86830d6e1a0434286bb021a0afc1a68899001a13ec768922f0c5a35ec21e84e50ae638a420881ad0c1e22f2110c22105ce0afc59f4221857e2c7204bc6bb012e19b404c8636842b3b2c4714091812208820f9c2bf05822aea048cabb161e1adc34286bb0d0e057c0c9821503e6047c0484221961e1adc35d8abb02be064c1db81f282bf2bdc55d818d161d04563fd8b5281d3004407440af8d22170c03c8e490fd610146d3842d21760454328864f030e057a054c0a9015e1a841b092b91b1a3f940e58738800317cc00041fb812e026470d41ed86ce24fa0e6c551039902c666880b105c6325a0a8c37f19c103d60c28293226d03060f480a583f607a407a815114da029446f83cd151e03040de40a581ea0f2c0a88a6d002226642a78a8f021e02940de415181ea088454d83cd151e07b45108151125a08b478981bf882619620a8c2210ad203d41e68a8f02a206fc423837a82a307b451085d9037e28242018f13125a054491e422181ea00442ec884707961e3403f420b9c92422c279840506a210ac21682331e120404103816081eb07b451089db080a00444cc842b085a040407a41bf837e257c10591211529082e30d81e883db07a40f681fb8c362a520f6c011133207b4890895e83db1dfc0f4cecb1539020623b8080839b155c003417d8cda1a0c7a54001800205f207ac00101e907260008fd8838b000417d419d800238020cbc00114a5063e00090be82ff00042e9417b80024a02038c00100e105ae0008fec82c300045e0415f80022e820aec0011035056e000908082b300046a7414d80023e0a0a5c0011ecd050e0008f34827b00047b0411da12206b4471411b88f63b1a069c40904ce13ec0698fea819f258c7628a9e819b04c47dc40cba4a22a72064c59713ad03062a58bd4816b159403640b199a21c141738e02813b1adc21f8fd28123444c0b2408f8d0a1a042b9408d8326081c0f380f91f461b9c39282310b5e1b8c376813d16d50056008801481170dbc2ef40898806063a02ec3ff23c9016627181f903fa048414940019d96000201dc63d09720d7a016c03b0f0d000604e8001005a1f54426808b011e00443f682ef04b900060168059000200443e8400180b200b4000805d03da1f7a02ec059005a1f8402c8001005a023404580890f1e08a402e408980b200b442683cd0fa618642f9884480bb04d40f4405980b22134045808f1bee0bbc12c4059802237dc3f94001813a00043dd802d0f5e37dc3e5402d805a210490f884c805b00b4000808d012201642c187c280b307b4016809d011a02442c1881e805b027440e805903da0004048808b005a047426787bc80b318fc4268681013a016408d882080b318fc426800100b2047401d8e711056215c3e2808d0122022c26881ef08be11bc0988e09000d016631f884d000203343db8a070d9241dc3f4808d0116343c40381ef02623a6a016c001013a023404787b71c0e1eea000c84d013a090400080c9018200b43ff8619108a17cc429402d9d662102000c0c900ba1a0434c8361005a0164044800108b6032a000c02d00ba02d41fa80b105b6030400080910c460f2c73e8dd70852397205ac08d012202d4044868100ba0d8434c845b00b2032401680cb8c5e) (ReplayFast.packedGroup 6 0x2420e4d0750736428c8fe83212275067618a819c838308a409a81f0837f224c01a41b98b2e160486a41af9d163a1c2be8d9c803321ac66b886c8027006489d8012835b288c0c48619035743a406041899d962892009c01303110696009929c832f004c8a9418f802614c20c6c01307ad05fe009914c82fb004c380417b802610ca0bbc0131f5105ae0098cfa82c3004c67a415f802605da0aec0130b89056e009923a82b3004c12841438026458a09fc013199504f60098eda822f004c127411580263f0a07fc0131dd903f600986bc8197004c33f40b7a2661882057c99d026a24ba052cea9043a159c8bd409d8026456a048d0e70c3202948748a88811f100c244408d88d606f203ec6470c92032a02fc46d037901460808142809702bc1054043837e10b201ec0131d99009e2eb802f05ba0d9c0f682ab1f0d004e021805f0026012c5a1803d16be06f402886830d021a1401384f716aa0aec1578b1d000631dc3958ef70a9a17bc5ac84431d9649b427688c50e5a13243b084b10af2012c5a180510a921adc58785bf031e07fc2d64051802601f416180510346045a03ec07d00a1017e01e805e80fb01f42db8bd080fb1a0c340861d0bde004c15d803d00960b0c1578b1d16be2bdc5ae8b43000613cc108818f161d017e009866b0d020abc0be405180260b0c5ad403d807a010e1618012807f042c12f403d89f6004c085804b16861a0c34085110576024430e8b1d16ae0abc2f78003242a49b456881b90e6a49dc222876716b213a424c40278d0a1a0c24086bb24ba1a3a010cecb12c9004e009802100961a0c34081bd004e18742f7803d15722b1455a8043157e129456084f70bfe18145648ab724da48543968aab0ec2041c93b8511007e2b0a021cab5158a012c55c86830d0a1aec24084df0992121c1828aab00be181c284850b0dde497c7d080f324da0cac55b403d8d061a0401080270c3a17bc0de803d09ee045434186810042009c30e85ef007a13dc80281bd004e1a0c34080210c3a17bc01e85ff0c0a010c255866d0d7607240ac92770c61010e27b804b169a2dec59c813f242a1cb456c8761020e49dc92e851116ea2da401fc4c916fd00f60de804b0d061a140e080510399009e34186810c3a010c01f85930026009c010804b0bde01f463f82c5163a2c3c5a183cf16be49fc195803d01fa081c18780bd0c9a057c0b5407d80960ab405b807d16362c345a88b2d15ea13cc937813c80fb019407f807d16122cac58c8af1040e13cc038815b031a3e3203ec07d09e613ac59e8b77242a49dc56d407d81fe01f45858aef0422058203ec0ff040e058459e8af3061e04f2021c03f0026009c010804b09f6399451c84fb1cca1aec1978c5d0bde012c34086850d0e0244300856d008601f40d28f911c52118408381d715c605fc56f407d89f639942f7832f009619c40478185250e107421183e3216e0fd40ff862d00fa02345918b13166a2dbc275818e811b03fc277808d15e20584579408d89de057459b89c3160101f60258b4915ea2c0c4e18b4a80870f24047403f8026009c0108043007e004c010804b0d061a0406e80f1064e0cac28a85b70c3a2ca45a78b3b168217bc94840438042012c3408685070a49fc16283c9073a15dc2db8b4f162e2cec3be8afe807f012c3418681007e010c5948b4f162e187415685ef167649b47ab86e124963e8c0c68aed0ef22bfa021c6810d0a087c2db9297084500fe0258c7f16ba00e610f8422804f2acc5e885b7158e009c10386830d0218742f78021156a012c55c8ab7242a063c55584eb24ee2b0a009c0430026008455a8abd00962ae401f85ef156608140138ab7242a063c55584e7020e49dc28a8ac30b6e13ac5634027855a2aea009c027008600fc2f7802100fa02345e885af0b6e004c0d6808e8027012c35b843f0cd619c415683b91fa6061401c809d01fe492c37086e71eae1c949368b3b16162cc41098012813b012c5a28b0d165a06bc57a408d8262012c3358671011a18141e783b900720272046c04b037a023c0c281ab147202342538b56811b012c0bd8b49011a2d9a0bdc04b02f62d145868b5115ea13c418d813c82f7019492586e1011a2d845888b6d09e205ea046c6830d0a1a1c240903909be4a340ef924b0dc61bb401e903f15a6090c566407d8d02010c3428573037a009c01e8043007e00840258185034a0f3c51c807d16ae129c5b08b4716da2c44102819680fb1a0c33686850d76120426a8630804f010c01f802100961a0c342868716362c7c18681bd004e2c8c2538b21090240e426a84df164a2b3c27481f315e201f456f808d030a09841028b08811b3f74594808d161107ce0258b1b061a1a0c343820f14be09846218ade804f012c58d80ff0c0a0f3c58c80b715e2009c0c68b08816f1a0434281a50ae5010e05b803f0bde008402586830d0a06f40e08043158a07365a68b71094e2da424084df15b22d6c90a82ad1671010e0de802100961a0c342805115722af4560830d00d6129455f848109aa137c2648ac3155613a402180fb05d224441028ab280a306f402586830d021a1435d84ab09522d9c5a4848109be13241828ad705d2054c0c2805083832ad459184a9164d02de01084f7037a02dc55a8115964e12ac8028b20816f00fc34181bd0c0a17fc27b85ef0d0a))) (q (q (ReplayFast.packedGroup 6 0x994202826a8197032c2df40e3806a0b7498786370a0241a2070c2e30289035e00b80cf819e06b2065d2f9182102ee2e48db50bda11f401a90f101520b742e640b5807630da057c01703c1024e00b82510022098453780af03d2024c09e8a1b066e02d4169825b046609641b08341002e408412840b585aa02be00b825114de1a4432480af027a437450d40938b9e01cc0038597012612bc31886470d821b1c632869307fe06dc83f8258812701cc0038597012502be00380730b2e426a04cc2c9206101ce0e7807280f7005c039807b01be07dc4498ce501320fe40bd907505020b240578149028215c46f68e9c815f1ce401d40998cf600ea049c2cd0afd01ee87681f880e701cc04c80d701c2038c0728d39016a04f4812407381fa01cc09e81ed00f6024c12581be8127024c03d81ed002e024417d85b905f207e40fb8893020602ec8d880352296047c0a08177064a0852049c6790cf6466417d407381260bdc05a82fb0a0e01ca049c07b03da224c8d890f1006a0ff410e8c71050901ee12682f305f5005e03d809d0126071c0e580af043e0bbc31f8d3922920e3400b40af80f6027404986a123a602bc152904d053102be31f8d390412182a049c1f903ee04c4049807b013a3634117834f06e20a6203dc0af00f61432057c2ab18a20b4c065863f05ae363411283fb00fa19ec1ad836107fe08f414c818b015d032e93081b7019606dc1ff81b8819743342578582802f005c8e040b5839e0c02057c28d0096090a03dc1cf250901ae07780df01ca1bda026c24106e100de74680971d2900a617283d2801b186c05a861907b6004401486cd0b5e01ac0ef9075009a428c1cd8f2302c203a40e491fd00f63d6c1768481202a072c5d2808309ce003407380371a16374c6008d59251e3a34727911104064c340ce4037802201b40b390192222007401b8c2b0006027c5f7800f17ba2e2c1738774813f025c6ea88491ab501b65cf80971a1901ae03680b50c320f6c00880290d9a109c0b2809f1a1616dc63b8d131dea339c68684ef040e01ac04b8b9f1f5e0b0415d82af000a340c679822b0005027e05a903909020f6c014801102ca01b421385af0b6e40dc6b684dd1a26339c5cf8005090e03e4103919101d203d491b40298052027c36680af07b618640528011111a1a4421e87b91c7d02fe0088298815f004404f802903ae4a1c198865d05a102962b5806c805300a409881fd014a041c04e813d09c202ec00f801b003a040c0088e5703ee027c7d382cb08ba0ffc10b812d015e428c08e90910686186421281cf0c361aa418280cb0b8202fc4758db111d102fe17285da815f395c1ed8572814b0294366815120ea03a2052c1310d9a05440fb80a5042a466c04e81fd015e040c0ba809f0ae502be366816a814b16dc036409f816a029475482150262027a052c131014a02d410a809f813e02bc18d40a5a38a02940e140af816a07f479d906f03ee467c08e409f82620f6418e83c3015e027c8cf8f7d221a060439781cd0f26151407680db01de48bc017819504da057c26e82df19bd02be05a813107b2085400880bf015e151433e86cd0cea069433c80b503fa0aac60d84e1020e144427d82ad0c26063e87481e8817f0f0c1ec82bf0572063c05a80bf0d3a185c16986cd026202d410a83170a6e00440bf8f8b03fa078c8938298817f1b3405a821502620c5c0088321017e179c09e40bfa06e085409886cd2446400c1b58491087e0fc47c580bf03fa078a190c0b50a6e0e3c065431d8d9a04c41ec80b5042a16dc18b431b802202ba18bc5470b7e40dc92081748447417c1114315a29618ac28a431384261502187c21303e106f625481bc80ef01dc0de430d895606f2184c55303790c1e2a581bc860b15e429443038af23ca2048c58d01210c062c7809085f7164404842f9897e024217bc4c3012107460e8809085eb162404842f3898a0242178c5a10121073e0e78090849b1494048424b8a4e0242006c0ef001902a6125824c8127024c05440639b8e018a177cb8906f50bb604e8ce485d718fc112400d81ca0032126c2950499044e0898be685cb17641e84157a506055a171d0df03d1022604482348517417c14542db9baa1acc6f7424186a60d4412041f3a0b60d5a063c027013202cc26d803503e6048406341ef87fe0d841fe842b036e08dc16781ee84173bf40f440f78c2e0b4a03cc4050d2601e4105835101ee1b0a16ac61703d10b4e7658a9880fb3b2c03e40af9d9602ba0f1cecb03c5033e76580ce823b3b2c08e40a19d960282168cecb082d0b3e7658872859b3b2c89e42c99d96433a15bcecb14e10aae7658a9e854b3b2c4ef429d9d96282a14ccecb13390a3e76589f4851b3b2c514428b9d96271a141cecb130909fe7658a5a84f73b2c50c42739d962472135cecb12e909a6765897084cb3b2c4b742619d96264212ececb1371096676589d484a33b2c4ad424f9d96252a121cecb13c1090676589ac84733b2c50142379d96245a11acecb122508c67658904844f3b2c49742239d96243a110ce211e1d087e1fa8eb6843b366404842138a3e0242107c361019505760658fe5057a465c15e82d702b907ee2e781fb01ba03b41698624822b04540c642059c1202420ffc3611ede4304491913b0d9d07ce8df8ff883e3162c04841cd9736) (ReplayFast.packedGroup 6 0x16c607830d1d55016e0cc80971825015e7538c0d037a3a8a026d123029d011613c80970089008e2cb88da804308040cc9104803f1864004401b8012341c0568cdb0031005e90f8008802b0024364922f0195002600f8009003600540f481ad0556366c14e40158c2e005400b80bf0012023c0d64017802a035c14e40158012005400d801700220a6411389a50539005e00481ac802b0b4c004801503c2005c008912104d5005e00882d3002e4484118401785a6005c10a8021018a0aaa010c40300120ffc07282692186038200bc229023207040a2401583c2038c004c009013a007a005cd13076e423a004c015001600249308de705490026004829c801701b4005801700460084036861700ad008e005806d002e0054005821321a2117c004801104fe134c14c809b009a43ac447402180da03dc010827f011a134c2f0809b04ae2302010c06d0016005e0118016801301b400480210b9e0b5c7f28fc102bd0086004806d0b9e0af48f0864705d6002c0398357002a451c00586c10d860b241ff821305e6305485e90f08013005403680110012008407b4009802201e4169829903c2096c2f0800908be04c402d400985a62094004405b8016151c1028549059216ca010c00b132a090c010825b214e20942ee845f0262198c2a282050cfa0b24110405780220b4c00a81e100ae0a2c141405780220b4c00a81e100ae088c118405785a602347ca401f802201b430b82d3053244840f040158a1a01b430b8c5b002a002c0368c5b05360f0c00f92cf0d3643f401181fb04de05c4131401f85a6078400891210531005e10982f901a20be4187400b817e015c00b800b056e089c09d8daf003d002e0f0805b04ae096c16982b7002e002c22f806280b70adc00b8dab044d015e14e801706a60adc6928226802f016c00b829d00b60fcc02d8057013a143202dc05b00f3185c036c18f0555016e048808880af0aac02b805b049e02fc03682371436402c83c8dab08be1e84169405b817e0db40368057059e3ef400d828e80af01b405f805b00f2006c02b407980b601ec03680bf01420b4c03e8dab011618f403c40a18c7601f6036805b017e01ec6d583551d7e0b1c03e90dc8113447c169405b817e095c02d808901230b4c12d81e0811301b405f825700b60db4005845f01ce028202dc0bf00da006c31f8089017e01ec09d8d7108be002c02d407b812202fc036891f00360944062807a812308e40088a1b00da247c4d2826080db004403680af053a0a64047806d015e0aac127828f002209ac7d582571f7a04c431f81f7036e0fbc16382ff00fa2152036c06d035901ee07382d280db3b141554063a016089a02dc05f05a5015e7d5807b06e501167498d9f0afa3a3a01ac50d09923e6408680f1069a0b840a9402d80da342a013c2f10121007e8ff801b802e007c1b08d8d0036182c013812100b600b2013c01b1ebe182c158801b1ebe182c159811d0036182c00f83611b1a005c09382710059006e00f82d70d4218fc00b809b0036009c78d80350166029c0f992cd066207ba01ac017003e009c00d83611b1a0b5c860863f044a00b40978127022a030c8ec811d054e0a84248402d86c2363416b90c11f7e18fc112873904ea030c0228114804f0d846c682d7218218fc11281210212015401a8739004e030c34d815c803718fc112801f00ae00c41b08d8d025e006c016863f044a063430e405785ae005c02b8027077607aa02bc01706c20b5c350839f0c7e057439c80a7057e4b3200fd14700c6007c8a58017005a0b5c31f822505a602d424892cd04ae015c1dd90f1083e082a05ac063003e18ac1ff82d7020a19ec3ee909880c7007c00b80b505ae182c7af91491246086c15982b10246047200fc0170a760b5c1fb836706d2472c866850107f618fc11280bb00c6074400f80b30419007e05c801f20d1018e16b83f706d2472c866850107f618fc031923f1dc20be496640bb85ae0fdc1b483fb019a433205ac2d70c7e089405d867b06d218dc06383fb0a7602d4066c0db014e48fc17990f0818f0b5c05d867b0c7e18dc8a5853b016b18fc05a81f281770b5c31f8451182a248c06e9149065e4b347af8635016b12f40634079923e11bc139402d817e0db414c8157005a19dc03c40999cf2025c73d4093a18e14fa040c02f06ce091c1228923247d01ce06b863b00e501ee11a813b047101e62e4815d1fc6051a039c079027a01cc040809300f606dc04c407981ae033c0398081012641d403c825d002209ac88b8215028202d413d80871c0a033426940b58b9202ec30b84bd016901e603980810126033c28d80e9069601e40d940e981ae02bc073c61705c5038e0c490210555033e00b833f019d020606b80e704ae020483a85c90bda11fc6c8807301d207dc0a480e281d3035c0738257010241d42e485ed08fe364403981cb01c5039e00880e7027a01ec0db80730592199c14c40e781ce306c06b90750d9e11e43d183c50a1617b482180e901ea035c83a83c508f217b460d813f03fe147412283be81eb08540cd8191027e0c92074c0d718361b3c33e8d1b2491039e05780e702620dcc135814520423afc1ff8f7b01c9039e03980d720ea46b407381f70396172407140e7803611fc13b92d70bd9035e06b833f054a0b4c057905f017d0026004829881cb)) (q (ReplayFast.packedGroup 6 0x7488680bf24523e9c0048ef7224648bc0cb80b9004e123c81c804480130004004801c8017127c250803101de060a004c1a32435000603c8009003e000406080e900162a5c4ec8649080a43940ab82671d05002e03080c08003002c00880008017007c00e80bb008e007405d80090016183481b8205050200846ed80c901d210140ab8dd08043007405d800b0c1a002481b8205050241bc0108c4f198e35840f381fd00f50086004801d0176002c306801f0266061c157803f009e03040ab80208017007400f8c77002202ec8488c350012448c872815704ce308401582870d7e002a004c01f18ee008c02c8009003a02e408e8011047e4952011c01d023a02e4008800900b2014c01d8041000601b4004801d017204742d780231ab50106837801101aa0a8415380b105fa217a011d06f00ea39ec65081230082008c6ea818703ce080c43380870ab501b644685f51c9203a202cc03b0022007405c811d001205946848cc7028212846868ce70406016483782bb05820abc0028cf31a06000c07d8e650476071468a40598022007405c811d0012059402c403b8022007408e80b9001200ec0b28cc7009e016684888890fd6226a027d06f000a0aec16082af19e6340c09580028077014c202813f014604dc0734009803a02e401d80790902004408e8059001100ee00e801f007601e405c80490182013c02f90e914dd013e0748a970be62762024c01d023a4a3c023c1bb018100ee00e811d20de02e40088163003a0474901402b81322ffa00ec04900760224015810f003e143462d8011008e448c6108c7714de055400e82950a2a000c27d807308164232024c0890056043c8918c21003e01e409086b900920c1c74e8a9700be3a240a8859703e219e4069863080930224015810f152100ee00f80c080570224015815701d227748918c21080a39fc6e88e810b622a42015c01f0182042403c8011005627745378a971336417c5fd8961007a2962015c9dd0022023c08480c70cea00aa019c0e7005743142a040239d0a03646014021a3ba000a00ec10b001b00cc010800d0d7218ec31e8093002a018a006c00d05ba0074015802f0e72007c06e80c28043043400680df005e01e46c38021024602a407b80430242043c16286b90a1a034404080ff048e0bd40364021801a00cc00e844e801b003400e8033005645e407b8043052a04941d8400d806601e4006802101260054286402181b601e4006803b005e060c008801f0a1600841d1831302ea008c053402180f20034017804900f20544010404981b6037c2d580ab061e0c0c0fc403b81663792012c12f19ae04d2010c0db01ba035c06f8033003e415c078400d805e361c010800d01a21432010c0df0066007c82b810701b6037406b8057002200bc00e81d502d201f409d400d807603dc00680e300f2361c01980f5093e02b402b8025005e00841e3402582124be2006c03b01ee19dc0848025001a0fe40e380ca801b042400685be804b00ec07b8677021203b416c8025015e16fa01dc10900f200bc00e8011018e02cc0b3803b001201240fe4021803e01e40688109024200cc24f803b1b0e19dc3398105007a03cc076814304ce16fc2c9800d04320bc48f9804f015a015c15d82af04aa094c73c84af00421d3407340f38cee007c03c80d10212142c019849f007600ac079810305b20ff4065c0cb039d040e0828079021204846c380e3015a015c1608e79004203a2068c0790076361c068816a81e302b402b40d18a2a448c00f86b9022a040c0368f0b081203440ae81170152212a068c249048a18ca01dc4f709f203bc06f80f1006600ac00e8d8700761434084811f024240cc0688057090a02b201dc01d0c7a044401d415d8a2a3e6413e412d825a017c09a40398a4214fa006c00d0071006e006801a82af003418a40a3801a028a01ac00d00690026738800882a7003414f4047808e00220a8c3bd001102a600680a8829f00341d041498f1a00220a3c00d1139043e0878008828b00340d04143801a21ba0a0c00d0c5502b600680ac827f003448a413d801a3f2a09dc00d120d04d60068944825f003449e412d801a2492093c00d1a7104960068ccc824700348a541219a0e002208fcef9001104762b58008822b1abc00441098d920022082c6ab0011040e353800881ef1a6400440f58d2e0022074c00d0359039e0068a1a81cb003450b40e3801a1072070c00d1455035e006841a81a3003421140cf801a22ca066c6b30011031e35a8008818b00344a440bf8d5a002205dc569001102e62b28008816b0034092400783be001a059c3df001102be006841d0c5605ba049c21301260c4a053c8e1213a0302052c293186a002435485e3028502861db80db23990276157800280e703bc06f80f109f201ca04dc0090a921acc16d89cb012e374a048ced908a9023e044899a811b199400440078022001c000804387960022003c00d0012286c0218007130e00041e68165119e04d41148ce68087003450d822d008629ba000c00d143629bc4e48001130d022e03c8a968113007c0d5407d83ca2e1c04b8b8080c3017c66b400d80fa0034286400b80160184604407da40a0022006c009014a003203dc597125101e630d800880e73db4187406da1de1432031c16b0a19011602281ae80b71854004405780ae) (q (ReplayFast.packedGroup 6 0x14047800700be002c0d8889e801703a4025808e800300044e84009800229fa003c00100f2000c047801d21d2001c4f289d30b86017c4278e97138a00f44a04007a1d2007403c808f000e002c070905f007a0312003c001011e001c874800900f20034540809514c1003600090e90b86002c073884f01c9002e0128e48800f43a40034009811e0024184800700120c2403c8003000a01840a38db0800f01e40018005011e001c45040098002007403c800321d22a044e9905f02fe2562003c8eb0096033a000c007024e0002003c007003a018a003c00d0012002c0038001001e14fc00983c1063d004e007800d002e044c004853f0426146404680150b2602da007c009001a003c00e92f90a22137460d400f80220014004800f0002037406d80df011a3044109853f0026041c0e781f8801b008400483130a8e150400c80db01be003408d850d1822023200cc0090a8214842a38079003a00640b59232803300242a3801b002e03ac00880230012151c22f801f012201e40108005003a0c5c00c40238012001400e81d30b7d006e00485410a460c4c00d9123247d006e002800900064bc401081750a8e117c00f809100f20074286803d01d6006600c8b81170e06f45d140018006002400d80010b5e0074015401b801e038c29f867d004202b40d28056800302b400089d700222654503801d0036016c0bf8a8d20be257200dca9101d2366c060400181c6009c00080b9011a15045d7831308be0074002801f00f20c5c00a84df03ea006a000c0110172038c0988023000205b400281b4804f02e4071808d004e151c0008056804f02e473580390e25009600180250c922772012c025002219244cd40258c9e1924328802d005210140128069004e369a014c0290dbe002428c80330052192402f8031061200ba018c535027200be00280ce805b417c014c6490115009e216842b04060142012c351080a1a441c94001834e0002011cd21000100861618000803b0454000400f820a0002005c2b9000100260668000800f0ab4000400581660002001c043000300140038001000600244a88011104a2602004c00300f2001c52b4003803a00040018549010e14d2000c001001201e4003801d0292000c08e80110016003c09c801d0a9200442978996801f000c000801d001201e40a4800700220474005801f0356007408e85490a5e23aa005c02900be021c4c14007801204240b54003800200240a48011130e000c002c0170011000e00080090292039c00f801d023a000c46988d521be21e2001c00100120524003802312a600040048079003e0524005800f00ee000c0028c7724d200b2002c10900aa05ac71c40038012002c0078025000201e400f8149003a001415480b50286051400184a1004e008421b813d075d009e6798d151a1a096c2fa8a7e804b000400e811d01ee157403c801f002218a49078c7700590016005801f058a02c46418021004e0012010c001003a03dc1b0817d029204742d7801102ca02943d3809f0091002e00e811d20de0b0415d82af0162000c01080a10015008e00080090292007408e8025005e41bc1608a6f026200040a4800701ce007408e8023030e00c419b8d4d233e07d448f4031800205244a9402f801200040a48953001f002401780010292039c03c801f066e2fcc15a82a9016a05145ee84a1001e096c53f402f800205245374025800205240c98a6f0047007c000814901ce007408e80f70232463c4ab894700ba36c2004c01f0011002e00083851a0600140378cf28013009400e8009001602fc0c28c770a1a43948918c2104ce00bc01b8035004600c201ac0bd00ca01d400e80351cde1b847ce8f63013600ec6ad8e931cb60844038403b80020e1404b8f151ab100c664f8097194100be00e80bf0055009600e80bf004a00ae0ee80fc804f33cc1748d02804b000400e800921ca099c28684c902f2308463b819f001601d405f809b005a3e8c37086e30eb61bb45b58025004e3a146509277254a3a3a013c0970046327a012c4e7017a14540838ca8801732e4005840904bd002e00582bb00160a8c15a8bf30002000c1858c0b181213cc1c28bcb0202081c0a58c77001d002e000801d070a002c1608bdd1812302c05f82a909e6000c034823b06320a247d08bcb040e053407c8b8b0a1a008e27080fc8017000400e8009030a0e140058c0b1cc63a8470781a30352358c68a83110e223cf4148809c801701e4000802318120b145f9829700160ea435f8bfe8017000407b801d001202ec0c28bb3004a009c250817d198a020c03580ef06c218fc005402780023004108806709e60e14601850d088a13240b9870b1ed61d846b484b3171649dc60240258422019c2798001070a12040b98f6b1ad2137c5c540238012021400e81a3000203dc15791d917ea0ebc10781530a29008600080f723b22fd41d7820f02b5002e00080f7029e0562004c001001217640088c5b00fd002603c80010022210c03f4001803a0004010801f0016002408e80bb033e3e9c03c80232246439402681292072363406b802b025a0092011c031000200740108027023a0024011802e80630074010811d016a3e62013c01f00020074010811d004e00be8918182804f0074010811d005e076a011c01100f20764162402180021cbc018818101de) (ReplayFast.packedGroup 1 0x2201e400f8005000e0024074808f0006012c0004005800600140478007001623a488b89e28017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30848 : (runProg 6 (evenMask 217) (s30848,get4 s30848 0) p30848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30848 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4364,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z5545,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R Z6840 u28 28),Z1554,Z1554⟩,⟨(R u116 Z2646 116),Z7506,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z166 u20 20),Z4778,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z910,(R Z5776 u120 120),Z910,Z910⟩,⟨(R Z1759 u100 100),Z6950,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4947,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z6242,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z7112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390⟩,⟨⟨(R Z544 u107 107),(R (R Z5364 u43 43) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1339 u94 94),Z6715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7295 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4443,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z754 u80 80),(R (R Z5620 u43 43) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1603 u127 127),Z6870,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u117 Z2748 117),Z7561,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z269,(R Z4810 u120 120),Z269,Z269⟩,⟨(R u84 Z999 84),Z5826,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6994 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7767 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z6370,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z7162,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470⟩,⟨⟨Z580,(R Z5415 u120 120),Z580,Z580⟩,⟨Z1375,Z6740,Z1375,Z1375⟩,⟨Z2431,(R Z7356 u28 28),Z2431,Z2431⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4595 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6897,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2815 126),Z7608,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4844 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6002,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u117 Z1909 117),Z7031,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z467,(R Z5219 u120 120),Z467,Z467⟩,⟨(R u84 Z1209 84),Z6482,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2185 u110 110),Z7211,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3525⟩,⟨⟨Z623,(R (R Z5455 u43 43) u107 107),Z623,Z623⟩,⟨Z1424,(R Z6764 u80 80),Z1424,Z1424⟩,⟨Z2507,(R Z7416 u80 80),Z2507,Z2507⟩,(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨⟨Z87,Z4736,Z87,Z87⟩,⟨(R Z887 u20 20),(R Z5740 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1713,(R Z6922 u28 28),Z1713,Z1713⟩,⟨(R u57 Z2941 57),(R Z7694 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4873 u43 43) u107 107) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z6118,Z1076,Z1076⟩,⟨(R u104 Z1966 104),Z7062,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3351⟩,⟨⟨Z487,(R (R (R Z5282 u43 43) u107 107) u120 120),Z487,Z487⟩,⟨(R u121 Z1274 121),Z6570,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u43 43),(R Z7254 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3645⟩,⟨⟨Z653,Z5492,Z653,Z653⟩,⟨Z1443,Z6800,Z1443,Z1443⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7455 u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4387 u43 43) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R (R Z5554 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),(R Z6845 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2652,(R Z7525 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z194,(R (R Z4790 u43 43) u107 107),Z194,Z194⟩,⟨(R Z938 u20 20),(R (R (R Z5793 u43 43) u107 107) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,Z6964,Z1763,Z1763⟩,⟨Z3018,(R Z7744 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4953,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z6294 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2058 104),(R Z7128 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3422⟩,⟨⟨Z548,Z5375,Z548,Z548⟩,⟨Z1355,Z6720,Z1355,Z1355⟩,⟨Z2339,(R Z7299 u80 80),Z2339,Z2339⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4478 u43 43) u100 100) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z770,Z5636,Z770,Z770⟩,⟨Z1614,Z6884,Z1614,Z1614⟩,⟨(R u117 Z2757 117),Z7582,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z287,(R (R Z4817 u43 43) u107 107),Z287,Z287⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5860 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1827,(R Z7000 u28 28),Z1827,Z1827⟩,⟨(R u116 Z3105 116),Z7776,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5022 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z6390,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z7182,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3491⟩,⟨⟨Z587,Z5425,Z587,Z587⟩,⟨Z1384,Z6745,Z1384,Z1384⟩,⟨(R Z2451 u127 127),Z7366,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4610 u43 43) u107 107) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6903,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2830 63),Z7627,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4850 u43 43) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1024,Z6026,Z1024,Z1024⟩,⟨Z1924,Z7045,Z1924,Z1924⟩,(R u126 Z3302 126)⟩,⟨⟨Z473,(R Z5244 u120 120),Z473,Z473⟩,⟨Z1222,Z6506,Z1222,Z1222⟩,⟨Z2242,Z7227,Z2242,Z2242⟩,Z3548⟩,⟨⟨Z629,(R (R Z5464 u43 43) u107 107),Z629,Z629⟩,⟨(R u84 Z1428 84),(R Z6782 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7436 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4742 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R (R Z5754 u43 43) u107 107),Z895,Z895⟩,⟨Z1723,Z6926,Z1723,Z1723⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7705,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z328 71),Z4889,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z6138,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z7073 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨Z491,Z5305,Z491,Z491⟩,⟨(R u121 Z1280 121),Z6614,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2284,Z7265,Z2284,Z2284⟩,Z3661⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5501,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6812,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2599 116),(R Z7464 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z6850,Z1582,Z1582⟩,⟨Z2659,Z7531,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4797,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R (R Z5799 u43 43) u107 107) u120 120),Z943,Z943⟩,⟨Z1771,Z6976,Z1771,Z1771⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7750 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4966,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z6318 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z7133 u28 28),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,Z3428⟩,⟨⟨Z555,Z5380,Z555,Z555⟩,⟨Z1361,Z6727,Z1361,Z1361⟩,⟨(R (R Z2346 u110 110) u125 125),Z7314,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,(R Z5650 u120 120),Z780,Z780⟩,⟨Z1637,Z6888,Z1637,Z1637⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7591 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z291,Z4833,Z291,Z291⟩,⟨(R u84 Z1007 84),Z5966,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z7006,Z1893,Z1893⟩,⟨Z3116,Z7784,Z3116,Z3116⟩⟩,⟨⟨Z440,Z5045,Z440,Z440⟩,⟨Z1182,Z6414,Z1182,Z1182⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7195 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3503⟩,⟨⟨(R Z595 u80 80),Z5433,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1389,Z6753,Z1389,Z1389⟩,⟨Z2461,Z7379,Z2461,Z2461⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4623,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5705 u100 100) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6909,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2843 63),(R Z7646 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4862,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u53 53),(R Z6062 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7054,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨Z479,(R (R Z5259 u43 43) u107 107),Z479,Z479⟩,⟨(R u57 Z1239 57),Z6530,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z7241,Z2256,Z2256⟩,Z3610⟩,⟨⟨Z641,Z5468,Z641,Z641⟩,⟨Z1432,(R Z6786 u80 80),Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4749,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z5759 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,(R Z6934 u80 80),Z1734,Z1734⟩,⟨(R u121 Z2953 121),Z7714,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4901 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6178,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z7078 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨(R Z515 u43 43),Z5338,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6638,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2291 u107 107),Z7274,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3725⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5515,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z6823,Z1484,Z1484⟩,⟨Z2626,(R Z7471 u80 80),Z2626,Z2626⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4429,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z5606,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z6860,Z1591,Z1591⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7542,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5805 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1791 u43 43),Z6983,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z3048 121),(R Z7756 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4992 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z6350,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7141,Z2083,Z2083⟩,Z3446⟩,⟨⟨Z564,(R (R Z5385 u43 43) u107 107),Z564,Z564⟩,⟨Z1370,Z6734,Z1370,Z1370⟩,⟨(R u63 Z2409 63),Z7347,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4577 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R (R (R Z5663 u43 43) u100 100) u107 107),Z811,Z811⟩,⟨(R (R Z1653 u80 80) u94 94),Z6892,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7599,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z295,(R Z4839 u100 100),Z295,Z295⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5986,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u117 Z1900 117),Z7016,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z3201 126),Z7799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,Z5206,Z456,Z456⟩,⟨Z1202,Z6434,Z1202,Z1202⟩,⟨Z2166,Z7204,Z2166,Z2166⟩,Z3519⟩,⟨⟨Z609,Z5441,Z609,Z609⟩,⟨Z1393,Z6757,Z1393,Z1393⟩,⟨Z2486,(R Z7405 u80 80),Z2486,Z2486⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4683 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,(R (R (R Z5722 u43 43) u107 107) u120 120),Z869,Z869⟩,⟨(R u65 Z1703 65),(R Z6917 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7689 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4868 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,Z6086,Z1060,Z1060⟩,⟨(R u104 Z1954 104),(R Z7058 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3322⟩,⟨⟨Z483,(R Z5274 u120 120),Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z6546 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2260,(R Z7249 u28 28),Z2260,Z2260⟩,Z3635⟩,⟨⟨Z649,(R (R Z5475 u43 43) u107 107),Z649,Z649⟩,⟨(R u84 Z1437 84),Z6794,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2560,(R (R Z7449 u28 28) u80 80),Z2560,Z2560⟩,Z4213⟩⟩,⟨⟨⟨Z159,Z4774,Z159,Z159⟩,⟨(R u84 Z906 84),Z5769,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R Z6939 u80 80),Z1755,Z1755⟩,⟨(R u121 Z2961 121),(R Z7733 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4937,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,Z6198,Z1118,Z1118⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7097 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3384⟩,⟨⟨Z525,(R (R (R Z5354 u43 43) u100 100) u107 107),Z525,Z525⟩,⟨Z1328,Z6690,Z1328,Z1328⟩,⟨Z2295,Z7282,Z2295,Z2295⟩,Z3756⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5532,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6833,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2640 116),(R Z7483 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5549,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1557 63),(R Z6841 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2647 116),(R Z7512 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4782,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z915,Z5777,Z915,Z915⟩,⟨(R Z1760 u100 100),Z6952,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4949 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z6250,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),(R Z7118 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412⟩,⟨⟨(R Z545 u107 107),Z5367,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1340 u94 94),(R Z6716 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7296 u80 80),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4447,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z759,(R (R (R Z5622 u43 43) u107 107) u120 120),Z759,Z759⟩,⟨(R Z1604 u127 127),Z6871,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u117 Z2749 117),(R Z7568 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,Z4811,Z270,Z270⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5830,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1817 u107 107),(R Z6995 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7769,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),Z5016,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z6374,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z7167,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨Z581,(R Z5419 u100 100),Z581,Z581⟩,⟨Z1377,Z6741,Z1377,Z1377⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7358 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4600 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,Z6898,Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z7614,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4846 u100 100) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6006,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u117 Z1911 117),Z7037,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z469,Z5220,Z469,Z469⟩,⟨(R u84 Z1213 84),(R Z6494 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,(R Z7217 u28 28),Z2186,Z2186⟩,Z3545⟩,⟨⟨Z625,Z5459,Z625,Z625⟩,⟨(R u84 Z1425 84),(R Z6769 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2509 57),(R Z7417 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4091⟩⟩,⟨⟨⟨Z88,Z4738,Z88,Z88⟩,⟨(R u84 Z891 84),Z5741,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,Z6923,Z1714,Z1714⟩,⟨(R u57 Z2945 57),(R Z7696 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4874 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,Z6126,Z1077,Z1077⟩,⟨Z1969,Z7064,Z1969,Z1969⟩,Z3352⟩,⟨⟨Z488,(R (R Z5283 u43 43) u107 107),Z488,Z488⟩,⟨(R u121 Z1276 121),Z6578,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u43 43),(R Z7256 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3647⟩,⟨⟨Z654,Z5494,Z654,Z654⟩,⟨Z1447,Z6802,Z1447,Z1447⟩,⟨(R u116 Z2589 116),(R Z7457 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4388 u43 43) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R (R Z5557 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R Z6847 u28 28),Z1574,Z1574⟩,⟨Z2655,(R Z7527 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5794 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1764 u100 100),Z6965,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7745 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4956,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1135 7),(R Z6298 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),(R Z7129 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3424⟩,⟨⟨Z550,Z5376,Z550,Z550⟩,⟨Z1358,(R Z6721 u28 28),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7300 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4527,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z772,(R Z5640 u120 120),Z772,Z772⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6885,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u117 Z2758 117),(R Z7588 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z288,Z4827,Z288,Z288⟩,⟨(R u84 Z1004 84),Z5954,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1833,Z7001,Z1833,Z1833⟩,⟨(R u116 Z3106 116),Z7778,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5023 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z6398,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R (R Z7192 u28 28) u80 80),Z2136,Z2136⟩,Z3498⟩,⟨⟨Z588,Z5426,Z588,Z588⟩,⟨Z1385,(R Z6749 u80 80),Z1385,Z1385⟩,⟨(R (R Z2452 u107 107) u127 127),Z7370,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4614 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6905,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2831,(R Z7633 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z308 7),Z4853,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,Z6030,Z1044,Z1044⟩,⟨Z1931,Z7046,Z1931,Z1931⟩,(R u126 Z3303 126)⟩,⟨⟨Z476,Z5245,Z476,Z476⟩,⟨(R u84 Z1225 84),Z6510,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2253,Z7232,Z2253,Z2253⟩,Z3550⟩,⟨⟨Z631,Z5465,Z631,Z631⟩,⟨(R u84 Z1429 84),(R (R Z6783 u28 28) u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R Z7437 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4745,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R (R Z5755 u43 43) u107 107),Z897,Z897⟩,⟨Z1724,Z6928,Z1724,Z1724⟩,⟨(R u121 Z2949 121),Z7706,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4891 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6142,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z7074 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨Z492,(R Z5310 u120 120),Z492,Z492⟩,⟨Z1282,Z6618,Z1282,Z1282⟩,⟨Z2287,Z7268,Z2287,Z2287⟩,Z3663⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5506 u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6814,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2602 116),(R Z7465 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),(R Z5596 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z6852,Z1584,Z1584⟩,⟨Z2665,Z7533,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4799,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5800 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1777,Z6979,Z1777,Z1777⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7751 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4977,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z6322 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z7134 u28 28),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z3441⟩,⟨⟨Z557,(R (R Z5382 u43 43) u107 107),Z557,Z557⟩,⟨(R (R Z1363 u28 28) u155 155),Z6731,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2401,(R Z7322 u28 28),Z2401,Z2401⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z782,(R (R (R Z5654 u43 43) u100 100) u107 107),Z782,Z782⟩,⟨Z1639,Z6889,Z1639,Z1639⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7593 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z292,(R Z4835 u120 120),Z292,Z292⟩,⟨(R u84 Z1008 84),(R Z5970 u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1894 u53 53),Z7009,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z3117 116),Z7786,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z446,Z5049,Z446,Z446⟩,⟨Z1184,Z6418,Z1184,Z1184⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7196 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨(R Z597 u80 80),(R (R Z5434 u43 43) u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1390,(R Z6754 u28 28),Z1390,Z1390⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7385,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4639 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z6910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2863 117),(R Z7648 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4863,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1053 117),Z6066,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z7055,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨Z480,(R (R Z5268 u43 43) u107 107),Z480,Z480⟩,⟨(R u57 Z1242 57),(R Z6534 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z7242,Z2257,Z2257⟩,Z3611⟩,⟨⟨Z644,(R Z5470 u120 120),Z644,Z644⟩,⟨Z1433,(R Z6787 u80 80),Z1433,Z1433⟩,⟨(R u121 Z2548 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4768,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),Z5762,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,(R (R Z6936 u28 28) u80 80),Z1743,Z1743⟩,⟨(R u121 Z2955 121),Z7715,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4921,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z6182,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z7085 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R Z518 u43 43),(R Z5340 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6642,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2292 u100 100) u107 107),Z7275,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3727⟩,⟨⟨Z683,Z5516,Z683,Z683⟩,⟨Z1485,(R Z6829 u28 28),Z1485,Z1485⟩,⟨Z2629,(R Z7475 u80 80),Z2629,Z2629⟩,(R Z4303 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4434 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R Z5608 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,Z6863,Z1600,Z1600⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7546,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z247,(R (R Z4804 u43 43) u107 107),Z247,Z247⟩,⟨(R u84 Z952 84),(R (R (R Z5808 u43 43) u107 107) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6986,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z3059 121),(R Z7758 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5000 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z6358,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z7149,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447⟩,⟨⟨Z574,(R (R (R Z5387 u43 43) u107 107) u120 120),Z574,Z574⟩,⟨Z1372,Z6735,Z1372,Z1372⟩,⟨(R u63 Z2415 63),(R Z7353 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4003 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5666 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u94 94),Z6893,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7601,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z296,(R (R (R Z4840 u43 43) u100 100) u107 107),Z296,Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1902,Z7018,Z1902,Z1902⟩,⟨(R u126 Z3204 126),Z7812,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z5208,Z459,Z459⟩,⟨(R Z1203 u20 20),Z6438,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,Z7207,Z2171,Z2171⟩,Z3521⟩,⟨⟨Z615,(R (R (R Z5445 u43 43) u100 100) u107 107),Z615,Z615⟩,⟨Z1421,Z6758,Z1421,Z1421⟩,⟨(R u104 Z2488 104),(R Z7407 u80 80),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4687,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R (R Z5723 u43 43) u107 107),Z882,Z882⟩,⟨(R u65 Z1704 65),Z6918,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7690 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4869 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1064 117),Z6098,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z7059,Z1957,Z1957⟩,Z3323⟩,⟨⟨Z484,Z5275,Z484,Z484⟩,⟨(R u121 Z1268 121),(R Z6554 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,(R Z7250 u28 28),Z2261,Z2261⟩,Z3641⟩,⟨⟨Z650,(R (R Z5476 u43 43) u107 107),Z650,Z650⟩,⟨(R u84 Z1438 84),Z6795,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7450 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4218 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4775 u43 43) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,(R Z5771 u120 120),Z907,Z907⟩,⟨Z1756,(R Z6940 u80 80),Z1756,Z1756⟩,⟨(R u121 Z2962 121),(R Z7734 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4939,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,Z6202,Z1121,Z1121⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7101,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3385⟩,⟨⟨Z540,(R Z5356 u100 100),Z540,Z540⟩,⟨(R Z1336 u94 94),Z6698,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2308,Z7287,Z2308,Z2308⟩,Z3823⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5540,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6835,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2642 116),(R Z7491 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4379,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R (R Z5551 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),(R Z6842 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2649 116),Z7513,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u84 Z184 84),Z4784,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z932,Z5781,Z932,Z932⟩,⟨(R Z1761 u100 100),Z6953,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4950,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z6266,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z7120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3413⟩,⟨⟨Z546,Z5371,Z546,Z546⟩,⟨Z1341,Z6717,Z1341,Z1341⟩,⟨Z2334,(R (R Z7297 u28 28) u80 80),Z2334,Z2334⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z761,(R (R Z5623 u43 43) u107 107),Z761,Z761⟩,⟨(R Z1605 u127 127),Z6873,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u117 Z2752 117),Z7572,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z271,Z4813,Z271,Z271⟩,⟨(R u84 Z1001 84),(R Z5835 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,(R Z6997 u28 28),Z1820,Z1820⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7770,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5018 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z6378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z7173 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z582,Z5421,Z582,Z582⟩,⟨Z1378,Z6742,Z1378,Z1378⟩,⟨(R Z2449 u107 107),(R Z7359 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4603 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z7615,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4847 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z6014,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1914 117),(R Z7038 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z470,Z5222,Z470,Z470⟩,⟨(R u84 Z1219 84),Z6498,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u110 110),Z7219,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3546⟩,⟨⟨Z626,(R Z5461 u120 120),Z626,Z626⟩,⟨Z1426,Z6773,Z1426,Z1426⟩,⟨(R u57 Z2515 57),(R Z7427 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5745,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1718,Z6924,Z1718,Z1718⟩,⟨(R u57 Z2946 57),Z7699,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4881,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R Z6130 u28 28),Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R Z7070 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3353⟩,⟨⟨Z489,Z5296,Z489,Z489⟩,⟨(R u121 Z1277 121),Z6586,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z7259,Z2280,Z2280⟩,Z3649⟩,⟨⟨Z657,(R Z5496 u120 120),Z657,Z657⟩,⟨Z1461,(R Z6808 u28 28),Z1461,Z1461⟩,⟨(R u116 Z2590 116),(R Z7461 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4391,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5575,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z6848,Z1580,Z1580⟩,⟨Z2656,(R Z7528 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4794,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5796 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1766,(R Z6972 u28 28),Z1766,Z1766⟩,⟨(R u57 Z3020 57),(R Z7747 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4957 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1137 7),(R Z6306 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),(R Z7130 u28 28),(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,Z3425⟩,⟨⟨Z551,Z5377,Z551,Z551⟩,⟨Z1359,Z6724,Z1359,Z1359⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7301 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z774,Z5641,Z774,Z774⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6886 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u117 Z2761 117),(R Z7589 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z289,Z4828,Z289,Z289⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5958,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z7003,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u116 Z3114 116),Z7779,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5024 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z6406,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z7193 u80 80),Z2151,Z2151⟩,Z3500⟩,⟨⟨(R Z593 u80 80),Z5429,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1386,Z6750,Z1386,Z1386⟩,⟨(R (R Z2453 u107 107) u127 127),Z7371,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4615 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5681 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6906,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2833 63),Z7637,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4857,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1046 u53 53),(R Z6042 u80 80),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7047,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3306 126)⟩,⟨⟨Z477,(R (R (R Z5249 u43 43) u100 100) u107 107),Z477,Z477⟩,⟨(R Z1232 u120 120),Z6518,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2254,(R Z7238 u28 28),Z2254,Z2254⟩,Z3608⟩,⟨⟨Z632,Z5466,Z632,Z632⟩,⟨Z1430,(R Z6784 u80 80),Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R Z7438 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R (R Z5756 u43 43) u107 107),Z899,Z899⟩,⟨Z1726,Z6929,Z1726,Z1726⟩,⟨(R u121 Z2951 121),Z7708,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4892,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6158,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z7075 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨Z493,Z5317,Z493,Z493⟩,⟨Z1288,Z6626,Z1288,Z1288⟩,⟨(R (R Z2289 u100 100) u107 107),Z7269,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3665⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5509 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6818,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2611,(R Z7468 u80 80),Z2611,Z2611⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z5598,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z6857,Z1585,Z1585⟩,⟨(R u116 Z2694 116),Z7535,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4800,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5802 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1787 u43 43),Z6981,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z3033 57),(R Z7753 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4981,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z6326 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z7136 u28 28),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,Z3443⟩,⟨⟨Z559,(R (R Z5383 u43 43) u107 107),Z559,Z559⟩,⟨(R (R Z1364 u28 28) u155 155),Z6732,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2403,Z7326,Z2403,Z2403⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4554 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z783,(R Z5658 u100 100),Z783,Z783⟩,⟨Z1641,Z6890,Z1641,Z1641⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7594 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z293,Z4836,Z293,Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5974,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1895 u53 53),Z7010,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3120,Z7791,Z3120,Z3120⟩⟩,⟨⟨Z452,(R Z5054 u120 120),Z452,Z452⟩,⟨Z1196,Z6422,Z1196,Z1196⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7198 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R Z598 u80 80),Z5437,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1391,Z6755,Z1391,Z1391⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7392,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5715,Z859,Z859⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2864 117),Z7654,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4865 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),Z6070,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1951 104),Z7056,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3319⟩,⟨⟨Z481,Z5270,Z481,Z481⟩,⟨(R u57 Z1245 57),(R Z6538 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,Z7244,Z2258,Z2258⟩,Z3613⟩,⟨⟨Z646,Z5471,Z646,Z646⟩,⟨(R u84 Z1434 84),(R Z6789 u80 80),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7446 u28 28) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4203⟩⟩,⟨⟨⟨Z141,Z4769,Z141,Z141⟩,⟨(R u84 Z904 84),Z5766,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,(R Z6937 u80 80),Z1744,Z1744⟩,⟨(R u121 Z2956 121),Z7727,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨Z1108,Z6190,Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7087,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3380⟩,⟨⟨(R Z519 u43 43),Z5350,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1317,Z6658,Z1317,Z1317⟩,⟨(R (R Z2293 u100 100) u107 107),Z7279,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3729⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5519,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1487,Z6831,Z1487,Z1487⟩,⟨Z2632,(R Z7476 u80 80),Z2632,Z2632⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4435 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z5610,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u127 127),Z6865,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7548,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨Z267,Z4807,Z267,Z267⟩,⟨Z969,(R (R Z5809 u43 43) u107 107),Z969,Z969⟩,⟨(R Z1814 u100 100),(R Z6992 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7763 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z5010,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1158 71),(R Z6362 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z7154,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3449⟩,⟨⟨Z575,(R (R Z5388 u43 43) u107 107),Z575,Z575⟩,⟨Z1373,Z6737,Z1373,Z1373⟩,⟨(R Z2423 u43 43),(R Z7354 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z5667 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6894,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7605,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z297,(R Z4841 u100 100),Z297,Z297⟩,⟨(R u84 Z1013 84),Z5994,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1903 117),Z7024,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7841,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z461,Z5209,Z461,Z461⟩,⟨(R Z1205 u20 20),Z6446,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z7208,Z2177,Z2177⟩,Z3522⟩,⟨⟨Z620,(R Z5452 u100 100),Z620,Z620⟩,⟨(R u84 Z1422 84),Z6760,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2497 104),(R (R Z7413 u28 28) u80 80),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,Z5730,Z884,Z884⟩,⟨Z1706,Z6919,Z1706,Z1706⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7691 u28 28),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4870 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),Z6102,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1962 104),Z7060,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3325⟩,⟨⟨Z485,(R (R Z5278 u43 43) u107 107),Z485,Z485⟩,⟨(R u121 Z1270 121),(R Z6558 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R Z7251 u28 28),Z2262,Z2262⟩,Z3642⟩,⟨⟨Z651,(R (R (R Z5478 u43 43) u107 107) u120 120),Z651,Z651⟩,⟨Z1439,(R Z6796 u28 28),Z1439,Z1439⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7452 u28 28) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨⟨Z163,Z4776,Z163,Z163⟩,⟨Z908,Z5772,Z908,Z908⟩,⟨Z1757,(R Z6942 u80 80),Z1757,Z1757⟩,⟨(R u121 Z2963 121),(R Z7735 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4940 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z6206,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R Z7108 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386⟩,⟨⟨(R Z541 u107 107),(R Z5361 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1337 u94 94),Z6713,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2310,(R Z7293 u80 80),Z2310,Z2310⟩,Z3854⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5542 u43 43) u107 107),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6836,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2644 116),Z7495,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4336 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4383,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R (R Z5552 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1562 63),(R Z6844 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2651,Z7516,Z2651,Z2651⟩⟩,⟨⟨(R Z189 u100 100),(R Z4787 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,(R Z5786 u120 120),Z935,Z935⟩,⟨(R Z1762 u100 100),(R Z6961 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4952,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1129,Z6270,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z7122,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3415⟩,⟨⟨Z547,(R (R Z5373 u43 43) u107 107),Z547,Z547⟩,⟨Z1353,Z6719,Z1353,Z1353⟩,⟨Z2336,(R Z7298 u80 80),Z2336,Z2336⟩,(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4473 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z764,Z5630,Z764,Z764⟩,⟨Z1606,Z6878,Z1606,Z1606⟩,⟨(R u117 Z2755 117),(R Z7578 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z285,(R Z4814 u100 100),Z285,Z285⟩,⟨(R u84 Z1002 84),Z5855,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,(R Z6998 u28 28),Z1822,Z1822⟩,⟨(R u116 Z3102 116),Z7772,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u65 Z424 65),Z5019,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z6386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z7178 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z586,(R (R Z5422 u43 43) u107 107),Z586,Z586⟩,⟨Z1379,Z6744,Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),Z7364,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4604 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6901,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z7620,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4849,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z6018,Z1023,Z1023⟩,⟨Z1919,(R Z7043 u28 28),Z1919,Z1919⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z472,Z5225,Z472,Z472⟩,⟨(R u84 Z1220 84),Z6502,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u110 110),Z7221,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3547⟩,⟨⟨Z628,Z5462,Z628,Z628⟩,⟨Z1427,(R Z6780 u80 80),Z1427,Z1427⟩,⟨(R u57 Z2521 57),(R Z7428 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4741,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5753 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1720,Z6925,Z1720,Z1720⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4886 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z6134,Z1082,Z1082⟩,⟨Z1977,(R (R Z7072 u28 28) u80 80),Z1977,Z1977⟩,Z3355⟩,⟨⟨Z490,Z5301,Z490,Z490⟩,⟨(R u121 Z1279 121),Z6602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2281,Z7261,Z2281,Z2281⟩,Z3651⟩,⟨⟨Z663,Z5497,Z663,Z663⟩,⟨Z1464,Z6810,Z1464,Z1464⟩,⟨(R u116 Z2598 116),(R Z7462 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4392,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R Z5584 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z6849,Z1581,Z1581⟩,⟨Z2657,(R Z7530 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4796 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5797 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,Z6973,Z1768,Z1768⟩,⟨(R u57 Z3022 57),(R Z7748 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4964,Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z7131 u28 28),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3427⟩,⟨⟨Z553,(R Z5379 u120 120),Z553,Z553⟩,⟨Z1360,Z6725,Z1360,Z1360⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7303 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4543 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,Z5645,Z779,Z779⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6887,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u117 Z2764 117),(R Z7590 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z290,Z4832,Z290,Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5962,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,⟨(R u116 Z3115 116),Z7783,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5027 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z6410 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7194 u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨(R Z594 u80 80),(R Z5431 u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1388,Z6751,Z1388,Z1388⟩,⟨Z2454,Z7377,Z2454,Z2454⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4616 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5696 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z6907 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2842 63),(R Z7644 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4859 u43 43) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1047 u53 53),Z6046,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7049,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z478,(R Z5256 u100 100),Z478,Z478⟩,⟨Z1235,Z6522,Z1235,Z1235⟩,⟨Z2255,Z7240,Z2255,Z2255⟩,Z3609⟩,⟨⟨Z635,Z5467,Z635,Z635⟩,⟨(R u84 Z1431 84),(R Z6785 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7440 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4748 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R Z5758 u43 43) u107 107) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z6931,Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z7712,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4896,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6174 u80 80),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z7076 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨Z514,Z5325,Z514,Z514⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6630,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7272,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3670⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5512 u43 43) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6819 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2613,(R Z7470 u80 80),Z2613,Z2613⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z5605 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z6859,Z1590,Z1590⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7540,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4801 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5804 u43 43) u107 107) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z6982 u28 28),Z1788,Z1788⟩,⟨(R u121 Z3046 121),(R Z7755 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4989,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z6338 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z7139,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,Z3445⟩,⟨⟨Z561,(R (R Z5384 u43 43) u107 107),Z561,Z561⟩,⟨Z1368,(R Z6733 u80 80),Z1368,Z1368⟩,⟨(R u63 Z2404 63),Z7337,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3995⟩⟩,⟨⟨⟨Z35,Z4568,Z35,Z35⟩,⟨Z784,(R Z5661 u100 100),Z784,Z784⟩,⟨Z1650,(R Z6891 u28 28),Z1650,Z1650⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z294,(R Z4838 u100 100),Z294,Z294⟩,⟨(R u84 Z1010 84),Z5978,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1897 u53 53),Z7012,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z3200 126),Z7797,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,Z5198,Z453,Z453⟩,⟨Z1197,Z6426,Z1197,Z1197⟩,⟨Z2164,Z7203,Z2164,Z2164⟩,Z3517⟩,⟨⟨Z599,Z5438,Z599,Z599⟩,⟨Z1392,Z6756,Z1392,Z1392⟩,⟨(R u104 Z2485 104),(R Z7404 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5719 u43 43) u107 107),Z864,Z864⟩,⟨(R u65 Z1701 65),Z6913,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7675,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),Z6074,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1953 104),Z7057,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3321⟩,⟨⟨Z482,Z5272,Z482,Z482⟩,⟨(R u57 Z1248 57),(R Z6542 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z7248 u28 28),Z2259,Z2259⟩,Z3633⟩,⟨⟨Z647,(R (R Z5474 u43 43) u107 107),Z647,Z647⟩,⟨(R u84 Z1435 84),(R Z6790 u80 80),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7447 u28 28) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4211⟩⟩,⟨⟨⟨Z156,Z4770,Z156,Z156⟩,⟨(R u84 Z905 84),Z5768,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z6938 u80 80),Z1746,Z1746⟩,⟨(R u121 Z2957 121),Z7729,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z6194 u28 28),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7089,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3382⟩,⟨⟨Z522,(R Z5353 u100 100),Z522,Z522⟩,⟨Z1322,Z6670,Z1322,Z1322⟩,⟨(R Z2294 u100 100),Z7280,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3752⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5523 u43 43) u100 100) u107 107),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6832,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2633,(R Z7478 u80 80),Z2633,Z2633⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z5615,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u127 127),Z6866,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u117 Z2746 117),Z7554,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z268,Z4808,Z268,Z268⟩,⟨(R u84 Z998 84),(R (R (R Z5814 u43 43) u107 107) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6993 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3071,(R Z7765 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5012 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z6366,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z7155,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨Z576,Z5401,Z576,Z576⟩,⟨Z1374,(R Z6738 u28 28),Z1374,Z1374⟩,⟨Z2429,(R Z7355 u28 28),Z2429,Z2429⟩,(R (R Z4014 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4591 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z5670 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6895,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7606,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z298,(R Z4843 u100 100),Z298,Z298⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5998,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u117 Z1905 117),Z7026,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u63 Z3231 63)⟩,⟨⟨Z462,(R (R Z5213 u43 43) u107 107),Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z6454 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u110 110),Z7209,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3524⟩,⟨⟨Z621,Z5454,Z621,Z621⟩,⟨Z1423,Z6761,Z1423,Z1423⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7415 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4734,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),Z5738,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z7693 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4871 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,Z6114,Z1070,Z1070⟩,⟨(R u104 Z1963 104),Z7061,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3326⟩,⟨⟨Z486,(R (R Z5280 u43 43) u107 107),Z486,Z486⟩,⟨(R u121 Z1271 121),(R Z6566 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u43 43),(R Z7253 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3644⟩,⟨⟨Z652,(R (R Z5479 u43 43) u107 107),Z652,Z652⟩,⟨(R u84 Z1440 84),Z6798,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7454 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4227⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4777,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z5774,Z909,Z909⟩,⟨Z1758,(R Z6949 u28 28),Z1758,Z1758⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7737 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z6222,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z7110,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388⟩,⟨⟨(R Z543 u107 107),Z5363,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1338,Z6714,Z1338,Z1338⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7294 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3866⟩,⟨⟨Z705,Z5544,Z705,Z705⟩,⟨Z1553,(R Z6839 u28 28),Z1553,Z1553⟩,⟨(R u116 Z2645 116),(R Z7502 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30848 ok30848)
