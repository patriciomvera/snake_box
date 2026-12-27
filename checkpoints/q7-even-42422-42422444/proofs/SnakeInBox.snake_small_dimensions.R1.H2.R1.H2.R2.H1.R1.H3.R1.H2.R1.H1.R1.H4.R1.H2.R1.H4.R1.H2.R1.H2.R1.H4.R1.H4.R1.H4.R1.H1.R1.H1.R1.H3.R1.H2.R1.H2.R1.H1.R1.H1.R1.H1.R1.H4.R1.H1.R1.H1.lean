import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30773 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144019866924613643) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8265123229802647207990) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1130494776270176282) (lf 40136939708425) (lf 40136939708425)) (node (lf 17249067257) (lf 101164465258508) (lf 17249067257) (lf 17249067257))) (node (node (lf 1138699) (lf 819740899725983772) (lf 1138699) (lf 1138699)) (node (lf 1342104577880973322) (lf 1008918479602712640) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1728595) (lf 1130517867088445482) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 855765297758978068) (lf 3211559) (lf 3211559))) (node (node (lf 1204243) (lf 100067101540406) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1117012562409111636) (lf 12282388643) (lf 12282388643)) (node (lf 193520556818512) (lf 1130531063778312272) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408215) (lf 111063023042592) (lf 3408215) (lf 3408215))) (node (node (lf 8043492070650799079562) (lf 981896881033134132) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 134699301781512) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449747505) (lf 828753600028393480) (lf 7449747505) (lf 7449747505)) (node (lf 10469212171) (lf 936856480001867844) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597573) (lf 136348502523988) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 9372062982216054931510) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 138000520839200) (lf 120410416455883) (lf 120410416455883)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 112710479126669) (lf 864776895999770652) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 8486511185782886891584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 1130534360165761072) (lf 52232641470535) (lf 52232641470535)) (node (lf 3506485) (lf 882787994900365334) (lf 3506485) (lf 3506485))) (node (node (lf 29139004465171) (lf 136350985551944) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 8486511200076538052698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1099005867797004484) (lf 666607513789169672) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457383) (lf 882806693040783396) (lf 3457383) (lf 3457383))) (node (node (lf 103914386137229) (lf 119858847760436) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 909828288926007304) (lf 2056403) (lf 2056403)) (lf 139649520484363))) (node (node (node (lf 4630585349) (lf 1867915) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 1671226) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989769924) (lf 138001058660388) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 125358017052700) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 119852807913544) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 134702925660222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375425) (lf 7674728322658879438870) (lf 3375425) (lf 3375425))) (node (node (lf 5838659603) (lf 136354744074360) (lf 5838659603) (lf 5838659603)) (node (lf 855785096552431766) (lf 136354475212896) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 127558852821158) (lf 6124994647185017716744) (lf 127558852821158) (lf 127558852821158)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 1008906378532044854) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 137998641659924) (lf 1597507) (lf 1597507)) (node (lf 7986798647) (lf 74773099495432) (lf 7986798647) (lf 7986798647)) (lf 1008906378532012043))) (node (node (node (lf 13221798021) (lf 1116987276057837596) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 1144034160575987770) (lf 15637880997) (lf 15637880997)) (node (lf 16040730831) (lf 134701315047462) (lf 16040730831) (lf 16040730831)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 9371927859933582409756) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 14362968150) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034775) (lf 138002265882694) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539273) (lf 765696605356900378) (lf 3539273) (lf 3539273))) (node (node (lf 153933775552532) (lf 1008905279020417076) (lf 153933775552532) (lf 153933775552532)) (node (lf 1414164371814629402) (lf 1130485978969063432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8523735119) (lf 7453178234893030866952) (lf 8523735119) (lf 8523735119)) (node (lf 810733698323546123) (lf 1044942878038360132) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 87046201075363972919820304) (lf 12214403126) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112163408068740) (lf 1130493676490096662) (lf 112163408068740) (lf 112163408068740)) (node (lf 2105589) (lf 666609715362562060) (lf 2105589) (lf 2105589)) (lf 105562176553024)))) (node (node (node (node (lf 286727) (lf 126453166161992) (lf 286727) (lf 286727)) (node (lf 160532187619362) (lf 9371927874227233570870) (lf 160532187619362) (lf 160532187619362)) (node (lf 57729796874309) (lf 1130507970409906202) (lf 57729796874309) (lf 57729796874309)) (node (lf 17249018049) (lf 936825693675978764) (lf 17249018049) (lf 17249018049))) (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (node (lf 94569476931722) (lf 1008911876090396736) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698602707) (lf 134702523875376) (lf 14698602707) (lf 14698602707)) (node (lf 3326247) (lf 936830091722801172) (lf 3326247) (lf 3326247))) (node (node (lf 10134659219) (lf 105564659515450) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 15435874388) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305041) (lf 1103512766159634536) (lf 15101305041) (lf 15101305041)) (node (lf 3440987) (lf 130854232637472) (lf 3440987) (lf 3440987))) (node (node (lf 1286173) (lf 981883680853753908) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1103496267042521096) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047094321) (lf 747672311242735624) (lf 7047094321) (lf 7047094321)) (node (lf 100067101294603) (lf 936856480941473860) (lf 100067101294603) (lf 100067101294603)))) (node (node (node (lf 1597575) (lf 1008923970718318603) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1008911876090232890) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300426) (lf 134703328296992) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3178761) (lf 7010438369321756573716) (lf 3178761) (lf 3178761))) (node (node (lf 112711552966797) (lf 8486367050803601473564) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1035953271506518080) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 16443179078) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424567) (lf 1044917583901622294) (lf 3424567) (lf 3424567))) (node (node (lf 5704687637) (lf 1409108) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503578662) (lf 1035953273251348570) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873428) (lf 1035953270701211700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926223028256) (lf 1130507969470382092) (lf 175926223028256) (lf 175926223028256)) (node (lf 1728691) (lf 1071957875511640072) (lf 1728691) (lf 1728691)) (lf 98965375320116))) (node (node (node (lf 2483200005) (lf 1117019160754192486) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 126450682986554) (lf 11208532105) (lf 11208532105)) (node (lf 990906280989720716) (lf 1130514568150859812) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3326223) (lf 792714901499150356) (lf 3326223) (lf 3326223))) (node (node (lf 1302667) (lf 1008892084881096732) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 14630469704) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 138001460740158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 1044917583901933590) (lf 3522881) (lf 3522881))) (node (node (lf 84023517546408279781031942) (lf 1144040760733057126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 1117019166726881382) (lf 136901614297269) (lf 136901614297269)) (node (lf 8121032807) (lf 7231799291609604079624) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 101166881488944) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1116992771199549494) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 1103478675661520916) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 206716307161192) (lf 8560226073697495678984) (lf 206716307161192) (lf 206716307161192)) (lf 1116992772475125814))) (node (node (node (lf 188423) (lf 810733699665920028) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 1867834) (lf 15637815433) (lf 15637815433)) (node (lf 6510223433) (lf 1130517866820010022) (lf 6510223433) (lf 6510223433)) (node (lf 3326235) (lf 828759098391920660) (lf 3326235) (lf 3326235))) (node (node (lf 3288473609) (lf 9371954881531346681884) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 1144034165810774106) (lf 12953460881) (lf 12953460881)) (node (lf 52232909938767) (lf 16845094982) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260747) (lf 936849887898239002) (lf 3260747) (lf 3260747))) (node (node (lf 50029859676187) (lf 864790089333997620) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559213) (lf 1103472077786349576) (lf 12953559213) (lf 12953559213)) (node (lf 140203773452495) (lf 101164196823048) (lf 140203773452495) (lf 140203773452495)) (node (lf 864776894657298443) (lf 12348801094) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 6644080675) (lf 963882482657837110) (lf 6644080675) (lf 6644080675)) (node (lf 47833655337027) (lf 134702523662358) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007229) (lf 8559955859918876213260) (lf 2007229) (lf 2007229)) (lf 963875882433953856)))) (node (node (node (node (lf 286739) (lf 117661435486294) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 1035953270835429430) (lf 12148056227) (lf 12148056227)) (node (lf 12101532530700077023300) (lf 1130517866014703642) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 1663115) (lf 112160655491100) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8043744292016778559552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 134701986136112) (lf 14698569875) (lf 14698569875)) (node (lf 3309867) (lf 8781695095570539806740) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 136350985551930) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 119861129461846) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789635) (lf 5682227753418909384712) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 1044942872669356064) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 12080283700) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 1103509461182251016) (lf 140200551833775) (lf 140200551833775)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059)) (node (lf 13691617419) (lf 114355518177350) (lf 13691617419) (lf 13691617419)))) (node (node (node (lf 1335443) (lf 14630871130) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1116998268757737530) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301387) (lf 138002265882656) (lf 121510062301387) (lf 121510062301387)) (node (lf 3326217) (lf 675621314274443284) (lf 3326217) (lf 3326217))) (node (node (lf 139271) (lf 112160655605788) (lf 139271) (lf 139271)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (node (lf 16711950551) (lf 134704134553680) (lf 16711950551) (lf 16711950551)) (node (lf 3391803) (lf 792716002487304214) (lf 3391803) (lf 3391803))) (node (node (lf 810733704834072708) (lf 1008926174841929818) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808136231) (lf 7453151213295266594824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 101166210400294) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 137998105100300) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007221) (lf 855758702299824136) (lf 2007221) (lf 2007221)) (lf 12080701492))) (node (node (node (lf 10000343173) (lf 17046790270) (lf 10000343173) (lf 10000343173)) (node (lf 15637815463) (lf 981902372551442490) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 1130534359360454692) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 81368558338068) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 1116978477548601372) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1867848) (lf 16040583343) (lf 16040583343)) (node (lf 9224362949183415074970) (lf 134703328313412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 101165404782618) (lf 3162439) (lf 3162439))) (node (node (lf 963857191810515078) (lf 819754093865517108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (node (lf 136904835916005) (lf 675614717204676616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539327) (lf 882809992917844030) (lf 3539327) (lf 3539327))) (node (node (lf 4362346527) (lf 8043645207327418089526) (lf 4362346527) (lf 4362346527)) (node (lf 14161633475) (lf 1130517865612050452) (lf 14161633475) (lf 14161633475)) (node (lf 17249018041) (lf 666609712812425228) (lf 17249018041) (lf 17249018041)) (lf 119852807700491))) (node (node (node (lf 1237127) (lf 8264952078723155656732) (lf 1237127) (lf 1237127)) (node (lf 1044931881714614408) (lf 16643981370) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085573325) (lf 1103512761730449446) (lf 123709085573325) (lf 123709085573325)) (node (lf 3490077) (lf 855785094202769428) (lf 3490077) (lf 3490077))) (node (node (lf 5436219409) (lf 9150620974244193681436) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 15436709990) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418591) (lf 138004682096710) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244369) (lf 1071941381092261914) (lf 3244369) (lf 3244369))) (node (node (lf 50031738707987) (lf 1026926280236859444) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 1130496974085505032) (lf 12684992669) (lf 12684992669)) (node (lf 131407076245678) (lf 936823494652723208) (lf 131407076245678) (lf 131407076245678)) (node (lf 85767544340487) (lf 114361558089808) (lf 85767544340487) (lf 85767544340487))) (node (node (lf 11208532131) (lf 981884780365381686) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 134700241305622) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438225983) (lf 8559964867118130970636) (lf 69826438225983) (lf 69826438225983)) (lf 1008911878976176192)))) (node (node (node (node (lf 1106053) (lf 119855827861588) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 9150620988537844842550) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 134701180551200) (lf 1663051) (lf 1663051)) (node (lf 3252619) (lf 1071957875780075532) (lf 3252619) (lf 3252619))) (node (node (lf 1206973497100812292) (lf 10469457948) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 1130517867491098672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3309873) (lf 738672804677025814) (lf 3309873) (lf 3309873))) (node (node (lf 14161240211) (lf 1116998272247857216) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1144039664040001622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1035953273856082082) (lf 7231754255613330292744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440993) (lf 114355518177312) (lf 3440993) (lf 3440993))) (node (node (lf 1279039888305586188) (lf 117659824472116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1144019871287656606) (lf 1130484879725854732) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2007267) (lf 792708307516522504) (lf 2007267) (lf 2007267)) (node (lf 123156845821963) (lf 8560226109981379395658) (lf 123156845821963) (lf 123156845821963)))) (node (node (node (lf 1089541) (lf 1144034161448697946) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 589882) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301381) (lf 138004682096672) (lf 121510062301381) (lf 121510062301381)) (node (lf 3260685) (lf 7010456383720266088468) (lf 3260685) (lf 3260685))) (node (node (lf 647199) (lf 1035913683047874588) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (node (lf 2031830) (lf 138004280049768) (lf 2031830) (lf 2031830)) (node (lf 3211583) (lf 936849887629803542) (lf 3211583) (lf 3211583))) (node (node (lf 810733704834072708) (lf 125359359361120) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 9372063002007264231514) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407277777063) (lf 8781316786604770230280) (lf 131407277777063) (lf 131407277777063)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 100060390441014) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151800) (lf 137998105296908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121147447) (lf 882780300064096264) (lf 8121147447) (lf 8121147447)) (lf 864791193073483830))) (node (node (node (lf 11074117765) (lf 94568469659676) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 125358956036154) (lf 12416589989) (lf 12416589989)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (node (lf 3424537) (lf 1044916484389994516) (lf 3424537) (lf 3424537))) (node (node (lf 1695919) (lf 1026940572277620764) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 17046683720) (lf 4362477585) (lf 4362477585)) (node (lf 14832853149) (lf 138001863393348) (lf 14832853149) (lf 14832853149)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 2214780949) (lf 864790088797077556) (lf 2214780949) (lf 2214780949)) (node (lf 1116998273120780468) (lf 1103458883646619656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136355080093924) (lf 6272586614173472079880) (lf 136355080093924) (lf 136355080093924)) (node (lf 136348502523915) (lf 107764488126532) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 53330676293661) (lf 9150449851752004452406) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868501719538221060) (lf 1130534358286712852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056411) (lf 6493920523659648335884) (lf 2056411) (lf 2056411)) (lf 136347495383047))) (node (node (node (lf 4899086345) (lf 9150395794262824747036) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 981890277923422272) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 1130507971483648042) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178789) (lf 936849887495585812) (lf 3178789) (lf 3178789))) (node (node (lf 11879456905) (lf 981883686356729908) (lf 11879456905) (lf 11879456905)) (node (lf 3691405347) (lf 14362001492) (lf 3691405347) (lf 3691405347)) (node (lf 105785658228184424395685918) (lf 1103509465611436106) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424597) (lf 96761721258016) (lf 3424597) (lf 3424597))) (node (node (lf 85232590957989897410068490) (lf 981883680853655604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 138001058430984) (lf 69823350956091) (lf 69823350956091)) (node (lf 909417) (lf 7231862342004387381256) (lf 909417) (lf 909417)) (node (lf 963856091224653852) (lf 882809985267433534) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 11476983971) (lf 1144014369366638646) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 137998776385558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140754603163886) (lf 693631313126834188) (lf 140754603163886) (lf 140754603163886)) (lf 1116998268757737479))))) (node (node (node (node (node (lf 155653) (lf 1144019867797536832) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1026940574022451254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 1130496975293464602) (lf 57729796874311) (lf 57729796874311)) (node (lf 17249067233) (lf 882782497342226444) (lf 17249067233) (lf 17249067233))) (node (node (lf 106507) (lf 7896026204447548293148) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 125358017347648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839167571) (lf 138000118562858) (lf 5839167571) (lf 5839167571)) (node (lf 3227943) (lf 8560145015501272629268) (lf 3227943) (lf 3227943))) (node (node (lf 1543675923) (lf 1035927981396901942) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1144034160575987796) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818464) (lf 1130534362313244752) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490135) (lf 114361557975072) (lf 3490135) (lf 3490135))) (node (node (lf 981871590655615114) (lf 125358017249332) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705583) (lf 137997836664840) (lf 69823216705583) (lf 69823216705583)) (node (lf 860241) (lf 7231871349203642138632) (lf 860241) (lf 860241)) (node (lf 1144000075715018763) (lf 107758448328772) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 1138823) (lf 139647037456468) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 105557948629050) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 16443179040) (lf 120410282221763) (lf 120410282221763)) (node (lf 3514795) (lf 6272568606372032331796) (lf 3514795) (lf 3514795))) (node (node (lf 112711552868493) (lf 8043645193033766928412) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 123158187999296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65427317907527) (lf 134702926594110) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522869) (lf 82468069965846) (lf 3522869) (lf 3522869))) (node (node (lf 3557007381) (lf 1671340) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 1099005867797004452) (lf 6051198663690790535176) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309929) (lf 101166076182564) (lf 3309929) (lf 3309929))) (node (node (lf 121506572181645) (lf 9150566944242804670516) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 1130496974353940492) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056371) (lf 936849886690279432) (lf 2056371) (lf 2056371)) (lf 864790088797028363))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 117653516222522) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 1130507971080994852) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244303) (lf 738671705165398036) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 1035940074951065628) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 126450682986568) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 138001460543550) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408193) (lf 882787996645490710) (lf 3408193) (lf 3408193))) (node (node (lf 3691241495) (lf 139653278957694) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 139653010145376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 130857454854310) (lf 6272568599774962565128) (lf 130857454854310) (lf 130857454854310)) (node (lf 3219847) (lf 101166478835754) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 125356539854902) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1103472078591655956) (lf 4765294659) (lf 4765294659)) (node (lf 7986667575) (lf 1044909887320539144) (lf 7986667575) (lf 7986667575)) (lf 12214919222))) (node (node (node (lf 7231862348606289805445) (lf 6715425576528734748700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637717129) (lf 15033172026) (lf 15637717129) (lf 15637717129)) (node (lf 16040714443) (lf 137999849930790) (lf 16040714443) (lf 16040714443)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 3288473613) (lf 1026943870812553244) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1144031966787518550) (lf 12953460909) (lf 12953460909)) (node (lf 53332690034767) (lf 134704133701702) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162443) (lf 8781415875692177211418) (lf 3162443) (lf 3162443))) (node (node (lf 153933775552520) (lf 12080070708) (lf 153933775552520) (lf 153933775552520)) (node (lf 1414164371814563866) (lf 1130488177992351752) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8523735087) (lf 738665108095631368) (lf 8523735087) (lf 8523735087)) (node (lf 810733704162213916) (lf 1071964475802632260) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 1335331) (lf 1116992771199664182) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 1130494776001740822) (lf 125357547602052) (lf 125357547602052)) (node (lf 2105565) (lf 7453151215494289850380) (lf 2105565) (lf 2105565)) (lf 105562444988480)))) (node (node (node (node (lf 155659) (lf 1105992) (lf 155659) (lf 155659)) (node (lf 160531180961796) (lf 1026943872557383734) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120437257) (lf 1130511268944838682) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248821441) (lf 828752500785184780) (lf 17248821441) (lf 17248821441))) (node (node (lf 1155211) (lf 9371765730346996776988) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 12885590080) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 138001058758704) (lf 14430134467) (lf 14430134467)) (node (lf 3162411) (lf 1044916484390305812) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 119858310889530) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 16643981396) (lf 169328347856916) (lf 169328347856916)) (node (lf 17248821457) (lf 1130534363923857512) (lf 17248821457) (lf 17248821457)) (node (lf 3162463) (lf 107756837699616) (lf 3162463) (lf 3162463))) (node (node (lf 18143888236565) (lf 1008905279020630068) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 1130517864806744072) (lf 140200686117047) (lf 140200686117047)) (node (lf 1657385142991847472) (lf 8781397851398063046664) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 11543199755) (lf 8560226106682844512324) (lf 11543199755) (lf 11543199755)))) (node (node (node (lf 1204363) (lf 1008926169741606923) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 125357210992698) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 138001863180320) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3211529) (lf 7231799298206673846292) (lf 3211529) (lf 3211529))) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 15302393920) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 16845832262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3506487) (lf 828753600967917590) (lf 3506487) (lf 3506487))) (node (node (lf 46732801187861) (lf 136350985551956) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 15302606938) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 61029942616135) (lf 7010429355525432049672) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506545) (lf 828759099599880230) (lf 3506545) (lf 3506545))) (node (node (lf 990895282651873420) (lf 15302295604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047604256) (lf 1103489670241091596) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1126034062429536434) (lf 7231979435594699227144) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 981883680853491723))) (node (node (node (lf 4630683653) (lf 16643981323) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 688186) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 1103496268921569316) (lf 1695823) (lf 1695823)) (node (lf 3162391) (lf 101165002129428) (lf 3162391) (lf 3162391))) (node (node (lf 1433739) (lf 125354795237404) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1144034160575987784) (lf 16040452267) (lf 16040452267)) (node (lf 1126020867820241098) (lf 1103509464806129726) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3547567) (lf 936831192174034966) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 16644407416) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1144040764491153510) (lf 12953526455) (lf 12953526455)) (node (lf 7047274569) (lf 675614715594063880) (lf 7047274569) (lf 7047274569)) (node (lf 3408255) (lf 936849889374634032) (lf 3408255) (lf 3408255))) (node (node (lf 12819095703) (lf 1144014369366425654) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 134702523645972) (lf 13624713411) (lf 13624713411)) (node (lf 25233924214) (lf 1044909887320735752) (lf 25233924214) (lf 25233924214)) (lf 105557411708939))) (node (node (node (lf 319495) (lf 918833290499489820) (lf 319495) (lf 319495)) (node (lf 15637880969) (lf 139653278580794) (lf 15637880969) (lf 15637880969)) (node (lf 53331750363153) (lf 137999850127398) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375389) (lf 7010555462912068419604) (lf 3375389) (lf 3375389))) (node (node (lf 5435957257) (lf 15302098972) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 126459139686502) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 134705744511046) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293515) (lf 8781505947684724785178) (lf 3293515) (lf 3293515))) (node (node (lf 50031738724379) (lf 864790090139303988) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 1130493675550572552) (lf 12953559197) (lf 12953559197)) (node (lf 140203773452463) (lf 882780298318970888) (lf 140203773452463) (lf 140203773452463)) (node (lf 864776899690758172) (lf 127555697705030) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 2886000675) (lf 981896881167351862) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 138001058545686) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810621) (lf 8781316788803793485836) (lf 1810621) (lf 1810621)) (lf 981890277923356683)))) (node (node (node (node (lf 548883) (lf 15302492295) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 15302311990) (lf 15369281699) (lf 15369281699)) (node (lf 12101532526851584983048) (lf 137999044821018) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3195139) (lf 882806691430170636) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 85767544586268) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 981902380672499858) (lf 138000521019440) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3178801) (lf 693636808134836246) (lf 3178801) (lf 3178801))) (node (node (lf 12013723795) (lf 1008911881190768704) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371927891819419615318) (lf 103916265447573) (lf 103916265447573)) (node (lf 15369789603) (lf 630578716770140168) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 114354578571296) (lf 3342687) (lf 3342687))) (node (node (lf 1279039888305635348) (lf 1116991671688134708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551833759) (lf 1130531058946473992) (lf 140200551833759) (lf 140200551833759)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987)) (node (lf 11543412747) (lf 1044949469739221062) (lf 11543412747) (lf 11543412747)))) (node (node (node (lf 1597587) (lf 1117012563415990362) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1144019866924613690) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 138002668584992) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178765) (lf 8559964871516177481748) (lf 3178765) (lf 3178765))) (node (node (lf 253969) (lf 85767544700956) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 9150620994035402981440) (lf 3154468903) (lf 3154468903)) (node (lf 16644833494) (lf 138002669437008) (lf 16644833494) (lf 16644833494)) (node (lf 3440955) (lf 855785094336987158) (lf 3440955) (lf 3440955))) (node (node (lf 85771907383428) (lf 125358956707930) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 9371981937213971415130) (lf 105015777091735) (lf 105015777091735)) (node (lf 108203214782563847118798918) (lf 7674512142180183867400) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375481) (lf 909828290939273254) (lf 3375481) (lf 3375481))) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 1130514566540247052) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523817079) (lf 882780298453483528) (lf 8523817079) (lf 8523817079)) (lf 12080734260))) (node (node (node (lf 11074084997) (lf 1144050653854679160) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 1008923970718318650) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 1130496976098770982) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 909808493555613716) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 1144000075715477532) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 136354743648328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126020317460381850) (lf 1103496271069052996) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211591) (lf 882790193923620890) (lf 3211591) (lf 3211591))) (node (node (lf 963870385950048390) (lf 8043600170231632674868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184565) (lf 139653412798566) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638257893) (lf 8559964864919107715080) (lf 15638257893) (lf 15638257893)) (node (lf 105562176487435) (lf 104465953243198) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 2214830097) (lf 1026926280371077174) (lf 2214830097) (lf 2214830097)) (node (lf 15235375299) (lf 137998642167828) (lf 15235375299) (lf 15235375299)) (node (lf 16712016057) (lf 6051198665889813790732) (lf 16712016057) (lf 16712016057)) (lf 119856096297018))) (node (node (node (lf 1368199) (lf 1026919681556381724) (lf 1368199) (lf 1368199)) (node (lf 1044936279761125512) (lf 17046683706) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123709085556881) (lf 1130534359494672422) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522845) (lf 882806691967041556) (lf 3522845) (lf 3522845))) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 16644669560) (lf 3557187619) (lf 3557187619)) (node (lf 105784551419033653416149022) (lf 1103496271471706186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342673) (lf 101166210138144) (lf 3342673) (lf 3342673))) (node (node (lf 85231410240267290920763402) (lf 105565196386356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 1103478674856214536) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 139654017433774) (lf 74773099184136) (lf 139654017433774) (lf 139654017433774)) (node (lf 85770967351324) (lf 1044949475108126800) (lf 85770967351324) (lf 85770967351324))) (node (node (lf 11476967587) (lf 125356540067894) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 137998776188950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1720444884563640414) (lf 6272586616372495335436) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1035933476740448320)))) (node (node (node (node (lf 1138821) (lf 119852807913483) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 9371981917422762115126) (lf 11611185285) (lf 11611185285)) (node (lf 50033081278531) (lf 137999715434528) (lf 50033081278531) (lf 50033081278531)) (node (lf 3293443) (lf 5682272796012252938260) (lf 3293443) (lf 3293443))) (node (node (lf 1206980094371930122) (lf 1116978477548388380) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103915728511117) (lf 9150566950839874437184) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531270608053633044) (lf 138000521216048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375413) (lf 747680004065984534) (lf 3375413) (lf 3375413))) (node (node (lf 7748434236364146507923) (lf 11543412808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 126458199326806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 128108474425541) (lf 630578719320277000) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 1044949469739221024) (lf 3490145) (lf 3490145))) (node (node (lf 86322065875085) (lf 8265123228703135580212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287591070) (lf 1130485979237498892) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251)) (node (lf 15302230151) (lf 8781695128555888640080) (lf 15302230151) (lf 15302230151)))) (node (node (node (lf 872488965) (lf 125359359058016) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 136347495497786) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1130494776941264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293453) (lf 7231817312605183361044) (lf 3293453) (lf 3293453))) (node (node (lf 647215) (lf 10469572636) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 9372062987713613070400) (lf 7449468967) (lf 7449468967)) (node (lf 16644833494) (lf 138004682702958) (lf 16644833494) (lf 16644833494)) (node (lf 3277119) (lf 1044936278686892054) (lf 3277119) (lf 3277119))) (node (node (lf 98966516703364) (lf 15033794656) (lf 98966516703364) (lf 98966516703364)) (node (lf 855785096552530086) (lf 1035953273654001760) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 131407143526567) (lf 5682272789415183171592) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473785) (lf 1071957877524906022) (lf 3473785) (lf 3473785))) (node (node (lf 2080595991) (lf 100061195747382) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 1103509461450686476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523800679) (lf 8560172030501967134728) (lf 8523800679) (lf 8523800679)) (lf 100064618414134))) (node (node (node (lf 13221601413) (lf 1008900885000749084) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1035947767908483130) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 1130507971215212582) (lf 7449731143) (lf 7449731143)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 7600842271574581133446) (lf 8486484144393913319452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369129474381430800) (lf 1671252) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101305037) (lf 1103509465208782916) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 828755800259641370) (lf 3342663) (lf 3342663))) (node (node (lf 1543675913) (lf 98960878813236) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 1957999) (lf 828747002958528520) (lf 1957999) (lf 1957999)) (node (lf 139647037456395) (lf 909834889216999492) (lf 139647037456395) (lf 139647037456395))) (node (node (lf 4362346513) (lf 9371810780636921724982) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311491) (lf 1130488178931875862) (lf 125907840311491) (lf 125907840311491)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595)) (lf 136347495383051))) (node (node (node (lf 9740205138888510980100) (lf 9371756723147742019612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747488291) (lf 1008911876090298432) (lf 32438747488291) (lf 32438747488291)) (node (lf 1008921229322190992) (lf 1130511270018580522) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195173) (lf 101165002637332) (lf 3195173) (lf 3195173))) (node (node (lf 14026940553) (lf 125356406571060) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 1144031961552699476) (lf 12282405043) (lf 12282405043)) (node (lf 105785658223678075989245982) (lf 1130534361910591562) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473749) (lf 104465953177632) (lf 3473749) (lf 3473749))) (node (node (lf 120407194837147) (lf 1035926877187407924) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 1103486371437723656) (lf 69823350956087) (lf 69823350956087)) (node (lf 909393) (lf 738665110377365512) (lf 909393) (lf 909393)) (node (lf 981870486713761803) (lf 7674728344649111994430) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 12013854883) (lf 8043744286519220420662) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1103509462121775126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153061709118554302) (lf 7674539165976971395084) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1116998269764829248))))) (node (node (node (node (node (lf 286725) (lf 123154362794056) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 8486484158687564480566) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1130500273828397082) (lf 44535120453641) (lf 44535120453641)) (node (lf 17249067201) (lf 76970511826956) (lf 17249067201) (lf 17249067201))) (node (node (lf 221195) (lf 8043600157037493141532) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 13691781184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 1130531061228175402) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 8781505944386189901844) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 12215222326) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 15033172052) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1585320401457250336) (lf 138004279394398) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359067) (lf 12348801056) (lf 3359067) (lf 3359067))) (node (node (lf 981870491076804746) (lf 13691682868) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251522628260181950494) (lf 1103492968507588616) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 860209) (lf 747672309632122888) (lf 860209) (lf 860209)) (node (lf 1144000076588236828) (lf 1044942872669372484) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1204359) (lf 139646433132555) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 105558753935418) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 16845832224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567))) (node (node (lf 112710479093893) (lf 8265006121918684200988) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 9150593972437638709312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 138001461477438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359031) (lf 936831191234117654) (lf 3359031) (lf 3359031))) (node (node (lf 5704491029) (lf 15302230100) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 9150593986731289870426) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099004218327990436) (lf 6124985639985762959368) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 936849888569327652) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 9371927873127721943092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047604256) (lf 1130500272888872972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859795) (lf 101164197330952) (lf 1859795) (lf 1859795)) (lf 864790093830291508))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 119852807913530) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989769868) (lf 1103489671851704356) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3260687) (lf 747678904554356756) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 13691486236) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 688200) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 1130514569895690302) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440961) (lf 936831191234428950) (lf 3440961) (lf 3440961))) (node (node (lf 5838725143) (lf 15436447846) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719541) (lf 9372063005305799114848) (lf 106115288719541) (lf 106115288719541)) (node (lf 130857387704486) (lf 6493929528659879837704) (lf 130857387704486) (lf 130857387704486)) (node (lf 3416479) (lf 936849888971980842) (lf 3416479) (lf 3416479))) (node (node (lf 6375858207) (lf 1035927976698921014) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1103473178103300116) (lf 5033730115) (lf 5033730115)) (node (lf 2039929) (lf 1071931485487415304) (lf 2039929) (lf 2039929)) (lf 12214951990))) (node (node (node (lf 1105927) (lf 810733698726395932) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 1117015860944044090) (lf 12416589961) (lf 12416589961)) (node (lf 130855844045002) (lf 1130514568285077542) (lf 130855844045002) (lf 130855844045002)) (node (lf 3277083) (lf 8560036929110215540756) (lf 3277083) (lf 3277083))) (node (node (lf 5435957261) (lf 8486511165991677591580) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1008926176989413466) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701915) (lf 138002668585030) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 882806692369694746) (lf 3195211) (lf 3195211))) (node (node (lf 153933775536136) (lf 1116991671687921716) (lf 153933775536136) (lf 153933775536136)) (node (lf 1414162721943142426) (lf 134699301470216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69826438291535) (lf 747672307484590088) (lf 69826438291535) (lf 69826438291535)) (node (lf 85765799510027) (lf 111063023042630) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 2617548835) (lf 1144014369366540342) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1130496975025029142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2105533) (lf 7674512144379207122956) (lf 2105533) (lf 2105533)) (lf 105562176651328)))) (node (node (node (node (lf 286731) (lf 136348770959432) (lf 286731) (lf 286731)) (node (lf 160532187619332) (lf 123157516910646) (lf 160532187619332) (lf 160532187619332)) (node (lf 57729259970569) (lf 137999044624410) (lf 57729259970569) (lf 57729259970569)) (node (lf 1157564758855778496) (lf 828753600296828940) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1269899) (lf 864776894657544220) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1116998268757901376) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 15302230074) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 17046683732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140752589652176) (lf 5460866824533992112136) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211615) (lf 936856480001851424) (lf 3211615) (lf 3211615))) (node (node (lf 18143888236557) (lf 125356405850164) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 134699301978120) (lf 140200686117039) (lf 140200686117039)) (node (lf 974931) (lf 828755799051681800) (lf 974931) (lf 974931)) (node (lf 105564659515403) (lf 1044942872669569092) (lf 105564659515403) (lf 105564659515403)))) (node (node (node (lf 1335435) (lf 14630838362) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 1035933474257109050) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 16442245152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227913) (lf 675621312663830548) (lf 3227913) (lf 3227913))) (node (node (lf 7526974222789667537028) (lf 9150449837458353291292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 1117018064799334464) (lf 3288719399) (lf 3288719399)) (node (lf 14430134423) (lf 134703731900490) (lf 14430134423) (lf 14430134423)) (node (lf 3522871) (lf 747680006213517334) (lf 3522871) (lf 3522871))) (node (node (lf 99516339626131) (lf 125358688272470) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 1117018066544164954) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 61029942616103) (lf 7231790284410349322248) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391859) (lf 855785095410728998) (lf 3391859) (lf 3391859))) (node (node (lf 8117414155484147122316) (lf 1117018063994028084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 1130511268005314572) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040053) (lf 855758700689211400) (lf 2040053) (lf 2040053)) (lf 1035926879402246196))) (node (node (node (lf 4630814725) (lf 16644137080) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 136347495596090) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 137999715909668) (lf 5436465227) (lf 5436465227)) (node (lf 3211543) (lf 855765297221861396) (lf 3211543) (lf 3211543))) (node (node (lf 1695883) (lf 1035913683047972892) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1144037459110920264) (lf 12819226791) (lf 12819226791)) (node (lf 1126020867820241050) (lf 1130531062570352702) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3359043) (lf 1044917583902130198) (lf 3359043) (lf 3359043))) (node (node (lf 118209782210711) (lf 17047060606) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184567) (lf 16644866168) (lf 136902151184567) (lf 136902151184567)) (node (lf 8121032777) (lf 7453160220494521352200) (lf 8121032777) (lf 8121032777)) (node (lf 3441023) (lf 8781505959779352690736) (lf 3441023) (lf 3441023))) (node (node (lf 104464276209814) (lf 864791188845625398) (lf 104464276209814) (lf 104464276209814)) (node (lf 14161584323) (lf 138001058529300) (lf 14161584323) (lf 14161584323)) (node (lf 25233924200) (lf 5534689831825006821388) (lf 25233924200) (lf 25233924200)) (lf 13690683403))) (node (node (node (lf 581639) (lf 810733700471226396) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 15435874362) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416017) (lf 1103509463195516966) (lf 5436416017) (lf 5436416017)) (node (lf 3391773) (lf 7674638249566820237332) (lf 3391773) (lf 3391773))) (node (node (lf 3288604689) (lf 1117018062383415324) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1867980) (lf 1466419) (lf 1466419)) (node (lf 69825364451407) (lf 138004279394374) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178833) (lf 1071941381092065306) (lf 3178833) (lf 3178833))) (node (node (lf 50029859659795) (lf 8043645206227906461748) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685058221) (lf 1103473177297993736) (lf 12685058221) (lf 12685058221)) (node (lf 139654017630414) (lf 74771488571400) (lf 139654017630414) (lf 139654017630414)) (node (lf 85770967253020) (lf 130854232637510) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 6644097059) (lf 13691699254) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 1130507970141470742) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153058959936684220) (lf 675616912067182604) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 981890281211904064)))) (node (node (node (node (lf 548899) (lf 1671179) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1144039661892517942) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101532530700077023240) (lf 1130531060154433562) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 3219847) (lf 101164465569804) (lf 3219847) (lf 3219847))) (node (node (lf 9887580933094851559428) (lf 981870486714007580) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 8265123235300205346880) (lf 103915460059277) (lf 103915460059277)) (node (lf 186922681647172) (lf 1130514568956166192) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211569) (lf 6272586621870053474326) (lf 3211569) (lf 3211569))) (node (node (lf 14161207443) (lf 125357211877440) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 6308806688) (lf 3375457) (lf 3375457))) (node (node (lf 1279039888305635340) (lf 1144013269855010868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 1130534357481406472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1666396739890462770) (lf 792708305905909768) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 117659288002646) (lf 127550328913990) (lf 117659288002646) (lf 117659288002646)))) (node (node (node (lf 1597603) (lf 1144034161180262490) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 5637734458) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121509793849541) (lf 16845094944) (lf 121509793849541) (lf 121509793849541)) (node (lf 3195149) (lf 693635708623208468) (lf 3195149) (lf 3195149))) (node (node (lf 647185) (lf 1008892084880998428) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 9371981922920320254016) (lf 4228243499) (lf 4228243499)) (node (lf 1835222) (lf 16845832286) (lf 1835222) (lf 1835222)) (node (lf 3506491) (lf 882806692101259286) (lf 3506491) (lf 3506491))) (node (node (lf 98966516703378) (lf 14631141466) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777123) (lf 666607517949919240) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408249) (lf 936849888703545382) (lf 3408249) (lf 3408249))) (node (node (lf 2214846487) (lf 139650057355316) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118384) (lf 1103496267310956556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121147495) (lf 7453367386077380771848) (lf 8121147495) (lf 8121147495)) (lf 1144013270727770164))) (node (node (node (lf 13221568645) (lf 810742501396086812) (lf 13221568645) (lf 13221568645)) (node (lf 15637880999) (lf 1144031961552699450) (lf 15637880999) (lf 15637880999)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 936830091722489876) (lf 3326231) (lf 3326231))) (node (node (lf 1433759) (lf 8043744272225569259548) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 15435874376) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 1130517868833275972) (lf 15101305051) (lf 15101305051)) (node (lf 3227975) (lf 84667093221402) (lf 3227975) (lf 3227975))) (node (node (lf 963870386419851398) (lf 8486322028001467220020) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622837) (lf 9372063008604333998182) (lf 16711622837) (lf 16711622837)) (node (lf 16712016103) (lf 8781325793804024987656) (lf 16712016103) (lf 16712016103)) (node (lf 126452897726475) (lf 936853188446388286) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 4362346525) (lf 8486367065097252634678) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1103509461987557396) (lf 1613893) (lf 1613893)) (node (lf 1153058410180968632) (lf 6124985642184786214924) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 126452897726522))) (node (node (node (lf 1122313) (lf 8486313007608072929308) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 1144050653250650170) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 123159329751244) (lf 1130500274902138922) (lf 123159329751244) (lf 123159329751244)) (node (lf 3178785) (lf 101165002440724) (lf 3178785) (lf 3178785))) (node (node (lf 11879456909) (lf 139648446742556) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 981902372551442516) (lf 3557187603) (lf 3557187603)) (node (lf 105785658228184424664186910) (lf 1130517869235929162) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3375445) (lf 91264163037216) (lf 3375445) (lf 3375445))) (node (node (lf 85232590831888008332066826) (lf 9150449850652492824628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 1144045712428351662) (lf 1044909887320227848) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85767544340491) (lf 1071971072872398928) (lf 85767544340491) (lf 85767544340491))) (node (node (lf 12013838499) (lf 1035927976699134006) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1130514567211335702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1720444884563640382) (lf 828747003226963980) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 126452897726548) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 136351656640566) (lf 15369347237) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 137999849668640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3318163) (lf 675621310113693716) (lf 3318163) (lf 3318163))) (node (node (lf 1206980094170578948) (lf 1144000075715264540) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 9371927879724791709760) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681532436) (lf 1103509463866605616) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391797) (lf 792716001010778134) (lf 3391797) (lf 3391797))) (node (node (lf 1220629) (lf 126455380754504) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 136353804124246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 828753601907441700) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1026940573888233524) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371810785588483047582) (lf 1130488178260787212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219)) (lf 1409159))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 139646433034298) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301325) (lf 1130500274499485732) (lf 121510062301325) (lf 121510062301325)) (node (lf 3326221) (lf 693635711173345300) (lf 3326221) (lf 3326221))) (node (node (lf 81605370723245044590002182) (lf 1116978477548503068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 126457528238152) (lf 7449600047) (lf 7449600047)) (node (lf 2031840) (lf 1103489673596534846) (lf 2031840) (lf 2031840)) (node (lf 3309887) (lf 1071957876451164182) (lf 3309887) (lf 3309887))) (node (node (lf 1237015) (lf 126459139424358) (lf 1237015) (lf 1237015)) (node (lf 855785096552530070) (lf 15302656096) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 130857454854370) (lf 675614713043927048) (lf 130857454854370) (lf 130857454854370)) (node (lf 3506553) (lf 8781505954281794551846) (lf 3506553) (lf 3506553))) (node (node (lf 4228112411) (lf 963870381587251254) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 1130534357749841932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523800663) (lf 909801896486158344) (lf 8523800663) (lf 8523800663)) (lf 100064618512438))) (node (node (node (lf 11074183301) (lf 125355869569052) (lf 11074183301) (lf 11074183301)) (node (lf 15637815461) (lf 14630469690) (lf 15637815461) (lf 15637815461)) (node (lf 7449862223) (lf 1103489671985922086) (lf 7449862223) (lf 7449862223)) (node (lf 3522841) (lf 7674584206371291693076) (lf 3522841) (lf 3522841))) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 981902380201885782) (lf 11879702701) (lf 11879702701)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (node (lf 3408201) (lf 7453250302382673575962) (lf 3408201) (lf 3408201))) (node (node (lf 2214780937) (lf 98961684119604) (lf 2214780937) (lf 2214780937)) (node (lf 32439015923739) (lf 1103463281693196296) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523735143) (lf 7231817306008113594376) (lf 8523735143) (lf 8523735143)) (node (lf 94568469200907) (lf 936856486981271620) (lf 94568469200907) (lf 94568469200907))) (node (node (lf 6509830161) (lf 981884780365283382) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 137998775877654) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056413) (lf 7010429357724455305228) (lf 2056413) (lf 2056413)) (lf 136348770959418))) (node (node (node (lf 9731907717) (lf 819740897981153308) (lf 9731907717) (lf 9731907717)) (node (lf 10994520702000933650442) (lf 12885491776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329751184) (lf 138000118366250) (lf 123159329751184) (lf 123159329751184)) (node (lf 3227941) (lf 1044936278552674324) (lf 3227941) (lf 3227941))) (node (node (lf 14027202705) (lf 1035926881885274164) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1008926169741606996) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 138002668699728) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 107764488110112) (lf 3490133) (lf 3490133))) (node (node (lf 120407060603027) (lf 12080185396) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 1130507969201946632) (lf 69823350956079) (lf 69823350956079)) (node (lf 909361) (lf 7674584199774221926408) (lf 909361) (lf 909361)) (node (lf 1008892084880637963) (lf 936853181466984510) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 15235080355) (lf 117659958689846) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1130534358420930582) (lf 44535120453701) (lf 44535120453701)) (node (lf 140754603163838) (lf 8559982881516640485388) (lf 140754603163838) (lf 140754603163838)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 548869) (lf 15301926984) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 119858981978166) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729259986953) (lf 138001058578458) (lf 57729259986953) (lf 57729259986953)) (node (lf 17249018081) (lf 909804095509102604) (lf 17249018081) (lf 17249018081))) (node (node (lf 352267) (lf 8264961085922410414108) (lf 352267) (lf 352267)) (node (lf 95669055742090) (lf 981890277923520576) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 882786895523250196) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 1116992774689718326) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1867860) (lf 1482805) (lf 1482805)) (node (lf 193520556703776) (lf 138004682096734) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391835) (lf 127555697704992) (lf 3391835) (lf 3391835))) (node (node (lf 981871590588432522) (lf 963869282075836468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 1130514566271811592) (lf 106115691372719) (lf 106115691372719)) (node (lf 663601) (lf 7674593206973476683784) (lf 663601) (lf 663601)) (node (lf 98967589650443) (lf 8560199085085080240196) (lf 98967589650443) (lf 98967589650443)))) (node (node (node (lf 1335431) (lf 981902375571374166) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 981890277923356730) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 138001460477984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 112711552835717) (lf 1026926278626246684) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580074636) (lf 9371954901322555981888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248672326) (lf 134703329247300) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408183) (lf 82469680578582) (lf 3408183) (lf 3408183))) (node (node (lf 3556941829) (lf 126455380754516) (lf 3556941829) (lf 3556941829)) (node (lf 11437260579116744491030) (lf 9371954915616207143002) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1099005867796758692) (lf 6493920521460625080328) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309935) (lf 8781505953182282924068) (lf 3309935) (lf 3309935))) (node (node (lf 990878240020267148) (lf 123157382692916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028272) (lf 134702523580428) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859763) (lf 1044936277747367944) (lf 1859763) (lf 1859763)) (lf 98965106884660))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 123151745450042) (lf 12416508069) (lf 12416508069)) (node (lf 990904631520952460) (lf 134701180829732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3293455) (lf 765693303332274196) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 981870486714220572) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 136347495596104) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 1130517868430622782) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506497) (lf 82469680889878) (lf 3506497) (lf 3506497))) (node (node (lf 5838921751) (lf 1117019162968784998) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 15436906598) (lf 12416639157) (lf 12416639157)) (node (lf 1908841) (lf 828744803935240200) (lf 1908841) (lf 1908841)) (node (lf 3359103) (lf 882806693846089776) (lf 3359103) (lf 3359103))) (node (node (lf 10671579287) (lf 12214288438) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1130496974890811412) (lf 5033746499) (lf 5033746499)) (node (lf 206716307161192) (lf 936823495592640520) (lf 206716307161192) (lf 206716307161192)) (lf 1116992772206690358))) (node (node (node (lf 73735) (lf 7084360458003596869660) (lf 73735) (lf 73735)) (node (lf 15637881009) (lf 1144037459110920250) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 1103496269055787046) (lf 1712209) (lf 1712209)) (node (lf 3293467) (lf 828755799856988180) (lf 3293467) (lf 3293467))) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 14631403610) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701911) (lf 16442441798) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244363) (lf 101165405093914) (lf 3244363) (lf 3244363))) (node (node (lf 1269787) (lf 1144013269854797876) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 137997836353544) (lf 12953559221) (lf 12953559221)) (node (lf 13503584176538181550126) (lf 792708304429383688) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85771235573788) (lf 114361557975110) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 2885984291) (lf 112162400534582) (lf 2885984291) (lf 2885984291)) (node (lf 125358017388676) (lf 1130500273559961622) (lf 125358017388676) (lf 125358017388676)) (node (lf 2007261) (lf 666609716973174796) (lf 2007261) (lf 2007261)) (lf 105558753935371)))) (node (node (node (node (lf 548875) (lf 139647037456456) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 9371954895824997842998) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 1130514567479771162) (lf 57729796874249) (lf 57729796874249)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 1400971) (lf 85766739279900) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 1144019866924777536) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 3244331) (lf 8560226080294565445652) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 1409082) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 1026940576169934934) (lf 169328347742228) (lf 169328347742228)) (node (lf 15504023779) (lf 5534653800828964536328) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 107758448312352) (lf 3277151) (lf 3277151))) (node (node (lf 15944730714125) (lf 1035926877187506228) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 137997836861448) (lf 140200686117023) (lf 140200686117023)) (node (lf 974899) (lf 765686708141637640) (lf 974899) (lf 974899)) (node (lf 13691617415) (lf 8781695121958818873412) (lf 13691617415) (lf 13691617415)))) (node (node (node (lf 1597579) (lf 14630469643) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 12885426234) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 16844898336) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449))) (node (node (lf 7527046280383705464964) (lf 9371810766343270563868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1144039662563606592) (lf 4228259887) (lf 4228259887)) (node (lf 14430126230) (lf 138002266783818) (lf 14430126230) (lf 14430126230)) (node (lf 3359035) (lf 765694404723032086) (lf 3359035) (lf 3359035))) (node (node (lf 99516339626117) (lf 1144031964640034902) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 1144039664308437082) (lf 101717107957911) (lf 101717107957911)) (node (lf 57731273252903) (lf 666607516339306504) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539315) (lf 882806693175001126) (lf 3539315) (lf 3539315))) (node (node (lf 990895282651824268) (lf 1144039661758300212) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691389105) (lf 134699570216972) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007269) (lf 7674701293364533772296) (lf 2007269) (lf 2007269)) (lf 12080021511))) (node (node (node (lf 9463472261) (lf 17046683659) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 139646433132602) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 1103509463061299236) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 882786895388737556) (lf 3227927) (lf 3227927))) (node (node (lf 1302663) (lf 10469670940) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 126459138850888) (lf 16040452263) (lf 16040452263)) (node (lf 1126020867820175514) (lf 1130534361105285182) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195205) (lf 765696601867157530) (lf 3195205) (lf 3195205))) (node (node (lf 819742003734659206) (lf 1144050656337707128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 17047519358) (lf 16711622839) (lf 16711622839)) (node (lf 1621361843598311496) (lf 7674521149379438624776) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3506559) (lf 1044931877553094704) (lf 3506559) (lf 3506559))) (node (node (lf 2214846493) (lf 864791189650931766) (lf 2214846493) (lf 2214846493)) (node (lf 15235326147) (lf 134700107087892) (lf 15235326147) (lf 15235326147)) (node (lf 17249018089) (lf 5682263784414951669772) (lf 17249018089) (lf 17249018089)) (lf 5637619723))) (node (node (node (lf 1122439) (lf 8043591149838238384156) (lf 1122439) (lf 1122439)) (node (lf 1044936280432230564) (lf 1144040757645852730) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12396644407632502259728) (lf 1130531060959739942) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3440925) (lf 8560081965106489327636) (lf 3440925) (lf 3440925))) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 139653279219838) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 134706147213382) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211601) (lf 8781559990880253329434) (lf 3211601) (lf 3211601))) (node (node (lf 50031738740763) (lf 8265006135112823734324) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 1130494775062216712) (lf 12685058205) (lf 12685058205)) (node (lf 139654017630382) (lf 909801896485847048) (lf 139654017630382) (lf 139654017630382)) (node (lf 112160655245323) (lf 936859785516154954) (lf 112160655245323) (lf 112160655245323))) (node (node (lf 6644129827) (lf 963870381587464246) (lf 6644129827) (lf 6644129827)) (node (lf 56630687899719) (lf 1130511268676403222) (lf 56630687899719) (lf 56630687899719)) (node (lf 2089087) (lf 675616914617319436) (lf 2089087) (lf 2089087)) (lf 1008911876090232843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653516222475) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532530700077006856) (lf 1130534358689366042) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3227907) (lf 936849886958714892) (lf 3227907) (lf 3227907))) (node (node (lf 9887580933094851559428) (lf 1008892084880883740) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 1026940574693539904) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647124) (lf 1103496269726875696) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337))) (node (node (lf 12013756563) (lf 12886310976) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 15302574166) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504007331) (lf 828739306377019400) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 127550328717344) (lf 3408225) (lf 3408225))) (node (node (lf 1279038238836817932) (lf 8043744285419708792884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287656622) (lf 1103463281961631756) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2056437) (lf 7674638242969750470664) (lf 2056437) (lf 2056437)) (node (lf 117659287601163) (lf 1071984262045827142) (lf 117659287601163) (lf 117659287601163)))) (node (node (node (lf 7158066364012550996100) (lf 1144034160575987723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 119852807815226) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 134705744511008) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 828747003763834900) (lf 3244301) (lf 3244301))) (node (node (lf 385055) (lf 125354795139100) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (node (lf 16644833494) (lf 134705745166440) (lf 16644833494) (lf 16644833494)) (node (lf 3522875) (lf 101165136658454) (lf 3522875) (lf 3522875))) (node (node (lf 98966046916740) (lf 1117012565899018330) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642841239) (lf 139652607492186) (lf 105015642841239) (lf 105015642841239)) (node (lf 128108608643239) (lf 8559955857719852957704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424633) (lf 101166210596902) (lf 3424633) (lf 3424633))) (node (node (lf 4228128799) (lf 864791188308705334) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1130517865075179532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121147479) (lf 7674728314962298044424) (lf 8121147479) (lf 8121147479)) (lf 100064886734902))) (node (node (node (lf 10000375941) (lf 864785696924631068) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 1008926169741606970) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 3408153) (lf 81370168950804) (lf 3408153) (lf 3408153))) (node (node (lf 1695903) (lf 8265123215508996046876) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 16643981384) (lf 4362477615) (lf 4362477615)) (node (lf 14832853197) (lf 134703328510020) (lf 14832853197) (lf 14832853197)) (node (lf 3260743) (lf 936833390257373210) (lf 3260743) (lf 3260743))) (node (node (lf 7896026205551422750854) (lf 100067638165556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 16712016101) (lf 693629111553441800) (lf 16712016101) (lf 16712016101)) (node (lf 1105931) (lf 1071961177267748926) (lf 1105931) (lf 1105931))) (node (node (lf 6509830173) (lf 105565330604086) (lf 6509830173) (lf 6509830173)) (node (lf 46734143692867) (lf 1130531059751780372) (lf 46734143692867) (lf 46734143692867)) (node (lf 2089211) (lf 6272559594774731063308) (lf 2089211) (lf 2089211)) (lf 475147))) (node (node (node (lf 4899020805) (lf 98966515908636) (lf 4899020805) (lf 4899020805)) (node (lf 1044936280432214152) (lf 105558754000960) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1008921229322190992) (lf 138001058709546) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 909828289731313684) (lf 3277089) (lf 3277089))) (node (node (lf 14026940557) (lf 98967589912628) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 125358687567956) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 138002266046538) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391829) (lf 93463186325536) (lf 3391829) (lf 3391829))) (node (node (lf 85232590957989897477251082) (lf 98961684234292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 134702523547656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144045712428351662) (lf 828752500516749320) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85771235786780) (lf 1071984267011932264) (lf 85771235786780) (lf 85771235786780))) (node (node (lf 15235063971) (lf 12214501430) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1130517865746268182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1720444884563509310) (lf 7231817308207136849932) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 12886040640)))) (node (node (node (node (lf 1335429) (lf 688139) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 139650191573046) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 138000118136864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3350935) (lf 6051207677487115059220) (lf 3350935) (lf 3350935))) (node (node (lf 95118293082253) (lf 864776895194464284) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123812) (lf 1026943873228472384) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761367) (lf 1130531061630828592) (lf 1761367) (lf 1761367)) (node (lf 3424565) (lf 101165136347158) (lf 3424565) (lf 3424565))) (node (node (lf 3556941843) (lf 1409096) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 1026943874973302874) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 128108474179749) (lf 5682263782215928414216) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539297) (lf 828755800930730020) (lf 3539297) (lf 3539297))) (node (node (lf 121506572230797) (lf 8486484157588052852788) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019320927797406) (lf 137998104789004) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2056419) (lf 101164197134344) (lf 2056419) (lf 2056419)) (lf 1409163))) (node (node (node (lf 2483101701) (lf 1867787) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 119860458373178) (lf 15503581351) (lf 15503581351)) (node (lf 121509793800333) (lf 134702523777060) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 1144000075715379228) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1671240) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 1130511271360757822) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 882787995034877974) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 1867948) (lf 3691175955) (lf 3691175955)) (node (lf 828762948696850582) (lf 1117018066946818144) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1071984270166999206) (lf 6051207670890045292552) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539321) (lf 8560172046994641551398) (lf 3539321) (lf 3539321))) (node (node (lf 6375596059) (lf 981884780365168694) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096901296) (lf 1130488178797658132) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8523800631) (lf 936823494653034504) (lf 8523800631) (lf 8523800631)) (lf 1008906381149601846))) (node (node (node (lf 13221666949) (lf 11544002588) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 1117012562409111610) (lf 12416491657) (lf 12416491657)) (node (lf 14027448523) (lf 1130511269750145062) (lf 14027448523) (lf 14027448523)) (node (lf 3162395) (lf 8560027921910960783380) (lf 3162395) (lf 3162395))) (node (node (lf 1140957193) (lf 9150566931048665137180) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 125358688534614) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738461) (lf 134703730999366) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 7674611231267590848538) (lf 3457353) (lf 3457353))) (node (node (lf 2214764553) (lf 981883680853540916) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629418) (lf 1103464381204840456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7449927727) (lf 693629114103578632) (lf 7449927727) (lf 7449927727)) (node (lf 810733703893778460) (lf 107764488323140) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 6510092321) (lf 1035927976699035702) (lf 6510092321) (lf 6510092321)) (node (lf 125358017388738) (lf 1103472078725873686) (lf 125358017388738) (lf 125358017388738)) (node (lf 2056381) (lf 7231790286609372577804) (lf 2056381) (lf 2056381)) (lf 139647305891898))) (node (node (node (lf 79174032212100) (lf 7084369465202851627036) (lf 79174032212100) (lf 79174032212100)) (node (lf 1342097980609806346) (lf 1144019866924679232) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123159329734800) (lf 1130514568553513002) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162407) (lf 1071957876316946452) (lf 3162407) (lf 3162407))) (node (node (lf 936845489248239752) (lf 12081004596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170899) (lf 14630469716) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 1103509466014089296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 12348604448) (lf 3539285) (lf 3539285))) (node (node (lf 711654513434574986) (lf 112162266316852) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956063) (lf 1103489669972656136) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944113) (lf 738665111987978248) (lf 7449944113) (lf 7449944113)) (node (lf 1035913685262712860) (lf 8781695118660283990078) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 12013887651) (lf 9371909859828724056118) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 137999044313114) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204511707326) (lf 8781343810401557757964) (lf 140204511707326) (lf 140204511707326)) (lf 1144019866924613639))))))
set_option maxRecDepth 524288 in
private def p30773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a058c0b1048e02c47f281cb049240c45f5506b8e62193a834c64f20cb1cc4321503196f205746124fe5859a177c2ed85d720611a6630e86989883306c60981c317b5306e0dd81bf17f11a2e00383f480130ac416d90390d26002403486110d162f925f0c085010e300a058c2cd0bbe176c2eb80b107360e7c19883be8c971d0432540b1839602c45f08c1b02ba31041298b6a8163072c0588c2117ce05745ba8253191502c61cc82cd0116418c82781e7056e021c0e481cb0362035c2ef829f0bae02c48328331072e0e8416d86930c221a2e345827e8163022c2ec80b101da03c47f28c33208a30c2833c4a50291419604585d90b022fac65980691fca4114657504f98ea31dc12a857f1909199639286649fcb0adc04385d908ae24d413f868d0c2a190405e80ed17fe130461a45218bbe176c2eb80c320610e662ef85211fca022c1cc9037059a413c14f906383f20a2a827d0371976412e2eb83af207b0cc41cb5037a07a31cc81b8ca1209e14847f28291190e0acc043806b0bae341c81a80bd0c861864341891d0646412a827c521206e328461c85d701ce2e5482781cb20c6412e8258396a0c7168c132833ea09f0b0c2eb82e3073540de1cc8c5118e607947f2808b0a42177c16a829f05920a2c0189051182e021481b902101da30e2810c2ad00d6175c05e90390c860e8430c83970d060c8c11843999fca14842eb82930532321c650808705560e640d881cb1a0e2ff461c903500d203b405e86430c321a0c8108c73207224741d08323072d40861cc81b11fca14841498c87010e0a6465082ab1a0e40d40e58bfd00d230e407680bd0c7e184434982db0bae0e848108396a08f0b3419f439998720e648318b948733411c068904f02ba0e62831c25f19753f4e16d8fd3046141863a0867ea08f3f9429082990bbe176c2eb839f208e0e6a7f2cfe5019241827f2c52120ba30e42ef8fe5054a41840e58bfd02ba418a830c52120ba0b0c2eb9060a0c7096c5ca5061a0960e6a82fc7430cc13f965de852120ba30e40708fe50586020c2ec85d7051a0a2c6288031006a01148288c17031a025431986110cbe417c1cd80d7039610b46838bfd19f6041c2608174a0bf1484825905d8bbe0a8c153808f0592416e0f9828aa0b310dc2198cf119ba340c1e183fd20aa341a82bc7410da14156227806d037e02f431f86430c22186437686d508de13841f950538e861902374c6650e4a1ba20c1c08d030540ce2d1807100e60cfc8195051839240b2827c15f02ba2f645fe904d8212053a328c6510e4a1a12825c3af197541262ef85db073e411e1a583bea07f023c81f5045886610a2821c61d0d0d1486290893ea0831a1c05e861d0c8d40ee2ec903aa07f0b24143503d98723f960d885d9036606d460b8bfd1f4b023481d491d83d608c21ccc39917f914862eb891d072e3e9481985210196035415482cd05860b246398ca1190e01ac0438fe51a0e17640e181bf17fa305c81dc111030d3f961d08d07206a40e40748b951fca01fa81cc2db017a1a4c3a0863ea06f40d46834521923a175c1cb85df0bb617642cf8597073e032406b81c91a0e40dc67d842d07961484292826104ba0efa81bcc170bb2130449a503588b233c2819c5d7019e03441cf4fa58bae030c062839e923b24742ed85970aae0d3c2ea491d923a3e944a55031877e0e6a7f2c59f0b2e014c02a85249f4b151c1ba8fa90bae2532490cfa50b8d247649090311a16167c2a4891d1fca14fa818c54d1a1524864909031128e152c68550318b3e090429f502f84423f52816c5d9205702340c34fa98b663ea2810c33119750e661998cba872f0e6406a83969ffb175c16885771fc3035c1cd46ad88d215347f046258c4a1ab20fecffd0d5d07ee0fd81fd0b551d1e24b86238dfa172c311873c8c4f16cc81086270e8d40a60eb8502a04f0284224502582d6064a811c6fd05e2188c350830aa04316cc2fb501f8e6a40763a2869ca03316c480c46278c4e1ccc2e5501b8906125a80cc2fb0635405e2c9830aa02b16cc2e5501383ea00da808c1d90a05403e31386c0a01b1be424b500b8e36188c36383a8a013121426250078b7e17da802c1df0751400e31386c10751400636086a58e921a9234fc1d90751188634f83a90c421b127ffc7471ffb1d2434d4ffb85de0c2a7fcc14706553fde33786f98e721be2382c7050e9219aa2fdc5d70bf5196e311865a9feb1bd47f9c7490e093fc631086a906553fbe26e81aa9fdb19bc7f5c7390d3d3fa601880330a313f9e1b585ec85b30b640ed83ac9fcb1524120891c9fc70b1c1424fe18b8e3f7e280847f8e6e1ce438c447588ea031c23f4fdd8b5e14827edc6010ba93f662df837b06513f5e00e803307c13f562d8835106ce0c627e9c67f0e821a4a7e8c5d70c0a3f3e1b485ec9f9b1b5c0fbc7250ca107d60fa81f70b553f2e2e984bc9f93043c2494fc789b61112282c4e50a093f16037807e8e171d043854fc3821204ca7e0c4db08913efe2eb8a729f7b11bc36887410dd93eee5c384c1171d3ee62d882210a4d3ed604883cb1f693ede03780fb00fd3ed6217845f08493ece26f83710bd93ec626f85ec9f5f0b2c1434fad8b42166c7d5c4db0bd93ea62e48fa78bea3e963998fa38e921d1a7d0c5b90b953e7e17b837706bd3e760fc82c70485) (ReplayFast.packedGroup 6 0x43ee2ef90faa1e730242ef90f321f70a7c1238c06a1ef43e451750f38bae43be87d890ea1b7177c047808b05461e7a2b2c56517fd4316035891d046241dc6014565a15e3004035900f180a302415785d7036e0e8c0768a2f0fea2ae416d903907021a5c22587310d0608d48688565182d42be80785d7219e02c485790c3073542be80780b10bbe176c86283bea0df091c14f500f8b46175c80790cf21de435c81890db039242bc1cd833f05c609042b7906f1289435e86b900ea1df403c86785970b46167c2eb894d05c60e5c1cd81cb21fe43f419f500fa1de165c2d1859f0bae403c60490f305c643e487b837921fe0cec87ec24504a243f287fc5970b3e175c12c826721fb148c5a750f7a1de403c60490f305c643e416e85a321fa090487b833aa1fb175c2b790a5182d43ce8078c0921de165c2d1859f0bae25341bc8381122e24141a5833b048a0944291893ea01f43bc2d185d7206243cc1268343201e43e417190fb929a0e0448250f98bae43e41bb8381157143e62eb8a1f06f2275a807c59f0b2e43cc12c82670a4640c42d1824d068643dc50990ef05aa0bdc8078360a1ef167c2cb825904ce148c87a8aaaa01f0e9c80786aea1eb0b8c49f50f3a06243bc2d185d7067a43cc171894d21ea2412879c5a3067a43bc2eb90f313ae2ae487ac381194943ce2d1833d21de175c652837906ee287a877c5a31f7e243c17182dd145e43cc87b903121ea0cf487750f58b2e167c87a50f78b2e167c60390f584b2099c2918a68a1e7175c1cd81c921af301c5ff90cf04ca2f0486b50f186f6271a877c9c706f63292876c5f1182543ae141868f0e621a0c874d04521cf14a42b650d7a1ae2f6a872c1cb067d438e2de84e70bed43861788308a1bf057461350dd998a115c66750db8bae433c86cc1c9073d435e0ae8b62a1ab09641dd50d38d461b2c39f85caa063071c81850cf85a2430616180b0a0df15741cc50498bae3ff61688fbb88c215ca375cfbb16c502d686082d50bbe175c2ed9049207e43047fe82d501620b4481985a30bae0c8c19f81cb07360e848188be1219641fc83780dd016a038c07890cf21a2118c2308c69182233f467a8ce5123a0f1c26086870e221bac20e50d18bae15ca867cba31902022c866c46101b5432e15582ad18a541be81882db0d2e1cc4341907f17c2175c8378235219314a42b7506fa0fe175c6008573089640e40df8c6a9ffb0b5405885df0bb60efc7fe506780d2320c63e906f0386419a863c3c7002d3ff62eb839704823ff25e0c5d703960ccc1cf4bbf821641425cecbc1177e2e640c58b9c977f06440c68bbe97832f045ff818f173d430686090c585a2175c85790c381ae15ca857c5d7215d42fe03881cb217d430616a80b0a17f0ccc0a750b585e242d285ec27f017a414c3465021811e0b2414581e3204142ee05e90b9a0ca247285bc7310d0518b6398862ca0d301a405e9069029142d618481fd83fa0d82859c7490d5d33b6296853119d942c65f2815d183d42be1cd834b073d42b60ae8c308c2b07ac30a891ca157035c1cf50a98bb202442148bb108663392853c0ed01d22d9a852c5d71562157455c50a3a03e1722850cc650a62338284fc7430c694276634861f174102c61cc857d0161426e02c80aaa133013c6455093810e01ac84950978e861a32832d0650d0542560359044a12707ac82286158c2a1a02848c1b3031a423e05e8097211b18fc3a08632991703cc03f468b80e201fc33fc5df0bba013c02881ac8c3f117c645461d8db602f430f86488c2319fc34386110c3a18a436c868a8c331864845c643017942262c08c80a10f02f431f86430c22186431486d50d171a2c03d50858e621b52840c6870e221b6283fc06b00da318a83ec23320ef078c145504583d608ca645c08b0bb24112058c0b119162dd464fc0e71841322e0048399191631542cf859704d6097c29f8c9f0a4614b45a35049877e0e5a81dc3c7094a0fea058c0b101160e6483c800918aa0aec035903b01aa06c40e581c9180a021405e86430c321a0c6459077193e14b411981e303d60a2c63a503b8162022c0048c55073241fc8408c75209240ec83e504983d60aec0359049046614c464950838aba2cda824d031180a41e415d806b0d06186432190490179420604585d705920a1c149839b073e0a2c1a5801f004e148403f826ca0ff02140438c0518ea40b41648031051541f683c82bb00d6175c05e86430c321a0c83d8323073e322c1648c7503d608cc2968c9f20ef09ac83b507b80d608c448e81e318ea0b24145503b811640ec61040b1873241e40048c55057601ac82e8ba5207e020c63a907b20fe41f405880bca07706cc0da8c0520762f9a83fc1eb01060aec32086158c2a1a3413f507ba0f62e9283ec083036202f483dc0e1184141e622d8c92a0e70f1c827c4c1083d02c60589031180a41260df8c9aa063023481d40b197ce070c64d40098bae0b3400481b120920e6a004c399209e02c42ef85db0bae00241df83970672322c5f5857f2062095c65c4009a0ba40fc16685d70662094c1cb839f0742072c839907700122e7c5cd815d16b541de6108b7520eb05745f34009810e038c004507388ba41c622d8ce8a09f02c482e903f209e0e62837c101020e4144601506d812a0b6c31a86958e861a527f2c09108be)) (q (ReplayFast.packedGroup 6 0x72c89881b101aa0324033906318e6305c6678d07206a021405e863f0e8219e489e8c870516078c0f98c51007e082a89ed131182e02140d88067206a02f432087430d1a42961ad81eb04f9418e5cd813d039644c48318c6b1992304c8528c8306b641c48528c8303d644c46098085036244be03380bd0c821d0c3468282a14b44c460980850362035c06a80c900ce1764145803503c610b467b8457226614c46745063973604f40e581b100ce177c2ec85d70bb6117489e83bb225e453404280bd0c861cc436a915720c6307462d8c6518aa17c48ad5063a14a176c2ef81cb0776035406485d90bae078c0f29063051630f42f88c1f18fe456e1d184c11539429622e81b100ce021405e86430e621a0c2ed85df03960eec89982310a620c8c66185f122b6429461884c12269456e2f890a50746456c89a50a5810a11742ec85d7153a42948adc4c1192945362ed85df027a072c1dd845d226206c406a80c90bae30046048bff180a300c2f883a3051620040f190a4a25f176c2ef813d039644f41dd845d226206c4043912f180230245ff8c0503d60e8c852513d830e11745cd813d039606c406a80cf0192019c04280bd0c86191439887250daa1a0c387912f22ae453460e8c271862307c2f884c1051613ec018913d093e0c8c0a9514d88ba2e6c0d88067010a02f432187310daa44bc8ab86450e4a1c3c31f87410c6604f40e580d522ba17c48ad84c118fe447c8a68bb2a2bb021406a8c79223e45345d4515b8362035c06184f709fa13fc8ad847d1901456e89880d50bbe17742ec85d7223e06ac0eb88e0a2b317642eb8c7918fe17c42608b32a2af035c06a80c900ce1764216803507820f2c1458c7b18a644fc63e512f88ba2e6c0d88067010a02f432087430d1a04f40e5912ea2ab14c4822513f8a6244fa897c08517ba316c831827e97bb175c2f8835b14e5156e2ec855b184d2e6e09e81cb226203542ec80e701d2037c0758bff184e30d46108b9f1866447c30f8c1f0ab730c41ad84c114b904f609e9131036203540338bdb17c62fe4042855b225e2f745f2913717fa0aec8aa913301d2037c5cd8be6a2ab14c45f95133a08208ca5eec13d17c60acc5fc912f0ab644c45ed80850362019c5ee80e72179156e06a80c903c607ac1458be4827b04f42ad50dfa26602f22adc55b21bd450e06a8572a14b0aec03380e9017a190c3988683046614a4852513781ae0354868455b82ba30d48988bff2286035c06a85d7184a0ebc89b855b01611cb63a2872d0b29450e8a1815d01ae03542eb83970646455415d9136a2ab019c08381b1227a1a1c388865302921294617515383e60a9a31dc0950c761a1a09ec375027944d62ec85d7226a0ddc1bd8a60a2a317642eb89d1153a0e04513506381aa03240f181eb20c504f609e91310399453601d914ca29f14a42bb514d831a02528a5cc87051a31428a4c4c118d5451e2ee85db0b42021c0418089183e2e8c63f8c7d0c3e1294257850d190213fc4145145856a0aac646514382ba30728a0c2bd190d44fe20083f4a27b0354064891d046241dc60f513b82ba30d289cc45d206941968328234a26f15cc61c51358bb2175c5048379137d44ce32287250d7544c60b381869737447c5cd512f88b22fca896c455017944ae2eb82c321b1414e00b80bd20a6184a348c7110d21416e0e5833a987b30f463a808f20b544a619990eca24b449460b428d83e60a32893c0d908f944961ad8c86a2470afc62951218d7e1b6a88fc08b05220a1a88ec2c50ae5423684680bca237190405e511998ea0d6c646503d8bae40f288bc08f21fd445688083ac851b023c1468288a227167c2a0511186b609f2270c48709c21312887c5d703924436161839aa217021c13e5109a05a042c0d7510786f20e9a358c7450d61441635f863ca2071a4431dc7110c75426e04580f50532426a880c7370d8943fe0fc82c7051543f687d8991024a21da87dc1230252233a30dc7110c3543e65fc85f117f943de3928644a1e712143a350ed8bae0ebc1cb50db8b661722801c74b0e0f1d1438346afa0061aba39bc7390e6d42be32380bca01f1c0c38e874e8def1d1437b461582b20c2a2b2c2f10615061e2eb900f215e15948188615191a2fb4613818701aa035c0ae8ca516fa15cc1358ccf162b15fc6664187a06218545f68c27036a01a464690db0bb2061c018803321da31e48798b15199e43dc2258457085a331287bc2ab010e03b405e8641194a15fc3a18ccd0d1a095413f81eb18b52c566138bed0bba176c2d090d108c2331c664850d198612bc27f84a5162943ce6468c790556175c06c90f3059e316c8739092a1e7323466782d321e332942bf8255199943b68188bed05160b2c667815d194a15fc5be906f84d63332831c28b18f1185681885df0bb641bc30a90db0bbe168c1a1833d047a418c123834b053e43ca837d0db0bbe168c1d090f321e20d0c19e823d20c641ba2b2d0af1812159487690f1874243e48788fbea1db176c2ef900f215e30242b28615877643da2b2c565201e30148578c09055e168c2eb8323047a300419d834b0c2a0b2c60b8bff074643b455c50f38bae243c4a68379122d18560358c0317c218522b2d0af201e177c2ed90f307761592879cc0921b6177c2eb85db20c643cc87d890f129a0de448b834b076d) (ReplayFast.packedGroup 6 0x19043a18613218e33a213dc07122de09ec66182d1230d1486231857284f701c48b784c102e205ac0b7808500ce176422c85212312119c23090490ac2331406f803b012210b41e080970c6e18d439887430c2e190400b827b01794626260807122de17742ec91810122118c214842d07820f2c2248093230e0aa416891750ac1461e2609181230b118c8685181998a0b448c045218bae1484230917918f2460e16885728a4301c409e85dd0bb2460c0488463085245fc2168c7907960b445e0844901b603d4290518398fe33141649181978232ba8b7c4c106b645bc63e8ce122ff023c165828b006a1764231842ca2fb14a4899516f86b605bc848c459010a019c2eb916f08ce11848bc8c1f0ab6039c01d909122f70aa42b9517988c245de2eb82cb0ae545be22c84c1010a04f42ee85d9189202442318429085a00d41e083cb0892024c8b791750ab60b2c1455175810a4156075840520a945be15482af01b60a2c07a8c749893019c6188c7f19ea039c04790ff05960a2c2028c6503e60ae46248bd1817a00fc5e8413d827a061a8b4cd07094a2ff2589c5a1095e17642eb8c7917ca320c64384a50be22c4a8adcbb90c3e33f25cfcbbd0c3e340a2b0ccc9198e2ea4260915a8ab7320c5d18c810982187c63f413d8ac203a4073813d1842156c8258c248ab7158407380df173e03ac619861f027a445c60f855b186915862b08186a2c317c459b513b99861764878c35b14b9192632480bc85030d6c140507397f213045fa4cb999720ad46614cb9a22e31f2602c7310c2d2fce8a09174975b44ec5fc4561975a15845f7cc2f02ba2fca5d6c561175a035c06a90d1227233a25d6c13d222e158463e81cb19860ad41ad913122c115860c38cb920e645a489b9131027a445c5f081b100ce2fbc2b080bd0bb2168425781cd21e20e622b0d073175a1584898813d222e2f840d886410e8619840ba8107180a2fb25f7d07322d244dc898813d222e2f840d8806717de45bc05e517598f20adc667516f827a445c89881cd07320adc8584befa0e6158409e9131039a412c612815d20e6035c06485d917f213045fa842d22da0f2c5f75073975a45a489b9131027a445c5f081b100ce072c6648c79199e0adc05e86410e861b948b79073198945be898813d222e2f848b481b100ce2eb489b8ccf18f20adc05e80d70192176487cc42d22da0f2c65f50f1856e2f94641904f894a2c4265cccb90396158409e904b17d730940ae8bea997306245d69169226e1584898813d222e2f840d8806718f2333c61382b7031a02f45d4864121361d0c621868d21e12eb65d6818698572f842ec85d7185629840bc810721f130ae892835b17ca320c2f884a509f5302e05e8bd18c7e1d04314807a975b2f445d69131027a445c5f091690362019c89b914117a702f432087430d1a19841ad8bd302e52f466059131027a445c5f091690362019c89b9141017a18fc3a086ed1902307c2028c8309fe11ba5e3cc1f03162f1a5d6cbad226204f488b8be122d206c40339137228202f432087430d1a19845e88bd986b605e45e9c01104f92f466059131027a445c5f091690362019c89b9141017a18fc3a086ed1902307c20281d708dd2eb660585dd0bb614342b091372262302c0b58cb903120dd40e68c2b031606345d685d717a22f645e984ff0be2299a5d6c561027a177c2cb85a302122eb4098824d06312eb609e9117226e45048b4913117c206c402f805722de2eb2615c13d222e44dc8a0837522d244c45f081b101ae03242ec8c1f186a45bc2ad8c2b079610b265cc2450279302e898813d222e2f848b481b100ce44dc8a080bd0c821d0c3728c0b030e32e463f83c7209e320a65cd137030e44c409e911717c245a40d88067228202f432087430d1a0d6c13e9137226204f488b8be122d206c40339141017a18fc3a086290ac2001465c840700f532e61268251197145be033916e94ab168425785d90bae298452a84c122e712945fa5171831a320c470c5d90bae17c426088e0a2830ad48a04c0ba2d244dc898813d222e2f840d880d70192019c2ec8429085e187c6058c8718f60af48b7d16d0179302e8b49131027a445c5f081b100ce0ad405e916d18162eb401d9091185545b631f87410c52019c8b5c041080201ea8b4d13708b611646835167885a31fa83ad04b196930168258bea8ac315846028c8d039641d46104c058ac2035c06a85d7180a41e42b98ca0980b04f488b856118ea0ad48988c0506b645865f081b100ce45828b2c2b506b60a0e00a82828ac3035c06a85d70ae615828b1c407210f019c84345618ac230e40339131027a15840049117229a309c5f08187183e06c41ad8fbf0be20a0434687430c8241c405e5161817a19043a1868d0501457e2529068a1e304f488b8c7922622f840f3827e8ac304f406b80d50bae15cc0048561074643c46674561827a035c2eb80d50ae600242ed85df0776445c8a6913122be15848928a2e8ac344c409e911717c206c40338560a2bf44c409e911717c206c40338ccf0ac340e42eb85611571457631f80bca2b7187c6625157800a01ea484c3a306b624228a6d145055e31e209ec0d701aa175c2b9813ca27b07ac899506386b6295a5cdc459198504f609e81cb173640d681a82bb057a316a81acc730572333a5cdcb9b027a))) (q (q (ReplayFast.packedGroup 6 0x2142eb835b16a62f062f88a7296a72d4c06f80eb173d2d4e63981eb056a44e48974a5388be03f482a842c84f7101413d48ef8bae29bc2978d0b04ce32ea13dc4e508dd026e09e85d7013609ec88b8c79059a0e7c19c90b084f7008c04d861902da024489c81bf010a176413d88ef01b20aa416482bf085a330c62d8c8d079614c40749091197d23be13d8023013618640b6813d0bae156c477903505620aec1cd8c5511eb0ebc62c48ef8bb202441458035085610b422f82870b3e151489c81bf010a019c05e863f0e8218cc8758b53086e02a447a855d14da05ac47746198732333a13dc09b02da008c89c81bf010a019c6438c5318f20aec529855b0c3209ea529c023190e314c15d8c7d02da02442ec80d9085a0f041e5917519a909ee327813d0bae0e7c191906717ca2f0463b409b82da02440119139037e021403385d904f60364154842d0796026c88b82c118fa31ec63a8041080203a4605409b82da02442ec827b01b210b401a82a914a60afc144809b22cf03a40759157a2ae187c64c409b804617640b68091085a0f2c2149139037e021403385d7017a18fc3a08629228217c447a861f14e6021403380bd0c7e1d04319816b013615f45d248f58bba175c22480a922ce175c47a514180ce33c48b58cdc94a7008c5298c8684f705b40119139037e021403385d90ab609ec88b8c7d228202f482c8fb522da31ea82cd117190244e404281bf00ce450405e86470e221c9c64385f10ace14ac64282510b0231d22adc091027a037407480df01d6156c145802701b6117c64c911f176d09ee0118375206a17640b68091227206fc04280670bae02f431f87410c6609ec2f88a53050e0a2c01a842d0856117c82c916782d629ca875c03b0131416603380bd0c7e1d0431985d701362d4c05488f496a72edc5d08bb1080a14c48434a538be2008c2cf85450bae31f4629853116a509ee04880850bb2321c145803503e610ac6289059007e02645de416d898209ec87584c114a631fc011816ca223127c0aa4a53804609ec26082bf192a15f467d427b8046130467d8a5318fe0adc89c81bf010a019c13d80bd01ce30c213dc023098233ec5298c7f056e04f42eb86430e621a0c0b68cc5073e0c8c0b8827b18c93efe2f88fbe94a7008c2608cfb227206fc0428a5301d2037c64a911f176543ae8678cc484f70ce413d4bdd810a4442529c067011e43fc1458c6503c60aec850913282e3019c48e416d97ba33ea011c08500ce1764011817102da0244231917f085a33a464183cb19b201042008a5319fa187c5dc80df230a0aa41678c6b03d609f403d862d0d1d294e042806701d6113c86882a905a233240de8c0a82db05c4011808500ce175c0b6846114a60aa416782cb18d6320c0f590ea94a7459c0b6c17119ee021403385d719fa03ac226816d01b20aa416782d1059631ac6648c8303d606f4529416d8bae05b42b9460f889a019c1e3860e98bf019c307c40507e905b60b88cf719fa033467483c7080a317c664816d1906183c8c48c1a94ab247486486108c1f04f42eb839f080a05c467b83c7089a019c3078a54a27b0ebc65a460f99ee1134075808500ce1b543988643017a0acc6358339186a0574839416d827a175c1cf8323073633f4075808500ce43fc1458c6b03c607cc626803f00f618a43a0860f002e05b48c34c5f82e233a420283c7019a1134075808500ce175c0de863519060ad405e86430e621b5452ad0c907e918d603390ff051631ac0f982b917a231320b8c63508ce05c416582cf058a0aa406c80cb098206fc01180850bb244f4214861f085e10b41e08cd522ae019c2eb856d0a52317c52a8c6298bf019c22c861918bd455e07480df1749317e03386d50d060fd4200904518bd33560df808500ce156c63e8c7b01be00ec22c8cd4a27b0b2c16782a901b2019c63f8a5518c92eb607484590a5e458a52ac1eb0bae43aa31ac17105a20aa406c80cb0982176431a8cc3198a331c21683c122e918d60b882cf058a0aa406c80cb098206fc04285d90bae18d452a842d07820f2c8738bac99ab10046054bad837e02145d68c9919ca33540748459212310048434bad837e021403380eb08a245d489e8c6294ab019c2eb8cf518ca03ac22881eb14a7439c899463582e20b2c06881bf0c6905c62eb8fbb0bae15cc0118171098217742ed85a108c633848c084af20e6295425284e50a1a294a0b8c5d71f7646140b882b5098206fc011808500ce33d40758451017a18fc32087410e8618a43468cf501d642420b8c4c1037e02142ec8171175a02442318029085942b61518908a1233384202827d00ce455a5d6c4c1037e02140b8917f0c6b424463e417199ea11446248ce0804705c45d6816b02de021403380230c6a119c85682a905a215845cd80df0076423a8b3c46121a1415601480da8c6b008c04285dd0bb218d40488463085210b41e083cb0892024c85682a905a2158482a8cc2a15b461431ac4c102e209ee8569072804713042ec835b22de009c011802901a2034c145916682e305c40b7827b0c6a33241689189978232d28c3ccfd010a11348c38c83056642ea8c3ccfd089a0214047828720420b8c64d4635810a175c1ad8c83011e43fc165917f051631ac67b81e303e60ae4626803f0c6a431e7dd8cfc8c6b019c075844d017a) (ReplayFast.packedGroup 6 0x2ff42a2842d220b316c8528618885b18d45fe9035089e021403381bd085a02f25d0cc530ace2e82860c35b146d10b6033844f080a2ff432187310daa427432087430dca19840de859f0a8a008c2ec85d720c64304048842d0782420c62f50c188ce176c2ee850d089e008c04290c118be107c850506388ce176c2ee850d004617646838c3911de13fc83150c1804602142ec8013078e0fc40ba8c3103ae2c8284ec3f307f20f041e38cdd214233ea31ac0230bb2167c31a8c5b213a42c630c90a98a8a42962988b30a13b03642278023010a175c2318cc5078e2f1c5f1d0c90c1d2f1e36987430dca107236dcba90ace31e231ac405089e021403381bd0db640d405e86410e86198484e849f0c6a034c011813d178d18d604281bd00ce02f432287250e1e19043a1866101b203340118167185645a431a828b094a078c2ad8be2a13b190c39886d50c821d0c330863f0e821bb40de8405089e008c042806707e60fe4009817902ea0d6c23788ef03ae14c460e46db837a036406980cd089e021409e80670db6127c84e80bd056a0ae46358c53094a0a2c5f1803102a11b6e23181bd080a113c0428067214a02f415a82b90136314c1e3856707e62e8436d910521d5429603386410c861d0c39886610daa42241f9509d88c6036422785d70c82190c3a187310cc21b5484490c918bd42460698bc782a206f406c80cd010a00c40808109051605e40ba835b178d42260de8023010a004c1e3817906b6026a83ec5d7230541d62eb917a91eb02f431f86430e821cc431486d511ea0fca82ac1670bae06cc6208c271f7f0ce41cf4cdd8bb23366048842c99ab0ac415d8c54999f422463a4cbf80e60b0406d4bb7976e159c6404c51990e159c5de4bfd8bae44723eac5d70fa92f0616090d0973f15b45a9c06722f923d6003807a8ab7019c2ad48ef8c861cc43418c87011e43fc6398375206a04f4033914b057e07941458231004e00c41918325029e2ff23eac2cf0ae50b4e1698ce118fa11348bc8ce485a7114c2278c7f22f233d2141c2af0572315213dc06718c631f404782cb20f9026e63f91791891008e011809b04f633a4169828302da332414086759a0e19d415b845b010a019c0f5855b8a6244ca0b6c283010a06f41ad816c8507037c075915a82db341c15b8ce908b6019c05e863f0e8218cc1418c9b0b0233f430f816c850723bc6838ce908b60adc03380bd0c861cc436a86830ab619043a1868d027a0b045298cfd0506317c29582511a090a0e15b82828ab7341c15b8ce908b604f4033859f18d615140f58531046e1f541fc8323064a127c0aa8bf885a7008c04d8d0704f633a422d8091010a320c87f8c6b057614c42ad82d3199206f447a455b8136320c13d80e90ab60afc64d48f591de421c67448ef8bb233a4200840519b23ed467e427b813609ec0738c348e4f31ac683859f19d2151435dc53114d9159e15f911e84f7026c67b827b0ace332233acc6b20ea00222b3c023013602c42b0c13d0bae0b0c89e839a85a7021409e80670bae023c87f82c918d60a2c1cf82bb03c60c8c11886870e22191c05e8281836630d213dc0230136341c22b808500ce06f415e80bd0c821d0c346827b222e0a04641427b8046026c6838457010a06f403382bd017a19043a1868d18d609ec8528c8284f7026c0118d0708ae02140de8067057a02f413d857d193509ee31f87410c66026c04282bf223e05b68758bb88137008c09e816d01360b4c13d856701ce037c0758561059a19d400445678136008c0b682d304f6186415b9139037e021403380bd0c7e1d043198567001232342c090eb0ac1159e011809b02da0b4c13d8619027a0b04529857b198e412c659427b837e02141ad827b0582459c13d82c10acd09ee0398091027a09ec06e80e901be03ac06d8b9f08be17c464c86bb01d604f4048807301ba036c22f8ce501d2326429582511a011aee2cf85d714de094429e427b856a09ec2b3cfbf22720ad403380bd0c7e1d043198ca10ace162465d82551a15159e8758b9e84f73efc09e8a532272019c05e86450e4a1aec31f87410dda18a40398cf11a0609ec20283850646159c294824303e2314401f807a8acf101484342d3813605b4011856705a61c9c07480df01d6158416191568e4f008c0b6809b0ace0b4c04885d901b210b41e583c1055244e40df808500ce02f432187310daa4304011861900ce330c62d913f197d0b4e04885d901b210b41e583c10552167c2a28279227206fc04280670bae0dd41ad82d30e4e02f406f80eb21522e7c2f88a6f0a624272393c5d71782190c39886d50b3e151489c806718e633c466e88ef080213ac1f9456782da04f42b380e701d203ac8ab867594a630ca2b3c09b00462d4c2b38675227202140df8619056e019c05e86430e621a0c8aa80b118b519d60588cc28acf008c89c8085037e026c5a98619056e019c05e86430e621a0c31f87410dda05b409e85d714a619d447a8a73010a06fc15b8067017a05ac2b3872691eb04f42eb827b19860e6c1d78caa8ceb335467245678c7e1d0433a813d0ace333c27f8c2e8e4f04f42eb8c5b11ea0e6a2b3c6470e221c9c15b85310acd294e04885d914a5335615b813d00ce175c6348cc703d614c41cf8323046d333e2eb8cc307360e840f08c2e96a7008c0b6809b037e)) (q (ReplayFast.packedGroup 6 0x175c06c87d3073e0c8c231808500ce02f432187310d061b440b88c648da3021403380bd0c861cc436a85d717c519d606c85d70fa6118c0668405050202140338675051600c40f98beb18920ab46328c3b007e01ec31487410da22f8a624c0d901a60a0409e8067192a30f41e3803f00f618a43a086d107e6127c252815117cd2fae06c813d0bae0e6c1d08067017a190c398868320722f4609e85d701b20e7c19180cd20f6315233ac5d718ea314c15686748fa7118c06c80cd080a0a04042806717d61f4c14581f317de316c6468c43055a2f425f7c4670502008c04280670506418c6244beb88c60364140808500ce175c5e0d145176340cc05e47d381b20a0404285d718ea31e462982af0ceb432489e4281804604f42ec828100e60b0433a844b0ac2434489c8bb119f919d614082c1027a2fac14082c1027a175c33a87d3073e0ce45f747d38cea2f0414082c1222e01cc011813d2096434483b8cb90fa620e283bccc701fa41dc06d47d38bb20d6c82787d3218120e62ec85d7190e31e464085f101fa20e406d504b98fa412c6618c5f209f17642eb835b0be22982825ccf111df1184672467585020b0488b8023027a175c477839f0672412c5fe8674a09723bc140813d0bae0b041cf83391782445c011904b0ceb0e6487c86750b4212bc82750f991de0a0409e85d705820e7c19c8bc1222e008c042806717ee2f9452982b717ea418e05e905922961902827c5d9209d412e2ec85a108c24154257904f17ed23be5e082810582445c0118085027a019c82590d117e602f432087430dca418c8b2808500ce0a0488b82c11782412c8688bf3017a01cc011813d0bb2175c477835b14c21f4c2f890c181b603f4681504b97820a0488b808500ce412c82a8bf3017a332432087430dca2f0487c905588c233f2825cbc105020b0488b8023010a04f4033904b17e602f432087430dca4154831ccc714a641646625055810a019c05e80230bb243c4477c0230bb2175c8b088eea09717642308cc721e232025e0c281058204f45e08beb837a41525e0cbc1050204f42eb82c117d52f061408bc1199232e688b802318bf17648914bc1810a019c1408bc1197202f4825906319852f0662f8281222e021403390c117822fcc05e8cc922cb19043a186e521f30a0488b816d80460214641816d20b233da860cc5f0502445c011808500ce17648258bf3017a19043a186e520c64164662809121f1418e32287250e1e0a0488b80230bb2175c83185f114c213dc1ad84ff183d412e62f8bc197820a0262fc281058204f42eb8c5f17d70e7c825833917d541661e3841e80270fcc00983c702922fd233ac675190529462ec85d714c2295c2738a5098bf41646618281222e317c82c80230bb233c48609123a1e2320a860c5d90bae458282cc28120b206f48605059a0b23324140911718be2fcc0428067017a19043a186610c7e1d043149059080a008c891835b227f05e4001807aa247445c641505998be0a0482c90c1849a329282cc40500461764860846720b20a0262fc281222e008c2ec906518be42c666190f118f941960de81bf1991317e042806720ca02f462f90b1056a3292858c281222e317c63b506588c60a0416085d7206743242164c5f849a0a02216c6430e621b5432087430cc2183c62f908919890a0609e842d0502112c2b08bfd05860e6489c845719fa294c67b4561889e44fa140c42d00460a042b082c3027a175c1cd83af206617646598bb181fa20c406d4281850210b4161813d0bae0e6c1d78bb1195515862168c2508ce17742ed850d20ca1582612c13d0bae0b0c1cd83af1849419601185d909fe2c8a5d8cbb1085a0e64161813d0bae0e6c1d78c59027a175c21682c3073e0c8c0428067057614c45e34bb1827a175c21682c307360ebc2308bb119652f1e83280bc976310b4161813d0bae0e6c1d78bb119550a060df8280976310b423182c3027a175c1cd83af22aa32bc1e3860f004602145e3442d9762008c2168bfd2153340466150778bb220c2680c61918b617642cf90a8885b10b45d88cc718b6008c2ec859f08c242c46614bb18046340483b91391a0e116c5d8507788962ff2680c42d004604f42ec85d71a022ff483b8c6b18d231cc2f880fd14c220d441c80db06b6448a83bc1bd010a019c6808bfd206a41dc05e5157831a238283bc0230bb2167c2a28bb1214a455a680cd01206a44740de808500ce02f432287250e1e008c2ec859f0bae151483b915b98d631cc2f8911f16660fbc5655077837a021403380bd0c861cc434180d9019a008c2ec85d722b614c452d8b3306b60e042f88c8320ee08da8adc1bd010a019c05e91578046176487888ee9a03036406981bd085a021409e80670b46118c2308cf519fa31a467283c7057202f432187310daa455481d83f507f62fdc203849f1a02099c19d8154a2ab175c864514b8e861b9284ec08f057e036a214c091085118d60338405213910b62168635198544fe2288ce88c6b18d4216802317fa2ec289ec067017a18fc3a0862900f600148994635885a330c216802300ce18d488e512f8be233da88fc5f109f544760118bb18bb2175c674916119e118d60de844b010a118c6708c63057202f431f86410e821d0c319868d0dca1074003916518fa159c04c8bb0885b008c2ec859f0c6a) (ReplayFast.packedGroup 6 0x33a2009c023050205b4009856106b618d413c85df0bb2119231ac09b08aa33822b0c01302da026c22c8cc901361164229828100460d6c13c85df0bb233dc232c61f0546242a009c01319ca026c009845919f9107689a915082db026c0b6913920e2341a13dd079194105b604d80b718fa116464140b7889645da04dc281013602c42eb809b05a2004c09e839f04f602dc155816d1f760c8c0428c6906721f545fb88ef20aa041c0dd915e82db09ec05b82ab027a175c04d82d1073e0c8c009808500ce247434387110c8e02f40df90c6816f09ec009809b05a2412409e85d7073e0c8c1cd83a100ce320404790ff051631a40f182ad1fa5026e01180b72276004c832808500ce09ec140809b222e453405e86410e861b9431f87410c66008c0b68cc720b2331430f90eb175105b605b9065010a019c13d82810136445c8a68464816f026c88b8c7718fa026c88b8c79016e321c832808500ce09ec140914d017a1914392870f0c821d0c372866100e6008c0b3813d083a30ac0b69111223d107688b8335162502de0099065010a019c13d82810136445c8a680bd0c821d0c34686610bae0b3c05b841d198e11842bb85290a72330c8b18ccc883b008c0428bd8816f0b3c88b85d7190211842bb85290a7231f48b18c84813702dc66180b718c602dc832808500ce026c81a827b004617642eb841d210633c220ec0bd0c7e1d043498bc7064644d416d40b78136167c2a280230bb24414011809b0b3e1514832808500ce40d405e86450e4a1c3c2ec85d722b6026c83290350b3e151401185d9214a008c00980b7010a019c05e86410e861b9431f87410c5217648a08fb520b233ea05bc59f0a8a176463490a51a05026e0099065050202142eb809b11de10748a28561016e316a2b0c08500ce119605e86410e861a34330802317b110760099065013623bc8bb8c7c8137026c20e8281228a008c0428067017a19043a186610d1a11945ec8c5a88cb190c398868308c2019c2eb90e8883b0a048a2827b002631a466381eb037a19d204dc023010a019c2ec846508c245e483a8c79037a02f4327864108021d0c63d86610dca3ed4844841d0135119613d801318d2320466382b9011e0b2c14581bd03c619d213dc28104f602c413d80130502412464c427b8502324c1408c8d037a0214033827b19420af405e86410e861b940118655222e31d42ad816c84f7004c1408c9908c2008c2ec917708c9004e2b0801282e30d6c19289be802705c4009863504f519d60428067017a190c3988683004640e41188323226918d62c08cf084f70a040098c9282e3004c09e85d702e20b441cf827b066232aa13dc281192604f42eb82d1073e0c8c042806718c633a415681bf204202f485c8c7c82e3004c01185d902e2445c8584171a0ca004c0b88635010a175c13d8c5b22ee0ab405b8c7884f70214033801302e20abc05e86410e86198431a80230bae15b413d835b02f200445a98c6284f7175c00986350ada14a40428067017a190c398868304f518d604280670bae03648328c6319860ae405e86430e621a0c8648c6300ce411413d41718502324a05bc1eb173d004e14080230bb2167c05b8013001240dc2a28581214a3152009d065016e004c88b8023050205c2009c281016e004c011808500ce40d431a80bd037a18642c08c8c8c6b40d4202863f0c861d0439886290daa1a0c31a86550b0245a4038849f027a019c639916900f60014118832302a919562cf85450bb2175c6468c551942326c216c5f10a622cca05bc0130bae460c00987d520ca004c2028281010a04f403385d7016e451405e863f0c82190c3a087430e6218a433086d50d0619541ad8c5b227a247403d85290646001c2bb83f301a2127c0a3815517d902de14080b7085a0a0c1568c5a885b004c202808500ce175c05e864f22fe0b2c8a7842c8c9f02142eb8c5321ce44f205bc281191a31d48bf8bee80270a0405b8013001241940118281016e445c009800902e3193c5f98405010a019c05e863f0c821d043a186290cc205c432a835b0b02186232ac023010a019c89f464f8bb2119688c8a5c82e331d42c08c86802702dc06c813d0bae004c8328fbf1835004e23180b7222e03642028281004604f403385d90bae16840b8839f06460cc419c84af08ca004c15586551621004e202808500ce02f432187310daa193c0098cb50da245ca32acc9b094a2f9a232cc8318fe2f941e39067094a195489083f282e3118c06c8281010a019c2eb8bc108c602dc88b80d90502021403385d718f231d41578bb0816f101414080b708ca05c40de86190b0232340338c5517a214c43084171850202dc0588281016e11940b88279080a1f4c33a8c6a8fa709e41408465004619d462d904f18e519d60428067017a19043a186610c7e1d04314802302ce44f403d85310006186489281788ab732348278ca088cb40d466a903682e3177c14080d9019a119c05b855b050e0a2c0f982a7006a021403380bd0c7e1d04314817108ca176421584370b0245022adcccf190d05c662a8c3d194207942ad40b781b21014140813d00ce175c0b880b7037e41946358c9b07360e7c1d083230cea2954641467581b2033414581e31fa505c614080850fa605c46358c9b055a2faa0b8c2810cea09e40b890cb056631520b8c675027a)))) (q (q (q (ReplayFast.packedGroup 6 0x9f62ef85dd054606ac13e835b05a611ac2608909186911ae2ec890a85a717646108ba519360634260889484fb176463a8ba3183e320c0c683a30982228a0b6c0130bb22dc45ba8b670dd60d6c0b6413d8bbe168c2ed833b076e107204dc09b00de426409e41cd839a32646198cfd01da44b20e6c44d017a03c40778c2082e30e8c26084ff152904f62ed85df00fe0eec2ee84450356176409e835b04fa130451f413d8bb617742868c75183e320c64083a309fe2a0204dc01316e20d6c0b8407f830e04f403f8013170e0994657407f80fe073404d407f85a6026c06180d5019211ac345807f003e013c145855a80ff030c067807e8ab717642ad835b0ac2317c82788950cea30e22b0c4c1186a2ee40c688988ab7321c5d19171183d11ae00985df0bba2e543758b8f16ce413c5b88567035610b68ab8b5a85a744dc04d427d977230d40c6889082e3176c2ee850d002617643758b8f17162d9c27f8a56827b004c2ad409ba1ae05c413c813d0db60a34621804518b601ac04d90dd0c323314042808f057e0a2c0f18cc3078e14c413e8bed020e005c30987430da640ec664427d80262df40b8808f057e11ac145413d8b4609f41a1809b0b3e15142eb813d18ca2fd467d90a10c3a33da09ec171011e0afc143809b027a09a413e85a306860b4c31a864e85a7167c2a285d905a631cc6318c6b18de13042958a0485a7168425785d905a628144fd8ced22d233c2169c4c11a0e33b450b427d813605c404782bf051611ac09ec59f0a8a004c2ec85d716de2e545c186eb085a2e3a04dc171011e0afc1458567002617742d185a1027a111404d8c13181a30245b18c0108d60d0c5ed84af064a12944f4409b82e217742b3813d088a023c15f828b002617642d0809b16fa33146648cc308d613045f684af094a2b7204dc085013604f40b8808f057e0a2c2b3828d04f241fc169827d08d615846328bf519c233d45d98cf705720c9408384a501ca41a22b0c5a3068641fc0428567027a023c15f828b03c60a1c1468561020e1904260864f85c61072320ccfd19d231345dc83c7008a039404c8017180a18da2b0c5dd088a17642eb9073147e2ba41c089ea88d700c401385a308d509f60098b6f17162dac5ad82b9008a03940eed08d013105c60b8809ba0ca026c6044171802607740b8818704fa156c2d183430bae0d6c2b08c6517ea33ec192912f139515861ad85a30686176452e85610c6b1304839832518d515861ad89c68ab7156c5be44f390fa0dec446427d82e2168c0ee834318f2314c5f283250b3e31f42a28635142d05c60c381dd09e6168c1a1856117c205c413e855b84ca329213ecbfd027a0d6c2d084af089641fc2ee85db0a1a193c8398641020e31946708cf704fa156a327c5d9137e2944635832517f1190622584c120e631ac61a9055020e0c9407789c1017a19043a1866103ae05ca0b8c5a30686004c2ec8b6f16c22df4375817089e7168c1a18c7918fe314c5f2832517ca17642d08c7d095e320c25284c113f5077632781dd09e6061a33ac18d177913ce2798675198a330c68084c1199119d62cf854506b619d46328ce10d7633ea33ac35b0bae19d453985f10e4d19d62cf854519e2341c26082690ce911ae235814e8ceb17641ad904f14b631cc2978d0a89e7004c2ec8b7d06b61bac52e446b84ca0cea0eec13d0ac207746088bff01de13cc5fe41dd97fa04f4327856117c2112c279867504fa077461a80ef20a909f667a80ef186107761ad907f0bb6177428685d90bae130413e8a6114ae1d0c27386d303ba30bc61983c708d60fca33accc701de309a13ec68d0cc20d6c368827c8c9f004c5b8826518ed15862b082b50566316a2b0c56118f113ce83f844b027a2f8400980bd09e619d432786e516c6099460346e5889641fc05e86430e621a0c00986e516fa316c6618269208a14bc66646e58646004c20e86eb04ca32bc36ac4c11969193e225907f017a190c3988683019a0b1432790c51801193e225907f017a190c39886830b46193c19d891d18b6319463584c10839193e225907f017a190c39886830c821d0c33080130c9e0d6c368826504622dba368c01103d605e48a48c648ceb176c2ef83b9058a175c1338655a22615ba327c01304ca2df2279c6450e4a1c3c32087430cc2112c63c8c7f180632046418c1f098213fc279849f2121191e887912b075e0cfa31fc08717ca451c64140138026061a31acc870a62314a30ec5f1064a286a2b0c2b918a5156e192915e88cb03d40d74281a0ae18a209ec46117f9026e0e081c517f240c4609402380ce022430e860e8027004c07380e91842008c00980e71849008e00980e90046026c09e82810ab6326a140c023013617642cf8465050218646618251199a14f42958b3088cb008c04d90a90503176401190f1027b004c0748c9f027a008c00980e901be03ac04d82810b3e314436d846500e6445c1608c8314a620e48258251190a14f4295915888cb004c06f8ba101363144011809b0b3e151488e85310bb22cc2140cc99198e340c5db904f19f9026e04d846117fa004c0748c9e8137004c07580df01d2008c64c8cc7176e0d6c04d824d1965026e16285d90b3e455452d854104ce32ca009c281002602c4009809b089641f20b6c3a3144d004e04d801317363322009c0130ac2) (ReplayFast.packedGroup 6 0x72c06d43b1876217b239cc6030bf91a3e16282ea875f0ebc1ca427f83ce09fc347820a8e6304cc09d810d06311cbe1e183f2885b072c038842c8e530f341f14727866e16aa392c2f106bd1c8e184901d0d860e9a390c29d0bd910f607b81a3087a02b238ec4a502911c6e16885748e2718b403d47118a3e09d2387c5b10b5a0d62381c3970dfb0e5416885f88de7072c20e46eb8dda11ba372c51f07c51b8e07b843b015d1b7e34383a8879b0f3c1e685aa8db706fc34646d58c0617e2368c6a50d351a3e33e868e8d9f19ec28046cd855a1b2e07180450d7d1b2685b8230850f071414346bf810641b2141c0830505077604181dc8d7b01ac89946bb80d62f1a35bc2ad1759008e22980228c2301b430846a981124162351c45520751a7604190ea80f7019c03d4173810a05ca118c06b046102660418098813b020c04e427f810e09fa0bac08502e905e6042817887ef01b41fb43f580da0fd21f9c06d07e50fee03683fa87f301b41fc4177810a05da11bc06b046d08d60358234829301a40a440978106025a20fc089083d1a5639c86a88cb31ce432c466d8e8a19b200bc731002d19f6398867c8d1b1d048ae468b8e821b8a343c6cb0d911a0e36586b68cff1b2c35146738d9619ca32ec6cb0cb919ee38e871a8cef1c7438146758e3a1bf2338c71d0ce1198639487208cbf1ca436f43c98e920f2232ac6bf0e25194e35f86f28c9f1c4439146478e4a1c3a322c7250ced184e3a186128c871d0c36746178e8619ea2cac72f0b290f2636683c8802f185c00b46138c26005a320c08f1fc518ee2d68fda884b024421240af811602ba291c5af0a450c762d8831c863f16c418f44278122109a215c0910855090e03982428517023c1454285811e0a12144c08f051117fe2eb85fe8bf3175c2fc45fd8bae17f2266c5d90999133e2ec84ce89a3176426844cb8bb2132a0a7c071029d0556038815482af01c40ab40ad811602b2055c08b0155054e038815282a301c40a845278b5e149a292c5af0a490c6e2d8831a864316c419043198b620c622eac5ad0ba90606046818082ff02340bf4185811a0612269c5d909a5025620c80948c6b01cc7ce461d80262e3a30dc013170d18660098b828c2b004c5ba459780262dba2b3c01316cd15860098b608ab7004c5b144e980262df2235c013172510b616890cc883b01c482641a7887611e20d2c1a70bd606921dec36d053d0ed61da818d0316378a1dace07031e394a1ccc2af01da0e8c16d435d8d2a1a32143c34320d205242768653050e0e121a1c4eb09d2437c1c242878e221af205bc3bd0bca0ed204ac07f0b4602548188646812b01fc16185d7012a0e7c06b90ed0bb2167c05b8b37027a09a42b9853f06ba0e6205bc18700fe025487686d4812b01fc16185a30bae025419f81cb073602dc171903e816f0a1c03f8187058617642cf85d704d202dc29f83990686130459b835d8aba2cc21a1cc6b19063414159852d21250a1e09e809580fe02248948c41050e02541328187050e01fc1d782d506ea004c2ec8b670dd62dc454c8a5d06ba0e9c36187450d3a0d1c30a89a0812b0a342b3826500262d8c5b386eb16d62d6c0838045031a038404a81750c660b4e3a0865e850f01fc894801304ca2d82141c2ad01c618ec48e427b8106038c022809483c7005c30d8686827b004c5bc407fa26201fa05bc5d70ca901fe009807f016e2d8c1298c06816f01fc00980b700fe445c2ef813d03c609ec1298249053e32bc1ad85d9196a1304485427b83c60d6c09e807f222e004c119827b048e2de213dc5df0bb20a7c485423380261baa0f1c07f222e004c5b8825318ed04f603f824f002609345bc40b796fa094c652409b811e3eba03fc18700fe026c66280b719921304652801316fa165c2cf825f027a073429291790bbe176414f8932839b01547db413d998e32340098b7d0b1241ba05bc01316fa02dc1358ca4816f186458a8c8c8137176c2ef807f0776026c05b8c9518620e8c67b8013170e01bc67d85df0bba17642eb85f1153a28cc0b588af0cfe322c0d540b780fe026c0e685db0bbe01fc1dd809b016e05c400985d90bae2e545b386eb171e0e8c2f88a9c816f176c2ef83bb0bba175c0d5813d074602dc119806b0ffe17c4635413d8bbe17740d581e30bb60eec2d18c39186a1304470813d083a2e741a1805102120d1c09840b7874608cc22b80b71772063445542338bb2341c5de84c1031a228a0f1c013172a2d9c2168b8e839b176c2ef83bb18aa308413d8ca100d602dc64d4171809e03cc7e240bd80d608ca05bc283037a02142ec85d7098217c454e81df03b613dc05e90f70e1d026e04d807f050606f4042817118ca3254618806b074603b405b903882e301fc04d82cb0bae430c2ef808f05960a1c14581f3054e078c01380b70bb6177c1dd8283037a02142ee85d905a611ac07980db08c2143483f81cd18d230740b88c6a839b02140de8283039a190c39886830bae4324119446b80262dbc5b390a700d60e8c81c42d3802617742ec85d70bb62dd46108c9b01e6130406d84610a1a326427f8a9514ae0de4593416d81ae450a04dc07f0136004c5c385df0bb60eec618816d01e6013c0098fc5170d05b663f8c950bbe42b204dc16d013509f632280bc82db176c2ef807f077605b413e804f1f6d)) (q (ReplayFast.packedGroup 6 0x33160f28bf298e703440678323073a36c241dc0cf004a40aa407c31306d60d62403cc730b991f863f08d211a1a063468f47e18fc2344c0c78d568fc306440c58d108f7333143dc85d30fc201bc0148019100e367c6638fb4900f01bc0148019080a0ff47e748059f6a367a3f0c7b90aae201a3ddc6210ac91ee641d8cc51a021ee43dd880519ea140c38a8fa30fc2203c685863a901f203c68290068fc320147ce87e08f77009400c8fdb1fa63f8c0ac87bb026e0d547f5c06f1b3e100c6d347bb80de3faa3dcc7bb0f723f6c7e94feb9a6e100c6974d01869e18ec6804a53802a00145294fe380e201bc6a984031a953f6e038840f080a3b240ae8f169fa701bc6ba84031ad93f3e6638d9c9f7f3efc202840b1d0d3efe0378d2f07fa34b274fc07100de3a7a41dcc950aae20ec662855708d2201a09fc143027e414a7dac40508163d627d7ca5b012d0d361a68c848e470bbc3914f9d80de077c6b94e9f8f5a3a7c694807100de3b360ac8d469d3f01c43d68e5780de35a2703c025003204cc1b781368f5b1eb40ae815f1c4d1eb6725815b1d3d1dfe3d68ce90efd37ee6a781591a653316662806f0c3a16b406980c1004a00642e985d11a16371c7038dfb08ed342e1ab80250032395c6858e529caf01c47668ec71d4e101c67a4e5382b6057472b4e0780e201bc6a88d7302b234d26d8c07100de35441928db09bf704cc67481369a170d5409b4bc7978e1c52682c80f06f61f82681c5f70d9f1b3c3a74d0181a2033c0398071068232141cd4cfb874e2f6e34387508f7f0dc45ed47b98f7e077c3dc4cf7a03a0c2a67ac80503be1f82678c15d02be38ba676cfeb0e3133a61b78fb099cb13642f64ce180e201bc75b8d9f02ba3bfa66ac22517372e6c18c4ccf80e201bc75c8da302ba3c0a666c0731993143c2a04cc78aae0f8a662cf711987034c060847c997304a480d4bf3855a1af2308c61101791c4e80083a88d230794333c2bb017918e623787130de110961668fbe82e70f041e18425086e36da001c35b0c7205cc001801117e518e633386650d2218e45ee8005012d2fce1558bf2996b06ec08381489967122c657c3d30b5504ee0cd813a93d3135c21089e89957077c652cb530b99328606d80f7193f0dc40d58a05021640aa64dc4730a191e9e23183d3084d1dce3b981230252232a3b9c873024a26323afc7a70ebe04a43b947a7824a048c3d347058e0a0652626c60b1f9d16362c6858f189930ee26e850c87170e2c61d4c99891212ba64ac3571909324e1b880a9054532361bd83a899173604643cf2f08023cc2642c6090ba93206640879e9907022c047822505493206045808f05c631fe10c82a098fb08641904c7b824a406a63cc3670631110e22180cd017e11f2613c0cd017e02440458c2698ef137c2224c759c9638dc0c68dda98b7135462d4c738e6a40742b24c6f825231ae869830a98d308741504c6585de048c1854c6386d6022c0468fee98bf0e047d44c5b8122023426747a9890a125a3bbc777024a048c3d447778ec604a43bb4c558b863fe2629c6a10cea406a628c4850252313624b8c498616310e33f86fe9883022c015801b011a30f609b81a4987718142fe4c398a6a16aa618c36d186129562298a54986b12242694c3385c60a8a618c219054930be7f8874c985716e417b832b0b96189439f4b878b622e1a613c47d08891346048808d09121342612c191031637ea5dbc369176d30860ff82010b55307e5ce83710159307622b83c70a620fea60dc42719b2304e26b8ba4838b0ae40e2908a9823038c0768d12981307941034c05839205fa5ffc5bb0be90fc608381bb00d2446c84590690c2642dc1f8823680a7014c7e24bfd80c21ca25fccb531f410cb680184c4864f0c9c2c7832c97ef130420f4bf580ba04da5f9c0972206442a5f7c6070bd92fb608b902a97d7018401b435d8a2a16aa16dc2ab05b60d748854be788b614ac1fa4be583920b241ca4be381ea02ba5f0cfeb0d892f6e26f8bd9815206ba5e8c2c3073d2f1e7d185f29783438c5dec503177319ec3a74bb785c60efa5d8c21906312eb630485ec975316cc8794ba58912133209dc10b02fd04d609d801d02692e86336871688f703dc23d4b9f8bb217b21f3c0a9054d0f7e1ef802107cd2e7607b80ae9737169c2924b9589ca140a1b1c37906c52e4e112831e971f0d9c110832097170bbc1bd832a970f0d9c2f6431d85f60c725c1c6b31fd615925bec6f90d652de638b850096eb144c01b4b71810a022456e84850e1340343844b6f83be141a5b5cb6306152d9e2898511006d2d8e2c785ca96c3125c08e81ae96b716bc2f64b53a2020ea2593c2d10ae1065e0958196962b42cc335436585e20d92589c085010607640ca4ae98e6e172a56ec485098d2a7616490d8801b01ac36c90852086422c00680bc94c3016c056438586b60e1252dd09f0da529561e3840714a70fd4528c28100f528fe03484a50d463f340a4464b8c9618ca519c04101d2103403d4a0589ba06ba027c04f015927ae16284610ae127a624484ca923b071c088817e9217031c06285729213071c0a748ef8912135426548e181ca011c04c489182fe060c08c84ca83c7078c05e483985860baa3ffd12107e51f5609987d386de0c623a4c3cd07c11d1617d83188e871144346474180e2) (ReplayFast.packedGroup 6 0xece039807107661a8c756815d1de91a8e3518041081a0ecc03887550f3a142428587c70ff62082411c025003204c2410c15d1d6d1fee03887fb02ba3b223fdc50b0a1201c43fd815d1c591fee2e9801301a2009400c8027209617b41898d89026233a41338189101e0a141918eae8f8f004c0688065004a00640138e511dfe3c5c61685d30bda0c4c6c4813119d2099c0c4880f1c0a3be4142832305063bda3ceccc30eab1a8c20583b300e23b140ae8f128dcb16041d18fa88d4700441d980711a1510462878fdc87671044200801100e20ecc715815d1c9d0ece351850b0766004c80146a3880a100400880711fde3f3a1d9c405080200440389037076511b6130852488231014200801100e20ece760815d1e190046014801900220f82116c2ad0a621d5435e413980e201bc0dc81c31a7900460088025003204e47038137062a00a41f1822d0a46099c068802705160a7c3ce422d8b3e197c80185d1097100460058411027211b411683b300221a8c203815d1cb11a8e25281c309fa116406980d100e601bc0328d331a4a1fec69b842f087614bc6988d0d1a421a8c07086d7210a191c84584f9057617bc2b98d388023002c208813908da08b41d984a509fa116403780111a661fec21d8d0d1a4203843f286e51a45004609c800b082211b41d984a50386116403982670f8e206421d84371cc639b47468089078e004240cc15d1ba11f1e1d981c304ce09843e380df0076057403980651c8a31cc72147c782ba39221d9c06f00e234747178407087638cc6e68e1d03720ecc1338e24876701c40378d1d01be00ec2038e3300e638840328c7304c2387a116c46d0822002c038822d094a330c717422d88da002c2088459027201cc03887c7080e20646618e2f1cc6070c1d98de5086e3a341e382671cda0224008c2ad01d201948458077210a3fc41fd8011045a41a21d9ccc3104237e21d8c3b30761208606f803b00e6398c0328c731d45206606980c11f391f1e03780d3018240ca236c00b0822116409c807100de10142018d1d1a6e12943e3846d09fa3f2a236c06f0ff6147c691846d0fc91fee04180891a1a10dc69847e580de01cc69281e5206a01c468e81c300ca192432a84f90d7a17bc06980d100de14a42ae85751a711f1e20884050272100c0378d37206a174c00580711a3a12940e180731a4a116423685590a5209840068d2307f6079400786bc88231044670448183ca08c2208c06f0c3204e4038802900320f848018ccf0bc6174425c841111de2e9426484ae882304e40128019026e0c5401483e307c201bc30c90030ba212e432f85230a8e333c30183d500e210444198835103216cc2e487350dee126424084ae8f7b157429944118272009400c8137062a00a41f183e100de186480185d10972197c2918547199e180c1ea8411104638c4429465f80e2104e2d284ae882304e40378619005200641f08ccf2006182c2e88025026e0f8c1ea87bd10421fec24e86fb0dea197c7d1841308223f6c2a98347108e3b2c3e347bd827201bc30c802900320f8466790030c16009409b83e307aa16cc2e490f30e761ccc3f2865f1f46104c2088fdb0aa60d1c40e87bd1d9715741bd8bfe99c301bc0388d2f1c5a05747284ccf897a1744801483b8dfe19fc18741399d3e04e4037813d1986142c7654435898238da09ccccf19c2006409c806f00e200942028feb1a521b9421a850d0bca173c09b84b91e320c6221ac06f027a3b2c2e784bc827301bc09e85e3086a04e47658e74886b01bc09e85e31d9634a209cc02900320f8426b883b086a137c21c85eb001601c40128405080e39e475c8f6f1dd23dcc09c84a509821b9418c88271e3316a42574d9999c6102c6684d89804a00641b68371026135fe0f586bc9af30acc84a4d73855a06d40328325074608c43a990409a6b136c1f04c73855a07946394ce9818200646bc4c7383ba02641f68637216e02f23dcc04503b91a162dc90a31ff5052601480190b5e0f8a005c7b91a6a002c28580d3018211e4037861d2005002e67487b91a6a01cc038806f00ca00a400c8f19208a18746e38da51b9636246a883fd089e174c6dc83e104c212e48018d7f093e182c30181e518e635cc0da80ef04ce366415682310d0a42dc0fb908b00160522825c025003216c409b5049812a186a822c06f0806371a78ccce900de370278ac39b1b5933a6674840100e23b1c0ae8f1499d31ee46748d349e1f434c2b24ecb8052006480183e099d3004c0388029004a006478783e307c204dc09985af19d2142c78c815d1d8e10147654f199e32101478a4f0f80e23b0c0ae8f0ea07703b47f84e319c621732729c735203a3fea718c7350dee127269acd3500e2394c718503781a6030423c4d3580de34d281ac06f00e6349415682671a4d40ce23e8d32a0430ffc6db500d8a1e148a801c025003204dc09990018b6233a27f8c2ad00ca42bc821813f04613fbe661815d1d811ee63dc84bc9f9f034c060847d1e193abe038806502ba37bc75882831d5d3e7623e8e8e9dab40741874ea384c239726fcc2671cd936c62008f5c8dcb00a400c86e49b27003c1fd4d79834202aa6abcd571daa063c7024d578322062c6fc4d0b9d7e05747854d0580e23a8c0ad8e509a0316cc2f94cf581521122663c55904ce09842948d931af2))) (q (q (ReplayFast.packedGroup 6 0xecc29784590f36019412c8d4506260ab45f984a3094209f435d82f903da1654322862503c20e8c195404d80de01c40398d4100ca099c6a282ad211d009e038802900de040c6a7879b0ac20ecc026814909f23f8c2e9800b04ce35140398d410806098469f81e5028617b401381e386e20db43af40278052040c1d9804d029213e4038806f0ac2353c201879b1fc6174c00582671a8a01cc6a082611a7e07940a185ed009203c4156844f004e343c04c80af8c6e19f41054027804e0304038806f00ca006435180af1a7610dc0828d4d1a7a0f1c0d99052804f0344038806f004e021c0418d43052a343a0a1c0f1089e01bc03880731a82182c3018d3d1aa204e40a1852917e61d643a986e50eb5050e037807100e6350406980d10aea08b46aa4103876600a4038800b023a10146788ea4809b01c43ab8401080a3b02014c00b02b600a400581030f360ecc039806f02b2159c0a1804d08ee0fc4285850916ca35ac3f48d650cbe0f0c02583ff1ace204c15685ed101e11b40f144bb8b3612ba1f8c029001605641f84477828612e2026c143009a12ea0a1c06f0ba6204c1ff8d6a809b12f42b380d3018201bc2d685d30ba2013423b865f0ef21dfa014c00b02b21e6c01486c90766050c0054495890a12520a1c07300de01940ad8d651ae2069c1338d131ace010c608814280531b243cd83b3001620440ad8567029201bc014801907c60f8440e8ccd0efd20762e884bd0a1635c22b3c06f0acd1dfe039806f10261dfc2978d648eff207409481250efd204e0378d749023056400546c9801605643644295852a0a12364c6c907661e6c005802900320f84202806f1fa6204c0248810902701bc2028d13086e35bc1e3808900e635947e985d304ce359c15680f1089e040c03288130a3e358c0f28613027e208634082309027022403780731aca099c6b382ad03c701bc0398d6500ca1564294826103c6358a364c00b07661e6c021840500de3f4c1338d67080a3f4c03780731aca0394032814390220794156809918e618dc0a186c883c707940f1481184c2358a407c0850106021c06880cf00de0094013880f1a223454142837102fd203e0428089018201bc00c86a3183e10cc6b047fb8b5e31323f4c06f1ad60ffc1338d748fcb0ac434647c78cf6141a3cec3ad0a0e19ec363479b8016047474f41a781a603040d344b38aae12ca3cac1e5055a1b2c04b83a10c6e19f485b8c0904620c1c19183588f1f1e3c205840d1f251e3e7c0840f1f091d562068cd08767002c1d98755023a34123aac00b02be0eca351c0cf004a06740bf463d8a121e722cbc1591a9513e601480191a690ece037800b00e200466a581591ad9002e06980c1001611f400843138a5e0ab4076800d07f6003c00a8bf280230ecc008806f0626367c6ce83fd1b450c4e00883b30626002c7e543f180de35ac6b883fd1ad90c4e037804d1b6636fc2048dc2809b05cc6dd83fd1b91002e1d98011001601bc2cb804d062635b40378d6b00de0ffc6ba83f104ce359a1f8c06f00e213e469e84a51a420ffc6ba850b046611643518755055a17b4130879b18220fc227cc3fd00de35c2189c04d0766395a026c59709fa0ecc008800b00de06e4026813d16ee34a46cf8d9d08b20ff41e18da30a120c4c27c8d170f361e7227cc63d00de0194012808301c2011c32482b91b36025c0c4818d180a356a189c06f1b3e01c46a384a508b2034c06891210caa0fec27c85290a6217bc2ba8da8809b165c1d98011001603440378065004e1d54351804d1b6634bc3ca8dc30ba61f1c68d80470f1e0c4c6c4882304ce06244078d95050a0c8c1418d8e8f1f01bc3e386190f3a09842248267054e1e3a3e3c06f00e2352c30c80d1019e1e6c3ce850d1b7e182c301845101de09841338d7b1b2a07946b98f148f3b142c2f6479b9b1233a23cac06f081236fc28586191c0e17b2026c01107661a8c026477980e61502351c0250032142426e81330f290136005823300220ecc2cb86a30eaa01bc2f6850b02e61d5c252804c8eaf01c40378d4907fa353a0b9c4032041013600587790cbe00441d987550466165c35185ed0a161e540128019026e0c5429288130016197c00883b30eaa08cc2cb86a30bda142c3ca8025003204dc18a85250266182c2e884590372034c06880c100de3f043ab844119ea066c1758ba50f3636dc0b98d7d1b2e0794026903a8f370ff40778cc71b751de600883b30eaa002c11985970d4617b4285860b0ef220423cac06f1f7e34ca3bcc7e903aa1de467a87948467034c067807100de00a401285a10bb2158466e902d095e129411988268eab01bc01280190b6204dc5ae46a381a201c40378065004e1d543518d491a3a354c18988230ba609846c481890342203c69f8267050a343c191804d1a8a0a0c6a1475580de0ffc3aa46a380de1a8c1308e071a6d1a8e25285eb0bca143422c84fd01820064351879b04ce307c219879d06260684411479d80de348c6938d3101da02243f246a380de1a8c69b479b8f36099c0378d270d473624351479b80de03b415683f10eab381c69643f1819e01bc032802507861a8c1b8836d104605fc6918d0d1a3e07940268083027e0fc2351c7950cbe14943cd459787660044039806f1b0a34946c183fd1b0e14242858e0700de01cc5b685970bd9) (ReplayFast.packedGroup 6 0x16aa77ac0a918ed273e5128381139d27261bd837913913b560a684ae954b2a6c2728aa49d8b13745f74ec1821a043c2d54eaf89be111a756c4d909953a9e17882ef13813a8e08581aa9d430de43b6467d81b6027c33e4e9f8922133274ec37101523a6e10e82a49d33123c21341ad805606b2749c27500a609ba6becd7d0b8d2e1e3058b869d1b38c418c4e5786f60e9a0d6c01b026e06b2729c6df17810cb62de84eb090e0cb42f94e4988e611c406d4e438b56040e28a81028953403c2544e318422087c01b435d89160d72345c68b0c65010e05280429c5f0bbc094830a977b2ef42fb4c8586ae32125e3cbc70a0538b68028be197c20c2a715d01d0cad389600f8031026d124e01a8492989304a46244e21835206ac70fc057026d381e1778c509c0b3e9c2e54df9822a054a6f6c48b0b5508a60978229063d365e27389089b2b155c64a4d138252344a6c7c1290f5136260ef83ac9b0f007c01a83e09b070f6c2924d7d8b6616e42da8a1a9af7144c10985249ae7118c6a34d6fa1aa0ee24bdc54d12f5359e2a6897c835b023404581ac9907320c2234d658b6631aa6b1c2470ba9358627386cf1a013556120850f0aa614fa67dccfb0be9034e27380d29a9f15542ea4c858aaa32125b0c48516c135362ab863a9a93139c814442b879610aa6a3c6010bf135162a68ad09a87053c2574d4198ca241269fc1d7032534f61bd90e2947f048c0ea8a3e9a77015c07a80aa9a733f1413b45178a26084c29142038476145c1014d3587de051c75b4d3181da3312696cfdf21b51c8e1bd87229a4f137c8134d2582522b3a691c5990a7934862528de69a3b312424e4d1789ce17ca5bac5270a460f745ba4ce98a1e33a268ac0930331344e6248cb89a231bfc32e81609a170d3c2ea4caf85de0c221e8c3d1195d34160958ace815b01640564cf585aa0a7a674c2410a812b3e2c68ace947f0dec51f4ce187a6146266ac45f084d1b7e36f8750999f087414f4b15962a0d92666c12b16e1331e2eb85aa9987117c23e4c9f9f8a09c2408c369102120d641a85ca9907336422f844898e7075c4534ae98d6616cc5744c1f86d2207260bc4690a0d30461bb8bf8981f18042fe4c0d86f62fe2604c03100660a2c06c8cd896bb035406b8b5c980b07241cd4c038066008409b4b6196c217325eec5b317b92fbe2d68bee9803122c01b4bffa22a172a5eec12921e52f062df837b0be92eb608e816703592e861e98cd896c3137c39a86f716c12e3e30285f896bf159480f90da96bb0a2c01a8cd88eff1524484877f0e992d262a685c695a715742a48fa88d5b1ab44be4acf8b96294e39a869da03a1bdc34e4a3f8c423fea3acc5570eb110462a884109243174c6b4475385c61d4a484c5bb0aba17ca429c55d1561211e73f85811cf120ee2ae8b08906b3b5439a4833891a16aa413c48d029612ba38acff30e29208e09290f28e8f120c3a346238c46127240ec5ad175911fe283847f0b99204e273837903b22f02408c2e3054d203e36f86fe8fd3154c29147478b6e1d1a3dec06108911e6e7298fa08f2b0f7411385248be339c473f85f11cf51dfe39b90da8ef31644185476d8aba2ffa3afc21d0a491d6e1bc90b48eb308742934757843a148a3a9c21d054d1ba6005876c8dcb20ec24e46c983b2064a35fc1d90a0e2e840c946a984360a9a351c2e5054d1a7680b84968c7303ac31c467d89ba327a001c2af0005199e07186be850701ac141465f88c6306a322c5bb0f79071603581c48c83070c51f4385856a0e12011c0eb0045052623381488c33011404c4173880e05ca072c0e5012d184615a8bdc8adf114c354456d89be33d2212c1cb0849159e1bd90068ac3044448444f986a22e3a251c0df0d390ec60428089181e30340438c03222e30048bf8c170b3e0ec20c2c5d9030a00cc0c180d719b2072403f423380de1864119861c88ef0db4641443d80ae10f2236c6010bf50fc602c822a876714c40f04365810a021c1b243b18a62151442142958aae0d5c31d422d8d1a003c1f942078b4e15020fcc5a9067d07b623181e3859615c20f0ca530c21069e2a5854d16910526202878e8287157456a413995a61524567404f81e6013a082c0511f85040e28b803681a716cc49085f281a307e432040c1822242fa059c36d19a901960e5839c809b07c412140298ada03642b7402780aa3f1200cc5310ccd002e038806f00520ecc00c800b1a7a034c060847d080a01c4752400b8016057c013404389be06ba013c06f005201c400c879b1986353c7f182670b0e351200cc0290f360ecc00580270032101c200803d0086057c0598071019e01cc0128ea11d363aa475381a70ba6099c13081bf1bda3a7474c8e9302fe06243ca4043880e100401e807100e601940af8ea11d363aa475381a704ce11646f68e9d0106037c156911b213e185c1308e9903ca025c09182068033009c038806f005215841d9800b16be34f46a881390c7a006440780431a1d006622c807100de030400c81a7183e1a8c6a484331a760f0c6a681050316130420f86e902e9010e038806f005215840138b5f07661e6c31e8d510272116469e850909fa002c02180e1032201346a981e300de00a403880731a820ecc297845916be15843cd80d10182040c69f8cc51a8a0ec4175410380de00a403880731a82)) (q (ReplayFast.packedGroup 6 0x1d9a3d6c0c900560d341ab814f0f59203606580c900562ad40a7839510192ad6047834f0ffa399c1ad8e70901b21241ad880c9093023c723815d1c4520367148e4c8ffb032c064863b07351f76047808d03aa048c71a8e4706b639322bbcd850aee151c3ee834d10991f7642085770fba151c3fe88490a9620323fec0cb017e022c0478d0b0bca3a6c17547dd8aee21043e4c54719d115de42085470aee143c3ab879e8ea7032c05f82ea8aef02fc06585771b0a30cc1754577908236143e480cd01960324045808f0ea6087415285710bca0e542fd857710891f26045808f0a8e1e7c3a9821d04ca0a942f285d5019603241ca802d04861f243fe87dd10920ddc55a4d579aae43fa6c2c841227e1e7a2bbc0cb019a15dc01682431b0a14bc6c5513f8116023c6344d8b819603342ba80cb005a090c6c5852b108930ce045808f0f3e0da4619513d848244ee2a091398b4e0cea6e2d0b3214536166e2852d1b09324e01a80330609108624784ca82fb0dc4054817d02f600dc21091531925108621082dea26f0db410c829e82430bd4090830aa14f0de48538fd2a26b2e448958cfea267101462351318b5e16b41208558a25f15142ac512d8b5a12e2895c40519d544a607580e9192d449665f853ea1e710cc07b90f2a247079488fc2ad017944765c8826116ed446e21b83e4a23310ec5305115848609b2888c8d1025221e267ac3771f3e0e9c13c8cf4a1f30e4c0a85041a08200da365c03b181517de1d182af0d9512a62de84a90bed37d688890f91be9444e1a38744a22306446fa4ab59ea614bc79649d5956a28b41c089d48767116c1d9510f81be01ea884c5fd00513b4e165828a9c07181482c85fc9bef37dc0c7818b1c0537de6fb81911da543fe87f8de0a20b38ec0c68e4ea1ff39440c68e3c9beb38040c58df4a1f3063c76840af808a02bc30c431586ce0c541df4175820e05d287bc36b0355060625f8180a1e7117c23c4e3382ba38ca714c15d1c51156e0c2855aa1e3030c06b84789c370bdc1b04d1f9c36057468f4df3810e02146f942db83ce0b6a876c03500660c141e650eb82b2376a81cc087055640e2472c42f08f122a647281df115143a628785510a453fbe0888feea1cf014409b50df82aa054c06190dd803a3f121fac00d07ea436e0078aa7802a1af2474c8e9154e075c45748e983be075447447e98a1e1fa286cc17104d9435e26a84cca1ab04240a950d383960552868cfed2049432e030822aa1930d5411090c9063217942ea50c98b4e148a863c5150a81317e2ae854918bd4316277827ca1830d9c86050c3990a0d5c2ab834d0c6a09ba1a2c345203143061a2874488f710cc23d46d18b7e1b4285cc5310a5a3daa617c5bf185e401a605c067181542d622983c707e51c760e1871ca14f429c3614c5398a61592858c3750bf942b6074807aa1533fb40c950a78d62428a270c16b09c142960958ffaa0cf0bbc83350a385e20d82253c483094d42862008f8aa13305641d4509582b605646ba50938b4e0cfa848cd810a62367a194c2f706ee0ca2847c2cb21033084145475386d21d4a1c2c1bd07093abe0548eae84530dbc11450798c1630ea30cc0e30c313a7e3009078994313545d24c1d89b23a7a173c4dd194104fe034813e850f01a414342358a623074840823485bf0b9c16f80daa107180c83ac4d50a19312665c82f118911f0e30187c320ea143283ec1d520c941e62fc89fd85a217f23e1c7c313da11c430189fd0bf20b442b8890514261554806c21d201927f660787c3943a27b44f0854d0f8627f48418735203a136c30185d720fa24141b6837112ae22244e387c5824615923e1c9ed13c2136c30185d70f8a1f0c39c86d505a212c44fb8e49143a07242a68ba50b9a281c39a84850dee125c0949078a11301447e250838b6e171a5d8c36d176141fe2b585fa93d727ac2fd507d8bda16bc509507b8256159283cc9570b62241483bc36d0bd941d626d89eca0e716141d65071a04a41be7f68564a0db180c2eb85eca0cf048c63544218842132a832c485024a125c7fb9024a0b30e3c1c680da97c32f847e95055854e0a9416f828aa0a3016c02f81a4a09f0234826c08b0355412e0458091088d41160a5833ea0833c34419503b811a022c0d250378cc641ac65a400381c6000a81ac5270a4614441f050338b4e0cf2814c36b1409409e28982170a4540860d781ab02162fd280fc05f026d28865108aba819f023481580cf006d405e1b781af035604b480b46158f5a35a47668d28816b02d430a5017811a00da807c5e5035d3f7e0488fdea007176478690029d3f05f474f5003891216aa7f8c5ed221206aa7f7c1c702a13fae0308fdc81cb011c0724fe3839240aa119c233035606bc0468cdd02162efc02f807f1fbf0f2c01b4fdb85920a2a66ec03500621764815905101ae337403f4621867e0cec0e58150861318841844b8b8b7e2e2a510ca7506ee28827e9c37907511b4665786d1171527660bd84cc939327244ec4fcf858214fa4dcc37913713f2e19f8fc1822a16aa7dfc0c501860e6a7d4c403081e367a7d3c5230b4e1444289831f1f4304b401b4f9d85fa0bfc01b4f0d86023c32371c05b0dc53c5606280c70aed3ab62448eac9e1b0c0c01b4ef99aa612946e14e058b6638124ecca310702276277bc48d0606) (ReplayFast.packedGroup 6 0x191c6eb844b00d604446e780850566421c6f584631bce378c0df84c120c5421e22581111b9e0acc6f38531037e30f246dc537022204548068aa71bca117c26988db1f9b43fc68648db9b9e40346f2845f1bc6379c2608deb1ba206940768dd911b609a42a148db9ba237546f0853103a6236a71ec17908a612fc71cccd91bc533be66c842709ae1332553c02500561a4c06e900d01b611846f2456f954e0fea29bc6e71bc22e5c5cc8115022600c4121853b1bd604446e782b319de38e46868537201a03a46f28dd908be09446f18de71bd213042b74df58516375a29bce390a6e3432677cb97173204540898031048614ec6f5802500561a4c06d8cef1a1a38f407d8de499df00ac012869301b6037408a81130062090c0888dcf056614da32fcde90496374a29bcb97173214ec6f5845b0a5202142d585371bd2101c51090868c2f379407d8e9a85670acc30b8deb05623a5a30bc2b305520404018861708c2118c6f28de11bce378c32f824306461b5c6778dcd094a1c747e690b499df00c415982a90cbe090c5cc8b97022a0ce46ee908f22351b5e2028cef1a19197e30b85690a52118c6f18de71bc20acc154810100621a4c1458dd7056a37741cf8425064619046e6461785660aa4012802b00621a4c06d828b1bae15c430b8df48a7714ec2d542b39baa0acc6eb82a90c8f00c414540c18552114434980c10666373c0aa849f1bc2101432f8de3098242d436b864709f617bc1cf465fa17e00cc349833302aa03048a08dd90cbe37ac15d824d1ba94506158865f1bd5362e6c58e9aa27f070c6f34237857612942988236a27b17e42f185e5035e05fa88dc2b51bad443e16290cca0730e8c81c500d81de3742771c3fd0e5d206640c8de898830574620481984d643aa349c8191bb21a4c620cc411a1920660618ee31baa0ab440c8de90d2634347e280530072374c0f28e47017a082e10586809c8f14bc6f048198d26285468646939c8e20646e68dd101ce071c6e780851bce3b8c6ea82b9201a37a403581b11bb6378422c868d0d26099c1cc8dd8a01b403487fc0e71ba140367e08ee31baa06c46f0852f080e0fd415c8e46851b0a346eb4fc19bce3bc622c8de09dc7374477181b102ba039c6e68ddb0396071c12a8247049a37746e78de71bd2374c6ec82af010a00fc6f0840708b2302a777c0ed1ba13bb612a8dd49dd712941fc4ee39c72343274dc8191a193a5e7338dd897c32f846f44e67849a376a723cddd039639166e88e3f82ba373271ec24f0b02376271cc2531bb519461338dda846f08dc3288cb48c5711746f346178a7237a406380c3018a02fc30b8d0d01f6362c6f285891bb1185e0f38de10a7237a406e803f080e01ec315820b8c2e082a71ac1131f812fae07e8beb1bc938a60ae8e23829e37320abc49f094a055a6ffc1b91ba10ebe1d78dda9beb376c1238dd29b1701bc07c80da9b0b06240bf4d7f836e0abc3464d1f810e0ad48454beb88a2379a1e6c3cd17d50cd66ed83351b9933be2018a151bd103c6156844f00da03c406384631bce378c0448dd1037213fc34686ed19de0ff40138dde99df113c237415782ae373263ac4591bcd1a464ec85310db2410c3484c7181d601ea636cdd9188309946ed4be78a5e02f2373c3351bb515be1e3856f0dce42145f383ff080e377c0e68d0c987b021c6bf4c3198620ece07882bb080a0eca618cd0d04be376a5f0c2551bb528865108dd0956b0444537cdcf037e379a510c1b30ac2373a50dc0191bc128561358dda93b314c41e1845b07f527565c190a2813f0dc404f81ae93a737d463a49c993aa29bc1bb8a1a938b2854557837714d527064e089d3070228aa4e0c37b06f2270a4dcc9d506f60de44e248f79392288242cca8d115a04ac4ba48559e1a0cf2428c85110b204a442a48518246049447b484989b22762422cd0919d614c4636480d80b616bc1e5911a90132024296852f19dd2026638852b18c1200e466812910e91ff6094812510f51c26242870909851fce1bc837b13811fc62008f108fdb03ec84447e386f626e23efc9f9149e0ddc54747dd880a0ff46dd47b7803e00d41f147b583b240921dac841076a1e7a3d6c24104e90ed61da85470f5a152480688088f5b15341da47a584421fa224bc485024a125a3c2c08b011e30c23b5c4dd20d91b2e2f185e5209d0a0601d8281221d15de2d3853c876b0ed4045808f18621e7a1dac577076a21322b9cefb02ba3aca1dac76b019200ac2b9814f076a30cc065801b011a0e5462081310f4a303c3c286cb02b63a5a3c2c01b005604c43da87df0fba1e123d2c0910116020404688491b9e38fc71c8e3d1c6a037c01d82b5036e101c2298c0a8ed703240158573029e0ed461980750116006c0468c3d0f4a00ac00d808d02621dac0918d1f1c691b2e1bc837b0f6d15ce1da8547186603340658091011a342c1a787fd227a178c30386010ae6133c3d688450a962144048808b0102023c046855d1dc63bac7768dff1dde0ad41bf845301be1b2a3d6c08d10061fcc3f887ed0aba139477843b598820ed23c7c2f117c11dde2a384070f1d1d9e06580c907290ed63bb801b005604c4048808b011a1d9c6ab83b50a8e1eb420387e30196022c01681d51ba2392c06f803b069e2954294852f048639123b3c01b005604c42a387ad101a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c0378d0d01e201c40398dcd21fe37546f084071bb609646e981e5007e01ec314905720c202f405d8be081e303c46f583b500de1a4c0ab8dd5051a427406d8dd71f9a0b0c0438d791bba42dc31581c51bcd055e1da806f1a1a1a4c65f8de1048a374c87f806f1a1a101c01f844b00321a4c03d862920ae379c1fc8eeb066a055a146c2bb00de3434225828d1bc20b1e20381e0851b01bc7e640f1876a01bc686869300560b146f280db201a118c6f08de30c1e1b648218a55007e374c1228dd51af20a32037cc6d01e2379407d8a151bd20ed46e8806f0d26378416383131bd6118406d82cf05960b446ea8dd71bba35e485b869707310c4e50a857f1bd10b1e07d8a151bd20ed403786930a5e14ac6ea8deb059e4332078ca150b1237a2012cde11baa00946e980f10b0237aa012c2ad00da403422580190d2630c46f584631bc6379c04483c70dae37fc1fa90af0d1a422c29790430c5242146f483f302ae0c8c29b802481e30ab42318de31bce1b5c044900d089603c4686803f1bfe302a159c15d066907b606e807a83c707b40448de280d7376c6f48eed1bd208dc6ec8ddb04d634341568dd11dde38fc230806b00321a4c5cc8b97029e0544159832f095a375c61c81e28567021c00c8693029e379c1918ef1037242ea11bc6511bd1045624f8150805703f488740199bc231d400c8de6804b098c6864019846e375400c8eef1d2d006600c8dcf004a00ac1918031046e37541668243172e2e6408c81170a760b1c6eb80870a5204546e681c31bc201a4159864922423bac1d790eb1ba10b1e5f28b8f153900ae11b8dd5004a0b3408a8dcd0386378425282b3020200ac8348087222e375a015cde11dde2a9c2bb8dd9062637aa012c2371baa3784012802b0d2613ec16380dd201a3bbc6f28dd9221e0b046f58577062714ac1288de8858f37746f08101022a373427d871d20d608dc6ea81c3094a01a415990691a3e375c163831289f708dc6ea81151b9a070c6f084a505660c8c7338dd91bb63bbc1298247075e34346e9803f00f618c432f8c0b224214a46c943af84aa094c6f484071a1908de11b8dd0862700c40438df4846f08dc6ec81151882373211bc1151b9a070c6f084a50c8e34346e88313103107de29881bf801a436c1fd40199bc204546e68069056602140dd81f71baa00646ec81bf1dde14a46f384a508b21924890856e803300646f581151b9a00ac34982c5154e362c00c8deb022a37340dd80851bc201a4159844b08c611843248de31bce37948908236837f00646f581151b9a06ec0428de100d20acc6ec8eef1f82192489081bf08c611846f18de71bca08de1e384a50dae0fca0dfcde1022a373434980191bd637640df8de7094a00ac01280db1dde06ec159808500d23f04324865500663c542f784fb097e130471c41bf9dde00646f581f71baa04546e681bb1bc20acc080803301b20b441658ddd1bae0c941ad81bf1c7a185a00cc1f71baa04546e681bb1bc20acc298845b003208dc6ec8eef187a0c9450d8ddc846f00646f081f71baa04546e682bf0586375c6ee81eb064a08dc6f340199bc207dc6ea8531022a3734349864100323bbc2bb8dd9064a0ebc6ee40199bc2116c0fb8dd50a6204546e681bb010a01a415990af0c92410c8908c3d003200540a383fa987b378422d81151b9a06ec159808503ee375429886ba8c83378422d81f71baa14c408a8dcd0376021415983230d7615de6f081151b9a0404012802b0d26037480680db1bca117c6f386411bc507de6f081151b9a0404012802b00621a4c2bb81f701ba40347778de51bb20b0465f910f0486117c6f58de7064609446f18de90a5619020fbcfc1022a37340dd80851bc20acc0fb8deb1bb609541298de91a1a14ac8b141f7810a04546e681bb056601a42bb8fc104fa07dc6f0810100620b3c12183230e3a379a5f0ceeb1bcd15de2bb8be08c2f378408a8dcd010a06ec08082b31a4241a22bbc1671bc204546e6802500561a4c2a38577059e30f4225844f0c2e036a61ec11502ce151c2bb82cf154e14a408a8dcd037602146f082b31bb6094c8b18d0c8aef15dc29e85a502352ad61ca8b8f073d286e16182c91bb2375c7778c3c8cbf0acc31a8dd7010e302a323c1151c8914de03d800504610b6e7338dd4837f198c85b81eb03670c9411841159bc204540d98deb059e37540df82cb1bae07ac15982c51bb202f42978de905a237746ed81111b9e0d6c77782611ba614dc16d41bf822a06cc6f582cf1baa01ac0888dcf05a237741658dd706b60b146ec8eef156a036404282b3020200cc34090b720be38f484541b3837e1a0408a81b31bb20b046ea82bf1bae07ac50d41bf8222373c08a81b31bb20b0c6ee82bf1bae0d6c1608dd503d60acc84b910a836706cc6ea81111b9e04541668ddd058e375c1ad81bf0a6f0e8c6e841bf9dde0b6c2bf865e83673bbc6f3845d156a01ac0888dcf010a0acc8459085215e410c3498de10a62006435d801506460fec24f8154822b06cc6f18647022204540198cee836706fc6f5802b004a1a4c32380db01ba14dc6ea81111b9e0acc01884571bc214c46e881b3187a37d20dfc02b004a1a4c32380db01ba14dc6ea81111b9e045415980330062379c0df8cef1bc611541458dd7187a236e29485708c8f378429b8dd511b6) (ReplayFast.packedGroup 6 0xcbe19789b31032200a197c72d10061c5c40c89b3130a0cbc2dd86aa865f19b40c389a703ae0cbc4d084d7174a059c0c9812513211ebe3d7897c90331c6439b85b30b85200e0c389a70f2b075c353c50708d225f230ec1f31da5170e5a4897c85ef0bdc62a43ab847a09042b841ef89b641b20c3c187135623fc05e89b10c0626d430389b30c1625cc569837912c5061e0f789b5075626cc2d989ab11fe26142d784db12c625f44c88b490e6a1cfc37b86870b8621dc0c3897303aa3f4a2e1cfb30bb226843d4811d0f7d13ae287855121d2358c2a043ab8d4e25cc0f789b5096226642de89910b5a170c4d588ff130a258c1bc84eb1f6621dc0ea812520361bd437f8fa30d0e0eaa275c59f0bb21e544d084eb0c3a3edc67e46a7896226640f789b513561a9c47f89850b3e17642ee8c9b0f2a26847e284eb0c391ebe2a586aa8e5b1574355cc8513611a9e4d585af11fe200c62646778b5e3eaa1d5c5f50afa0eaa0c3c1871031170e23389850957136c28641ef90061ebc3d887b3105a26cc6078e9f096225f44c883751332120c28689851c9206c41c9838f12ae25cc4b185c3028e0bdc19586a70d561a54358872d0cee1b147cf81ef09560b641d382ab07d61aea416c82d12ae17f42fc82d107261ec43d9850d1c922612416c5d70e720dd44d5881911fe26142d789731f662fe40ea8876903326ac3fd88fe9007136c4c24747824a1d1a0c3c8770bb2061c4b1816b13411ffe1b482e3199d0d362a8834c8e8b04ac0c947438aba2d422b9c5731b351c767848ebd02ba36a238ac4d708460f6c22346fd88c211f2373c681213e186236bc33b21f20cfa35dc08721791ade02f83e28d2f1764672469383ae0cd60a383348cbf017c7eb8136861b0bc418646518aae0d32324cef31d5605746c0464784da1906166824286930d243a2462b8d0e3f4a30bc2e9077d15de0918129114115be870830f0ad3048c09488928a7715a42fc453786de3b1228ac05f18060f8a281c01f006204ca27dc031006a361c5ba83e2820704bc09681028897017c394442b8aaa342a1fbc803024a048c4c743f58dfa17f21d9c377070229fa1d7c45517ed0d160878c00866b048c0b08e2b1ff50cbe2728bc6834f140c38a84c28273069c09c4325995e3ffc5e0431386da3e7418f42e78bc6112212cc367218201741a2423184b216d459082310b7228046aa8b1e85b7075465242cb86e206a212cc25904621b5212cc2310b66096459742c78a2a14f212cc5b30b7228242da8d55166508c6118825885670db45c942598b662cda11bc36d0432444a118c23704622c8c12c828d89b62b9a12cc6030ad215ac2dc8831105a281c39c838b07260dd454c8ca503aa143446e82e7126908de2da8b3084631534564422d824a04a443841f783d6231c091898883d70494094886e83c7182c1b583b883c3071c7d241a38256055e811849c822b16c483b410d8bae433c1cd40ff8882111c078c0f7015503062f58c790642043402b81a3026502f610e87e8817304d430a4073886e10aa038c36b077501be2f1900e804b07240d2401988662e740108cd4802b03bc3a1400786ce0d12000c025000e03740378d0d00ce00643498073093e005407e8de51ba2000482b80711c520acc6ed8dd5066637746f081b7057210141164071800e2fac00a4001802a0b6c3148007002a374407e8de500e6127c0378d0d1bc2379c22781b900020ae46ed80c11bb900566f08dd901e237541568073093e0454314905720c202e407f8071017a00541fb40ff80de03fc00340b9822a18a46ec80f11baa0ab4039849f00de34342028de500e202e46f341159bb203c46ea8073093e379c15684591bfe000600380dd00de343403381bf00e23794202800081e3006434986e7029d000647a8001017502e622c9057000e03740378d0d00ce0fec0078dff0d1901ce00c869302a101ae020840b18e100966e6806f1d35001e6f080190d26001c05c8024800f006434980070646388c89f8114800f04540038de500de34340398eef01e237541568071058e01ac6f581e10802377c0ab82351bc6070622f88e482af0064349849f028a055a08ac0190d2600960128115038101c62988070838331d40038de500e603c46ea82ad1dde06fc0fb80718a5e01ac6f54025800e379403980f11baa0ab40378d0d1dde009429480711bd601ac63a82c680e301cc0788dd51b9a0ab4777845b1a4207da012cdcd00e603c46ea82ad1dde00946f5853108b607dc42181470d7500960038de500e603c46ea806f1a1a01ac29788430d6e379a003c07301e23754156806f1a1a3bbc34983b3004a10142278deb03c214a40038dd7011e0b2c06d80711b9a44fc0f180672116302c47a90b7000a051c118400781e237540378d0d00e60ecc6f58025000e377416881c1227e37343a0808d14dd07060788dd503d6021c227806f1a1a101403982ad1dde019c00c8693211623d485b849f0462051c0ab400781e237540f58087089e01bc686840500e60ab4777806700321a4c003908b11ea42dc24f8231064a055e0a88dcc800f113c0378d0d080a01cc0788dd5055a006434981c11b9a055c118868920c218a4856800702a2127c3ff4157838237341918a2081e301bc68680190d2637441598e2880e701cc6ec40bb880a31c2039c23705b6)) (q (ReplayFast.packedGroup 6 0x1aec2a6856e8d77048c447456f8b9a1cf433d81df0246141c234888e89e70db41b8812112c221944ad81d908ff11a42a6847e898717f444e4457911a048c4ac43a581160a821bfc7fd11a6048c4ca411b8296046a1afc16b03d704ac3a240cb81963c340f5430d83a613ca10dc20f043600da0e9c88b03a622ba0f5d04710a9074e1c0887e82df25b4832896a8243239c1b8836d0962074c0f58121061a05bc46f8a6711a20e0c44d416f8b66172c39a901d0ade05bc4d8889282df16cc2e5873f0d0e1cd4358901d05e20de42b289b30a0a189c883835f1c0a04a40fb816f03b613b415881e70ee21aea186c87910ca16cc2e583790e7e3814343857d220d04860f581d309620db4473849f024207541bf83a512ca0c344af43a583aa419428289a286ff264c282895c82430754091878f074a28fc1be837f024229343e78a450b66172c6b28bff0e6a1ccc39e859305ea19b43838fa30cb606640b080e3050e41a46808457098504861bf837d147e048c0ea878f159e16343ed8a3b14be1ea437a86ff1f46197433f816502c2048403c828720d217cc22b8708874b048c0ea87b90ec60ea452f86c30dee1ea20f5c1d30962239c1b685e503d61ba4436812b159e22b42fe837502562b3c47381d5101e297c2b2869b0d42407459690b30ce21b0c3928199074a09e404982d518d1203e0ea812b101e1ea2456ca7520fa2ce2436c7b906ea1ce40918a4f16061fe62b281d521a11ee60ea81230ec629348388b008ec70ea436186c5203a1cdc5b546e98dd226544bb89930bfa07541ba854d19491ba609286e912ce257c2fe81d5092e0dd440746e989fa1d8c2fe83750dd241f44d14763a0fa2692374c6e90462172c0ea8b528dd31ea40b586f50cea42cc39e8b6306c107ae0e984b111ce0dc41b685eb0bca1ba40f5886f10f621e4436886510d217e42fe82d10ec61ea433a873d09891d8e26283750ec61cfc34383a902b221ac2868e49072630ac43141eb86da12c41b888e703d6233a262c54d0b9907ae27e84c511be225411881eb1e1d131626289b1113513161c18d2514cd0e0e81187a883a712c4473837106da0da40e98383114222b46928866870717940be83831a0a2a1c5478a25024607f62fe82f102d615941ba81fc870712c42f28a9b151a299c55d8a310f5217f40b586f506ea37120e9c36906da0dc453f81d312da25ac4ba830d824a2ea20e9ca7f153a2a6c5468a6714621fe40b58485092e419437a86ff039e074c7f990b30ce619fc26384c52146065c186845507061ee254eca7f0b66048c7878acf144929fe45188a1115a2f744334a6f8aca07548544a67a222049409189928c97048c50a40998c96026252ac3771c35222e1bc8377111528860ec8fd29437396484a8ea8942b07543c74a099d9e3a540ae8d5893d3171425e49b395d2255a3a2d06f0e8923a62ab87568fe70e5c09a856913660d642e987f31396299c51e88e9138b3fec72c89c10d411fce2b489b51c9a39643f187f313821b1c83949c18cb619ec0b2840f0a0d26d60ef81d5112d26ce1cb8e4b1ce223a40ef87f2936315a456749a794d22aac8838b4e934339c477d81591d650ae6128911705410ad615c82b51e5106ce0f286e70365239e2f583711309162e2c58aa303aa239a3adc2050eb51e9e3d384ca9333062c7e9499187aa068a313c3790c4d261664c897d923a2e924b9c9c11389258e0b384cc92af0de485148ff8b3a168c2d4908091eb169c2d185a91842445c769853e91cb16e42d989fe90ef077c28241b3857206ca421c4591dd520c62de8d168fbb100c3ee442188461082416c5a50a81000e0de8002903b03f437e4819889e3b8a402c0fd0d1d02d682e80b488f7117c23d472b89b61caa401c6030a751ece0418df28f63155c86447af81ee44623cec36f1f4d1e561818fca8e5b0da482a4235857608d2119c5df04651cae3058c9a8dbb017480946bf855a2f9a353c8051ecd162e0eb81df115514167e991012029061e0ec879c82fb14144d98d670a0a26cc0c389a702fa25cc0ef85cd0e7a19ec35345058a0a26ac47f897d0c02061c4d38469017a26c4014854b0ba218044da855d0d7e162c16a8557043a1d647cd81cd04ed1afe0c389a702fa25cc395867b16dd1ab62738d028a0b14144c2462b86ee0bda282c6ad12fa061c4d3846912c616b40be897303be23fc7d985d70bb226d44d085050c561c7a356c877030e269c0be897303b225f423485070e2e1bdc35689991322049424b86bf1342059c60946ad830e1aae24f84b48d53097c29345c389ce34f45dc9010865f15ec696417d82fa061c25a417d8d5626cc6b386ab13662614197887702fa170c4d088ff06d602a45b089908b87181435589b3065e21dc4c284df091213344b185fd0716059c1ba89570b861cd43588e1a82fb23fc35589b3065e21dc1b58985136a1ab44d0848910923ab421184df099a27a43d887b301520b7c354817c8d5b16cc0c389a709ca1ab2355c7af0c1216b41978877130a137c1b58187134e25f44c886ab07aa26ac2f684110bae17644d88029136a26842ae84e51a0d1aae0c389a708d218242d684df06d61aac36e841700262072355c6f7092a2e7c4d0432f930a061c4d3832f0e2e1e52197c991065e26d437b89ab0b5e23fc7e884d7092e26822e1c5b90b85) (ReplayFast.packedGroup 6 0x2d5a075c6df0ed902660548c82812708b404c837111e6048411688e70132024c27980eb14ca048c3fc8b2481d703ac049822d11ce026427981d90bca048c18485650f1e40743928b3881d7239c04c822d14be024c279849f0bca05bc2c982ef05e60bd409181d9030e0c3c0b480eb0d8d05a609181d9030e0c3c3ec87db200a0eb41ba82af045e1c5c38c866d0cb2064c0cc816102d2038c0228cb520d20a1c32681a70836184a117c1d9172a17f453a40eb8cb619c407541878d42407433d8725172a29d20b7c1230fb207641858e2d0d42407432d86710cf61b0c0c98199075a05a407182af147640440b284e300ee077204cc09309e604841b8836d06d202640c3816f03b2179409a81231c960d3c1178309137628fc7fd869f149d0c2609184c2845f0d846c786f70e4a1fca0b7c18701320dc42f2836d02de024c279813508ae0bbc0ef8c51119a224c2e083770832401471683090d621b140938f9f0d2a0ca4117827e88af115c4408d0b0aae232a22bcc5105e221f42b4834f03be392a20cc1df0d861c942d9418781260264473837106da13cc0c3889505e2231c09a81df025238b47258377069e22120c3c09906da0dc404984f30242239c0ec8187148a04d40fb856f069e392a0c3c4f30256026404981d906da0dc44738135030e28dc1788e2d1c960ddc1a789dc830f0db41b8813509e604ac04c809303b2392c2e981871cb10266473812106e20db404984f30132235c57e8a5708ae2c7a04cc099112e291c095813503aa392c1a78ea707060c2a04cc58f02d6048c537409389e60484473837106d217ac04c8a29152a22940b58a8920f604ac242869b0d423fcc338867515ba065c24d841901260f542238a808133239c1b48099152e0264473836906e208b454d8a87144e228c279845793221d6204cc09906d22a2a04cc36906da0dc42798585093e115c3d486ff0dee197438b8e071b1e1bfc339867f02521594187809911190e0e62187a886c3075c832416f86da05f4090822d06e2239c0b784c506da0da42f2838314622a6c178816b10b22a34357836106ea189c55285fd15751abe35986f90f511a7e80e8724898741bc3da43838706048411688e702de131453885e50aca1a6c350901d216619c436184c302d62c940ec8a211672159480e86c30bca42c41d444c3a146255c36483750bfa2d121c1c123098905be34f816f098a130c09083690d5e048c35d838315111aee2b286a10ce2075c81246af8986131434f816f0ff21314091816e8d3f05bc26284c302420dc41b683690d3e048c35d8555026a291c3d481d50dfe1abc72c46bb83b2155409a8e59030e28d424b86ff0d5f1a1c839418788d2061a34fc457145643a4208820507aa1b94512416f898a130c090836d06d205bc4b0895912b61a7c38b86f7092e257234fc1d9182d05be262812111ce0db41b4869f12de075c0b7469f86da048426284c30bca10ac34f907d13151a7e0b581d90d3e41944a8469f86ee1abc52a44c38bca131409088e706e20db42158555017a04d40fb84c30d3e257c4cd897912a607641bb8e5907522704363469f8d3e295c51b89bf03b2271234fc565203a1b0c58f8a0306ee40122b7c2f115fa27c41bb8e2c89870da426144c5845a0484473837106da0da42f284c5112a237c45188d710de0bc4215888506ee07dc71644c586e208b42b785e5085613122d9c8931fa6234a262c36906da0dc409084c50b661a7c432886306ee077c43483a90d8e19ec60b469f86e202f434f887d1c0e224a34fc2f118a2232a2d9c89710e2163e464858582520e0a2b7c0bd11d91316446886705e2219c62888a0898702f454b422d89e608b426185650cfe1cfc26284f3098608b447383710bca16142b7858f0aca4074361900506ea0de42fe88be8b1f159480e86c30d4219c42f2869f14421ed41ba85fd159515be473836906e21614261822d113e15bc53c458582420da453d84f309860bc411688e70b0a16cc0b5858e8b6704841b888b48b1f08c4635458589e608b426185650d3642cc178836106ea255c09085e50bfa2b32261c12114c613cc1168369098616143cd89b68b0b0dc411684f306d2130c446849f0646161451685b5106a172c39a873d0cda196c075c67b0133075c0b281610326066428380eb007e026465a458586d2130c05e8a2a8987239c1b8812109e608b42f28585112a26d43b183750b1e31ac2d984c28b1f163c2e5873d0cf62e54261458589e608b40ec8585075a2ffc361858f19ed16162c281d90dd21732337c7e31479189e3d48ff52011061e2c281868adf075c812866f0ce61cdc38f85cd0b06141a279c36d02f908b6473837106da08b431381f6845b0db41b881210ade08b4279836912d6077c43b89950d7615244c780bd1319189e2b7836d06e2048411684f306d2049443381df0c4e21ec35d87450a9221d23a2c37106da02f43b9422d845a262a2b7c36906e215bc2bb47258d8642c480247098a1e1492313c4e50c4d1aee2f290b1194915be1b8856f02461aec38485cd0a9a22da384c1df0e7a1cfc33d86870a0e161c1d646bb825215bc0ef81230d7616d45ff81df0b6a172c374c73d0cf6161c28346bb86e202f4466456f82420dc40948123119113ce090837106da0da422b84f30ade048c44b456f86e20da41b6845709e6))) (q (q (ReplayFast.packedGroup 6 0x328425e48af9fd2331a453c5c5114e040c5588aab0b1e2ae462f8a2e914f05f44578a8a911b38bc4944869911604ca381c1251171163e1b785af0b1d11de39c86030f36035c381422988ee08a23f1c125025221a2160c2c104851dde7fd811d0eed0a7e14f82a70c6a436227dc6030a1900b601684fa87a716941e9442189ae1082119c5dd04651c66301887e8d47144444644fb803e13ea32ec0ed1afd00560dc801487a70f4c67745c9881e44aa2a1c54303aa31cc5514543914e077c471441b9a82217a1decf611ed60ff47b9431f80be1cc2051c0a30d450ae60ea8c8c83df3e347ca84011b95040e38c8219020607bc1a887e305c6150c02b8051057209b20f7c1030e3208dc10c836d017a19743c2874311da099c1f383bd054e106c1458ed3014e03540f7849b063e10741a284ae8937169c2a241ef846e0db42d8849b03de17223a1c21906da0c3c5d882fd0dd21cc405385f5854e17d415246e98d660f9c2fac2dd0515126e2a482370935150e10c83bd222e150a2e4cb17155629a450982f71679126e24d85c90e661cfc7d18687134e15f44b985f5169d150e5d8821904da05c47e28c7f018a23fa25bc1ef096d040e38c821906da16c432e878502060c3c5d888f50dd21acc010873082070db42d885c50206138e0f784bc820702f42e28ad10a920db410c88ed017a431c48587850dd20c7c081841b097a138c15280a70a85138e14580c505ba422427141038f0a08641f38eaf02060b74290853e8a870db42d888e70a851ba61b685b111ea1ba43a1490b86da16c41f180a700be0a9447a831e91db086488b824d0779239e4858fc508d618f40a447d982e20a9a32ec65d0e331e9449f44d18bb2134424487d886bb0bec1a38241067e16c40a5835d0e3123962a4837b05b6217a146c4d5051923860b68d4291bf180c61d48c9828e2e2a45fc29917c522e62e58bff0e6a0b543368d15054d0eee4f583ba913b075c283489b88c22ad23cdc739164e1b5232ec0bd15d9188e0e585fc89c7138c138454d93722722097c12f043e08442a6412f86de1f4c190812f0e8515361b7865d0e860c6a20dc2fd083515262e285471192152409c854d11c216e445f87571f72169c1ea82b3023a188c46f42298f1e148c2d382288a93232445f854d1136237c4648ad1043a151c29383d511721524470879b023a1efc44e48b99192238417788b88f4f13543d340ad815a0a7a45cc12b1a3915262a488b891c31f242a489de91bf152456147778f7e2bb20b9c77702e636cc2048dbe91a73ea46d184071ecd23462dc90669193351405e88bf8a9a247a45bc5af03dd22d6389817b07e91b7e30186de915f16e41778c6e8f4f16943d386d4915b0dc45ad48a58b8a12e2451cec10265228602c805d035d227e13b833104e122762a48af0913715244bd47c98f9215242a68ad48f931f246a2489789ba182c7f348958442444a447cd251251088e1118213006d0a8e0ea88a8815b02b4151488d87b63f7237cc52707b61be2445cfe91d8121fe1c985fc90fb3fa477b487b89aa17b243cceb902ba368a43bc237127d1e563ca86208af3160c2bc8d6090eb122c3ec487186e221b605484df0355219617190d9102101c630580708fc70d44187466f89b604521d9c66f139a19bc1d98a228cdf19bc1bb87e313c91c1638284c690b344242fd485586ee1b6a424c2dd05ca036a41ad0f10a19203e06282cf193d202e87883f48f3f1e7c3ce47139fc61ce222bc39108ad0bde1bb81df0e260bda359c3710d651ff603783f5004a17f23fcc1cb095d09be139826f00aa1fce07c8fc48fbb30ec06d80f714091f6e06b85708837140c18f433583aa0cd2005c00b08350f6600583d88dbb002c36e421b8016086a065c00b01950c4e005831289f7002c27d434580160d123ecc00b1c85040e00581028f77002c7f243cd80160f32015c00b00551ee600588548f6b002c5b347a98016380a16fc00b05bd1e7600590588f1f002c3ce477180163f7a3b1c00b20051d1600590168e87002c7ce47378016392238fc00b1e1919f6005867c8e33002c71846f980162dd206dc00b01b500de00580368dd3029c15246e5a1ae3a6426746df89121ce442487028db7075409187ba8d73180435c46c99122133a363c00b1006380a24bc16b092e2df470d46b98bae4002359c0a90549124e01884928d5f002c746469f89722e942b08c988c23402c28341e7808a079c04b91030c211976005812f1f41193608481508c8738d40a8400b8016202a313c4dd170d170626d8b868b6f182c1b583be8b67113c1f9458f8ed612f22c2c2ef1a250f9e1b883e6829305246e490a11f2515be125912e8ad30b2447f414982921f746e14513a1a6303a0f8c51303e2148a279c4df0891063e279818f031a3952279c00103163822271d117053d000e0c68002898b17842f483be8987024c15343f988b60fe224dc5b711c90f666f69040870b1b4c32183d8837b06f41c2835b0d72417c0bb441b8bb2106a22bc60320fd106e2d5849108350b2e26e82ca8837123c01b44198aae342a1d6c43f14c10ca677c8dca861f0db463e430d81a240fc19d430988c6109a143c81914b62382117c0850db508b606180d708f9074e18681d31139069e19c8640830f3ddc85c8f3882df021c155908a82d303f423e41218e86) (ReplayFast.packedGroup 6 0x5b4060812f019e4132060c02f018105b603e80b7063604b43e9821f04221e941cf84b109ba001c131816d005e022c3a2416d872e097414688f709d102de03e839f0962001c16385a902da0bfc05b416d800e0e7c258807d02da0b1e097828d109905b60b68007073e12c42a9807d05fa169c2d482c70ade0c841db86e901690ede56883df0d4e43c4490416d8b5212bc17f816d029d0e7e03e839f025e413c26f83be873f01f41cf803504120eda106c83b1619082610c86e8800b0824002820c873f0e7c0038425851a2bca1dfc7850f210e7e3d88aec87130924446436791ca09da1a8c7df139e0de41bd89ba858309dc1608272863f0a340908b5515662f0450c431581aa030c18a40b5851a252a03ec31f016a01f4323821906cd0c7e1b3830f04320c7c5d885a30166001c1cb835115a20e243378973073e1424473439f92e60e5c2b9883508390e2628588d286cf1cc41b343878bb221ea1b3c007072e24fc110831f0e1200a4146836191ee04847ab43538c7a1a9a1a8c3b70e8602cc57642c78936095c163434581f20a9a18cc0d501860baa18ac2eb222909664868925126624e41b0885c846b109425741e38bb621f2060c345016f238416340959b4e3c1c0ae8eba800f025400340b580a63f140288320812b168c2ed809506ce0d447ea831b04b60c52003c351012a1dac24f83670b6202d419190c1000e096417d825b04920efc05b8353067e18147e282630fda052c44a8211017e031c35783cd06ba1c6c65981390182078c7cb85811e9d078e0f183fd15a1078e79f8f87046a3e3a060cf9b1e823e6411a8f92816b02d4640812f004202541b38fc5018a030c17483bf016e18141cf40b5816a02542d8902f09f2169c02888a2816b24fc04a836704320b8c3ec409586ce16c41a880950182430412c80b518c6137430585b703c60e241c38ff1117e1cdc83c40c1812a0d443b58367018216dc22185a30632091483c85dd2091110e04a8627018332041db809506a20d9c097821905c600d406043b7927e1ec425e425d8b62156443a812e81830edc25e409586ce0d4406085a3063208841b38351016a182c06085a30632238c44c809501820d9c1a885a306321dac05a84b10b3e175c170825d0a4211ac29e813881830d4405a844301820d4417d90c106ce1ddc122833e818302d4305835106ce03041df422589560f7a060c0c1016a088411285c107bd089605a83510182186c1b3825d0c2e08842e08ad1044a43c423c84610daa2f4230dc367016a0d4430583b8818302d41a8844305c60302221c3670c160efa060c35106ce0c8463c85a70b6222d4292893e816b0d4409e80c0812b01fc30d80b5048a0252060c4bd0f620d4425e893f183e086406088108123022c048844292431074257461f87be234a2eec5dd0b42187c25785610355244e78d84051e2d243e50d815f1c65239e48788e70802102c7be490f9ef636ac2028f788f371b54230879a9217355c3f084011bee0004485818d1c7520ce4198875006d242e72784011ca123d601983e291db137c1ef479da12a354a1ddc79d0775239e6d683fd1b5d239629c826c917322e46c048e3a1360efa469c6a715a114b6469852d0a5e3db2469cf310a563cea1dbc609190a0eda45ccf31080a3cd21a9c36706a618241df48b580be228a455c0df01ce38023b5c76b09711cc63d8893e8c8f1cc41904173807a00ec000414982e605221dbc647076d226605a83b68c2f182c30b488d91a62262353c6a7111a36c46d148a783ca1b9c88f48999b4e3dcc2028f6a8dcb1354372488d9f6a0ff46ce482381b242aa3bbc319063601747e143bd80be1adc0198132844b234c1de40b38166089418fc31f0641050e0a18ad88ed71ec41a9860906ce43d41df473386aa353a381c9211ae91b2638c84d50daa1b2423184270dca1ace019817e8b730f9c35982bf210116d64ab89990ac9163e166858b859e17ea24ecbc10afa395a189c6031169085610a831288ef075c489441b8ee6392a159c56d0ee23bd2146c8a5051a106c44482b313ae075448280bd142e16d410e80930e0627da20dc28d0a9217343998fa30b8a106c0818a171426275c2c78a1f1d42271a20dc28d02fa34944fb42b394260a362a485b90b8e1cd480e82b308ee0a3420d817d0206162c24e86d50f36180c230850d09b6248a2c5c8e5129912762c58c11121d0a3623b82b30a9216e42e3873f0d0e1ccc7d187350d622294049849d0b62040c10c876b19ea22643bb8a4b10460a34836476b8b72162c60888990e06292a24ec4770a9216e42e38735203a05f487d8ffa88ef0acc2a485b90b8e1ccc7d1849d0ed6040c4468477121e0ddc4a2876d129922362a4890f06ee32ac49d476b893a15242dc85c70e6a4074446817c893b0acc2a485b90b8e1cfc34387331f461cd435888a50b8a024c24e810304321dac2c78cf50eef29b47658a728ed7127408182b30a9216e42e387331f4627a423b8b471d962d3a24ec8a501260acc2a485b90b8e1cfc3438735203a17141ac817d195e081424e85af017a0a7c16a8e57097a1dac7178b0c893b15242dc85c70e6a40743bb817c8567245c2a485b90b8e1cd480e88a7115631940be86f7114a1714049821915562a2c4118125153212741ea8b9b1f72149413385a7054e0acc02b81330216)) (q (ReplayFast.packedGroup 6 0x2a426f8ff086370c6c6a3418f831e3b5c0c78c251c81029e00f8227014e1cb2069c32f01a5138e2ec84d7183d032e10e8093019617d405387b51b0600da060c56d01460302268c21b05410c0e2d68302896f445c43243038bae18047d9411b8606046a255c6070ba9126e3038418892f139c235c50117722422065c01d0066052c24680cb0f7111962a88ce888930f6c1ee871e888b15745a744438ee211120cccfed03311106479812b161503060608474876f12b43934273848200141db8bf521ce09ca209c30320890f4e1718940877f16942d48794877b095c19f43b7860604241d043a59e2a1a3a18ec2fb0faa0c721d0c241067d017602e822a873f1194175411b891a046a065c0cb073d02ae38c80aa873f3b541cd438784d2098c1f3436f803600bc1f1904a811f023c1d2423980620c0411c862086db01541f140a589be02943de436181520dc426f87bf06ab0d540d5435d9e2a1bf21aac10b203d0d26450822a868f217c08a8928867b024c1b9432181f611e218ac2e905c230cc06d430f8c1641d217fc46307a5002608680d70bae0e5c120871b0012093c81e813c85fb0b1440742a387420a8a17bc5bd0d5907de0c481f685af1acc66a429f835e042c7f142599a4a2c1a11ecc9307a108de1b5869684230014108421f89aa261210ccadb02fa0454462421581b23f82108cadb03f734940be41e385c602c2099c53b0f510456095858d14a6171a057c1e5015d040e305838681ff124c0fd40ab8e6e0e4439c409988c217ea03ec38f02fd001603e809901560d5439985db0bca180400282fb04820cfc1a487770d960d72055c0ab00fa0d8405e8b4c813301f404c83550e661794300800505f6090419f90190212188204cc07d0156040c00380ab013202ac07f807d02071e9411b894081ff040c03e80050bae180c33780ab0f4a250204cca71156e2c7450e82f7168101f604c87b110ee026403e821905ad01f61088115000a03fc04c821506aa01f43d885b1043e092c09981e31a15084604c87b101fe045400282fb046e08541aa807d047a001c258911305fe096207fc115000a0bec11b809906aa085425887b105ae16c480c831d0bbe17ac108821f10fa309c07f41158132085417e8503022a08dc16b87b1096216c417d833d04b1045604c82fd0f62175c2d88115043e21a208ac099042a0d5417e86010f620ef42588ad10c76175c187836d022a0a7c1a38269103a1a9a187c09906aa0bf428186010bae1ec400385b1062a21a217ec09906aa0c3c39842198d72001210ac099042a08dc3984215896a001404c87b10bae0b5c300866f127d082639b8fc681673fdc63d4099815602cc1b7832105fa0b5c05984df0b62175c1b0821904121e141f385b9003e00d410a874304ce12243c786b701310bf6059836f01560bf4190c005046e22544a042fd81660dbc16b85b1096d02ce0598005046e0d82059c32106c20db45d882fd061e086411b80b30c8e01442ac82c081670db405940ff8bd60f6401b8ce1079e03fa1b0c0ab12950d1e2f185f8864316c4190836d09c60b5a19ec42109121464663432189720b5c1a380ab000e12f426d8985120e2444430892b123224dc1bb849686373a7c2b84317817e3f1217fc4890bd60c6c4be833c80fb01f417d82ff067e0c5c3bb431580a20c541fa42d795da02ac3d88af284f3123445742219bee441400041a799e237ea0c1c2430c82162a087cd57080e1f8204dc09b207e17ea082c39510b1040e0558af281e342fc2fe40b7830607242fe40ab800e02ac11b828c8157040c49f8221000e09e41a3889505f60c743e985eb124602dc07885250b4a144405582ff047a0c6c19e891d099903c649f822104f20d1c18e805f05f61f4c0998109016e001c078851b20663efc41c8d3881e324fc1108279068e0c7402f82fb0fa604cc08788950bbe16c42d540b7927e08844918279112a17ac2f282fb068e1f4c18e800705ae0c842928d7b016e216408281a70b8a104c25c40ab9906015c07880ab0882031c5d04321927e09e42e28221068e0c7402f82fb112a177c3e985b1116a04cc25c831f8b4a042425740bb807e02ea17fc2fb0fa60cfc82d82fe8637301426642ff85f60cec003831d221a041216bc391047a0cea082c33f020a09b2163c3cf0a3108a60ef822885730dd42f185fc84f3001c146419383aa064a114c1d510b502d60ef8610800b001c18d822100fa0d541468005016a08a413383e715e50016003807d06aa0a345ab83070636001c1cb822100fa0d5414688f7064200a40908f27058e001433c906106c20c7c3b6874b0ea21ac434382b90a963dfc13382551e9a44dc79e82d704f212047cf8a70858f0a3416382ff06c30a3455b431f851a0c7c5ed83608573278c15c88bc86c3286415c88f086431e9418d42ff928e0bfc430431b800e01f41aa828d16990bfe483837b03aa03aa163c28d129d09767618d5108023b1a0b6c90f0f3a34da097c5170581033e3b88fc680fb01f43d880ce80fb001c03e836d016904b62f58449088e08b407d87ba819f01f41b6893e8183330c22340b79a760bac07e844880fb02dc3d8807d176224fa03ec39f00fa02dc2d18ec4816f02dc0148007051a0e5c1b040b7816e0e7c25c86070e6502de1cf807d09ba16c405b87d30636084410f812d09a2) (ReplayFast.packedGroup 6 0x3c62b8c590b4e00547068083006e0c8c19b830105f6407c79780bb1e62146401a80231db2078448e81c71fde3ab43dd849f050e3cd2011cf370372039c0c68022806b035415486432116127c842872e8047059c796803b1e6e019c01180bf1e520ad401a40bf81063b4c79d8097057a423205dc109203e321a01bc0151c1a01d40af8e610c920424073820f0de6158486a80d51db2127c7988519031a0bf4011ced91e5a008c797805f026e0c4478e81e711fe3ca2011c3c305020fca00ac5a700ea3cdc0dc815f1cc2192408480e700ce315c62c80570046072c0e38ed9002a435445185191e62127c0428f2d01aa015c045818900d607fc01b83c101760fcc842908b055e3cac1488284817722e4645843b21e101ae0428f29056a2f4a00ac0570212005201ac35b010a0d0c1ad808502ee06f433290c48047015c3248109041e005617d8136801f05bc79a8f37001e13fc779400f9e6e3cc40078e0d1de6020c036816f1e6a11440f680dd002a008c0b78f3508a200d46c080f91e560aac79483b30dde427c30c861d1e3900d60b78f3508a207b406e80bb00ea07b40b78f35018602fc62b8c59210a19240af820f1cc20424326849f095a20642d98f2f0782017c36e831c80473cec036803500463cac77980f91b0205bc79a845103da03742af806b01771bc4237406b83da030c84283f91086127c755815f057d00d6779808302de3cd422881ed01ba005600a86ea804705bc2c08f34801f3cc479b816f1e6a03d4795800f0046160479d402381e636040b78f351e6e07b401a80231e5d00d622880410c71008e7998ef3037203d479580f31b0205bc79a80c7018a00d479482ab11b6008a01ac05b1e6603d40798d8102de3cd401a806b05261c440f9406b9b0202ec78e403582de3cd406380c50c52415c46d860e801f003c31886530069003e0b78f3508a207b406e800f08dd00d60f6816f1e6a1144100400f9de603cc036816f1e6a11440f680dd0de21bb48428035002a08bc00786491db20fcc24f8fee806b03d479580c705620aac79d8f2900d6109c01a8ed280d703cc6c0816f1e6a10dc0358f2e876707b40b78f350403037423741ed82de3cd445c8f3101f203cc03683fd08063cac7068ef31e5e3ce404182010c6607b479d82b1002a3cda0f6cf371de606e40f642018c32098c78e41ed80aa03cc70680831de603e4795816f1e6a113c03680dd018e031462b8c5904c63c7402286190c66077432e82ab1e5a3ca42b885690aa61ca20b7c0fb1b02019c07b8e0d0076020c77980fd1e56030c05f8c5718b219240af820f1cc21934084849f1e62146479b81b9076607b4314862d20ae19740b7872f07e63cb47948f2f07820edc100805f006d0ece07d8d811de619240af8e6102120bf66458005203d0afe3268e60841f3bcc6c0864902be1074730420397ae2f542f6410d8aa204320f8c0291eed078e002898c83a7083c10141a38d46088c37c410d8b5a1764208850f07ba11242d5800b03e220b2039c009041216bc05e821d021a409c29383d507ba078c15f80730baa106417e84b3072e001409a81a303a610fc2a6854b076510fe7428e810afe050c2038e6b04ca34aa0e9c3f70a961f8c53b8977146a0ecc36d88b2834704d487e83971d2210fc741855d041a074c0be81a314e512ce3108183018a0b7464f443f872e153474142fd80520bf431043db857e024c25a42bf8b5e002410e810d0a4e409c2f6843f0be9078e1b482e303c508ce2ab84bc83c717b421f82a6821b155c00485af097a3eac039c093097100262eb859f0bb2177c05e821d0eae00a4292800900fe01cc153826904ce04f2004c5a30bae078c058810d072e002413390e4841316bc05482091f66167c119875e84133a742ed87bf06e221b4085808d015216bc104821707b61c5475783d116ba2fb2104c7bf06e221b4085850b07ce0afc1b8886d011a1efc08586f90bb602a42d7817b2102122426482090965142e81580c301ae2d7477a850b0e591cc65ae902c8e5b11f477a471f86f202a438f86c3203a1ac42b28bad21451c7e88382d510da0f9c0b3875a8333048c63281d70331086e4088c0304351c2621783de8dd3147c1ef46e789b6180c2cd84cd0daa17f40e482d10af31cdc84140d389ce15e406946cf89ce1b3c41843af800a05f206fc03b01be0eba1e2c3c5075f0ebc34580968d97174c76446bb800a26ba359c6b30d76101c2018d708d773c4c2078d6c8d730dac2d785d70c0a3ec2341c1290d3a1c922dac1230d75115e401871908ae036a18bc01b062d089e343867f0d0616d210bc227042e00da359c9131ae91abe298845b17e50c7618e901e8b17162c0d742a391520a8c0eb8aa08d5b36846d284c11ab519e633c83ff081a35b20f9c1f3000a08aa34bc0c501860e520b7c0e302dd1a3e24981f4886310c42f646799e16101c6b5466f87a23352323c6070cdd11b600e88f485870b0c23646218c02188408246279caa35c40ad8ea48c43035c18d461b80ce01b46cf461788ba116c7b445fb908e39a229ec2ad0a791776300842a8b8f20746a345c1854e24fa2dcc1710b173a8c873457588c2351a2b9c4610ae915be48a81df127114f637384808a4305745f445199e62116479b45039cf239cc1fe8e7489f30dfc2ae83f689d315442ea432f86e2)))) (q (q (q (ReplayFast.packedGroup 6 0x139c0fe846903a61b3c2808717203a1c1c270810d000e08040be907b21c208148748b08840340740be907b1615043655b87f710a62a6408689d683fb062c1bc838101a6139c2de85ef03fa1d2c2f98a7d13c22b5c1a6814283fb07cc0c5837901a6407438384e103fa41ec53b8ac1158e138c48d41fd83160de40fe418b89ce16f4871874b0e9e4074358867b20220bdc5de8469031607f60fe800512d107f6003817c8317428c0c5856483e7204c0fe8189150a32140f941fd81a62bca0f9c1f303fa2af46cb874f0cf635220fec1d315e107ce46181d3116107c6002898e83df00141ac409981322b420e9c469092d05ee33c817a838f0e0c7fd41c18bb21cc20d8c00b0e2505d609581fc8277048c69f40cb95a2278409d80cb0eb2247a065c49b0aae106428b86510bca0d3c0ba87e90286018c1da891f0bea016c81a80cb096905d610e891e82772b6456b8175117604ec51c417581ea247a0a8c7c90b9904ee2a48b5f02562b1204ec0730421026617187ff043a430a035c5511991018e31d81f0806717942f1839e801700cc0f986d50ad6180c2fe8c5b0016435c0e485788017002c24484b88067018c00580330d921092031c00b0c0617f40198c1d00c616a486b8313066e3c6425c406380c6316c46f803300d6026405584330ff9026603581f311be018c36a856b0c0617f44018c5b0bb21b9433781c90bd21f72035c00b11de12e2031c005026a018c00580330dbe12e2031c1f30daa15ac62d871921061cdc0058005180612e466a88ee801707cc2aa81f31006180c36a856b0016316c84187370dca1e9c2fe80330c76018c60e831306621502031c1f30016316c26a86d50ad6420c39b8803038d002e0f985ad0daa180c2fe803318b613542ec80c320ea072487890d7099e16942d490f3038210c40358805052e3ecc323828f03a6155409a800b0c760994031406b83e6180c83a90f10bb216b426a85fd0392133c21890f321ae030c019806b02a2155409d406b83e6030c301907509aa17f40e484cf038243c42088ad10bb216b421890f321ae12440e581b10daa00cc2f784fd097e080403581890a6e04dc5fa803906ce174c04c867902ea09740f7809d1bde101c68741ef8c6e18cc316870b09ea13dc1f58ebf1a9628cc758417582ba07bc04e863305a605d4107cd5d07fe357a0f7cd1907fe346a04cc0990e1a417c84f809d1bfa05d46f8409983de13d427b832907d602640ae86ca80d700cc0f986030bfa13540e490d7099e41d487890f30bb216b4218806b0403072c012813b03eb174c30a413b8c7620b40028247222e04ea0f9c79b210507b65c881e799d6100466d413b85420dca03ec57710cd00ce019908300fa135409d80c30e56071e0e386e4827701f462d87a8806700cc39c40998fe23c5a019c09918b60e341b5807d0c060e3c3ee80330f3e001c39590831806335204cd083006601f43cf80fd0b6e23bc1ab84b880fb0e2c30180d901ae420c44d809880670e2c30184d503da04ec03e84cb006635cc34f40338276316c0f9803282f73c5c78884011ae904ee62d907903da05ec0f3838d06d2180c1c5889b0fba04ec0038c1d043507ce26a86e71fa100ce26a860303da01f42658369084e00cc0bf80c3061e1b1c1dd407d892201f42fe41ed86d2180c26a90d7099e2e3c2478fad0611079e301807101320b7a0e3c2d7112106f60e680530a4d066e2938fdd0a22088a0c8c4071d0d06367f58522830f14b40c34177a1a617f20b7c125024625420a8c17121120692098c1710b1503d6104821080af015c085819b026103be12c83ae81cb42446d440bf86f633ea05dc0050466145201bc0c5058a449201ac68b083d008e0c683c4801f003c77940158212407a007c00f002a36040118eab02b242247304023802a360401180351e6a003c0138f2f1fde127c7988171050e383201ac0351e72008c04680151b02003c13187ed02e209a478e8e611c1a3cac04180e1032217dc13d8f2d0c6610b47988f370a323cec03681b90fc900d60118fef093e15840e3808d002a360400785470f92009c01a8f311e5e146479a83ff0e5e1b64749864f005614b42a7403581de3fbc24f800f004e3cc47978f370a320ffc40c84ff1f79008e00a8d81001e008c86e8f371cc2003c0138f2f00963b640c58c5718b2014c0b88fc5000a3c7470681a5004203841e28f33006a3ce41348f2b0bee09ec79686330396053c0a883b71e62146417f806d045e0ac479d40359e5e315c62c803502a2054c06b83bf19dd00d6025849f1e6214641e183ff0e5e1f8c1c24023802a36040079088802b005403a815f1cc219240118035006e01ae0028134806f072c0c480d51e6e06e408480e7006e0cec0a940379e5a3b6428c806718ae3164256908100d500d603a85191e62057c73086490212039c0a8849f000a407c7978c8b00822944397402380ea146400a8f370372057c73086490212039c0e3813b1c1a36147f784ad093e071c798810900ea00ec0118f33006a02ec7d790b4806b127c0468f3118ae316401a81f5079a3cbc6458faf0e5d008e7f784ad038e02340848c5718b20f4436e8023006b1f4c0bf402381063fbc24f81c70212019c007901f01763cbc39786d3210a427c84580e505521eec79a401580ea3cdc0dc815f1cc2192408480e700ce) (ReplayFast.packedGroup 6 0x16b4014812086232ddc0ae8c22827316b42d78138824304846844149862216bc2d683130e721b5409c8cb7029209941c9802b061d0c4e2d681fb0b5e17842d88b07135a2cfc3418aac83f702242a480291a1208342d881fa862316bc420430fa26a026216acb77028732c42028ca8817f16f41c08ff8813302fc04c40cb864a15f4391409981322b5205fc30f15a2143c474891e8133247c05f8099061d02fe1d780cb017e050c80e89e11176429456241438e96032c18989e11d9629f2065c311019502fe18880bf01970c8c00280cb02f902fe18985bb123e0c4429489e1000a05f41878143017e026453e40bf864a02fc10282d507ce2afa189cad90623247c1878ad10c0201cc55f42279d42089c3a8430f923e2b4456b8005157e082445d82fd15890a460b890891409070e765829083830dc438f41ad838612940e0418398ca33b40e940898306054439e867b035a022416f8309160a2a2c46781d9182e2b12184c00503f50bf6682817c843300143b940a5814a08aa0d6c00505fa03d4077408984320c1c0c185d709ba180c456808915a105260f78cb68113086400283070bae137430188ad01120dc423683df203e2f62044c5d7043213743018307115a17140028371035a002c38c808908ae15643cd814902e242240d741ad89ba06b2183c00505f90866077860305be086400285d704220dcc33b4219800a060c3e488a504321ce41c880930e32180c26d88b706021cdc286430189b60dba0c1c2df051903fe2eb80ff030506760ce814880bb0fc402e800085bf03bc302809d05bd0bf6447817c85bf03bc49186b90a92001416f429f86d60a7c87b42fb8b9a1cd480e8c6485ef00142eb823d19b10b7e1a3817c85af21ac092897e85a705446be42919782159c22e837b05de1a1c33f8625074e0ea46578fd901da06e414842c58ff217f20abcb0502fa298c094815685870a040b686b3081e100c2cb8d2e857f101c1ff8db88013136c00487fa857b00144ca428f851e208215ac5990b5e44ba00cc0190d5d0a5e00c8d30852b006482942918032331209fc019027d071600c81c4851f0064309427d803209f2145c0190d19005e00c8016846f006435e41c1803241a20cfc1c9181d06762e986a683334204249828a832f00ac6a3419583aa2352079cac9166e12c430080f3161e0d5c642838b1652280c0bb8d3481e70a5459b40b38b0a31244df409b91ba341457f4089818a031c33e408782521a72042c4ad1bf1020e2a48b4c8103164c254407f83be2c1202bc0a92051006602b80190b9a152400c4057800a05f439a86b106ca1f5a00cc237003201fc3c6401980fe006400287868033021c03f884b01060c1c00c879903b2048c0cc8789069e02140418e011da2015c725401980fe212c00c84b101661e4a03fc00502fa0224425807f0c02020411b809b01e6206c58285b50f9d03ce666882b0d061faa04dc0810032026c3bd40899096021404480f30cd63fcc859819515ba131c24384b1102d065600280810f560d943e840f3800a020400c808501060654079877b0f56065c40d4195803208dc04280830ed21e8c0cb87e681e70064042808301e600143b0809b852e1dd203fc081003208dc0428089010601fc41b87831002026c41240f383aa065204dc48503aa1c12043c0190f01020603f884f0102002c531884b0c02021c04082370f962c4c3368724810f020400c87648103006403f8081010e1e0c002876106ca1ac4005877d109618043924087800a05f415a8005024605f2040c4bf003208dc042828f0ed2001414887a280ff006403f8781010a021c0408b130cd642cc1b187d6810308dc3fa407f846e212c00c82bd010a020c04387810fae1fd441e83630d6a19c440a864702fa065c40f4019909608dc03f801903820214002809b0f161e1c04090a6813707043c640818f32077c3c64019803207043d04019838216b404280870bae0014300819f1ae606746078e9f01361ecc7708081047a3b3c00c8c1b1dbe13fc582817d0f82161441440818726020406d8085010e1ecc76d80f3066628220cec6010382026c0ce8083010e303c74f81c9072a0d3c707419f838218040428089010e067c04d8edc833f070415f819d8c02175c2d6819d033e17b215fc6010112020c043809b1c21070640a8209107d01fe15f83711d8a022404180870bb20ec403f8ba303822eca03fc3b119ba176405482c31fb60a2c03f80d908510b0e1d890310c7d0afe00287930f0e04a415a878a838330240e040b3810a020c3ae80b30f2d0af60c283b0816702cc0cb4237846e0014417881f052e05f215acb8306c90a5e0948b70846f212c00282370f16138c3e642378c1216b440f823702fa021404183650d6a19c40cb875d09c61dba148cb1502750a3e3f5880100161fba023c04702f90a1e7e280f303550a060d3862684bb15b475783e708be05a212cc171068a3f12119c5af089214741ec422f9e923d4c1d18efe84533f8c756817e84472d3457982091295086e3b9820197962f342f641fd818a449a0f9c6930b0a2c120e9c469113905be0b788810252218a023c56514c5008e023802283170b14161410d845211dc42b40d381a604342738b2b02d6138419687070af62de2069c10d03e6034c5a688131556138c49f410d83e6062c1bc838101a6)) (q (ReplayFast.packedGroup 6 0x2cdc564847f08d2268c300899d01b20ddc20c895281b3001443781d90c210326041800510de257c023899d03b20de4075899f017a23e2041c04711ba07640648b37159211a423f80830a0e1c5c80e860101b210646328a0681b31f1452c408394be020c23481d90aca1f1c35040c98c962972023cb1f000a05f403d8a63152a235c3258b3700f62a54002817d11ae298c42a8a010246011c33f89310e7e05445728b250c020f6a03dc3af00f6026e04d8b34817f021c38b407b80f6182420c8b2a8167048c09488c6810704ac580407b80f62cd4002809b10de0bf44c4407b810601ec2588b10810701ec07980830166231c4f882ef18ca1a6c35280bf148902ce03d80b3010700144ce8981001223e203dc07b000a020c6ca899c8107020c04c81d303061c5c04389f08107365446c407b9b2a2c7a01ac165010e195a015c02b062500b6582812902f900ae01a802d0056179c2f485e10b62143407d908904be094c0b88291054e21445e48bc3178a02bc000406581f61bf201ac035196202640328403195101960158c89005a16bc2d68065196d00d6016802b191216bc2d6803500cb098c2ac8c3f04ae14a400788a702e22e9a01ac02d006a07346534035996e02641ff8ca8805b02640328035005a00ac2d785ad00f62e245b680c916fe03641388b690ab20794294911f114e1a245ac9121101a2e045c2844f078e020a06cc07b005a2e245c0840322390326016807b17120ff45c0407b805a01ec0648cd30802338a064c02d00f6338c2038cff0192098465840c98b5e16b40168cff0ab214a4671803518ce01946259123114e1a245da9121101a33cc1e38453010712e424f83fa80f700d42028c61080a01ec2e48261195101ee0328035005a00ac2d785ad04e209b42ac80c90a521014015912922461a0485b909f1b3216bc2d8846d0a2a18645e78baf02b620345f88cdf217e113467381c5198100d6016807b006a0c3c12a8082819344cc62540838286026203dc03503550196016802b192e2dcc6488037880a026201ac02b006a00b42c18c96806b00d42c4802d0266338a01ac02d0b122e22016c02d0b5a16bc041402d81d2026403d8035005616bc2d680370ab2227c1388641005a032201bc0d9006e01ec01a802b1a4603e4262826d22620b34032831081b300dc7fe807a806f01ec01a802b0b5e17842d685f9006e227c2ac83670666052201bc5e10bf203a401a802b0b5e16b401b855906ce16b425e80d90bc217e42308089037e03dc3d4870e837f00ac2f482a70b5e16b44a04037813200dc06440f98b5a095415a40e997222d945c680e9037216bc2d68b910ab214a401a8b6900562dcc5b688a7052e2d6422a90f3170901ee03d803516d22dec0158b7301f214a45b281b703562db4453829716b243cc5c28455171906ae5c880e984aa2dda03dc07b01d205262d684bb097103a62d78099039e03e4294802b0bce17a42d880e90a2a042409a8e1f031206ac2b09131037e10040a48c8e837f00ac6488cc1185a17dc5d740e9813203a42008c2d02be2f3a074c5ad0972127c07c8529006a00ac0f6825503ce334465e8c8f1852335c62e82af01d206dc22c81be83cf00ac2f481e683db329c2f4802b006a079e2d783df087617020e7c0350b6202646238401188a073c5ef80151786057c60c41cf8b5e16c40ad85151785052662e88a7175503e60a4807b999630dc5c88035189e00fc01b807a81b316bc2d683010422213203dc02b193a03a4064807b0c5e1a641cc40358bc203e412382610b3215042d6803516a20364014846113fa15c206cc809108900d607c80d9048e09842cc80610a82073c1ea85af011215240148ceb19f22e446848453078e083416983df0e6a10ec37b8bbb092a00d425140d981f2026413080d8839f16bc1e5842f07c903e65bb80f9049632dc6548133880e026207cc133194e2ddc033802b191203a400782ad04ea1ba4654842f01f232b401d845303ba308c0e781d10ccd072e2068098827311145a3413396ee32a4090c401013103e6653843b174d032603a80c903cd03660f680c981921d545c040c987fe101c5bf402b805644b201bc5e70bd217842d88b91186e057c0ae8203002a2fea015c03700560ba41268251196e0ed409080d90bd217842cd8235077100de07c81210b32026406480cd01ae07ec01b8540819300ac18a80c901f200ac17482e10bd21784099826716ee0ee461187410a4104ce09085990a8103e601582e90b5a099484480f9097a05c481440f98bce16bc2f485e10b6204d410d40d98bc204ca015c12102721d4c18c802b04a207ec015809904d200de13382d4805704e40908753063200dc17580f90056080404c870f196e32c42078b76806f166406c803680570c643a9859901fa00ac7e782ea8273080409085e70bd217842d685b1063a1d9c16e81c9039607bc25e8c2317d21434878815910e204e2188c31117d10b7616e88490a760e7218ec31d04021c3a18ec5e10bfa080465185ad051a23da189c5ad09790806100814d01aa04842f385990b3a17842d68241074221fc133853f097a3eec2864201824216b41208201097a179c2f0850c8403179c2d780fd03f603341b7847883f716640158544824304840a4c5ad0b5e156209cc135040104862d785ad03f60f4c0fd81490272) (ReplayFast.packedGroup 6 0x180c002817d018223cc0ba8b0a819b001c5a640c1800e088a04ec0071682005c47980050b6a05f2044c00716ae2d040698b1c809f0dc405480c0800f0c1c077821d000e013c3ff834b096d013e077830701ea0c24027873f0d0e1cf432d873b0cc21cd480e80070646152405e83af01122a2c04e8017019a201c185859105ea293c4498a4905b2075416d877f0c8a05841be84ed0359033618380ef01ea001487e409d860e03bc04e80890b8a183418380ef01ea171410f84b8819316840c140b78996005a056c1ab21cd02ae0f48294811b258c4ea408b9826005a041c20915b5016650e8a7107022d5a027c151000d00ae7af8f5b09823b9200fc04f003e02640ce802b0aae013c354863a809f00ac2ab863b0962013c289801f0132001402c84db0cbe0b0c02a825f2069016600f80578c0e1432015c02b09620162027c34f1a8e013c31d85350962007c04c8607083208e402b8257058e067202bc04f0b4e1c64258833f0dae19342368056809f181c00f804f08320892027c5d7000a007c027834f00af007c04c802b0c0e00142818c3b10a1013e04c80d9203e439c0ce401f803e181c2158082803f002c02784b1000a300c7e48d4708c2175c303801f0b4e015c0a284eb0635015e002813508c21ce428485d70116042c17f85090192015c0d08697088e11e2045c005026a1ce400581b11c3e0bfc14f84471015007e06c809b026e007c182404f809e351c74f8739013200ac0058017015611cc046808b0dc605c48798737085a067c30a85d302da05ec056840d02be0642055cd4708c2013c00580ab037e0c840d281e1069e1852055cd4708c2013c05581bf0ff902b605680b70982083a05bc2bf1b8102b66da83ff1b7902360d28025011a1cda055cc630f5203dc8144059800a24b458388fb18922432027c04f005600142eb8c9506e60322027cd4708c2155418d402b809e00ac12f82630c7500ae027821d000a013c02c85090bae181c059808f026a002c2588193013202ac01580b712162302015c0591a8e013c28485d70c0e02cc00584b1032602ac2308301005502ae00285d707be11b40bc830101560c12047c371204100ae055802a8107351c230831a80b3013c00285d70c0e016426e83710166408202cc04f0bae0264303808f0166016414e82990526136c05680c7039e026402785d7033a020c37480f3048e081c18d408f809e175c00584b103260264047819d07be018423680ce811f0874027c04f05ca013c047800b0962137428485eb0316175c06681990549033604c8171075a0672047c0cd011e0a6c09540cd8c0e033406b81970a19023e04c8607011e006c017831701b60f8423c819c81b701cc180408f8316036c38c84fb033e023c23c837101fe181c0398005026a12c4289809903a607140878b070ee600140e3887283a7001409a81f48057002c015844681ff0994134863a809f013c15084b11d3e002c2eb8198811f175c5f7404f8132023c28484b109ba136c02780ff039d023e04784b102e203fc0df81d281ff002c3038557093602f407f827083a702640b881cf87be0672047c08f0c0e0f9c03981710962002c30381cf0ba6155413680ff015614320e7c0050c0e342c5838773000a26ac0e3c00b002e071c3e141c5800a04d40b641bf81ee15d423c402b80560bda07fc02b01fd06ee015823c833300ac0cc41ab8056222a0cac02b0861064e015868e830b00ac197418380560efa0bcc02b17f905ae01583b6820700ac0814165805609e20adc02b106505260158726828b00ac225414380560f320a0c02b187104ae015906c822b00ac876410780563eca07cc02b1ded03ce015874881d300ac3b140d980563b02064c02b0c7902ce0158720813f00ac2f6409b805616aa041c02b0c7a0d4c28f888c800f001c108808304120c1a041c005010605f44fb88d1119d020e2a4800502fa045444490fb0d0901c626b8016800f0a34003893e80af00ac44b400793d2020c02b84dd0c160b7c003811d013e0b8c038882308f21432003c5490136001c5af8a6880af00ac305836900ae3ecc054887119ba2efc6b785f481370b7c5a740838a92001c47582fb005623ac1b482110206005c26d8c4d030a15244e1816b0ab630541358c06800f001c4d5407b8132332423a838880ef1a9c04c40478a96026200bcb2b126a005c1048ae6802f026446e8017000a011c27e807b03ee01dc4b689a31312075411880890e8e172c59b87350e7a1414606866d0cb6064c0b081bb020e40dc0bc40778136005e02384b1002e01dc05981d5118e020c0238585110a126c46c40b3808e12c400b8077010601ec545858513a2126c54b407780f6065454840178106011c0598005026a12c472585d3002e2bd4043865702ca0d3c4fd82ef1a3a103472c401780f600140238135010602cc72584fd01b2019c03b8079069e032432b86c30e0205840a38141028a27444f88885189232e4689858d09061bd437f859105e619cc0c981790cc619a433280170caa0fa41eb83c9094e115427b827d06fa0ea206cc005008e04d404180b31c96174c30381650cae342c064c0b3203a3fec37b8cb913e1020e00280470106126c4ce4083800a020c4cb807b12da21bc0ea8953028e26240fb8d1118f5020e258804780f62a640238005010621bc0ec895f0192))) (q (q (ReplayFast.packedGroup 6 0x1a10dcc0f000d084631d8006841f1804003420b8c0e001a101c1c7155507fe0e389d683e7071c54941e9838e2a2a0f1c1c7150507660e3839a83af071c1cb41d5838e2a7a0e9c1c705d506c60e38394832f071c4b841678ba6001a0b1c5d5000d05160e389da827f071c557412b8b9e001a085c5d1000d02fe05f8b6e808b001c00180450ba63a3a022c547032e000c1298e6304be39740f2810b1cda09ac74781710002011435f8e88808b0114105410b8006099413381968107020c58341018202042a091c0791195042e03c88808203279c104890080af001c26e805681bb071c55440bb89e6015423687b70ee231da034c007096215540a24051a03e145428d80d880073c0c00280031b46057c43c8e79002a01da001c007038e001409181671cf20144781908902e21fcc06280c31c2e3d2c034801f21ce389409a810b09ba3ba4143837107360a147aa80031e8901a625a8007000a048c0b38e79026a01a42ea85e30bca04c2034c007000a048c0b38e7900a21fcc7a581711c2e422406e90e7020212c475c806904ae098c05d800f1e4a3d747b381e5114e0ab402283c3025604fc1474123838e001c0028f03017a39e409184b1005a05c40eb81df1c2e01f403785d504ae098c13481d3001d048e0038005017a39e47f78171096a437c0d2849b0ee502f608490e68017001c00585470ba6016438181211df9020658281e902f901e60f181ff00f202040e38b051516170c4fb408183fe27dc0e380070102001405e80790c022a2c58281d903fe078c24f8177026a051c70e885105ae01cc58340bd80f207cc0f1408183fe27e403c8b0503c61a4c15e407983fe078c03c8007003e00144ca89f9038e0cd45454079838e00140f185bd151607fc05e895106f6051c0ea8081191a03ac27784f10d8a1b0432c86951f46058c1958327178201e417c82bb046d02f600381c703fe078c54581d5147e048c0d885d3000a04d405e89f501b6011c74540bd93e602f448041b1800a06c20ffc1c7000e0d3c0ff8005026a126c54581f1131907fe35581e283e3075410141e3838e001c54581ff03c62bdc4f78557000a0d3c232863b130e2c6c57d82271485078e00381c703fe2a2c00281f113e6078c1a784b1160a076409a82038246392a0f8c00703fe07c41a789f683e3071c0038557096201fc00281351e0e392c023812302de11940f841ff838e001c5458203000a261c51f8c6515f640740ff40b581c202d2101c201038e2c1454581d5000a03843088b6f06ee1c5c80e8c6512b90806258800683ff180400f8725160907ee1a78006838f001c1ab81c683ef038459e40ff822a0db201ac0ff006907d60878e74838f001c3048bb7038e24fa0f7cf231e4204846bb41ed9a9a001a0f5c5bb0b7a2c6a0f4c02d1a39079e2ab80068223035c2468111095d078669480371ce9074e79286cd1e95073e27280a68393038423541c79b2a001a0e2c5c7000d07060e580e91b7d06f60de80f501de040c6d941bd837a36ec0878dc2837f3e4c0908dc8837b03fc01b8f84819f3d8c7ba810f1ed900ae067802a837706ec6dc8dc7021e37020ddc1bb01fe00dc7c141bb9f1204847c841ad82a2367c0a881ad1ed506c609a8e4a806b04a401a406b80d6001a0d6c0f51ecd01fe03f8a8a819f1ab409081ac8047001c2e980cf0d5a00ac09081b11eca3da470a80231dcd06c66b4800702420162069c555000d01c603880d282c305843568037035b3da477384c11ec906ae295852f1b52003c167857282a3054409981031b4505460a88da6834306846ce80371eb1068608780ff1b3d06760bd8e7283333d440908f52832f34cc74781331d11064e18681ff05110646060813a82c305847b741839ec604847b6417982f239f20bdcd29024239d20bcc1791ce639d409981031a52073473c417981d239d2040c081185d02de05380b682eb05d47898f1b026635c20bac175006e040c6ba41759ada03d478b401181ea040c00841679d72056478141619ee213047744151806e3dca0a2c4b90c0e175425c413b814e005a04cc415013104de20b809882570fb404c410f87fa0262081c403013103fe205809880f301e404c40f5881e0262077c409013103a61ff809881c311a404c40db87de026206bc4bf2055005e266801681a7133c00b40cf89a6005a066c423002d030626c8016814f122400b409d89be0702046c1c90451008e0708022811303ec0de40598ba63bfa005c17b0131002600285d7022a0f8a003c3af00160164004808d01120de406086db000e23ca046c007156d02260038a7080b3001c5ab4009800e033402c8b41000e033c0048b4c80b3001c0608a7100b213f404e4059800e03341b4800b109a29c458580c111e600140be844115e62d34081842109ae029c0448b41091241ec350808d0ce2016407487b5026a046c0b3813a8017001c0058a70819b001c4a5400b800e00140be82f10182002c5a080cd156e23cc09185b50616005c35086711a7e059c1c5800700162d040668ab70c0a0304479800502fa175c50e8693163a17e461a8c1308c606ec213400b800e002c53840cd800e03340698b410c06252c0398af281a7001c538800502fa030447981d91616110483d835f03d6314c80e801702ce2c743618ba505720ea2067c00715e5002e003800b002e) (ReplayFast.packedGroup 6 0x13040888ed080ab01d445580e70876002a00bc01700523db200bc055096a001c4138075000a015c80f8e7509f240ec0d18475002d015e03a807708ea02440d14055896a001c4138f6900ea001402b8f6d0c2e015477f807b1eb211d4033804f1c3e057c0ce406783963dac09581b901ce01d4002815f02f604d471281890026019c08380970c660a2c15482b7050a3d0a03dceff000a14540af8e7480ab01d4002805480af01d4002835d00ab01dc28a8e7502be3bfa027ce1302423852018c2150e3500967a3810f1e9100860c98006803b3af473f81591e11006600283f7009d005e0f381ac800f00640028007002e007405e8025006208040b1817100de0082018c01921be0072012c26902e2098c26190de803b006400e80170422083c31185d7010a05dc0a78223022605040b2401d802e001c00c8005003a08042b090d521a6054c23682cb033a04940cc401d8032158400b8007000a12d4049801d083a042409a8515045a21c471080c1037602a42728b3c803b001c25a80930032158400b8005003a0086126841a803b06a426f80c111da02a459e847509ca06ea00bc0070032005c86f821f052a08740498055004e144405183e0802f001c10e87e903ce04ba003c019000e082c10090df02a6055401880d504aa24fc13c824303ce09d2003c0170032158400381e7000a098459e81df001602f40b88e4b034a2142003c019002e00741308b3d08da077c0a780c3045a009c0038002803b079c00bc0190ac202140b185e3002e24ec135821103be3c14272894c8033008400c87e900ad0066010821d04d6007400c84b50042079c13c850f1fba0f543f48213031a17942f185db0032001403d8c270346056c06c809b05da020407080030352022405c401d8042007402b8205043a00944818005019605f2012c02103ce08444a4401d804a007202dc0870d86013638b80339b12161c5b7401d8042079c1088019037e058c05485e30bca309c0d1801d0066015c02d808f0c82091402681fd02a208ba047c21104ea09c40c3405b84223f141248f15030d015e01081e7037e149c13782c10486031401340338042079c10e82590581009601081e70aba011c03140218032016c505805b0042009401980570392284202fc9f50252255202dc05b004a00842df837b011e077c02b8bbc80b700640ea8021004a00cc02b81c901b9013e14b8e4a804b006425a4021803212d405080a5017e013c00180a7000a08442eb803300b609a407f805f00420a4484440218042084412b800f062e05c413182690006006402f82911f8a009416882c9003a035406784d101ae14c40d2810d1dfd009600281b1004a067c13389d301c20a9c42d405f845e043c0e34021841e00842458fc5058a0314082405b817e013c00180a7006604fc0d0805f00b504fe107818b0b1e09b40d080610011016e0018005044606840f0846d0012016c3ed80d7034a1dca027c019009e02fa053c019096a029c257413180ca088a071c4750c3d02fe05086bb00322d0c07080bf160d02a65a1847501c2000a03ccb05124e03840018475020e01e2052c033169602840198019160e083c0028b3b0d0626a2050c019027e00140f481d5032e0384094800308ea038c1478260809f07f4116820f020a00ce576816f01a6058c002804f08ce02a401980a11a4e1454037403388ce034c0b1800502621edc865802704de1454052823f006504c623380d302c60b9c0b881bc814b034c002827504ee08ec05240a981a6058c2f285e3015215b477a83cb0d6e06ba027c16f0032034c0b185e3000a013c00c800303fa05bc06981630bca178c00280fd026209d413b823b069103f607e81d282df006400287730231023e00c8b3c809f02a41b0808f009d046600280e3826a01a61268e4a80af073c257401980d20a640028057003205bc1fb801f06fe06cc10081b5001e05e407185311d66046475e417982f23ada0dac171000a18d4124824f054221420bcc1591dfd038e1fb80db0a62056472981f2803306cc0028057026a007c73881791c4e208c73a8e4b036a0a640b8826304d2095c0008e5b1cd2003c071871b03ca006473f4299800a015c05c41b3800a007c02b8125026a05e4713861502e20004131826904ae396c73481b3001d04961bf816f06f6016409281e880af082c02b816283af3d847ac81331b39015e034805703ce007c01481390e39015e00f81d702e2137400280570fda162c1b890ef134106660cc8d9a838f3d447a383a31df90466411871a822f01540b884428137046408b809a82af00140ab41c181c200b2003c547053200dc003407980f223320dfc1e70a2d068e0f381a280ff01fc0e081be80ff36dc7c581331f01017e02f800880fb071c03f4059838e01f2003c059000d0a663818006803f007c003418b8316001a14bc1c70545067e0cf8006842b071c10a406380c6001a086c1c7021900ce0e38032852b23a4003429389d6001a148c1c70d2d0a3e1818006851b071c2b742898636001a082c1c702090a1e255800684fb1774003427989d2001a138c1c7074909ae0e3891684cf071c19e4261838e245212ac1c7063109360e38542848f1064003423d838e443211bc1c707e908d621580068463071c1a84229838e3efa113c1c7180908966b980068447351c003421f8eb2)) (q (ReplayFast.packedGroup 6 0x41c49f400f8016006c01783e303da0032005c00d003e001c009811d001e01dc0fe80190016005419c8614802b003410885ff0a7215c2005c00d0436003400f84b5000e104c00b800f00ee11d4048801908fa03dc0b4800b002604740028015003a02340d28851049a085c261401d801a007c00c847d01ee08b423a8211041e175c0038005032a099c0d2913d095e0a2429a8148802b003400f84b5000e104c0078077003211f407b822d08ea004c08e820f0bae001400a8195019a099c06b81a4802b003400f84b5000e104c00b800f00ee006423e80f704220234011400f801a007c25a800d0422098c1348171002a095c0074015801a007c0988003002a043c00e4015801a007c0988003002a3c847a381890079007600383231e923c8c29e8e148027003400f84b50422001c00280130262000c00e90e704ae104a00ec1f51ce5004e0ce800d0422079c0028135001a007c10785d701c6002c0838012803311841114013801a007c146400d800a0034003820b048e00640098773004a00aa009c007001a082c11a82870026095c010834100620072010c1710402001405e8fef03490076003800d041608d4123828704ae09a40028341016202b4003800d0416091c11a81390039004e00983d5000e00341058247046a00a409c81831b51004e0038019002600341058247046a008401c820103d604a449e82870a8e08042ae892d0906036c24c86fb0dfe198433f87790a6500e600c8007001a082c123800511f500ae006820b000e091c4a140218026001c006820b048e080458c86bb189229aa00cc00d050e082c00c802b070e0082015c00d0416001c1238aec80330064003800d0416091c5778007001a0064002837f026a080411c820b048e136c0158e751ce611b401c8d2903c2000c3d787091cf618540008e771fde0f1c4e980df1c6d0066003800d0416091c00280190ee60096006820b000e08d4012820109b600ac1238301000a04d411c8e731cea11b403680391a52078400187af00aa11c42398e7b1c9605cc00084590372077430a82a90e8215cc2f84039839a045a015c005000e04d41058247050e1dcc0bd817104d2098c12b803b001d0096002800d000e04d4105824703c623040f88982804304f40834019801a082c00382350052091c10081391976041c5758adf01b63db2009c007001a082c1238013024600341058007046a091c014820d1976041c5764013800e003410582471249003600680070482034c00982070741004e003800d0482034c00987ad004208f400c4021800e053425a4019a276001a00bc007019212b40fc4013801a004c0698171000e058c139806e8027003400980170fda00e200bc00d0006004c002813501c200b403440138fd20924035400d800e001425a8017001a014c12d824901f63c54209800321ce038401685fa801b004c00280191a52008400b800d00ee06b4012851f08d9003600980191a5212d423a8d6909be00346ce842f0876019c766400d802612d46b481fd003211d43df80fd1b2203b42b98da90562367c22d802b002e127c0748da70496003c072822713b2366c0db800c8057006400b84b5000e046c0128475034a137c21d847b005604ea012c00500ee06b4374851f00c21edc159822a803312d40038017000a209c5fa40178026001400b8d9f0032058c6d381ad0bc617940748475035636746b4829708760d5403740198026005c6cf861b027a00140958019026a38940288077001611d40fe822d020e0a1407e857303b236346c88da91b3603b422d81b72071008601684f901c236a41ae80028033004c00b8d29025604f400281e70432038c083801911fa04a403c4019802e004c00c826d04e2039200cc013002e35dc02482511b2203446c682ab04fd005e0b880170b4e0064134803f0042095c0f3800f043200ea010c4b5002e169c00c803f04d205c40038257001e424c89c814d007608a40ec802703fa00840128002807f001c00280bd077900660b8800502c6178c2f280190b7201ba00cc005026a00640238e7d09f2018a00bc4b502e20c5c0038005002e104c873803f02c609bc0cd806f007100fe25a8005000e005c20990e7001e05c413481e7007600fc1ef81cd0176086201fc4b502e2001c00b800f000a104c873826903ce00ec01c80211e923d1c087800308ea07f47db812d008500860c48171000e0c8c01e8f231e42382c087804b0506000c78f847504ba008201ec2ad02e2127c003832309021a0484f827b1c2a384c08786910006019470c403b800e0c8c73480010a7a396a01cc21900d1005e1278257096a05c4003800502c6176c261852301f2439c0378851023100560028135038239ca009c01300ea12d40028015007a005c00181ad00ee01440f04017800e00ec020803f007a00e4009800508ea005c21d843902e6382c6138e250466145200bc01300ea00140eb819d03de013c09581e71c4a10f4059805c802b01d425a8007000a005c09080370266000c02b815d02be005475a81d7033a0534095813508ea06140ab81df04d50056003800508ea10ec217843900f605340a5801500ce02dc73b8e7b030210d203dc01300ea001430a80510129019e0038005029a005405b81110349015e0098075000e00140058f0708ea10bc21c80511e0218540a68f05016e) (q (ReplayFast.packedGroup 5 0xea43628695001a04a40f4805f11922c6a006c20b000605f409482930ee6020c4924009816a00b2003c17d000604a4000823080070ebc0038003001607fa003c00300120034003800300162412003c0070026003c04e820914d1003e008800f18922902007c00f15c1004e00780070006004c00589bd142a220a009c0110006002c1058c4913da01cc4e140118006002c4fb400f84020024001800d80162832004c00300160024361808713ed00260058009020227ca004c0870099001e001800100120804003800b13f2016c507400980060004004800b13f1002600080030012002c62489ca8013000c000800b13fd001e001800100160512001c00303d20bbc68e83d504d6087c10140039ff64074361869b1f4612740008003000e3fec80e86c30d4219ec57d820100662c12003cffb0d361a940a3862b1716293a001cffb0d4219d480e86c30cf61a6c7d182ef1972347400080030402001c24e8b42800f077c01a8b6e8007004c000849d15c62c64039892e80030024002801f00020044003800f041e3f5c0018475026a0032007c011000e007c25a801902e2008a003c01f096a022c002800900020f541078267002e003c0398006801f175c002800b000204541b6800e802f175c1078439013d003e0048005026a1dcc0074009803e12d4000801120a2175c107800909be3f5c07980031e31002600580010022007c25a819120a2002410785d7115a0f54003c929092a1bdc49d872504d5000600f8001045a002c10782368003001400f821b06ea12d4003817100220084012800b0036005c00c802702fa00b40228001005203bc7328e5f015e39ba014c1a5044234741778886804f001400f821b06ea12d40038171002200840d2801701c201140c780590c22149c126402583d22c1403e80e10c21008600290e7063e0082011c0170986248a010c0050bae036487340118016083c0cf8236801b00440068280802305d40d3801102d90076177874b0e9a1d4480e86950d0e0c2c84c8b8a800703c4001401b84a6000a00cc2650005005e12f8002802b059c00140138216000a007c045001b003408180f51a5d003669b80371d15002e0fd8002800f000c0b381bd00fd000e006821103ce002c00a8013001a001c001826d0672086a005c00d000e004c005846d0f6e003c2eb8143066e086a00ac0130016003400f85d7000e0db425a821b079e05aa001c00d003e07140fb8002802700341118007001a005413e8391002615c200ac00d000e004c2ff83ab0681004e00682250026002c1ef8071001a088c23080c7044a002c01381608027002c23683df001a083c2eb819f02fe) (ReplayFast.packedGroup 2 0x54002800b000605f40948001161a001c0be8003025207a408f812700120804006815902be07440ed89f705de00745e085bf1716401c36881c30ac6117434a86e10d8a0e9c2bf8581013204dc57c806d09420f0c0558594801b000c0be812903d2001c004820101d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30773 : (runProg 6 (evenMask 217) (s30773,get4 s30773 0) p30773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h106 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s30773 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5481,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u126 Z3291 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z194,(R Z4956 u106 106),Z194,Z194⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5601 u38 38),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2083,Z6476,Z2083,Z2083⟩,⟨Z3500,(R Z7138 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z387,(R (R Z5212 u22 22) u106 106),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5766 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6684,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3718,(R (R Z7447 u28 28) u80 80),Z3718,Z3718⟩⟩,⟨⟨Z647,(R Z5365 u38 38),Z647,Z647⟩,⟨Z1566,(R Z6002 u99 99),Z1566,Z1566⟩,⟨(R u56 Z2888 56),(R Z6808 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7798 u99 99),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4582 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z5508,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R Z6308 u80 80),Z1899,Z1899⟩,⟨Z3333,Z7040,Z3333,Z3333⟩⟩,⟨⟨Z288,(R Z4981 u106 106),Z288,Z288⟩,⟨(R Z1125 u118 118),Z5633,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2200,Z6532,Z2200,Z2200⟩,⟨Z3569,(R Z7194 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z446,(R (R Z5256 u22 22) u100 100),Z446,Z446⟩,⟨Z1340,Z5818,Z1340,Z1340⟩,⟨(R Z2607 u118 118),(R Z6733 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3789,(R Z7523 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z695,(R (R Z5393 u53 53) u117 117),Z695,Z695⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u121 Z2959 121),(R Z6842 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1971 u118 118),(R Z6364 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3384,Z7063,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5006 u38 38) u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5664 u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R Z6574 u99 99),Z2310,Z2310⟩,⟨Z3614,Z7267,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5301 u22 22) u50 50),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1392 u123 123),(R (R Z5848 u53 53) u117 117),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2663 u99 99) u123 123),Z6751,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3866,Z7625,Z3866,Z3866⟩⟩,⟨⟨(R u7 Z722 7),(R Z5424 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z6112 u80 80),Z1659,Z1659⟩,⟨(R u57 Z3033 57),(R (R Z6866 u99 99) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4935 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1011 84),(R Z5565 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2013 71),(R Z6422 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),Z5035,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2402,(R Z6632 u99 99),Z2402,Z2402⟩,⟨Z3660,(R Z7340 u111 111),Z3660,Z3660⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5333 u93 93),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5964,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u56 Z2833 56),Z6773,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z4059,(R Z7746 u28 28),Z4059,Z4059⟩⟩,⟨⟨Z782,(R (R (R Z5450 u53 53) u100 100) u117 117),Z782,Z782⟩,⟨(R (R Z1760 u100 100) u106 106),Z6180,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u126 Z3200 126),(R Z6894 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4496 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),Z5487,(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1830,Z6260,Z1830,Z1830⟩,⟨(R u126 Z3303 126),(R Z6941 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4962 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5610 u106 106),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z6494 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3506,(R Z7153 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5222 u22 22) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5779 u53 53) u106 106) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2491 108),Z6710,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3737,(R (R Z7452 u28 28) u80 80),Z3737,Z3737⟩⟩,⟨⟨Z652,(R Z5374 u106 106),Z652,Z652⟩,⟨Z1585,Z6010,Z1585,Z1585⟩,⟨(R u56 Z2897 56),(R Z6815 u111 111),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4195 u22 22),(R Z7809 u111 111),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5514 u93 93),Z910,Z910⟩,⟨(R Z1921 u117 117),(R Z6318 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨Z293,Z4986,Z293,Z293⟩,⟨Z1129,(R Z5638 u50 50),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R (R Z6542 u28 28) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3575,(R Z7200 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1363 u28 28),(R Z5823 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩,⟨Z3830,(R Z7568 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z701 u80 80),(R Z5403 u50 50),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6068,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2963 121),(R Z6847 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R (R Z5546 u93 93) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1976 u118 118),Z6380,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3390,(R Z7071 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z324 71),(R Z5014 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,(R Z6592 u111 111),Z2339,Z2339⟩,⟨Z3619,(R Z7276 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z519,(R Z5306 u22 22),Z519,Z519⟩,⟨Z1424,(R Z5855 u50 50),Z1424,Z1424⟩,⟨(R u56 Z2671 56),Z6756,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3881,(R (R Z7690 u28 28) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z745 71),(R Z5429 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,Z6126,Z1680,Z1680⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6876,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u56 Z2047 56),Z6432,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3449,(R Z7118 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z340 7),Z5041,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z5731 u38 38),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2412,(R (R Z6644 u99 99) u111 111),Z2412,Z2412⟩,⟨Z3666,(R Z7357 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z603,(R Z5340 u100 100),Z603,Z603⟩,⟨(R u126 Z1541 126),Z5974,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2868,(R (R Z6783 u28 28) u80 80),Z2868,Z2868⟩,⟨Z4071,(R (R (R Z7751 u28 28) u99 99) u111 111),Z4071,Z4071⟩⟩,⟨⟨(R u1 Z821 1),(R Z5455 u38 38),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1767,(R Z6194 u28 28),Z1767,Z1767⟩,⟨(R u126 Z3206 126),Z6899,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4518 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z5494 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1839 u44 44),Z6276,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4968 u38 38) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5617,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6506 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3524,Z7172,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5233 u22 22) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R (R Z5792 u53 53) u117 117),Z1322,Z1322⟩,⟨(R u121 Z2541 121),Z6715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7466 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z663,(R (R (R Z5378 u53 53) u106 106) u117 117),Z663,Z663⟩,⟨Z1597,Z6022,Z1597,Z1597⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4212 u22 22) u38 38),(R (R Z7824 u99 99) u111 111),(R (R Z4212 u22 22) u38 38),(R (R Z4212 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4636 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5519 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1952,(R Z6328 u80 80),Z1952,Z1952⟩,⟨Z3359,(R Z7050 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4991 u38 38) u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1139 7),(R (R Z5643 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2274 108),(R Z6550 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3591,(R Z7241 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z487 u76 76),(R Z5285 u22 22),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1372,(R (R Z5828 u53 53) u117 117),Z1372,Z1372⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3854,(R (R Z7590 u28 28) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z705,(R (R Z5408 u53 53) u117 117),Z705,Z705⟩,⟨Z1643,(R Z6076 u99 99),Z1643,Z1643⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6853 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4298 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4720 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1003 84),(R Z5551 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z6400,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,(R (R Z7075 u80 80) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),(R Z5019 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2346,(R Z6602 u99 99),Z2346,Z2346⟩,⟨Z3642,(R (R Z7297 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z541 u76 76),(R Z5317 u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2694,(R Z6761 u111 111),Z2694,Z2694⟩,⟨Z3886,(R Z7733 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u12 Z764 12),Z5435,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1703 65),Z6152,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z3116 108),(R Z6886 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),(R (R (R Z5582 u53 53) u93 93) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2058,Z6446,Z2058,Z2058⟩,⟨Z3456,(R Z7128 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z344 7),Z5049,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2420,(R Z6652 u99 99),Z2420,Z2420⟩,⟨Z3691,(R Z7396 u111 111),Z3691,Z3691⟩⟩,⟨⟨Z618,(R Z5346 u50 50),Z618,Z618⟩,⟨(R u126 Z1546 126),Z5984,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6788 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4081 u106 106),(R (R Z7760 u28 28) u111 111),(R Z4081 u106 106),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5465 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z6206 u99 99),Z1779,Z1779⟩,⟨Z3231,Z6915,Z3231,Z3231⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4558 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5501,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R Z6294 u80 80),Z1871,Z1871⟩,⟨Z3322,(R Z7000 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4975 u53 53) u93 93) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,(R (R Z5628 u53 53) u117 117),Z1114,Z1114⟩,⟨(R (R Z2160 u44 44) u58 58),Z6516,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3550,(R Z7188 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z431 65),(R Z5245 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5806 u50 50),Z1336,Z1336⟩,⟨(R Z2556 u117 117),Z6723,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3760,(R (R Z7480 u80 80) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5386 u53 53) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1602 u93 93),Z6032,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2951 121),(R Z6836 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4227 u22 22),Z7835,(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨(R u84 Z945 84),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1961,(R Z6348 u80 80),Z1961,Z1961⟩,⟨Z3376,Z7059,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z315 7),(R Z4997 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5649 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z6564 u28 28),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨Z3608,(R Z7252 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5292 u22 22) u50 50),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1384,Z5837,Z1384,Z1384⟩,⟨Z2646,Z6747,Z2646,Z2646⟩,⟨Z3861,(R Z7595 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5419 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u80 80),(R Z6092 u111 111),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z3022 57),(R Z6860 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4927 u22 22) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R (R Z5560 u50 50) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3434,(R Z7080 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z332 71),(R Z5030 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5704 u53 53) u100 100) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2384 126),(R Z6620 u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z547 12),(R Z5327 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1443 u76 76),Z5954,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6767,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3967,(R (R Z7741 u28 28) u99 99),Z3967,Z3967⟩⟩,⟨⟨Z774,Z5441,Z774,Z774⟩,⟨(R Z1736 u50 50),Z6168,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6890,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4950,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1023,(R Z5590 u100 100),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u120 120),Z6460,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3488,(R Z7132 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z366 71),(R Z5200 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5757 u53 53) u106 106) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2426,Z6666,Z2426,Z2426⟩,⟨Z3710,(R (R Z7437 u80 80) u99 99),Z3710,Z3710⟩⟩,⟨⟨Z625,(R Z5355 u100 100),Z625,Z625⟩,⟨Z1557,(R Z5992 u28 28),Z1557,Z1557⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6798,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨Z4086,(R Z7769 u99 99),Z4086,Z4086⟩⟩,⟨⟨(R u65 Z849 65),(R Z5472 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z6224 u111 111),Z1790,Z1790⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z6925 u99 99),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩,Z4461⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4468,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5482 u50 50),Z859,Z859⟩,⟨Z1824,Z6248,Z1824,Z1824⟩,⟨(R u126 Z3293 126),(R Z6938 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4957,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5602 u38 38) u50 50),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2086 57),(R Z6484 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3501,Z7143,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z389 1),(R Z5217 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5767 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6688,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3722,(R (R Z7448 u28 28) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5367 u38 38) u50 50),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1568,(R Z6004 u99 99),Z1568,Z1568⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6810,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨Z4119,(R (R Z7800 u99 99) u111 111),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4586 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R (R Z5509 u93 93) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,(R (R Z6310 u28 28) u80 80),Z1902,Z1902⟩,⟨Z3337,Z7041,Z3337,Z3337⟩⟩,⟨⟨Z289,Z4983,Z289,Z289⟩,⟨(R Z1126 u118 118),(R (R Z5634 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2206,(R Z6534 u28 28),Z2206,Z2206⟩,⟨Z3570,(R (R Z7195 u80 80) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1341,(R (R Z5819 u53 53) u117 117),Z1341,Z1341⟩,⟨(R Z2608 u118 118),Z6734,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3799,(R (R Z7524 u28 28) u99 99),Z3799,Z3799⟩⟩,⟨⟨Z696,Z5395,Z696,Z696⟩,⟨Z1614,Z6056,Z1614,Z1614⟩,⟨(R u121 Z2960 121),(R Z6843 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4695 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5542 u93 93) u106 106),Z969,Z969⟩,⟨(R Z1973 u118 118),Z6368,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3385,(R Z7068 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),(R Z5007 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5667 u100 100) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6576 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3615,(R Z7269 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5302 u22 22) u50 50),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1393 u123 123),(R (R Z5849 u53 53) u117 117),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2664 u99 99) u123 123),Z6752,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3868,(R (R Z7645 u28 28) u99 99),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5425 u50 50) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3034 57),(R Z6867 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4354 u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,Z4937,Z87,Z87⟩,⟨(R u84 Z1012 84),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2019 71),(R Z6424 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z337 7),(R Z5036 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5724 u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2403,(R Z6634 u99 99),Z2403,Z2403⟩,⟨Z3661,Z7342,Z3661,Z3661⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R Z5336 u53 53) u93 93) u117 117),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5968,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u56 Z2834 56),(R Z6779 u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z4060,(R Z7747 u28 28),Z4060,Z4060⟩⟩,⟨⟨Z811,(R Z5452 u100 100),Z811,Z811⟩,⟨(R (R Z1762 u100 100) u106 106),Z6184,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 Z3202 126),Z6895,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4498 u53 53) u100 100) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5488 u50 50),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1831,Z6264,Z1831,Z1831⟩,⟨(R u126 Z3306 126),(R Z6949 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4965,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5613 u53 53) u106 106) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z6496 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3517,(R Z7156 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5227 u22 22) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5784 u53 53) u106 106) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2497 108),Z6712,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3750,(R (R Z7461 u80 80) u99 99),Z3750,Z3750⟩⟩,⟨⟨Z653,(R Z5375 u106 106),Z653,Z653⟩,⟨Z1586,Z6012,Z1586,Z1586⟩,⟨(R (R u56 Z2903 56) u64 64),Z6817,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R (R Z4199 u22 22) u93 93),Z7810,(R (R Z4199 u22 22) u93 93),(R (R Z4199 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4623,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R (R Z5515 u50 50) u93 93),Z915,Z915⟩,⟨(R Z1922 u117 117),(R Z6320 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3352,Z7045,Z3352,Z3352⟩⟩,⟨⟨Z294,(R (R Z4987 u53 53) u117 117),Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),(R (R Z6544 u28 28) u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3578,(R Z7217 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z459,(R (R Z5275 u22 22) u106 106),Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2619,Z6739,Z2619,Z2619⟩,⟨Z3831,(R Z7578 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5404 u50 50) u53 53) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6070,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6848,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4283⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4715 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R (R (R (R Z5547 u53 53) u93 93) u106 106) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨Z3422,(R (R Z7072 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5015 u50 50) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5686 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u111 111),Z6594,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3620,(R Z7284 u111 111),Z3620,Z3620⟩⟩,⟨⟨Z535,(R (R (R Z5308 u22 22) u53 53) u117 117),Z535,Z535⟩,⟨(R u84 Z1425 84),(R Z5856 u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u56 Z2672 56),(R Z6757 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3882,(R Z7692 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u71 Z748 71),(R Z5430 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z6130 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6881 u111 111),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4941 u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z5576 u50 50) u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2048,(R Z6440 u111 111),Z2048,Z2048⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),(R (R Z5738 u38 38) u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2413,(R Z6646 u99 99),Z2413,Z2413⟩,⟨Z3668,Z7369,Z3668,Z3668⟩⟩,⟨⟨Z609,(R Z5342 u106 106),Z609,Z609⟩,⟨(R u126 Z1542 126),Z5976,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2869,(R Z6785 u80 80),Z2869,Z2869⟩,⟨Z4072,(R (R Z7752 u28 28) u99 99),Z4072,Z4072⟩⟩,⟨⟨(R u1 Z823 1),(R Z5456 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R Z6196 u28 28),Z1770,Z1770⟩,⟨(R u126 Z3209 126),Z6900,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4530 u38 38) u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1842 u44 44),(R Z6284 u111 111),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3319,(R Z6993 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z247,(R (R Z4969 u93 93) u106 106),Z247,Z247⟩,⟨Z1108,(R (R Z5621 u53 53) u117 117),Z1108,Z1108⟩,⟨(R Z2131 u106 106),(R Z6508 u99 99),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3545,(R Z7173 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z427 65),(R Z5240 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5795,Z1326,Z1326⟩,⟨(R u121 Z2542 121),(R Z6716 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,(R (R Z7469 u80 80) u99 99),Z3757,Z3757⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5380 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1598,Z6024,Z1598,Z1598⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4215 u22 22) u106 106),(R Z7825 u99 99),(R (R Z4215 u22 22) u106 106),(R (R Z4215 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5520 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,(R Z6332 u80 80),Z1954,Z1954⟩,⟨Z3372,Z7051,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4992 u100 100) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5645,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z6552 u28 28),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3593,(R Z7248 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5286 u22 22) u50 50),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1373,Z5831,Z1373,Z1373⟩,⟨Z2634,Z6743,Z2634,Z2634⟩,⟨Z3858,(R Z7591 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5413 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z6080,Z1650,Z1650⟩,⟨(R u57 Z3019 57),(R Z6856 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4730,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5552 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),Z6404,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,(R Z7076 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),(R Z5020 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R (R Z5696 u50 50) u100 100),Z1177,Z1177⟩,⟨(R Z2347 u111 111),Z6610,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3644,(R Z7299 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z543 u76 76),Z5319,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1433,(R (R Z5865 u53 53) u117 117),Z1433,Z1433⟩,⟨(R u84 Z2696 84),Z6762,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3923,(R (R Z7734 u28 28) u99 99),Z3923,Z3923⟩⟩,⟨⟨(R u12 Z769 12),(R Z5437 u50 50),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1704 65),(R Z6160 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z3117 108),Z6887,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4946 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z5583 u53 53) u93 93) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2071,Z6448,Z2071,Z2071⟩,⟨Z3458,(R Z7129 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5052 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2423,Z6654,Z2423,Z2423⟩,⟨Z3696,(R (R Z7413 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨Z620,(R (R Z5348 u53 53) u117 117),Z620,Z620⟩,⟨(R Z1547 u93 93),Z5986,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z6790 u80 80) u111 111),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨(R Z4082 u106 106),(R Z7761 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5467 u50 50) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z6208 u99 99),Z1787,Z1787⟩,⟨(R (R Z3232 u61 61) u64 64),Z6920,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4559 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z5502,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1882,(R Z6296 u80 80),Z1882,Z1882⟩,⟨Z3325,Z7037,Z3325,Z3325⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4977 u93 93),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1116,Z5630,Z1116,Z1116⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6524 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3563,(R Z7189 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z436,(R (R (R Z5248 u22 22) u100 100) u106 106),Z436,Z436⟩,⟨Z1337,(R (R Z5807 u53 53) u117 117),Z1337,Z1337⟩,⟨Z2589,(R Z6724 u99 99),Z2589,Z2589⟩,⟨Z3762,(R Z7481 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z683,Z5390,Z683,Z683⟩,⟨(R Z1603 u93 93),Z6036,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4230 u22 22) u50 50),Z7848,(R (R Z4230 u22 22) u50 50),(R (R Z4230 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4650 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z5530 u93 93) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,Z6352,Z1963,Z1963⟩,⟨Z3378,Z7060,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5652,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6568 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3610,(R Z7255 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R (R Z5294 u22 22) u53 53) u117 117),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z1389 u123 123),(R Z5838 u50 50),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2652,Z6748,Z2652,Z2652⟩,⟨Z3862,(R Z7596 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5421 u93 93) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u80 80),Z6094,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z3029 57),Z6861,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4930 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5561 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),Z6416,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z333 71),Z5031,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u126 Z2388 126),Z6622,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,(R Z7333 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5328 u93 93) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨Z2825,(R Z6769 u28 28),Z2825,Z2825⟩,⟨Z3971,(R Z7742 u28 28),Z3971,Z3971⟩⟩,⟨⟨(R u12 Z775 12),Z5442,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1744,Z6172,Z1744,Z1744⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4951,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1034,(R Z5591 u100 100),Z1034,Z1034⟩,⟨(R Z2080 u120 120),Z6464,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3489,(R (R Z7134 u28 28) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5202 u22 22) u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R Z5760 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2427,Z6672,Z2427,Z2427⟩,⟨Z3712,(R (R Z7444 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨Z629,(R Z5358 u100 100),Z629,Z629⟩,⟨Z1560,Z5994,Z1560,Z1560⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6799 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨Z4091,Z7771,Z4091,Z4091⟩⟩,⟨⟨(R u65 Z851 65),Z5473,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z6226,Z1791,Z1791⟩,⟨(R Z3259 u123 123),Z6927,(R Z3259 u123 123),(R Z3259 u123 123)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4486 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5483,Z864,Z864⟩,⟨Z1825,Z6252,Z1825,Z1825⟩,⟨(R u126 Z3294 126),(R (R Z6939 u80 80) u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4958,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),Z6488,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,Z7144,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6704 u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3733,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3733,Z3733⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1579,Z6006,Z1579,Z1579⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6811 u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨Z4120,(R Z7801 u99 99),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4587 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5511 u93 93) u106 106),Z908,Z908⟩,⟨Z1919,(R (R Z6312 u28 28) u80 80),Z1919,Z1919⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨Z291,Z4984,Z291,Z291⟩,⟨(R Z1127 u118 118),Z5636,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,(R Z6536 u28 28),Z2207,Z2207⟩,⟨Z3572,(R Z7197 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,Z5821,Z1358,Z1358⟩,⟨(R Z2611 u118 118),Z6735,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3823,(R Z7526 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z699 u80 80),Z5396,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6060,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2961 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4696 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5543 u93 93) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1974 u118 118),Z6370,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3386,(R Z7069 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6580,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3616,(R Z7273 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1421,Z5852,Z1421,Z1421⟩,⟨(R (R Z2665 u99 99) u123 123),Z6753,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3875,(R Z7647 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z725 7),(R Z5426 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z6118,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3071,(R Z6868 u99 99),Z3071,Z3071⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4938 u93 93),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5570 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2024 u99 99) u111 111),Z6428,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3446,Z7105,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z338 7),Z5037,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z5725 u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2404,(R Z6636 u99 99),Z2404,Z2404⟩,⟨Z3663,(R Z7354 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5338 u93 93),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5970 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2842,(R Z6780 u80 80),Z2842,Z2842⟩,⟨(R Z4067 u93 93),(R (R Z7748 u28 28) u99 99),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5453 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z6188,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z3203 126),Z6896,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4430 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4508 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z5490 u53 53) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1834,(R Z6268 u99 99),Z1834,Z1834⟩,⟨(R Z3315 u120 120),(R Z6961 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5615 u106 106),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3519,Z7158,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5785 u53 53) u106 106) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6713,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3752,(R Z7463 u80 80),Z3752,Z3752⟩⟩,⟨⟨Z654,(R (R Z5376 u50 50) u106 106),Z654,Z654⟩,⟨Z1588,(R Z6018 u111 111),Z1588,Z1588⟩,⟨(R u57 Z2940 57),(R Z6819 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4203 u22 22),(R Z7815 u111 111),(R Z4203 u22 22),(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4634 u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z5516 u93 93),Z932,Z932⟩,⟨(R Z1923 u117 117),(R (R Z6322 u80 80) u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3353,(R Z7046 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z295,Z4989,Z295,Z295⟩,⟨(R u7 Z1135 7),(R Z5641 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2219 108),(R Z6546 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3579,(R Z7220 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z472,(R (R Z5279 u22 22) u50 50),Z472,Z472⟩,⟨(R Z1366 u28 28),(R Z5826 u50 50),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2620,Z6740,Z2620,Z2620⟩,⟨Z3835,(R Z7588 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z703,(R Z5406 u50 50),Z703,Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6072,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4716 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R (R Z5549 u93 93) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),(R Z6392 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3424,(R Z7073 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z326 71),(R Z5016 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5692 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u111 111),Z6596,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3621,(R Z7290 u111 111),Z3621,Z3621⟩⟩,⟨⟨Z538,(R (R (R Z5309 u22 22) u53 53) u117 117),Z538,Z538⟩,⟨Z1427,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1427,Z1427⟩,⟨(R u56 Z2683 56),Z6758,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3883,Z7704,Z3883,Z3883⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5431 u100 100),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u65 Z1694 65),(R Z6132 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6884,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4379 u38 38) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4942 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u56 Z2049 56),Z6442,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3452,Z7123,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z342 7),(R Z5045 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1235,Z1235⟩,⟨Z2415,(R Z6648 u99 99),Z2415,Z2415⟩,⟨Z3689,(R Z7382 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z612,Z5344,Z612,Z612⟩,⟨(R u126 Z1544 126),Z5978,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z6786 u80 80) u99 99),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨(R Z4074 u100 100),(R (R Z7753 u28 28) u99 99),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,Z6200,Z1771,Z1771⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6902 u80 80),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5498 u50 50),Z895,Z895⟩,⟨(R Z1843 u44 44),Z6288,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3320,(R (R Z6994 u28 28) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z268 u22 22),(R Z4971 u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1110,Z5625,Z1110,Z1110⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6512,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5241 u22 22) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5798 u53 53) u117 117),Z1328,Z1328⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,(R (R (R Z7471 u80 80) u99 99) u111 111),Z3758,Z3758⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5381 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),Z6028,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6832 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4218 u22 22),(R (R Z7830 u99 99) u111 111),(R Z4218 u22 22),(R Z4218 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4646,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5522 u93 93) u100 100) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1955,(R (R Z6340 u80 80) u111 111),Z1955,Z1955⟩,⟨Z3373,(R Z7053 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z306 7),(R Z4995 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5646,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R (R Z6560 u28 28) u111 111),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨Z3595,(R Z7249 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R (R Z5288 u22 22) u53 53) u117 117),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1375,(R (R Z5833 u53 53) u117 117),Z1375,Z1375⟩,⟨Z2640,(R Z6745 u111 111),Z2640,Z2640⟩,⟨Z3859,(R Z7592 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5414 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u80 80),Z6082,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z3020 57),Z6857,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4921 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1005 84),(R Z5558 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,(R Z7077 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z330 71),Z5021,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z5698 u53 53) u100 100) u117 117),Z1182,Z1182⟩,⟨(R u126 Z2377 126),Z6612,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3645,(R (R Z7300 u80 80) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z544 u76 76),Z5322,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u84 Z1435 84),Z5868,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u84 Z2701 84),Z6763,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3955,(R Z7736 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u12 Z770 12),Z5438,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R Z3119 u123 123),Z6888,(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨(R u84 Z1021 84),(R Z5586 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6452,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3469,(R (R Z7130 u28 28) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5053 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5753 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2424,Z6656,Z2424,Z2424⟩,⟨Z3707,(R (R Z7416 u80 80) u99 99),Z3707,Z3707⟩⟩,⟨⟨Z621,Z5350,Z621,Z621⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨(R Z2876 u120 120),(R Z6791 u80 80),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R Z4083 u106 106),(R Z7762 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5468 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6212,Z1788,Z1788⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6922 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4570 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5504 u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1893 u38 38),(R Z6300 u80 80),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3326,(R Z7038 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4978 u93 93),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1119,Z5631,Z1119,Z1119⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6526,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3564,(R Z7191 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z440,(R (R Z5253 u22 22) u100 100),Z440,Z440⟩,⟨Z1338,(R (R Z5812 u53 53) u117 117),Z1338,Z1338⟩,⟨Z2596,Z6731,Z2596,Z2596⟩,⟨Z3763,(R Z7491 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z686,(R Z5391 u50 50),Z686,Z686⟩,⟨Z1604,Z6040,Z1604,Z1604⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4659 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z5531 u93 93) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1965,Z6360,Z1965,Z1965⟩,⟨Z3380,(R Z7061 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z317 7),(R Z5000 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5658 u38 38) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6570,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3611,(R Z7256 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z493,(R (R Z5298 u22 22) u50 50),Z493,Z493⟩,⟨(R Z1390 u123 123),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z6749 u80 80),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3863,Z7604,Z3863,Z3863⟩⟩,⟨⟨(R u7 Z719 7),(R Z5422 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u80 80),Z6100,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z3030 57),(R Z6863 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4931 u22 22) u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1997 7),Z6418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3439,Z7090,Z3439,Z3439⟩⟩,⟨⟨Z334,(R (R Z5032 u53 53) u117 117),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5717 u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2390 126),Z6628,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3653,Z7337,Z3653,Z3653⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5330 u93 93) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1464,Z5958,Z1464,Z1464⟩,⟨(R u56 Z2830 56),Z6771,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4055 u22 22),(R Z7743 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩,⟨⟨(R u12 Z776 12),(R Z5446 u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,(R Z6176 u80 80),Z1757,Z1757⟩,⟨(R u126 Z3198 126),Z6892,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4952 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1044 u22 22),(R (R (R Z5594 u53 53) u100 100) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6468 u99 99),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3491,(R Z7135 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z370 71),(R Z5203 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5761 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,(R Z6680 u111 111),Z2454,Z2454⟩,⟨Z3713,(R (R Z7445 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨Z632,(R (R (R Z5359 u53 53) u100 100) u117 117),Z632,Z632⟩,⟨Z1562,Z5996,Z1562,Z1562⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6801,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨Z4095,(R Z7777 u99 99),Z4095,Z4095⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5477 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z6232,Z1819,Z1819⟩,⟨(R (R Z3260 u111 111) u123 123),Z6930,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4490 u50 50) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5484 u53 53) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1828,(R Z6256 u28 28),Z1828,Z1828⟩,⟨(R u126 Z3302 126),(R Z6940 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5609 u106 106),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,(R Z7145 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),(R Z5220 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z1288,Z1288⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6708 u111 111),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R (R Z7451 u28 28) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R Z651 u93 93),(R Z5373 u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,Z6008,Z1584,Z1584⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6813,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R Z4191 u22 22),Z7806,(R Z4191 u22 22),(R Z4191 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4590,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5513 u93 93),Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z6316 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z292,(R Z4985 u50 50),Z292,Z292⟩,⟨(R Z1128 u118 118),Z5637,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2210 u44 44),(R Z6538 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3574,(R (R Z7199 u80 80) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5272 u22 22) u106 106),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1362 u28 28),Z5822,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2612 u118 118),Z6737,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3824,Z7538,Z3824,Z3824⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5399 u53 53) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2962 121),(R Z6846 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R (R Z5544 u93 93) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1975 u118 118),(R Z6374 u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3388,(R Z7070 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R Z5013 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5670 u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6584,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3618,(R (R Z7275 u99 99) u111 111),Z3618,Z3618⟩⟩,⟨⟨(R u12 Z503 12),(R Z5305 u22 22),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u84 Z1422 84),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2666,(R Z6754 u28 28),Z2666,Z2666⟩,⟨Z3880,(R Z7689 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6124,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6875 u111 111),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5571 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z3447,(R Z7108 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5038 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1222,Z1222⟩,⟨Z2407,(R (R Z6642 u99 99) u111 111),Z2407,Z2407⟩,⟨Z3665,(R (R Z7355 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z599,(R Z5339 u93 93),Z599,Z599⟩,⟨(R u126 Z1539 126),(R Z5972 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2851 u53 53),(R Z6782 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R Z4068 u93 93),(R (R Z7749 u28 28) u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5454 u38 38) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6192,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u126 Z3205 126),(R Z6898 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4510 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z5493,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1837,Z6272,Z1837,Z1837⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4967 u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5616 u106 106),Z1104,Z1104⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3521,Z7165,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5790 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z6714,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,(R (R Z7465 u80 80) u111 111),Z3754,Z3754⟩⟩,⟨⟨Z657,(R Z5377 u106 106),Z657,Z657⟩,⟨Z1589,(R Z6020 u111 111),Z1589,Z1589⟩,⟨(R u57 Z2941 57),(R Z6822 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4210 u22 22) u38 38),Z7817,(R (R Z4210 u22 22) u38 38),(R (R Z4210 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4635 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z5517 u53 53) u93 93) u117 117),Z935,Z935⟩,⟨Z1951,(R (R Z6324 u80 80) u99 99),Z1951,Z1951⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩,⟨⟨Z296,Z4990,Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5642 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2241 u99 99) u111 111) u123 123),(R Z6548 u28 28),(R (R (R Z2241 u99 99) u111 111) u123 123),(R (R (R Z2241 u99 99) u111 111) u123 123)⟩,⟨Z3589,(R Z7231 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z483,(R Z5284 u22 22),Z483,Z483⟩,⟨Z1370,(R Z5827 u50 50),Z1370,Z1370⟩,⟨Z2623,(R Z6741 u99 99),Z2623,Z2623⟩,⟨Z3841,(R Z7589 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R Z704 u80 80),(R Z5407 u50 50),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1637,(R Z6074 u99 99),Z1637,Z1637⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6851,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4297 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4719 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R (R Z5550 u93 93) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z6394,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,(R Z7074 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5693 u50 50) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u111 111),Z6600,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3633,(R Z7295 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z540 u76 76),(R Z5312 u22 22),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1429 84),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6759,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,⟨Z3885,(R Z7716 u99 99),Z3885,Z3885⟩⟩,⟨⟨(R u12 Z759 12),(R Z5433 u106 106),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1695 65),(R Z6142 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z3114 108),Z6885,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5580 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2052 u38 38),Z6444,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5047 u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R Z5742 u38 38) u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,(R Z6650 u99 99),Z2418,Z2418⟩,⟨Z3690,Z7387,Z3690,Z3690⟩⟩,⟨⟨Z615,Z5345,Z615,Z615⟩,⟨(R u126 Z1545 126),Z5980,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6787 u80 80),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨(R Z4079 u38 38),(R Z7754 u28 28),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5464 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1773,Z6204,Z1773,Z1773⟩,⟨Z3211,(R Z6910 u99 99),Z3211,Z3211⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4555 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5499 u53 53) u117 117),Z897,Z897⟩,⟨(R Z1844 u44 44),Z6292,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3321,(R Z6996 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z269 u38 38),(R Z4972 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1113,(R Z5626 u50 50),Z1113,Z1113⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6514,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1331,Z1331⟩,⟨(R u121 Z2548 121),(R Z6721 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,(R (R Z7472 u80 80) u99 99),Z3759,Z3759⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5382,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1601 u93 93),Z6030,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2950 121),Z6834,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4219 u22 22),(R Z7832 u99 99),(R Z4219 u22 22),(R Z4219 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5524 u93 93) u100 100),Z943,Z943⟩,⟨Z1957,(R Z6342 u80 80),Z1957,Z1957⟩,⟨Z3375,(R Z7058 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4996 u50 50) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5648 u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z6562 u28 28),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3596,(R (R Z7250 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5290 u22 22),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1379,(R (R Z5834 u53 53) u117 117),Z1379,Z1379⟩,⟨Z2643,Z6746,Z2643,Z2643⟩,⟨Z3860,(R (R Z7594 u28 28) u111 111),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z713 7),(R Z5418 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,Z6084,Z1654,Z1654⟩,⟨(R u57 Z3021 57),Z6858,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4924 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1006 84),(R Z5559 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3433,(R (R Z7079 u80 80) u111 111),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z331 71),Z5029,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2382 126),(R Z6618 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3647,(R Z7302 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z545,(R (R Z5323 u53 53) u117 117),Z545,Z545⟩,⟨(R u84 Z1438 84),(R (R Z5871 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u84 Z2707 84),(R Z6764 u80 80),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R (R Z3959 u53 53) u117 117),(R Z7740 u28 28),(R (R Z3959 u53 53) u117 117),(R (R Z3959 u53 53) u117 117)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5439 u53 53) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1714,Z6164,Z1714,Z1714⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6889,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4948 u53 53) u117 117),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z1022 84),(R (R Z5588 u100 100) u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2078 u100 100),(R Z6456 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3472,(R Z7131 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5198 u22 22) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5755 u50 50) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R Z6664 u111 111),Z2425,Z2425⟩,⟨Z3708,(R (R Z7427 u80 80) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z623,(R (R Z5353 u100 100) u106 106),Z623,Z623⟩,⟨Z1554,(R Z5990 u28 28),Z1554,Z1554⟩,⟨(R Z2877 u117 117),(R Z6796 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z4084 u106 106),(R Z7768 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5469 u53 53) u106 106) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,Z6216,Z1789,Z1789⟩,⟨(R (R Z3234 u61 61) u64 64),Z6924,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5505 u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),(R Z6304 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3328,Z7039,Z3328,Z3328⟩⟩,⟨⟨Z287,(R Z4979 u100 100),Z287,Z287⟩,⟨(R Z1124 u118 118),(R Z5632 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨Z3566,(R (R Z7192 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1339,(R Z5817 u50 50),Z1339,Z1339⟩,⟨Z2602,Z6732,Z2602,Z2602⟩,⟨Z3764,(R Z7502 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z687,Z5392,Z687,Z687⟩,⟨(R Z1605 u93 93),(R Z6044 u80 80),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2958 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5534 u38 38) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1968,(R Z6362 u28 28),Z1968,Z1968⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),(R Z5001 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨Z3613,(R Z7265 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1391 u123 123),(R Z5841 u50 50),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2661 u123 123),Z6750,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3864,Z7610,Z3864,Z3864⟩⟩,⟨⟨(R u7 Z720 7),(R Z5423 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u80 80),Z6108,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z3031 57),(R Z6864 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z5564 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2007 71),Z6420,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3441,Z7093,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z335 7),Z5034,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z5719 u38 38) u50 50),Z1210,Z1210⟩,⟨(R u126 Z2394 126),(R Z6630 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,Z7338,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z557 12),(R Z5332 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5962,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u56 Z2832 56),(R Z6772 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z4058,(R (R Z7745 u28 28) u111 111),Z4058,Z4058⟩⟩,⟨⟨(R u12 Z777 12),(R Z5449 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6178,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u126 Z3199 126),Z6893,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4953,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5597 u100 100),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6472,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3498,(R Z7136 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1271 121),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,Z6682,Z2463,Z2463⟩,⟨Z3715,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5363 u38 38) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1563,Z5998,Z1563,Z1563⟩,⟨(R u56 Z2885 56),(R Z6803 u111 111),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4102,Z7796,Z4102,Z4102⟩⟩,⟨⟨(R u65 Z854 65),Z5480,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z6236 u80 80),Z1821,Z1821⟩,⟨(R (R Z3263 u111 111) u123 123),Z6931,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩,Z4465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30773 ok30773)
