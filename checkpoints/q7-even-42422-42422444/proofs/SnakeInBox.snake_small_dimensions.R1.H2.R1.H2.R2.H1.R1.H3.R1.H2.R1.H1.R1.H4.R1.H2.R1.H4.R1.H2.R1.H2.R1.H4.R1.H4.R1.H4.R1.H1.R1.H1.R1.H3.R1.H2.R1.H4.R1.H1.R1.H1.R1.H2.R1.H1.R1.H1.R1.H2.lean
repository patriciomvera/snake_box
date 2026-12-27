import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159514902604) (lf 57349) (lf 57349)) (node (lf 12416508069) (lf 918833285130944564) (lf 12416508069) (lf 12416508069)) (node (lf 12396576851988690042896) (lf 8412724216084984234060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 112710479126669) (lf 819740898920677404) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 100061598449718) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 1117018060370149476) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 855785094202769428) (lf 3522869) (lf 3522869))) (node (node (lf 5704491029) (lf 9150611967044938924060) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629418) (lf 954875276826345530) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 134155788124324) (lf 138001058545686) (lf 134155788124324) (lf 134155788124324)) (node (lf 3309935) (lf 8781442903887011250214) (lf 3309935) (lf 3309935))) (node (node (lf 8117414157133615939724) (lf 8412634126500250615852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15436792002) (lf 1035945568885194816) (lf 15436792002) (lf 15436792002)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219)) (lf 918833289358835764))) (node (node (node (lf 1204363) (lf 117656200593419) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 954862083089530932) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 1026937269984641108) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7453178237092054122508) (lf 3162383) (lf 3162383))) (node (node (lf 385035) (lf 85769020981276) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 9150503894947532996662) (lf 3691421747) (lf 3691421747)) (node (lf 52232909938767) (lf 1130511267736879112) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375425) (lf 792721505414152214) (lf 3375425) (lf 3375425))) (node (node (lf 954862087519248516) (lf 8412526040109193527340) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823216705591) (lf 117654858416186) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 1130525562596212762) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 936853183077679166) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 1008900880974168108) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 125352782102592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543)) (lf 100059853537291))) (node (node (node (lf 10000343173) (lf 125352782102539) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 98964502954036) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 1026938369496268886) (lf 14295802005) (lf 14295802005)) (node (lf 3195163) (lf 7453277316283856453644) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 1026906483658915868) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 8412724203990356328502) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321425) (lf 1103478675124649996) (lf 15101321425) (lf 15101321425)) (node (lf 3424597) (lf 909828290133966874) (lf 3424597) (lf 3424597))) (node (node (lf 1269787) (lf 94562295431212) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1117019159478976570) (lf 13624713411) (lf 13624713411)) (node (lf 1639368545190641708) (lf 1130496975964553252) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 918820095219302428)) (node (node (lf 10773132750418740527108) (lf 819754092120686644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436448781) (lf 116556688949320) (lf 5436448781) (lf 5436448781)) (node (lf 16577650871) (lf 720657313366704136) (lf 16577650871) (lf 16577650871)) (lf 9328869434))) (node (node (node (lf 9731907717) (lf 774704904928591900) (lf 9731907717) (lf 9731907717)) (node (lf 3288719403) (lf 100059853570102) (lf 3288719403) (lf 3288719403)) (node (lf 14967038163) (lf 1117018059967332442) (lf 14967038163) (lf 14967038163)) (node (lf 3260711) (lf 765699907515662356) (lf 3260711) (lf 3260711))) (node (node (lf 5570207763) (lf 9150539909450900865052) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091735) (lf 6040322106) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 1103478675661520916) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 104465953980478) (lf 3408225) (lf 3408225))) (node (node (lf 156132597514252) (lf 94565114052652) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907840311491) (lf 112156226453568) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040730801) (lf 1130525563401519142) (lf 16040730801) (lf 16040730801)) (lf 94567328596012)) (node (node (lf 1368103) (lf 1026919677798334516) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 126452293746760) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 1071944681372106760) (lf 2007261) (lf 2007261)) (lf 6040322059)))) (node (node (node (node (lf 548869) (lf 1117004867103031372) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 1008905279020531764) (lf 12416508041) (lf 12416508041)) (node (lf 15101206735) (lf 1026932872340865100) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 112711552966797) (lf 8412535038512355262492) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 100062672191542) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 855765300040679444) (lf 3522871) (lf 3522871))) (node (node (lf 99516339626131) (lf 1035913684658733084) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058221) (lf 1035940071326974010) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012188368994) (lf 134700241584150) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391859) (lf 7453340386469849055280) (lf 3391859) (lf 3391859))) (node (node (lf 4228112411) (lf 918828890439909420) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 123151745499200) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 138000521297968) (lf 2023603) (lf 2023603)) (lf 98962086723595))) (node (node (node (lf 1597587) (lf 126450683035659) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 954862084163272756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 101165808320524) (lf 3293455) (lf 3293455))) (node (node (lf 81605370723245044590002182) (lf 918820090991345692) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8412670160794827784246) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 134699302060040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522881) (lf 87970997403670) (lf 3522881) (lf 3522881))) (node (node (lf 5838725143) (lf 810742499382820908) (lf 5838725143) (lf 5838725143)) (node (lf 1564854) (lf 7114276922) (lf 1564854) (lf 1564854)) (node (lf 7449960491) (lf 138000119103530) (lf 7449960491) (lf 7449960491)) (node (lf 3383707) (lf 999906876395864132) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 94566456442924) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 136347495776320) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 1130525565414785092) (lf 8121147447) (lf 8121147447)) (lf 100064886997046))) (node (node (node (lf 11074117765) (lf 136347495776267) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 9150593965840568942644) (lf 3288703013) (lf 3288703013)) (node (lf 1540295950055694418) (lf 1008923972731666518) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3326235) (lf 7453340366678639755276) (lf 3326235) (lf 3326235))) (node (node (lf 10805715085) (lf 85770363273244) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1026920777712959542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101304993) (lf 1130514566540247052) (lf 15101304993) (lf 15101304993)) (node (lf 3408215) (lf 7674728324857902694426) (lf 3408215) (lf 3408215))) (node (node (lf 50031738740763) (lf 94564040261676) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 136347898544186) (lf 1728707) (lf 1728707)) (node (lf 69826438324303) (lf 1130507971080994852) (lf 69826438324303) (lf 69826438324303)) (lf 1026906486276390940)) (node (node (lf 15369281699) (lf 7896026217641687826484) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 1117010363385823304) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 675614717875765256) (lf 206716307161192) (lf 206716307161192)) (lf 125353654517818))) (node (node (node (lf 352267) (lf 810733699129049116) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 963870381587251254) (lf 3154468903) (lf 3154468903)) (node (lf 16711868629) (lf 8456585306) (lf 16711868629) (lf 16711868629)) (node (lf 3195179) (lf 882793497827508244) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 963856089278496796) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7114063930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1035953273856082082) (lf 1103489670777962516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539297) (lf 122058140024926) (lf 3539297) (lf 3539297))) (node (node (lf 88521223397517) (lf 954857684640268332) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 112157300195392) (lf 125907840311429) (lf 125907840311429)) (node (lf 15973613744) (lf 1103478677137915946) (lf 15973613744) (lf 15973613744)) (lf 94567328710700)) (node (node (lf 10847144907794593103878) (lf 98964502691892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 8412670172889455689804) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 7674701293364533772296) (lf 69826438225983) (lf 69826438225983)) (lf 7114063883)))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 1116991671688036404) (lf 12416589961) (lf 12416589961)) (node (lf 15101206673) (lf 9150621000632472748108) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))) (node (node (lf 7527046286980976582794) (lf 819740902544556060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 963870381587365942) (lf 11879702701) (lf 11879702701)) (node (lf 14832738461) (lf 137999447818248) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7674755343157132083220) (lf 3473723) (lf 3473723))) (node (node (lf 117108525670533) (lf 6715425585324827770924) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 116554273030202) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 1130494776270176282) (lf 15504007335) (lf 15504007335)) (node (lf 3252619) (lf 104465953521726) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 8486457131592242069548) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8456454208) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795)) (lf 1035926877187244043))) (node (node (node (lf 872488965) (lf 8456454151) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 8412679166894570913844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531270608053633044) (lf 8486529211176512684116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927))) (node (node (lf 1433739) (lf 1008892084880932892) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 963870381855916086) (lf 12148170899) (lf 12148170899)) (node (lf 15034212558) (lf 1130484879725854732) (lf 15034212558) (lf 15034212558)) (node (lf 3424585) (lf 882787997316579350) (lf 3424585) (lf 3424585))) (node (node (lf 12215050386) (lf 7527091331768779194412) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028272) (lf 1035951066443415610) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 138002266587210) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 12013854883) (lf 1026915280154820652) (lf 12013854883) (lf 12013854883)) (node (lf 113263322349706) (lf 1035940071326974024) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679)) (lf 100064887291958))) (node (node (node (lf 13221798021) (lf 6641602571436743295004) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 1026938371241181270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490077) (lf 8191264172823892541452) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 918820093004709916) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424645268) (lf 1035927978309894198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17248821409) (lf 137998105378828) (lf 17248821409) (lf 17248821409)) (node (lf 3391835) (lf 90170691747876) (lf 3391835) (lf 3391835))) (node (node (lf 85232590957989897410068490) (lf 1116987273641410604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 6040387648) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 134701181108260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978477548142603)) (node (node (lf 11611185285) (lf 8486322028001467220020) (lf 11611185285) (lf 11611185285)) (node (lf 990904631520952460) (lf 136347495645256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018041) (lf 747685508200841224) (lf 17249018041) (lf 17249018041)) (lf 9329000506))) (node (node (node (lf 1400971) (lf 8264952078723155656732) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1035927976698921014) (lf 7449468967) (lf 7449468967)) (node (lf 16644751572) (lf 1026943868799320160) (lf 16644751572) (lf 16644751572)) (node (lf 3178801) (lf 87970863185940) (lf 3178801) (lf 3178801))) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 117653516124218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 134700107366420) (lf 7047258149) (lf 7047258149)) (node (lf 3309929) (lf 104464342908990) (lf 3309929) (lf 3309929))) (node (node (lf 103914386186381) (lf 1035922479140896812) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 1008922871206674496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 1130514568553513002) (lf 974931) (lf 974931)) (lf 1035922481624170540)) (node (node (lf 12282290339) (lf 963869282075672628) (lf 12282290339) (lf 12282290339)) (node (lf 1827023) (lf 963882476483821644) (lf 1827023) (lf 1827023)) (node (lf 2105593) (lf 7674755336560062316552) (lf 2105593) (lf 2105593)) (lf 8456241163)))) (node (node (node (node (lf 1138821) (lf 116556688949259) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 8412634130898297126964) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107603027) (lf 1117004866230616140) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 720660612170072076) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 954848888547131420) (lf 253969) (lf 253969)) (node (lf 1450157) (lf 1116992771199664182) (lf 1450157) (lf 1450157)) (node (lf 69825498701915) (lf 1130500272620437512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 8781587009179482718228) (lf 3244351) (lf 3244351))) (node (node (lf 954848892909928580) (lf 7527082324569524437036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1117009263874179130) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 114361558171728) (lf 3449251) (lf 3449251))) (node (node (lf 15033704604) (lf 963864884297777196) (lf 15033704604) (lf 15033704604)) (node (lf 50033081278531) (lf 123153758814272) (lf 50033081278531) (lf 50033081278531)) (node (lf 2040053) (lf 138004682702958) (lf 2040053) (lf 2040053)) (lf 98964502642699))) (node (node (node (lf 2483134469) (lf 123153758814219) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1026919677798596660) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 1035944470984310868) (lf 14295916693) (lf 14295916693)) (node (lf 3424537) (lf 7453250294686092181516) (lf 3424537) (lf 3424537))) (node (node (lf 1187857) (lf 1116978477548437532) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 963870384271835190) (lf 1482805) (lf 1482805)) (node (lf 193520556818512) (lf 1130493675819008012) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178833) (lf 855771900465889306) (lf 3178833) (lf 3178833))) (node (node (lf 1543675913) (lf 8412535047308448284716) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 1035953265466703930) (lf 5033730115) (lf 5033730115)) (node (lf 876589) (lf 16845635688) (lf 876589) (lf 876589)) (lf 85765799510027)) (node (node (lf 8338730055520019054755) (lf 9150620983040286703660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1026937269984591944) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 1130534363252768862) (lf 16712130775) (lf 16712130775)) (lf 112159514787898))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 846773498580123788) (lf 1035926878798266420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14967038103) (lf 1026943867054456922) (lf 14967038103) (lf 14967038103)) (node (lf 3227941) (lf 720660612706942996) (lf 3227941) (lf 3227941))) (node (node (lf 14027202705) (lf 8265096193911231774748) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 4832362554) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 1103472078591655956) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 91270203375654) (lf 3277151) (lf 3277151))) (node (node (lf 1286173) (lf 954857684640202796) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 7114129472) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 138001058676774) (lf 16040911023) (lf 16040911023)) (lf 810742500255236140)) (node (node (lf 15369281669) (lf 98960878813236) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 125351439925320) (lf 6376005711) (lf 6376005711)) (node (lf 2056381) (lf 909815094786473992) (lf 2056381) (lf 2056381)) (lf 8456192011))) (node (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 100060390490166) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 1035953265735155812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 7674593213570546450452) (lf 3375413) (lf 3375413))) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 126450682888250) (lf 16711622839) (lf 16711622839)) (node (lf 125909316706469) (lf 137999447932950) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342701) (lf 7010528450110397169700) (lf 3342701) (lf 3342701))) (node (node (lf 121506840682637) (lf 7822338316140471222316) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909059) (lf 1117009263874179136) (lf 15503909059) (lf 15503909059)) (node (lf 679987) (lf 138000118644778) (lf 679987) (lf 679987)) (lf 94566456066059)) (node (node (lf 15503646887) (lf 1035926877187342388) (lf 15503646887) (lf 15503646887)) (node (lf 44535523156041) (lf 1026932871938129996) (lf 44535523156041) (lf 44535523156041)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075)) (lf 7114129419))))) (node (node (node (node (node (lf 90117) (lf 1035940071326973963) (lf 90117) (lf 90117)) (node (lf 11208532105) (lf 954862082686779444) (lf 11208532105) (lf 11208532105)) (node (lf 12396644407632502259728) (lf 1008918473831350348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293443) (lf 6272559594774731063308) (lf 3293443) (lf 3293443))) (node (node (lf 112711552868493) (lf 7527091322972686172188) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1008906378532094006) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 1117019159479009382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 882806691967041556) (lf 3359031) (lf 3359031))) (node (node (lf 3556941829) (lf 1026906485403975708) (lf 3556941829) (lf 3556941829)) (node (lf 1414164371814629402) (lf 112156226453562) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 1130507970141470742) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 7231979452087373643814) (lf 3342703) (lf 3342703))) (node (node (lf 8117414155484147122316) (lf 8486421102795223040044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15436792014) (lf 117654858416192) (lf 15436792014) (lf 15436792014)) (node (lf 2056439) (lf 1130517867491098672) (lf 2056439) (lf 2056439)) (lf 954862082686615563))) (node (node (node (lf 1335435) (lf 123151745499147) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 8265096207105371308084) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1117009263874228308) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 8191048000041778364428) (lf 3211535) (lf 3211535))) (node (node (lf 647179) (lf 1116978477548388380) (lf 647179) (lf 647179)) (node (lf 3959857203) (lf 918834387998048310) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 1130514566271811592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 101165808402454) (lf 3408193) (lf 3408193))) (node (node (lf 1237015) (lf 8486313016404165951532) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 117656200593466) (lf 69823216705567) (lf 69823216705567)) (node (lf 1621361843598311524) (lf 1130534358689366042) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3219847) (lf 7674755369545411149892) (lf 3219847) (lf 3219847))) (node (node (lf 2885984291) (lf 1026915279752085548) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 126450951569472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 138001460822078) (lf 8523817079) (lf 8523817079)) (lf 100064886784054))) (node (node (node (lf 11074084997) (lf 126450951569419) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 8412724202890844700724) (lf 3020251173) (lf 3020251173)) (node (lf 121510330671253) (lf 117656200626262) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315))) (node (node (lf 5435957257) (lf 1035913683047874588) (lf 5435957257) (lf 5435957257)) (node (lf 103915996995749) (lf 1008906379203444790) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101321377) (lf 1130500272888872972) (lf 15101321377) (lf 15101321377)) (node (lf 3490133) (lf 936849887898239002) (lf 3490133) (lf 3490133))) (node (node (lf 50029859676187) (lf 94562832302124) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 126452293746746) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999)) (lf 954848892238331932)) (node (node (lf 10773348923200854310916) (lf 819754092523339828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 1026938369496236104) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117028512710705334) (lf 828743704423596040) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 123151745237003))) (node (node (node (lf 9664798852) (lf 9150359765465805717532) (lf 9664798852) (lf 9664798852)) (node (lf 3288719399) (lf 100060390441014) (lf 3288719399) (lf 3288719399)) (node (lf 14430134423) (lf 125352782102618) (lf 14430134423) (lf 14430134423)) (node (lf 3309863) (lf 792721505279934484) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 954848891365916700) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 123151745286202) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 1130500273425743892) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 107764488863812) (lf 3440993) (lf 3440993))) (node (node (lf 1279038238836817932) (lf 1116987273641459756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 1008918473160097856) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248690353) (lf 134701315325990) (lf 17248690353) (lf 17248690353)) (lf 94562295316491)) (node (node (lf 56628540137507) (lf 1035926877187293236) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 136347495776328) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 855785093397463048) (lf 2007229) (lf 2007229)) (lf 123151745286155)))) (node (node (node (node (lf 286727) (lf 112158642372619) (lf 286727) (lf 286727)) (node (lf 12416589989) (lf 1026919677798449204) (lf 12416589989) (lf 12416589989)) (node (lf 15101206733) (lf 9150611993433217990732) (lf 15101206733) (lf 15101206733)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 6346382602072256233604) (lf 8486322014807327686684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 1116992771199598646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101304989) (lf 1130484879457419272) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 7453367392674450538516) (lf 3359035) (lf 3359035))) (node (node (lf 117108525670547) (lf 1116978477548781596) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058205) (lf 112157300195386) (lf 12685058205) (lf 12685058205)) (node (lf 108203214782563847118798886) (lf 1130534358420930582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424627) (lf 8191210149419573297200) (lf 3424627) (lf 3424627))) (node (node (lf 6375596059) (lf 954857685043019820) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 125351037190208) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419)) (lf 98965375369268))) (node (node (node (lf 1597603) (lf 7114276875) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 9150539922645040398388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 1008922871877861460) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 855771899526365196) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 954848888547180572) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 8486457137089800208438) (lf 3959840803) (lf 3959840803)) (node (lf 105785658223678075989245982) (lf 137997836943368) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 855785094336987158) (lf 3547567) (lf 3547567))) (node (node (lf 5838921751) (lf 819749694074175532) (lf 5838921751) (lf 5838921751)) (node (lf 1564846) (lf 136347495645242) (lf 1564846) (lf 1564846)) (node (lf 7181459531) (lf 138000521756720) (lf 7181459531) (lf 7181459531)) (node (lf 3408255) (lf 936859780147445834) (lf 3408255) (lf 3408255))) (node (node (lf 12013838499) (lf 8412724198492798189612) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 8456585280) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800679) (lf 1130517869235929162) (lf 8523800679) (lf 8523800679)) (lf 1026920777309929483))) (node (node (node (lf 13221601413) (lf 136348770959466) (lf 13221601413) (lf 13221601413)) (node (lf 3288702989) (lf 1008905281033994292) (lf 3288702989) (lf 3288702989)) (node (lf 12618104422856248672278) (lf 8486529212276024311894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3375389) (lf 7674701295563557027852) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 918820091930968092) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9150611981338590085174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890896033) (lf 1130517865075179532) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424599) (lf 882790196339834906) (lf 3424599) (lf 3424599))) (node (node (lf 85231410240267290920763402) (lf 1008900880973905964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1859779) (lf 112155286896704) (lf 1859779) (lf 1859779)) (node (lf 69826438291535) (lf 1130514568150859812) (lf 69826438291535) (lf 69826438291535)) (lf 1035913683047514123)) (node (node (lf 125905692565667) (lf 819754094268170292) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989769924) (lf 117656200593480) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 25233924214) (lf 7231817306008113594376) (lf 25233924214) (lf 25233924214)) (lf 126450682773515))) (node (node (node (lf 614411) (lf 810733699665920028) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 100061598400566) (lf 4228243499) (lf 4228243499)) (node (lf 16711950551) (lf 136347898544218) (lf 16711950551) (lf 16711950551)) (node (lf 3244331) (lf 909815095591780372) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 1008892084881145884) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 136347495432250) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1130514567077117972) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 12349341800) (lf 3391845) (lf 3391845))) (node (node (lf 103914654638235) (lf 963864884029227052) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182341) (lf 1117004865827602496) (lf 125908377182341) (lf 125908377182341)) (node (lf 140753461969072) (lf 1130500274902138922) (lf 140753461969072) (lf 140753461969072)) (lf 918828891312324652)) (node (node (lf 10847144912192639614982) (lf 98960878862388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695947) (lf 8486457149184428113996) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640414) (lf 855758702970912776) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 9329000512)))) (node (node (node (node (lf 548883) (lf 1035944469373550603) (lf 548883) (lf 548883)) (node (lf 828759099600830600) (lf 98964502806580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1008921229322190992) (lf 1035940072937799756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 666609717644263436) (lf 3293449) (lf 3293449))) (node (node (lf 7527046286980775231620) (lf 85766202408988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 100061598515254) (lf 11879702701) (lf 11879702701)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 909808495569223700) (lf 3506491) (lf 3506491))) (node (node (lf 117110136348821) (lf 810742494819418156) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 1008922871206674490) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577847527) (lf 1130496975293464602) (lf 16577847527) (lf 16577847527)) (node (lf 3375481) (lf 936856486981271620) (lf 3375481) (lf 3375481))) (node (node (lf 123705863938193) (lf 954857686116761644) (lf 123705863938193) (lf 123705863938193)) (node (lf 50033081294923) (lf 1026943867054456896) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763)) (lf 98965375500340))) (node (node (node (lf 2483101701) (lf 8456454155) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742090) (lf 963869283418030132) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531270608053633044) (lf 1026937270387376212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))) (node (node (lf 1695883) (lf 1026906483658850332) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 123160269340878) (lf 1130488178260787212) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457353) (lf 936831192845123606) (lf 3457353) (lf 3457353))) (node (node (lf 14362534034) (lf 7822239236948668891180) (lf 14362534034) (lf 14362534034)) (node (lf 21475369022) (lf 123152416636986) (lf 21475369022) (lf 21475369022)) (node (lf 13355938164155175485482) (lf 138002669240400) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 774704900767711243)) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 112157300195400) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 1130525566220091472) (lf 7986798647) (lf 7986798647)) (lf 4295442443))) (node (node (node (lf 73735) (lf 6715389547731715719196) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1026919679543509044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761491) (lf 1035945570495938646) (lf 1761491) (lf 1761491)) (node (lf 3522845) (lf 909804097522712588) (lf 3522845) (lf 3522845))) (node (node (lf 14026940553) (lf 9150503880653881835548) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1116992771199942710) (lf 1499191) (lf 1499191)) (node (lf 9445746397716005126304) (lf 1130534357749841932) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440987) (lf 765703206855852070) (lf 3440987) (lf 3440987))) (node (node (lf 10470252682) (lf 94566456180780) (lf 10470252682) (lf 10470252682)) (node (lf 46734143692867) (lf 123151745351744) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503584176538449985582) (lf 1130534359360454692) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1116978478823964700)) (node (node (lf 15369347237) (lf 819754095341912116) (lf 15369347237) (lf 15369347237)) (node (lf 990906280989720716) (lf 8456454216) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153058410315284664) (lf 765699906710355976) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 136347495383047))) (node (node (node (lf 1663115) (lf 8412526031313100505116) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 100062672142390) (lf 7449600047) (lf 7449600047)) (node (lf 16644833494) (lf 1035951068054077536) (lf 16644833494) (lf 16644833494)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569))) (node (node (lf 12013756563) (lf 85770363420700) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 6040387642) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 137998642249748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 107762877792324) (lf 3342697) (lf 3342697))) (node (node (lf 121506572230797) (lf 94565114118188) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 1026937269984591936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 1130517867088445482) (lf 974899) (lf 974899)) (lf 94567328989228)) (node (node (lf 15503515811) (lf 98962086821940) (lf 15503515811) (lf 15503515811)) (node (lf 1958095) (lf 8412679180088710447180) (lf 1958095) (lf 1958095)) (node (lf 17249018081) (lf 909801898499457032) (lf 17249018081) (lf 17249018081)) (lf 9329164352)))) (node (node (node (node (lf 1204357) (lf 1008923970718318603) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 918833287144243252) (lf 101166882275464) (lf 101166882275464)) (node (lf 6107619411) (lf 963886874530332756) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 85767947239452) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 100064014434358) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034719) (lf 138001058430984) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277119) (lf 720660612841160726) (lf 3277119) (lf 3277119))) (node (node (lf 954862087519248530) (lf 7822230229749414133804) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956087) (lf 116556688949306) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 1130511268944838682) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 7674728344649111994430) (lf 3473785) (lf 3473785))) (node (node (lf 123156108116112) (lf 8412679162496524402732) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979639883) (lf 1035953265466703936) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 1130511271360757822) (lf 2007269) (lf 2007269)) (lf 100059450884103))) (node (node (node (lf 2483200005) (lf 1035953265466703883) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1035926877187555380) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1117009263874359380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 8191120057635816423436) (lf 3490073) (lf 3490073))) (node (node (lf 1140957193) (lf 85770363207708) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 1008906378532306998) (lf 169328347856932) (lf 169328347856932)) (node (lf 23623114846) (lf 1130494775330652172) (lf 23623114846) (lf 23623114846)) (node (lf 3342673) (lf 909815095994433562) (lf 3342673) (lf 3342673))) (node (node (lf 18790662164) (lf 8486322023603420708908) (lf 18790662164) (lf 18790662164)) (node (lf 5570601027) (lf 125351439925306) (lf 5570601027) (lf 5570601027)) (node (lf 827469) (lf 138004682506350) (lf 827469) (lf 827469)) (lf 85766202163211)) (node (node (lf 1351717) (lf 1116987273641803820) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1035944469373550664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 134706147213416) (lf 16712130743) (lf 16712130743)) (lf 116553870163979))) (node (node (node (lf 4899020805) (lf 7822194192156302082076) (lf 4899020805) (lf 4899020805)) (node (lf 846771849111306380) (lf 1116991671688314932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2023639) (lf 1117015860944044122) (lf 2023639) (lf 2023639)) (node (lf 3162407) (lf 7453178241490100633620) (lf 3162407) (lf 3162407))) (node (node (lf 7674638256168252833928) (lf 8412670146501176623132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 112155286831162) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1103473178103300116) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 101166479573034) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 94564040310828) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 136347495497792) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407076245678) (lf 1130507971215212582) (lf 131407076245678) (lf 131407076245678)) (lf 819749693805658123)) (node (node (lf 125906229502117) (lf 954862082686664756) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 1117018059967332424) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 936836692550746120) (lf 2105589) (lf 2105589)) (lf 9329164346))) (node (node (node (lf 80999653353768227677749252) (lf 810733703289798684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 918834384642506806) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 1035953267077333092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797))) (node (node (lf 3556941843) (lf 1008892086894460956) (lf 3556941843) (lf 3556941843)) (node (lf 16711622837) (lf 7114129466) (lf 16711622837) (lf 16711622837)) (node (lf 134155788370116) (lf 1130494776001740822) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162479) (lf 7010555471708161441828) (lf 3162479) (lf 3162479))) (node (node (lf 6936696433977169445004) (lf 7896125292435443646508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503909071) (lf 116556688949312) (lf 15503909071) (lf 15503909071)) (node (lf 1666396739890462770) (lf 1130534359763107882) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94567329153068)) (node (node (lf 127005875298467) (lf 98963160563764) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 112157300310092) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139)) (lf 8456306695))))) (node (node (node (node (node (lf 155653) (lf 112159515033676) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 963869282075738164) (lf 12416589991) (lf 12416589991)) (node (lf 123709085573325) (lf 1008918475173527628) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 7822239228152575868956) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1026920777310011446) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 1117019159881777254) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 936849887495585812) (lf 3408183) (lf 3408183))) (node (node (lf 5704687637) (lf 1035913683316555804) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814563866) (lf 1008918473160097850) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029942616103) (lf 1130514567211335702) (lf 61029942616103) (lf 61029942616103)) (node (lf 3482023) (lf 7010555475006696325162) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615890572) (lf 918828889097732140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126458200178882) (lf 1117010363385823296) (lf 126458200178882) (lf 126458200178882)) (node (lf 2023651) (lf 1130525564072607792) (lf 2023651) (lf 2023651)) (lf 954862086377865268))) (node (node (node (lf 1597579) (lf 125351037190155) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 8412670159695316156468) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134467) (lf 116556688998484) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 8781343810401557757964) (lf 3244303) (lf 3244303))) (node (node (lf 647199) (lf 85770363158556) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 954863182601158710) (lf 3557187619) (lf 3557187619)) (node (lf 69825364451407) (lf 1130517864806744072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 936836693490270230) (lf 3440961) (lf 3440961))) (node (node (lf 5838659603) (lf 810742498040643628) (lf 5838659603) (lf 5838659603)) (node (lf 96114251522628260181950494) (lf 123151745499194) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621353597059760200) (lf 137999716450340) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3416479) (lf 909834883848290372) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 94565114265644) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1117019159478976576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495)) (lf 918834388870463542))) (node (node (node (lf 13221568645) (lf 1117019159478976523) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 8486511179185817124916) (lf 3020251149) (lf 3020251149)) (node (lf 9003002017000365523092) (lf 8412724221582542372950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 101164465848332) (lf 3277083) (lf 3277083))) (node (node (lf 5436219409) (lf 85769021095964) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1008906380545622070) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025113761) (lf 138001058463756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539285) (lf 7453340374375221149722) (lf 3539285) (lf 3539285))) (node (node (lf 50029725442067) (lf 918828887084318764) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 136347495776314) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 1130500274499485732) (lf 69826438324327) (lf 69826438324327)) (lf 85767946993675)) (node (node (lf 11611185315) (lf 7527091336166825705524) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 1035945568885194824) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929)) (lf 123154631229498))) (node (node (node (lf 106507) (lf 6715425576528734748700) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 918834384642457654) (lf 4228259887) (lf 4228259887)) (node (lf 14967038103) (lf 126452293746778) (lf 14967038103) (lf 14967038103)) (node (lf 3326247) (lf 101165808386068) (lf 3326247) (lf 3326247))) (node (node (lf 10134659219) (lf 963856088204754972) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 125351036977210) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 138001058529300) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 111063023747146) (lf 3490145) (lf 3490145))) (node (node (lf 156132597465100) (lf 94566456229932) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377247941) (lf 1026932871938015296) (lf 125908377247941) (lf 125908377247941)) (node (lf 17181819088) (lf 137999850209318) (lf 17181819088) (lf 17181819088)) (lf 94562832187399)) (node (node (lf 56628540203047) (lf 98963160514612) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712335) (lf 8456585288) (lf 1712335) (lf 1712335)) (node (lf 1810621) (lf 936849886690279432) (lf 1810621) (lf 1810621)) (lf 125353654517824)))) (node (node (node (node (lf 155659) (lf 112159515197516) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 1035926877187407924) (lf 11879620745) (lf 11879620745)) (node (lf 123709085556881) (lf 1026932873683042380) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 7526974222789667537028) (lf 819740901202378780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 100064014368822) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))) (node (node (lf 117110136283283) (lf 85770363551772) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992669) (lf 1117004865827602490) (lf 12684992669) (lf 12684992669)) (node (lf 13208400238713586335782) (lf 137999447965722) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3506547) (lf 882809992917844030) (lf 3506547) (lf 3506547))) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 7114276928) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403)) (lf 1026919677798285323))) (node (node (node (lf 873787397950750852) (lf 9329000538) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 954862085505450036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186922681647172) (lf 9150593983432754987092) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162391) (lf 909815095054909452) (lf 3162391) (lf 3162391))) (node (node (lf 1433745) (lf 963856087936139292) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 954863183674900534) (lf 12282405043) (lf 12282405043)) (node (lf 123160269340878) (lf 1130534357481406472) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359043) (lf 936849887629803542) (lf 3359043) (lf 3359043))) (node (node (lf 84023517546408279781031942) (lf 819749694476828716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 8456454202) (lf 12819284142) (lf 12819284142)) (node (lf 7181459499) (lf 138001461280830) (lf 7181459499) (lf 7181459499)) (node (lf 3441023) (lf 999913473465630800) (lf 3441023) (lf 3441023))) (node (node (lf 15235063971) (lf 1008900881645305900) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532298) (lf 136347898544192) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523800663) (lf 1130525565817438282) (lf 8523800663) (lf 8523800663)) (lf 100064887128118))) (node (node (node (lf 11074183301) (lf 8456585227) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 8486529193584326639668) (lf 3020201997) (lf 3020201997)) (node (lf 1540295949585891350) (lf 1026938369899003990) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3391773) (lf 855760901994168332) (lf 3391773) (lf 3391773))) (node (node (lf 14026940557) (lf 8412634117704157593628) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1026920779055136822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248821457) (lf 1130525561656688652) (lf 17248821457) (lf 17248821457)) (node (lf 3490135) (lf 936833391868379162) (lf 3490135) (lf 3490135))) (node (node (lf 85232590831888008332066826) (lf 1026915279751823404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 116553870278720) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291503) (lf 1130517866685792292) (lf 69826438291503) (lf 69826438291503)) (lf 85769020735499)) (node (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 936861435992506508) (lf 123151745499208) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924200) (lf 7674539163777948139528) (lf 25233924200) (lf 25233924200)) (lf 7114014727))) (node (node (node (lf 1155211) (lf 7822230220953321111580) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1008906378532044854) (lf 7449468971) (lf 7449468971)) (node (lf 16711950549) (lf 1026943867457142880) (lf 16711950549) (lf 16711950549)) (node (lf 3260715) (lf 936836693356052500) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 1026906483659063324) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8456241210) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806309) (lf 1130517865612050452) (lf 6778806309) (lf 6778806309)) (node (lf 3457383) (lf 130854233047150) (lf 3457383) (lf 3457383))) (node (node (lf 121506840682651) (lf 1008900880974020652) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026937276964839618) (lf 112158642372672) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17181573296) (lf 138001058709546) (lf 17181573296) (lf 17181573296)) (lf 1026915279751708679)) (node (node (lf 10847144912193109417990) (lf 918833285130879028) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966972619) (lf 954875278302806092) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 7453367386077380771848) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136347495432203)))) (node (node (node (node (lf 548899) (lf 116555346771979) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 7822338320538517733428) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728595) (lf 1117004865827848268) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 139275) (lf 85766739279900) (lf 139275) (lf 139275)) (node (lf 1450159) (lf 1026920777310076982) (lf 1450159) (lf 1450159)) (node (lf 53332690034775) (lf 1130494775062216712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 8191291198819703324692) (lf 3522875) (lf 3522875))) (node (node (lf 117110136283269) (lf 810742495222071340) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244527) (lf 1026937269984591930) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911015) (lf 1130500273828397082) (lf 16040911015) (lf 16040911015)) (node (lf 3408249) (lf 936859785516154954) (lf 3408249) (lf 3408249))) (node (node (lf 10805805200) (lf 9150539918246993887276) (lf 10805805200) (lf 10805805200)) (node (lf 50032947060803) (lf 1035951066443415616) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691)) (lf 1116991671687872523))) (node (node (node (lf 4630585349) (lf 9329164378) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 963869284760207412) (lf 94569476931722) (lf 94569476931722)) (node (lf 186922681532436) (lf 9150611997831264501844) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 1695919) (lf 1035913683047809052) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 14967029966) (lf 137999447851020) (lf 14967029966) (lf 14967029966)) (node (lf 3195211) (lf 765699907918315546) (lf 3195211) (lf 3195211))) (node (node (lf 117659959222418) (lf 7896026213243641315372) (lf 117659959222418) (lf 117659959222418)) (node (lf 21475369008) (lf 1117015860944044090) (lf 21475369008) (lf 21475369008)) (node (lf 876645) (lf 138003608764510) (lf 876645) (lf 876645)) (lf 810733698323546123)) (node (node (lf 12013887651) (lf 1026915281496997932) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1117004865827602504) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 1130534362313244752) (lf 7986667575) (lf 7986667575)) (lf 9328721978))) (node (node (node (lf 188423) (lf 774704902110019612) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 1035926877456089140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134423) (lf 1117010363385987158) (lf 14430134423) (lf 14430134423)) (node (lf 3178789) (lf 8781559983183671934988) (lf 3178789) (lf 3178789))) (node (node (lf 11879587985) (lf 918820094346887196) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 100064014712886) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 1130488178797658132) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 792724804620124198) (lf 3490139) (lf 3490139))) (node (node (lf 85772310036618) (lf 94562832351276) (lf 85772310036618) (lf 85772310036618)) (node (lf 46734412161093) (lf 125351037042752) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584176538181550126) (lf 1130496976098770982) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85770362912779)) (node (node (lf 12148056197) (lf 819754096684089396) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 123152416637000) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 101165808287752) (lf 2105595) (lf 2105595)) (lf 136347495383051))) (node (node (node (lf 1155085) (lf 8486313007608072929308) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1116992771199549494) (lf 11879702699) (lf 11879702699)) (node (lf 16644833492) (lf 1117015860944126048) (lf 16644833492) (lf 16644833492)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))) (node (node (lf 14161240211) (lf 8412724189696705167388) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 123151745351738) (lf 12416639157) (lf 12416639157)) (node (lf 6778560549) (lf 1130534358286712852) (lf 6778560549) (lf 6778560549)) (node (lf 3441003) (lf 999913477223727184) (lf 3441003) (lf 3441003))) (node (node (lf 88521223348365) (lf 1116987273641525292) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276964839556) (lf 1035944469373550656) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091)) (lf 1116987273641295883)) (node (node (lf 12282355879) (lf 1008905279020466228) (lf 12282355879) (lf 12282355879)) (node (lf 16040845519) (lf 963882477557563468) (lf 16040845519) (lf 16040845519)) (node (lf 2105569) (lf 8191291192222633558024) (lf 2105569) (lf 2105569)) (lf 9328869448)))) (node (node (node (node (lf 1335429) (lf 1035945568885194763) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 9150503893848021368884) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839151171) (lf 963886876946251860) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 828747003226963980) (lf 3293453) (lf 3293453))) (node (node (lf 647185) (lf 1008892084880883740) (lf 647185) (lf 647185)) (node (lf 1450129) (lf 8412634131997808754742) (lf 1450129) (lf 1450129)) (node (lf 69825498701911) (lf 1130507969201946632) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309887) (lf 7010456384819777716246) (lf 3309887) (lf 3309887))) (node (node (lf 954862087049461892) (lf 810742496966901804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956079) (lf 117653784674362) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273498697) (lf 1130514567479771162) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 882809987549134910) (lf 3506553) (lf 3506553))) (node (node (lf 15033704592) (lf 963864885371519020) (lf 15033704592) (lf 15033704592)) (node (lf 58829979607107) (lf 125351439925312) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 1130514569895690302) (lf 2007253) (lf 2007253)) (lf 100059450884107))) (node (node (node (lf 4630814725) (lf 125353654567012) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 98963160776756) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804037) (lf 116556689129556) (lf 14832804037) (lf 14832804037)) (node (lf 3522841) (lf 8781415867995595816972) (lf 3522841) (lf 3522841))) (node (node (lf 3288473613) (lf 918820090991411228) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856916) (lf 1026920777310224438) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556818512) (lf 1103475376589717516) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375445) (lf 999887088542007322) (lf 3375445) (lf 3375445))) (node (node (lf 18790662152) (lf 819749697295401004) (lf 18790662152) (lf 18790662152)) (node (lf 11880144581317376901187) (lf 1117018059967332410) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 827437) (lf 1130494776941264932) (lf 827437) (lf 827437)) (lf 85771235622940)) (node (node (lf 55528894341157) (lf 94566456573996) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996941) (lf 116555346772040) (lf 5167996941) (lf 5167996941)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975)) (lf 117653516009483))) (node (node (node (lf 4899086345) (lf 774704903854850076) (lf 4899086345) (lf 4899086345)) (node (lf 846773498580074636) (lf 98964503085108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761431) (lf 123153758814298) (lf 1761431) (lf 1761431)) (node (lf 3211559) (lf 738678309751390228) (lf 3211559) (lf 3211559))) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 116553870213178) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459523) (lf 1130494775867523092) (lf 7181459523) (lf 7181459523)) (node (lf 3342687) (lf 101166882226224) (lf 3342687) (lf 3342687))) (node (node (lf 1279038238836817932) (lf 1008900880973955116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943859833552900) (lf 8456306752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248936145) (lf 1130514568285077542) (lf 17248936145) (lf 17248936145)) (lf 94561892663303)) (node (node (lf 125906229436549) (lf 98962086772788) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 125352782102600) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 999887087334047752) (lf 2105565) (lf 2105565)) (lf 116553870213131))) (node (node (node (lf 81000834017446539126980612) (lf 819740897981153308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 954863182198341686) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 1117018059967381604) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424565) (lf 7674611227969055965204) (lf 3424565) (lf 3424565))) (node (node (lf 29139004465171) (lf 8486529180390187106332) (lf 29139004465171) (lf 29139004465171)) (node (lf 136351858475188) (lf 136347495497786) (lf 136351858475188) (lf 136351858475188)) (node (lf 134155788370084) (lf 1130496975025029142) (lf 134155788370084) (lf 134155788370084)) (node (lf 3244399) (lf 7231979450987862016036) (lf 3244399) (lf 3244399))) (node (node (lf 8117288054694580748428) (lf 918828888023990316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14362984642) (lf 117653784674368) (lf 14362984642) (lf 14362984642)) (node (lf 2056437) (lf 138001058758704) (lf 2056437) (lf 2056437)) (lf 98960341893131)) (node (node (lf 127005875364007) (lf 1116991671687970868) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1117004865827717196) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 720657313635139596) (lf 3227907) (lf 3227907)) (lf 8456306699))))) (node (node (node (node (node (lf 286725) (lf 1117004865827602443) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 98962086887476) (lf 11879637129) (lf 11879637129)) (node (lf 14027448525) (lf 8486529206778466173004) (lf 14027448525) (lf 14027448525)) (node (lf 3449251) (lf 828743704692031500) (lf 3449251) (lf 3449251))) (node (node (lf 112711552835717) (lf 819740900128636956) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 1035927976698970166) (lf 16040583343) (lf 16040583343)) (node (lf 15101305045) (lf 136347898544234) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 101165002719252) (lf 3424567) (lf 3424567))) (node (node (lf 46732801187861) (lf 9150620974244193681436) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1026932871938015290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365607) (lf 1130525562327777302) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 855777394668585002) (lf 3359091) (lf 3359091))) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 117656200593472) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 134701986414640) (lf 2023635) (lf 2023635)) (lf 963869282075574283))) (node (node (node (lf 1335443) (lf 125353654517850) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8486457135990288580660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 8412724220483030745172) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 765699906978791436) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 85766739329052) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 8265096208204882935862) (lf 3557187603) (lf 3557187603)) (node (lf 69825364418639) (lf 1130525561388253192) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506497) (lf 999887088273571862) (lf 3506497) (lf 3506497))) (node (node (lf 3691241495) (lf 9150395803058917769260) (lf 3691241495) (lf 3691241495)) (node (lf 12819284142) (lf 125351037190202) (lf 12819284142) (lf 12819284142)) (node (lf 1621361843598311496) (lf 137999850668070) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3359103) (lf 8191291225207982391364) (lf 3359103) (lf 3359103))) (node (node (lf 11208532131) (lf 1116987273641672748) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 126452293746752) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147479) (lf 1130514570298343492) (lf 8121147479) (lf 8121147479)) (lf 954863182198259723))) (node (node (node (lf 10000375941) (lf 126452293746699) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1008905279691817012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1008923971389489238) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 7231979437793722482700) (lf 3293467) (lf 3293467))) (node (node (lf 9731940489) (lf 1116978477548503068) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 8486529194683838267446) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305041) (lf 1130507969470382092) (lf 15101305041) (lf 15101305041)) (node (lf 3359063) (lf 8191210137324945391642) (lf 3359063) (lf 3359063))) (node (node (lf 50031738724379) (lf 954857684640153644) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 8456585274) (lf 1663171) (lf 1663171)) (node (lf 61030076833839) (lf 138001058660388) (lf 61030076833839) (lf 61030076833839)) (lf 1026906483658555403)) (node (node (lf 12148056227) (lf 7822239241346715402292) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 117654858416200) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161192) (lf 7674512142180183867400) (lf 206716307161192) (lf 206716307161192)) (lf 125351036928011))) (node (node (node (lf 221195) (lf 810733698726395932) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 954863182198292534) (lf 7449485359) (lf 7449485359)) (node (lf 15101255893) (lf 136347495776346) (lf 15101255893) (lf 15101255893)) (node (lf 3162411) (lf 855771900063236116) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 8412679153700431380508) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 126450682822714) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 1130507970007253012) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 114361558630480) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 918828887084433452) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 1035940071326974016) (lf 117111747289221) (lf 117111747289221)) (node (lf 17181819056) (lf 1130534359494672422) (lf 17181819056) (lf 17181819056)) (lf 94562832187403)) (node (node (lf 10846928735012479320070) (lf 1116991671687921716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 136347898544200) (lf 14966989007) (lf 14966989007)) (node (lf 1153058959936684220) (lf 7231979435594699227144) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 126450682822667)))) (node (node (node (node (lf 286731) (lf 963886874261880843) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 98963160629300) (lf 12416491657) (lf 12416491657)) (node (lf 14027432081) (lf 1035940071595622476) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 7527046280383705464964) (lf 9150404801462079504412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430800) (lf 954863182198407222) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832803997) (lf 1130488177992351752) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 882786897804951572) (lf 3440955) (lf 3440955))) (node (node (lf 99516339626117) (lf 1116978477951549468) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915929829532) (lf 112158642372666) (lf 103915929829532) (lf 103915929829532)) (node (lf 16040911075) (lf 1130493676758532122) (lf 16040911075) (lf 16040911075)) (node (lf 3539315) (lf 936853188446388286) (lf 3539315) (lf 3539315))) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 1477237857281671176) (lf 136347495645248) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2056371) (lf 134703329247300) (lf 2056371) (lf 2056371)) (lf 1026919680415924276))) (node (node (node (lf 1089541) (lf 136348770959450) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 963869282344288308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 186922681647124) (lf 1008922873220038740) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211543) (lf 7010501415318493364236) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 85767947288604) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 954863185017077814) (lf 12148170915) (lf 12148170915)) (node (lf 15034212566) (lf 1103463281961631756) (lf 15034212566) (lf 15034212566)) (node (lf 3195205) (lf 8191210135125922136086) (lf 3195205) (lf 3195205))) (node (node (lf 118209782145171) (lf 819749695013699628) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 1026943867054456890) (lf 12819284142) (lf 12819284142)) (node (lf 7181262891) (lf 134703329050692) (lf 7181262891) (lf 7181262891)) (lf 3506559)) (node (node (lf 11476983971) (lf 8486529189186280128556) (lf 11476983971) (lf 11476983971)) (node (lf 112163810721930) (lf 1026932871938015304) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800631) (lf 138002266128458) (lf 8523800631) (lf 8523800631)) (lf 100064014286859))) (node (node (node (lf 13221666949) (lf 9329164394) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1026919678201331764) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540295950055694358) (lf 9150611998930776129622) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3440925) (lf 7453367388276404027404) (lf 3440925) (lf 3440925))) (node (node (lf 10805715081) (lf 8486421093999130017820) (lf 10805715081) (lf 10805715081)) (node (lf 9002857884217955877012) (lf 1035927976967716918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206689) (lf 134699570495500) (lf 15101206689) (lf 15101206689)) (node (lf 3359067) (lf 101166076919844) (lf 3359067) (lf 3359067))) (node (node (lf 85232590957989897477251082) (lf 94565114003500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 117653516124224) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538450182190) (lf 1130525563267301412) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 85771235967004)) (node (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 990906280989769868) (lf 125351037190216) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130745) (lf 693629116385280008) (lf 16712130745) (lf 16712130745)) (lf 7114014731))) (node (node (node (lf 1269899) (lf 810733700873879580) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 1026920777309962294) (lf 4228243495) (lf 4228243495)) (node (lf 15034138836) (lf 9150612004428334268512) (lf 15034138836) (lf 15034138836)) (node (lf 3309867) (lf 999887088139354132) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 1035913683048022044) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 116553870278714) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7047258181) (lf 1130525562193559572) (lf 7047258181) (lf 7047258181)) (node (lf 3539303) (lf 882809991307231294) (lf 3539303) (lf 3539303))) (node (node (lf 86322065875085) (lf 1026915279751938092) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 116554273030208) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947)) (lf 1035922479140667403)) (node (node (lf 88859811120685952352403462) (lf 954862082686713908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 8191237149027105013768) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 136348770959424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561544788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 918833286070501428) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839167571) (lf 112158642618444) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 139271) (lf 918820090991296540) (lf 139271) (lf 139271)) (node (lf 11879686289) (lf 100062672257078) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034767) (lf 1130496974085505032) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211583) (lf 936830093333495828) (lf 3211583) (lf 3211583))) (node (node (lf 810733704834072708) (lf 810742495758942252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356244511) (lf 116555346772026) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577781927) (lf 138001058578458) (lf 16577781927) (lf 16577781927)) (node (lf 3424633) (lf 999913478834339920) (lf 3424633) (lf 3424633))) (node (node (lf 123156108116112) (lf 954857687458938924) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979623499) (lf 1117015860944044096) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 16845832296) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116991672963498036))) (node (node (node (lf 1409392645) (lf 1035951066443415563) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 1008905279020679220) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916741) (lf 1026937271729553492) (lf 14295916741) (lf 14295916741)) (node (lf 3408153) (lf 7010528436916257636364) (lf 3408153) (lf 3408153))) (node (node (lf 113261375783050) (lf 85769021030428) (lf 113261375783050) (lf 113261375783050)) (node (lf 819754100241744018) (lf 963870382929657910) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843297) (lf 1103472078054785036) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 101165808435226) (lf 3293515) (lf 3293515))) (node (node (lf 14362787991) (lf 819749696221659180) (lf 14362787991) (lf 14362787991)) (node (lf 1597507) (lf 123153758814266) (lf 1597507) (lf 1597507)) (node (lf 876621) (lf 16442982504) (lf 876621) (lf 876621)) (lf 810733704162213916)) (node (node (lf 15235113123) (lf 1035922479409578028) (lf 15235113123) (lf 15235113123)) (node (lf 5436448843) (lf 112158642372680) (lf 5436448843) (lf 5436448843)) (node (lf 16712130791) (lf 138003608305758) (lf 16712130791) (lf 16712130791)) (lf 112155286781959))) (node (node (node (lf 319495) (lf 774704902646890524) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 9150620987438333214772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827031) (lf 117656200757334) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 7674521155976508391444) (lf 3195173) (lf 3195173))) (node (node (lf 14027071633) (lf 954848888949997596) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 1116992771602710582) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 137999447916564) (lf 6913040483) (lf 6913040483)) (node (lf 3539291) (lf 882796797167697958) (lf 3539291) (lf 3539291))) (node (node (lf 10403070090) (lf 918828887084367916) (lf 10403070090) (lf 10403070090)) (node (lf 55530505183301) (lf 126450682888256) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911055) (lf 1130500274633703462) (lf 16040911055) (lf 16040911055)) (lf 810742494416699403)) (node (node (lf 15369412773) (lf 98960341942324) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 123153758814280) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 855771899257929736) (lf 2056413) (lf 2056413)) (lf 136348770959418))) (node (node (node (lf 24740152582149) (lf 810733701947621404) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 100064014319670) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905947) (lf 123153758896224) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 7674584206371291693076) (lf 3309873) (lf 3309873))) (node (node (lf 7748434236364146507923) (lf 1008892085552283676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 125351037042746) (lf 136901614297269) (lf 136901614297269)) (node (lf 13134550210374361710628) (lf 1130488178931875862) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457387) (lf 122056528953438) (lf 3457387) (lf 3457387))) (node (node (lf 103914654638221) (lf 94566456295468) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503843523) (lf 116555346772032) (lf 15503843523) (lf 15503843523)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 15503581351) (lf 1026919677798383668) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 963882478899740748) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 999873891047030792) (lf 3162371) (lf 3162371)) (lf 7114129415)))) (node (node (node (node (lf 1597573) (lf 117654858416139) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 918833288486420532) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1008922871206723668) (lf 14430150867) (lf 14430150867)) (node (lf 3326221) (lf 7010456379322219577356) (lf 3326221) (lf 3326221))) (node (node (lf 253963) (lf 1026906483658801180) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 918834386655871030) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 1103489669972656136) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 8191048005539336503318) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957683957892) (lf 8264952087519248678956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956063) (lf 1026938369496236090) (lf 69823350956063) (lf 69823350956063)) (node (lf 66527500755017) (lf 1130517866014703642) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539321) (lf 7674755366246876266558) (lf 3539321) (lf 3539321))) (node (node (lf 1335331) (lf 9150548925446248644652) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1117018059967332416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 1130517868430622782) (lf 2007221) (lf 2007221)) (lf 100064886734902))) (node (node (node (lf 9463472261) (lf 1117018061242564708) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 1116991671688183860) (lf 3288703019) (lf 3288703019)) (node (lf 14832803989) (lf 1008923970718351446) (lf 14832803989) (lf 14832803989)) (node (lf 3162395) (lf 7010555458514021908492) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 1008892084880998428) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 100064014581814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 23623114832) (lf 1130496974353940492) (lf 23623114832) (lf 23623114832)) (node (lf 3391829) (lf 7010555466210603302938) (lf 3391829) (lf 3391829))) (node (node (lf 18790645768) (lf 819749698637578284) (lf 18790645768) (lf 18790645768)) (node (lf 1614019) (lf 125352782102586) (lf 1614019) (lf 1614019)) (node (lf 630829) (lf 1103475378200330276) (lf 630829) (lf 630829)) (lf 85771235688476)) (node (node (lf 55528894275589) (lf 1116987274044571692) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 1117009263874179144) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943)) (lf 6040272907))) (node (node (node (lf 9740205138888510980100) (lf 8412490002516081475612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1116991672091082804) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 125351439925338) (lf 16577650839) (lf 16577650839)) (node (lf 3227943) (lf 747685509006147604) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 954848890023739420) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 117653516058682) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 1130496974890811412) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 1071953479075741744) (lf 3375457) (lf 3375457))) (node (node (lf 156132597514260) (lf 1026915279751872556) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747289283) (lf 954875276826345536) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248936113) (lf 1130517866820010022) (lf 17248936113) (lf 17248936113)) (lf 94561892663307)) (node (node (lf 8412526040113556504708) (lf 1008905279020417076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 126450951569480) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 87970057879560) (lf 2105533) (lf 2105533)) (lf 117653516058635))) (node (node (node (lf 95118293082253) (lf 819740898383806492) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 963870381587300406) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 125352782151780) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 7674638249566820237332) (lf 3506485) (lf 3506485))) (node (node (lf 3557007381) (lf 1026906484061798428) (lf 3557007381) (lf 3557007381)) (node (lf 34638576050203) (lf 8456306746) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 1130500273559961622) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 855774096133701668) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 8265060173910305767468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15436726466) (lf 1026938369496236096) (lf 15436726466) (lf 15436726466)) (node (lf 2007267) (lf 1130507971886301232) (lf 2007267) (lf 2007267)) (lf 98965375221812)) (node (node (lf 1035927981531652258) (lf 98964502741044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750363153) (lf 112158642487372) (lf 53331750363153) (lf 53331750363153)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619)) (lf 112156226453515))))))
set_option maxRecDepth 524288 in
private def p27389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8346bf5093a11a424668c806f2006340c0ab80e7211f04e4673416f80de039c0b78154a11b0cac845c28704f2406a844c2a906420c0a7ffc0c91ffd421e68985311a393d6e7ad8c8ea10b1754841c4c50ad942061f480b6a0ff3ea480d507d85c20cba83dc0e71e8541e666b8d0d02b632d283bcfa920df0a2480d4cb9a0de32e465f50759eee35c2839c7110cbd41c606080bd191141be123823d1a8118463888610a0db3ddc651502580aa02a4812812ca0d702a431085f98bf219c41475069818a02a237ec7290d1517fe32f85ff0dfa1542833cfdf0b9140ae334902b051932e611d8cb8a0cb01047b04fe185463f842e450638e461862830c2d32009417e066905d8092022a82dc06900ae069482090598452197439186688cef19dc32f505780ae410282ac3f12075414e806856aa0a318843908616a09f02f4123828ca09b01b401f808aa097018c824c5d90bae00fc0208182a01b0f8c80650478c4a02a2822c6050519410e0cf8236a08306940f4500d80da403281fc027046d40f680e8d2aa077119425a4d898a0a362281ccf771b0140de06b84cf033940d626184b0a06702a431085f90ce20a32818cf771a3940be06283db200140b630c902b8e4619ca814c07307c602da813c7110c61409631886778e221892302c6050ced408e262856aa043061c0c58d06a03f019c0348d129fff01b40ba8ffe8c5b1c8431646458dfe191280dc5d50acd36660d7823689f713ec7fa8d8a89f7366427d85d90512095480ac27f06553d167a2865a9b330ca480a901b195a34ec809819502ea33d46cc813905c2342a80ec1691f75406e1078d98a0331c8432d50178e46190280ac4fb1fea176412c825d00e209fc8035013815a0caa808c25d200f06a411b4ff584f20caa27dc4fb1b313eee037815289f70cac19480ad016240246bd84fb04f2362c11d8d53047a334c024808b05c2342c69d81751f753fce31986ff0cc13eee67a820f027232b27a2c7210c1d13ee1948ff309f626a4195828306523fd48048d7b0b1e160c1888d0b05de3eec17c85ad134e17b479f8f3a8c1b00fc7b544fb86523fcc8048d7b200e0cac1418329137a254c7fa84fb0c1a163c2c18d0b05de3eec17c82f5083626fc49485a71e760a8c7a287130e521c1a804c0712011403e01f8062a01b0f141d65007a00e3fd4685900f1b720cac05a827f096a35ec2238fbba01a03740718fba9edb01cc7b6500f9a163fd42518ffb08f2348c0378157201203746bd900d80aa0ca419582d304be0a0c0968d670c6a06940f386050cc5402e33180a90c0a18a2804c27f0465401e6cc82e106513fd67fa832aa00701bc8015005834a079a7fac0b1016a40146dc8ff5096113ee27d8328a00b063c0c58d0b1a46400e0768156a0030a2c05486710e4218827ffc04701153ff61ee8ffb9eee36c27fcc0ad065d3fde79f85c689f7162c2be84fb1fd617547ab85649fd7162c2c181f90a313eee6918f4380de055a393c5a31e85183618889b51f7626cc2d185ed0e4e18343898fea9fe70b846cc4fbb9f763fcc6dc8ff5898634ea7f9c9a31fe626d27ddc9a3136a26ac24c8fbb1b713fce251846b13353ea6143832a8d13159c2b683e90ab5182e305868883673ea434541b1836206cc2cb4ff1885e3fbe36185cb0c13182438e4fdb8b463f8c7d8cfdb0e4d1b3e7d8860d0d161b3c7f6c3030af211fa7f5cfc713693fa62d2851f0b8d3f9e0a3815e9fcb1b0c15186090cfe0af27f1c5a30bdd3e667cc868a9fc30af47efc7150cf71c9433d4fdd8e2a172a7e8c59f1fa1181e38b86070d4a0cc27edc60d0e26172a7ecc28906613f5e2fc86b908013f5620b842e9f770c444d584931f753f4e2d884489fa30ab41654fcf816a12ca7e6c0f905793f2e2cc85f10ba53eee7dd895e9f9315e415e4fc78b46172a7e2c1ab00593f0e30686a09f8312ec20b86e31f7f1b042174fbd8c121b9425d4fbb89763ee637286090d4e0cca7dbc41908fd3ed62d785ee9f6718347d8c6a106653ebe35086838e521a0a7d6c4b91f571afc39286e08cfb19f419986070d493ea639486789f4f0a8415e4fa582560b62385c70b0af53e8e32786c18e321b027d0c6cf0e52192a31dc6090c753e7e36a86e70d253e7635e8f9b8e521b3a7ccc7290e253e5e303868705b13e5635e86c78e521b1a7c9c64f1f231c6433e4f8f804e00a42744f8d8b6a3e2e095844a845f09fc1174f8984fa08c27c3c48d06ca0f2a7c2c4b91f071c5c38c86e29f03166c27d4f7f8b5e0c6c16b4f7d882e10b2230c46508c203da7bdc2c501d2045a7bcc34707513dde03983eb068e0ec27bac28d0cb61c843384f738dfe18ca7b8c0b3005906ae0d581ad0b2d3dbe1f5837c9edb0fb41d84f6b81ae018a7b4c0cf03293d9e2b2856d04f63d961fa80b69ec712241e74f61819e018a7afc4c51eb53d7624483d2875301cc1f583a89eb7328c23c8ca69eb3167c0eb85009ea301cc1a08f509eaf0f947aac33f06fd131626283e709613d4e06980629ea30f0c1f183a89e9f0f941be4f4d89220c342f346eb8e4a1baa7a5c4890bcd3d261cb84829e8f14547984f4589b215ea7a1c5c91e8317b479fc7131e7b1ca43934f3b8b4e172a79cc5a90b953cde210842300593cd62e5857305753cce154831306013cc60d7827d03fd3cbe24a841b08f9) (q (ReplayFast.packedGroup 6 0x19dc0f650af957e0c6453550ad9eee34c2854c6270d371bfc34d50a79afe0b5467f50a58c52089c337c6db0cdd401e0389006a14709ec2ad50a1a142348a127c1a9049d428617f8d7aa13f09d46aa425180da09441195051a0a202a284dc27b0ac9425e6b582ff1afd41760388cd4a0b3339c19a424f80e2093c11a504b8836125423f5043892a31c2817cf4301ce06127f8c31906613f0e13a82369f671cac346c7250d19366603680cb04a64172673c6730d4933560d7827d046d2ba63e68a29020221da3e6c0ff020a237a301c6db0c051c5e00d803f030a0552368c4191fe1182630486c28d7f168c2e446b78e561a2e39286d08d133ecc34546738e321c5a2fcc62901510a2e39286be84430a8c15e4153844217e4846828b0d12054c69643af8baa02dc066856c82a70ebc3448d7f02ae054c80e802701ce05646638ce700ca02f401b807b0c32185c39187210ce6199c35b823704be0a3235bccc700ca35fc6b78261045206940d18d5b1a9208046c64689a0061a2457483af0bb2163c2c182f305da07d46cc820104aa1f32344c3af0bb2163c2c187cd0d6e0bcc17681f51b321a22145d08d1a320a2c66a86b79f861adc5a34cd5a11a3464574828b851602b42fc8d15211a346413282210b1e160c16981f51a220bac02b82f905ea335410f82811a1a348c68a8265033a412c8218bab064617a469084c51a3e1fa4817504b9a4617545a385e920463482821c31914ba321c15183070d161ca433c8713057a3cec0828c5708ce30f266ac0571a26407c0d2905920090a2e84685f904420a2c68c83af1b3233543e6c7cd129d33562ec82550402345a574cfc315d10ebe2ec807100da09643b9428b9a22015c2fc8d15211a346413282210bb234341458b471652253c3e887cf15d20c6c53990431a2e198c32f82f50db61c444f286030cd608ac68982370056067c0d4825d019206540ba808919aa0ebc585810301f634741ca8016851734348468d110bf2345468c8221051602e406081952096323a145cfc305a609941458319109e3dd4821c05720850a2e02b87eb051619d4388865f208740140f390431a251a2610082548bf3088484682990d1234642fc87cd937a0c644b046898bf2163c2c190030d12081417987cd1f87428456a831915111f362c5857d0d12082c27e90030b1e160c10282f31a92368c7e187cd09e22b223e6c5f905120aa43e683029f870a644b047cd86623f0c3454689a006163c2c182ed0bf21a245448bab06423632344c58f0b060bb42fc8d8d06320c4c56a45f98532253a110d08d0d1208845a3857d0b1617e468c8d170416343c27e8b3b037a279417a8ae90d6f0c6c53945f9968e163c2c190030f9a400c5a3858f0b0608141798a7315d20c6c2fc468984422d1c2be858f0b16160c84686b72006425c3448d7f15d20c6c53982f305ea08044f28d4509fa06f459d46898d122ba2847cfdf05751a2684b9003168e163c2c185d5211e0c6c53982f303f207d4344508f84720ce48018d031ade08ec11e8d49198e083c0b7908f1939425e8018b470b1e160c3e6c2ed15d229cc18d8d8c8d6f345c68a8221211a34643e88b470472425c05680b50d6e343c11d82471a2632cc11a8281003a348c04785e91a4212c42ea840b0ad51ade110908d1a2a1f4411c8201041e323c06086b71a22346468a82650f9e1f345a3909b1a25425e13282210f9e1f443e68b47047208cc689823b212e343c64782010182344484dc1a5213308b433586690e221c8c32f86732127401418d828e9a3716b424e85ee844342341108d1904720ce48498d6e8cb70a8c15d45f985a617e411c83391ade363468d823b048235fc66382110cb6327284acd9d07be369219cc06f0671346e6c6806f04723524107820b193a35fc32d8cc7047a35bc35bc1a90469196e8018d0302de423a2fcd08b065d08868508220867308d4155c0271e85088611083110cb61a2c39486790b1e160c1558d1b063217e419c9003213d0ce611c8d13067201c435b4d1b84420c4411c884f2132400c68983390d6f067c11a45f98afa162c54482f513f60aec0dd84fd214d0aae11083110b1e160c15585f88cb7163c2c190950622088418382ab055217e615183392006426418c85f92146400c03785d90afa163c2c182ed13a60b2c07381568bf317642be858f13f62a2417a82c8867308e42ea8d1300e208d4119801d005606a40d780ad016a097c13a82810762343c6888d151a463474123805703ce01ac1ef8cb30cc6023c36d83b30d6e0e8419c8d1b079215aa110c2212136428485283192152345c84b82010416323c6888d1500a6030480285f90cb542ae1c5803500bd42a66878d170afa162c27e8a89214f0bd44fd81bd173942962be858b15aa429c68790a905ea4292854c5d90afa163c2c582c92149429e68b884f047217541058d15047a32cc68680c9009215b4047840b0339429652e81bd09fa31fa84dd09b21430c841898baaa137400c188858f0b06426418c909b2142428e10082f315114286801858f0b06427e1768a88a13b1a04355871f0b95426e2be858b09fa14f45ce50998afa163c2c5858315aa0bb4179820109fa14f463f5095860a424e849908d2129425e108820f1a2a08ec68750958472346464e9095198e031c82681691a594256120823d1a92) (ReplayFast.packedGroup 6 0x8d20a2c14520fb0fc411f5021898a34ea806c4c10961354e31287110cbe35ec0388cd51ace0c4486680531aa609d40d0823703ce009c16982d50262342a6dbc28521693696132826f1aad353e2ea828121e215b2128c3f5047f115c25a414981c60b5481241459eee052411f8db900ce36b40a280b9018202ec0618d85199a36cc7fa806d1b4208ac6ba853105fe094413b839587ca02da128c0c11b0a02ec666822b1aea026c6dc8d61034a08b433587110cbe09442828db684a3026c0299040845709d41284145847e36b40a28da1029241f20a2c149047e36e41ef806700a6062413980a90c461c8c32086690d6a051482e822b1ae905160a4823f1b720f7c033818900a609cc05486230e4619a46b081451aea14c417f81a50459051611f81491b720f7c033818900a609cc05481451b0a01c41399033047208d40d482491a9d051603886230e4617ec31087210c2e08fc033805304ea09441198237199a08e40cf8031075e01ec1ca8145002d1d86169832e8c5301cc31446678682032c1e9462987c6036405b44fb89f6369211fcf77047d0ebe018807c847f11e411f90c508f218a46b88149075d18a60a48ffd00ce062c11f825f00a611e413a8d81018218a211fc667029211e46d8823f0ec242646b882ff0bd21f6c87b80b68ec30f94333423f829211e46d88ffd0316019c3b0823f20191d8606080bb1b0209446644667829211e43b090211ae2199c862d08b1b3940867fe8067031636ac061805304be18a605486290db61c046d8827f04ea36746c085e90aa614e4819476188f236ac06181491b623ff40c580670ec240346b890212133367483ecff5203540866d885d505fe17a43ed80b71a6203542b5500d80a601c466a82371aba00ac0cf82711b53402c281837e8ec311e46d580c3029236c47fe818b00ce014c11f8d7104da02a431287110cbe199c873832f05a61d846ae82df1b211d8602990048ccf11e41d7d0c51b6108fe059814908f236c47fe818b00ce014c66a82371aba009c0cf827101521894388865f03ce0b4c098832f21d20b546ce41499eee0ebc0a4806700a636b411f866704be09ec1428287050236146b08da11aea03040d281890ec20e6c84c8b468ec3014c054900b0c42140c3908f570c1e36a48558db68ccf08fc1f483af1b5a052403380590ac236148788d750cce06248108da120fa0cbc173821a8ccf0984060855b0a06014c85a8d61034a4104805865f07361c44335822c847f0ebc6d6806700a636cc06183d70cce097c13d8287050236146d08d75031208fc8194667875e36cc1f986671aea1d840c490f88ec3156c28183af1b5a0f5c061806700a642d46b0826921a5199e2ea8071046602dc14d856c875f1d841d784790292019c7bb86669b4f030405d8cc28ccf0a04142827b04be014c6b88d811aba03040d285591b5e3d5c6d380350716017c30787210cce08fc1134761875e0a1413d825f08f2062c0a480670ec23ddc0298dab1b02357406183d9034a02a431086230e421c8c3388669051a14e41164761875e0a0480643af88f21d841d783e921f644021d7c5d707e6440c03983aea2071d8488150ff8baa15b2806c47920e91d8623c81490bb240341f4856121e243ec6b88d8121ee02dc0368cc904b208f43b050f781ae34c2878c5d900e208cc11b80b7035243d2806c5d7201a09ac878807307de0ebe1d783aca1e311e40c5806700a636ac06183d901521894388865f07e6156c28190b520823572806c4790316019c80690f320e940366b8807119aa08dc0cf90f08293052480690ff050e43dc6d050ffa1ee43e61958da0a01b051c0a4806700a643e487f83f7220a097c13d8287050240346b790cf1afe02ec018823d20a201ea882d0ff07d2441487dc07321f60eb2882d0f9220711e4880c32b1b3943fe87c90ff050e439a87fd0ff00e60fbc1d685d7075f0ec41a083d3016e032c1d750ffa1f211e47d48d9ca1ef019c2ec82ff1aea01c466a8281046643cc11b8d611b5a067c0d4826f21fe43dc6d950ff80a6030c1eb900b0a0643f61f9855aa1f7103c05b50f988f2052403385d905fe43940388cd5050208cc11b819f035243cc87890f787ca02dc2b090f5819a0972879c071050208dc01583ef076143c60298dab1aba0fcc06183d904de43be2ad90ed8a06402a806cda11b3e331c23c900ca1d7342c6d280e305fe0542859c5e9216518ae31580a884570bfc29890db045543a668384791a090e861d0826b04da42d46d243a1a0ba35bc85a83a0a1cf36847bb84791b39439683a84791ae9438e2f48324a1c317542b250df81521884390860f00bd43762208474a163054c8438d22874b14c41d243a184d642c2115c22b0a7e0e8286dc26b05fe004c00a8151073a08b286cc621015140368068d9ca1af42dc1328d6ea1ab407c68990d3834a402a868c3dd2061433e1ee8f771b394336866827104e6356a866cd6704de3692865cf771b59432611c828ca18f14641c150c18a624302862c5e905fe14a45a350c38a622ca2805d00b03d14306114853f074542b61ef90aca15342a405450bf8a6235ba384c7250e1215ea857d0af217b0c4c18d8b2ca1772a045c8832115c1354e6bd824f1aa542e60348d28a16f09ac1308d7ea16b14542ad50b38a6236b2858c2731af53ff61f08ffc8cef))) (q (q (ReplayFast.packedGroup 6 0x357c58e814504a20bfc1d080151ac2029c53582d51a0e053e22e8136814f0bfc0a28d61014a029c033805305a6401433186db0c8e34d40a780d702b2065258ec25105fe05145968015094e2c746a6858f0b0611741794ffb8db606543238159029d36ce11e89489abf41541798d4da15e42ea128c01507aa09447fe84fb1a7a0f7c86584c5215934f68068db889f7005427d8db507be34ee7bb8daa84a300540048d3b20ea0f741288d749a770f546a74cbb9b0635ac14090f0802b002480d8fa91976005400490ff07d236da00ac0151977002480d46b5833e08d411c9032802b13ec69d800900ce014c35a90b701521884390860f1a7a00546ad81a521923d5c6cd90ab1b45005603380530152188c39186690c8200540a282ff165a1f040a8814f002205641138239047a08ec65d805301521894388865f0c421c8433890929a7b13ec69d806700a6002435a90b701521894388865f0c421c843388015028a357c6cf900505a642bc14746b58d6a0fcc0048d4f206e34a269dc18922160e7a65dccbb20be34f235ac01509f6357c6b98d9f04de01c41408237046606240cf82390d690056004901b002a0c442a1910c802b002480d84fb0012360c1f481452072353c6b59097002920b617f82d514d51ad6033805301521894388865f028a400485e81e689f70fdc1d0c00921fd07066bf90a11b1500260a2800920ba09dc0e083d5074242d47fe8d3b09f60f7c35a80d9016e20d42a4882c9a773ff40a290ed07451ad66d98dab21de12c21d0c3d507b60f5c6db8ffa83833fd41d0800904ee41740a281c1216a34ec35a8d4d207534ee6cf84fb01b218a469d80b6a07735ec6b78d730bd2036441a80b683830fc41f9903b213e07041d190a185fe17a4596509f87e60f946da503b87ca35ca6a6c2ff165a1f042f480b701b236d21d0d117074206240c38ff5073e40ec68143a19fea445c00483a11b6e1ad483e8da09a7735346ce46b5a0ba051483e83a39aea36e47bb82ff218636b21d0c06700a6445c0048277074202a431187230d6a41740a2909f1a760e8a84fd1171b6e002269dd117001209dc82e8145028234ec06a80b70f8220d42f490a09a77002482e81451a7617a48878b2c90030ee44004677965a2c9424e8b1c874735bc27d8f771b3a14c41db83a2873f06240c58da080133fd400440318cee02a2004c0090062367c1cf8561212b3ddc84a439f801200c41cf910b1b410e7e00480311b3e03646ad814500ce014c0c5839f0ac2433427d80a90c461c8c33486b51eee36746a680b704ea35bc0d290c09a9b01c485f882c873f002401881c187ca367a018c00900620f5411f81c11ffa36e41ef90ca83833ddc2b08db307ba36aa018d07d031200240a28067006207041cf8d611abe359c2f480d9165a20d405b82ff213d0e7e0c4806700a6002401881c1219a02a431386ff0db205147bb839f1a9a0bfc59490b3165935366a68d539b6635d406c90ea9a9b019c0c481c1028a162c2c19115088e431a1cfc18900ce014c05486230e461ad43348641028a36d46a98ffb01b20bfc0d290db073e1f040a78227076601e40ac82390122334a0e0c27b0ac2448c6af8d7304de06948624031831200240a2806700a602cc05a83f3219a02a431087210c2e19541f28db31b6a17a459682ff1ae643ec1278237046600c46a6801d004e067c11c81c100f60ae407f8159022e33b200ac52f165100260048015047d43ae0388275016d36a603983ac84570bfc3e0401587e200260a2806700a6445c66880091b42356c0c58f771b3a36a486684fb0152188c39186b5002a08aa6d4c27b0ab6448c2818da31ade0e34134800699a30f641eb90ca8013445c0a28cd1219a00246b08d670bd22cb441a82ff1aaa349c13a83a581aa02da004cf7700ce062402980a90c461c8c35a8145001236a488c82ff165a0e940c48067028a188c391864105fe054406e90eb2237117409951198c4e1bfc36c86230e461ad40c4814500ce446c6a94da980ce06240298015866e00546d440099eee188c39186b50c8206240a280670012446417f8b2d029e056488f83a5874a447288fd11f1a7544667bb86230e461ad40a280671aa644642f48bd2a23f03540ca4d6584ea448a668c14504f6156c7bb85032246447c6688d651aaa0e3417f8af299a306240a2806700a609bc05486230e461ad4003838d1b5e35e41cf83b905fe33443e080cb016d001e02980a90c421c84307805f000e402a88fc18900ce014c009911f1aca0e346aa912104d602a2891c07104660a6e14d80b6a243051403386210c461c8439186b90c82100c0a684b71a4e056406a8196a23f00540c4806700a609bc805422b874a0e7c6b783b90456331a88ec5e91b59446e1fb85d7223217a425483fd073e2ffc83a822b079d44666d68d75073e08ac1dc8ccca22f0fcc870c3f721c144562f484aa80131884390860f0011444e663822b1add4446057819ca21f0bfc694510d9f5213ea885cd9f098a34b2884c0730761441e16a853114e5441613b80b6a20734ac2628d82a20343ec2628d29045632d287dcccb045635ca87ccd7b0456334a87bc3f70ad943be03983b106820eb413b8629016e032c7ae50ed87aa08fa869c40b0ad9432602990ec829306240338148a18b014c877400980a6002402f5099a192) (ReplayFast.packedGroup 6 0xec41f884b5088e04b431986ff0cc208346a081a103cd0ec66ba90e50bd22afa1d0c3a119ba34721d0c22b07420fcc83e856104f6163c2c182f30bae0ec406880b700da0f3c3338d9d21ce367c4008cc68ccf0bfc3cf87c10fa21ee4874839705aa3572314c2111b19152623c8d348763163c2c182f3001232546468c9d1eb620b21d0c56104f6163c2c182f30012175c64b8d6f1ae2355467e80d105aa0fcc05b806d0f5a1ea41e783970f4908ae1d0822b21620ec422e85488763002464e8ca3195a0bfc2988b2920aa3d6a115c3a1001209ec1d880d507e602dc82a80190c5208ac647462981aa018a115c0091eb608ac64e45498b1e160c09b821105d513ee01f8f60880319a40048c95193a069417f852f04590ec668683a120aa34d41d884791a610ec62b085d50bae415426983b105fe34b21d8c45d0ced0e8e0048c908743002464b82111ad907060e0826b04d2356a0e0c5491add053e1138011034a05446ae84791ac10026004908b0656002600490911eee0e8c0a7905d199601bc0ab80e720060e841d1814f20ba332c037815701ce400c004815320ba07020a7c3a3029e00242ea90cd0802400c1d8818d014e408c67c43b1829e0e8c866840100de055c073900307420e8c866814f080201bc8018157004e039c1d884fb0c520f741ef83d71a7a36d2314c33900de055c0738667200619c403586288ce333fc09c8ce289f701bc0ab80e7200633bc27d44018012348c6658d151a3a344403583df080218960c680a720aa33da200c0c100e2002402980a90c42189439087110ce2197c2008cf705aa1ad40f34401818201c488d80272131070635c81c10a62100235ccb1d1a1518a611c805320650ec605a8cd087470ec46db83b1029e337c8018cbb029e0ec466f806f2006055c07386290762053c66f806f02ae00a41bf83b1074612d4223814f19be01bc8018fbb0cce055c0738cd5050203746d280530a061ae48208069034a198c86486db0c6a33d468282d5025933d62c7858305e600240a9839b1a990e8e0a783b119be01bc801815701ce18a40a783b119be01bc8018fbb0cce055c0738cd5050200a46d286b906fe0e840d2806921920f741d14cd58baa02dc2b685d90bae335266fc0091a3a00246a78cdd9a2614bc0a94cd581ae03340c24cbb80120634053903519f1199e060903d1b4d18a667d813919b90ec60a783ad87d243fa191d0b721ae35aa0a7c0092122053c2eb8cbb19aa417413b83230c52332c1fb8073075a0ec4333910499ab3ddc0a78cbb0b1e160c66a900306460bcc11f8275200600240a98cdf19de41d48658d5d1a0a17a416a8a7704460a4c49f4cef80de055c07390030012054c29886b899bf01bc0ab80e7200613ea66acd6519950c8e2ec85d70645332e00490b08c5300240a98d1f1a4618a48434cbb8012332c05a80b3029e33548018157004e039c11b8f77197533561f28d1e99a308dc65d4ccb829e438265dc00902a61ae427d853107412c762988cfc89f7342c200c13919e90e861d08d048747341c09c8cee829f10042b0827b001217642eb83f307460fcc0a78561001232ec58e84fb20fa334227dc27b07e6156c281814f0ac213ec00480530b1e160c83e9123014e353417990031a2209bc86a4cbb8bae01bc036807319660f3c4008d1c963b0a7488246b9838233f22a4c26f1aa9053e0a78401801242420a7c56104f600242ec85d707e6053c1d1cd1f064701bc7dd815701ce0e8c05b414f87e636dc13d856109f60fcc2ad8503029e09ac10f800902a6014c2eb8f77080201bc0368d111a3a0f3c1eb83970f72203419190d48803158427d83f31eee09ec2ad8503029e09ac034800900a608fc05b80a719a2035405486210e421ae42008d5d1b5e0e3400344018ac213ec0048153072e10041c68d3889f7002405d80c31a66332c80e8d1e874304e4675414f8ac2053c82e83a08747032c06a818487430024689900319fa01bc0ab80e7038304e466f414580de05120a7c14f04f600241f9855b0a06448c83a8d731aaa35e403583d704de0e3483e80a7000d053e05d80c321f5051681f8156814f06340c88d072006348204dc0a91fae1882004c00920fe3fd4004c009018603040a2809b029e029c88181c11b09029e0a28009018202ec061809b014e02e41d08cc700da0f9412843a1829e087c0a28009018202ec061809b014e0bfc5948f770742428429883a3098a34c21d0cf77028a053c17f809b165214bc6d8414f828a002406080c30136053c6d391031afe362c6b5806d1b0a33542f48d570742362463243a1801203040a7809b1b4e01b46b58cd50b16160c28c414f801202ec88980090176030c880809b21f2051405c814f1aa617a441a8251852a02da0a7c1450012030405d80c301360f94053cd831b3e36d487d82ff165214c469d409b8012030c06080b9028a029c1f485611976369c6bf806d05fe02dc1428d57013629ac0a790a68137029c1f485610012030c0608cbb1afe0bfc0a280b91b4e01b405b82851aae34ac04c809b00ce014c16990051ff6198a053c009018602ec06080b91b06332c13d806d002b0fcc05b40098012406c7d48015028a09440538ffd09f60e8417f8b29165a15248108db88743005484a80a7802a0f546db801507aa029c867823f1b41029e0a2858f0b06)) (q (ReplayFast.packedGroup 6 0x26004906c89f70d1c7b744c5808a3d82252c009194512860048ca08763002464c43ad8012325a1cfc00919290e760048c928737002464643398012322a191c009191d089e0048c9c840f0024655417d8bea15b20bdc17d0bca05ea054ce2d02b639aa01fc03f015107a60f49025025a129431a8153064907a625184a121520c920abc4cf0331054e36d869c829709bc0c482ff200a0c9432f87110d31029e24e899880ef3fd400240378e4218fa002c0771b22001403b8d8c800b052c0028fbb02ce407403581410b1e160c801807705da054c05380371a9a0e6c1cb815720ba0c8c6808055031a07a41018cb91a8e3394662803b017a07020f4c0a700ee35f20abc0050282163c2c1900300ee0bb40a980a7029600dc0378157003640742eb81e9044e3dac1e7414b800a01dc1fc83ad00de17642eb8fbb02ae039c0c280a9818e018a03bc0a7000a400c0048077194636746c08d050412083c6d280551aba352c16a81a103ce198c36d861d015240747dd8cc902b2019405e8247007201ea054c005014e34c403bc06f015208241078077019e055c00d806280ef34b4801858f0b060bcc035814102a635341ce900300ee36940a5806f02ae03740738d271a4a335c16a81a10076079c00b86030cc5052e8018cf88153002464e8c91006f01ac7dd816702b240748018009193232348388c891916099402a818d006e081c03d86190e46188c0a580a9194a0f742628ca6840f002411c823d0672325a053c009014e08141038c9a814f001480180090b1e160c17983b10c5201bc0ab80271f86006c06a901d0282054c80180a707f213ec7b585d7079e0e7a053c211014d13ee037840184f60052113c2271a9907a60f48d0087f3002464d40a79a9a00242eb8c951946323464b82d5072e14c40538cad0ac20f3a1d8c0050746034403183ad80820eb21cfc39f1b210eb603785d90bae1c5a1cfcd4d0d720e5c05382d51aaa14c46b34227872e029a0f4c2d51ab1029e1138a7a80ef015402b8cfa800b00240028077191e082468b4077800a00240538077000a41742ec85d5073e0eb40f48209040609546c8908305fe35f46c98479129208ec6a341e9875a0bfc1cf8077000a417400483b103d2080464d41e9801232642ec8c9304aa07a21d8c0091ebe43fa1d6c00520ba002464b82091ad90e7e00282070012081464d407780ee001400480a7993a08246c640779a6200141d1905d00ee34a417f8f530bae010401f9049008a41e41e8889b11420e5c44b4077a1fe001410383a2800b175403b839f21060e7c0028d1d00d601dc80d8d1921fe345c6888d1507d2348486880a70012323c6d2820f1a1e0eb405e84fb19650eb60d08057201640cc281823b0ab60a04689439f9a1a001603b80051b3a0eb480d83b11b4211e46c68009193a033c2be858b041e43fc1f38d9b09fe0e7c6a48d7f0bb235bc12a823b134613cc6d143e7808a3d4a1d6c0051a590e86140855a873f01c4140823704570074031422784560c6455141e984762522002c077000a406a0a7c05703d1037e03885d9202208ca002c0770bb200140388281046608dc0d4825d029e032406f414f80ee00142ec8071050208cc11b81a904ba0e8c06380df875a02da002c0771b4a062403380051aba35c402b81a505fe34c411390850012328c01f82ff1aba015c6c08da50312019c6d680df0e46188c0a78dab00123dac651414f818a0f6405440df8012328c06780670c8219a40a78239209a3ffc0ac80df19d5089e6b88d810bb2175c12c8cc9047a02f44a4822712a619a43918623015212946d684c51b560f3c4a283f91285001603b83e70a921314002839f0742183426280771b4a019c0048c951eb6015c20087230cba41846a643a185fe01dc6d2818900ce176412c8621074208f405e89490eba253c23c839b1ac202a40d290a48c4300247ad8db319110e7e17f84c50012176464c8d8508f20e7c10782551a8a2524120860d1985001606b84c51b4a06240048c971ad635546ba805707ba11e41cf900f0012325c06b8067197e02f405486210c461c8439186170c8200142678196800b02f40338159029a083c0028cb900f515261f3854907d24032300c6270151152603b83a30a9200fc7a945498bb2096469482ff1a5615244a4823d19690f9e03b90fe87630fd481a414b87ae41a206fc0df02950e862ec82591986333423c89491972083c1cfc58f0b060bac6a6422b94e629ac1cb8a6480ef08ac03b807104ea17542b2839581b20e5211fc3e7016d08ae03b83f31ac90706828807c80ef01dc0e086251a3107060c48187073e41546814077a03e002411583a121620ec4314858f0b060bcc0e082ff00ee35746828db100ae069407182d514ee29cc2f485451b5a07bc1f884b50cc6111c36d8635025901de17f858f0b060bcc0e0866701a201dc318823f16521ae429882d51acd08fe17f866701a201dc11f86008c63163c2c182f307e23534300c47921d20b546b0407785fe1e6c3cf8a6b14e60e6c23c86b90a620e740718d671b720fc40d284b5088e052409686330c621bfc38886010cda190c00b8227029600bc03b823902b2022c66946298c523272338c87d0636224a333c009192a32348838cac87630e84858858f0b0608ac17981c10012325c6b78d5519fa35ec02b80e305aa) (ReplayFast.packedGroup 6 0x41469ac42f1a670af4698c66d0d891c660368021003201bc38c817a9a5b01b403882589a5701b4038825a8fe70c2469547b180e201bc75a47a38fe61ec418c87a28fe70c4c19087f28eb31d6429c87929a57073c12d4d299d72399c0ad8e2a9a4f3e5c39646a98d521cb2692c4990f81348e2b785750891093633d824d058106d60da81b70b2d348603482610bf117de02b81a10bed347e1378191208d34761da83bf1c9134662d585ec9a2f3a141c48e829a2b0fcc1c14d1386661a8c352867b0ce63cd2688c04300c50ee61dc83b51c15343e6518f389a1b135c26d8ac88d6f1adc23f4d0b81ae03247074d078a621ae2682c04d0239340e28a81fe9a0317cc2f34cff8a62154a67ec07104fe02da67dc051005933e62728cf78b7e165a64cc3eb193133d6156830b059533be065808e99cb3e443524cc5892202240c248479e7a17aa422c49d1a3620de25d88298cd21cba40ec1cf0591204e24385e68243168c368411b8242006c08d47e78202058a3e5c35108591d2e41487e70e962114423806700d6331441b846b08da207440985ad0946323c333872f0bde0c643e54cc5908e019c035849909021a2c64dc6e10975325e2cc8c9699330d1c1bf4375811209721b6c36d003e0dd264bc5f10bcd3256066808e9087161427e483b8b2613fa401c49909751d2e3a5883a890b128c242476f851610b23a5cce5106e17d43a58cc50e2a1a2c67288371936210c4018c950b361dbc2f34c9580ce01ac64c882906ca325a3b7ccc50e2a1a3464a876e99d70c641824c9980ce01ac2c684451931339666287150d16211c033806b090220a2671c3650889337e2e082ec99bb127425d4cd785420c6c16c4cd58b2213f47c0805106860dba669c2ad059933461b284fe999b1a3c7c88220994b17d42f3474b81f21d2c65288128f2313847c0474b81f2019c03287910e96058c327867319891e4607c88470b46044c3c885cb0e2a19ec11087ca890312642404ccb9f7e1b4a663c579060d32960338069198a1c54346828b085e15e46524cc59f8e211a661ccb5057932ee08884449973138c270802c996b15cc2e54cb387ee12e2656c42d06a20f4c1fb84be9957166c2f34c9580ce01a41848c94994f102c2b2429b85260a6a652c3070f95328e67383328327064c05b4ca182260b3a64ec10702c5326e033806b090e3262421c537108532664148c97991e204a41dc83b0a6a210a3b7c76f0a72210a64ac7cb0f22324e15183069923019c0328160991f10642414c8d80d60f7c34c4c8b8bca0f2a644c33f06f92c76025808c934736a488483411eb9225e4d18187112d268e4d18e9d031e3b1a4d1c18d0312064474f489783160624757482d81ae08fa400c62d0c2d1f4601a80c10716017a3dcc48b03091ea607681308f4b03cc0aa479f8b2e06ac01684e103bd144e073816702a905de0bb85e68a1f143c28985968e0f1174383479b89d2165a3aec48f0bcd0d261a583490b2d1ca618582c88e4b12241e547239e8a053a390c3e506fd1c6608e848f03011c5e2c285608e230ab4164455f8abe179a2ffc5ff20ad1b9613481a500d2015c82390730dc9158e2b185e68e1f02d4209470d891a179a335c30d04b508a60d182290cd6070a385c05106dd1c1e099802906f91c161a283728aa3098c28285508e070a1c7b2470185460c0237fc3e508251bee19f836e8df300ac1b846f78bbe15b2379c2630a0a3dd40a746f1804e077a376c6250aa51b9e19f83848dcb1d840f346dd87e63d5236dc28700291b660bb808a864f0a1c19346638cc618322bdc60b0af51b5619f83728d9b411430946cb8d020cca1a2c3450686165a361c2d70d771a0c33c46b984c208ec0d1902b045119ae32c866a8d6b19a425c46b381ae104a358c41906aa10b203dc0bd04c600e40d0824703ce1974831807b02b23da2178c45d06f90ba6174858905e107a60c881e8838301940e046af80ae402a018c05700611ab602080628297015c0a5414984de05221d7c065075d1aae134905a80bf014c02f41e780ae079a03ec06500f908a60348228829b019c0a6415180ce054203dc06500f507ae02b81ea83df015c0f741ed80ae07b2096c055025908b6034822c8d531c64385469f8e321b2a34ec7190d611a1e38c86868c731c6431c464d8e4a193200bc711002d196638886588d331c8486c45f78e4217da34ac7210df51a0635586a88cef1aac34a466d8d561a02329c6ab0ca518f6355863c8cd31b9c37246678dce1b52331c6e70d99197e37386c28ca31b9c32846578e0a1bda320c7050dd918fe38286b28bfb1ca42fe433d8e520cf22a0c69f0a8118ce34f87028c631a7c37946298d3e1b72313c69f0d75189636d87008c471b6c37846218dfe1b622fdc7230bf5187639186ae8c331c8c32b457b8e1e15ea306c70d0af517f6383857a8a831be42a0433d8d5a0cf200bc5fd002d17ee2fd80168bef17dc00b460384fe08da2e9c0711f1108be038822e8afb01347bd409380da024a047c06d011d13f62cd84fc859b167c16642cf8b3e0b3a1d5c073075508de0388236846301c4118423380e208ca11ac07104690236036808c811701b4045409180da0242280c59b0a0113fe2cd84fe888b167422242cb8b3e0b2a168c59f05a10b262cf82c88ac316642e9415580de05522a4c39100ed)))) (q (q (q (ReplayFast.packedGroup 6 0x26d2870d09b21c145366998434a29712742f545098a3e14228a4c20b0ad914262e5871b0c821422898c5352261451e15085b30bf9451626d85450a11450e29c8c3ca2832ddc89fc53912b130ce89f91410a7a30ca8a0c539227f263c89ec5351325426e84d856ca147428c2b6513b90ae14e446251398b7e0bba84fc417213e3e9a899c9290a72297247fc9150a7227ea42fc85f0a6a44ca42fc85f11fd44de430853d11fd44d60de90d9a1b23ce2899c53d10c144c629c895e90bf14e442f512f8be24492896cd331b5944ae20584d2a2531b1431e813e924b448c492853d149d449e362863d0275094614e8250a13342644ff51258b760be42b051238a6a14e44905121923614e4514511f8a8615aa88ec53710b144660de8d9385420aea1a6c34d1b25445e29b8539130d44562f88564a22706ec79a510f837a0b02885c5390a6e24626aecd5d0ac9302614490f6930b442c604853d0a762612604c9b10a7e3022468c53f11a144364dd853f1829442e29b85350a722602883c9250a7e286a881c049011943c615090f0a20314dc29a8be8a1ff041c853cd35214d436e14c90daa13315144fc4c6d86364262600cc0118da14ec6014c018a6e14d460050e7a1ce31f287dc5370a6a302a87cc535139d43c60dd82baa15f42bc1d550ef87c60eaa876ca190a6e293a7e4cfc9086543a614c856c9f8312747e050e78a7630525b2c53716c942a68548a5ca1c7438c527853b1435439629a85371199438e29b8535143143861f7855a8d971b2c39850db83a6095286cc2a1211d435e143856aa1ab42442e54fdf9fbe1732868d109080e0f4a7c1c4bb1f06171a867c49d188132ee2468367197543361898d0ea1970c6c68750c9804e00a411b80b522113e967d28334a18f050464950c58052007c08e4cad995a1732861c53514a143062d186d09a0316646805059a0b2172a368c1050da142fe29a8c62a17b0a6412e50bb8b5e0c6c2f650b781f205040c14cad89221c5438e828b0cd232b285ac0d70301425620585f5212906ce0d98700a1670c6435f8f990e013e7e7cf8c8ea16308847ef86bea15f0d3c1a08f80a15b06dc0d484fca15700ac88450a98636274a853c5cb214b1c54850c67b051640ea84fcd31085d427684785cca13319f47d350979b3a442284ac2990ad5424677f87149ebf3d7c2194d73883235cc7ce842c98eb424463a509399ca0cd2848c49918cd422e062809aa10f14d45b950859f361b7a841c535148541fe25f907d9f06173283ccc930366196a83ac4db0a8a14ca838c319167941b61ac8f7c9ea73d4c79c506983a613fa830c1d30a01401e803825ca0bf074c27e505b83a6097282bc10720a141567d1815ea0a33d7c21a504d8a6a2dda824c535178d41161f081c0852f0a5c12e504187b240ca81fcc270a6a30aa81eca430a6a291a7d9cfb30bd940ee7e4842e9a9314d44fb4d459a92351268fc0571a3d40e606986aca06b03540ce4f6b80723daa6bfc59d1afd40c613c83a4890b106c2424ea389223a8a681c2851a050ebe18d8fb4817702ec1d7502b80ce01ac8184d6b861235aa6a9c53f1aa5408e03380691925408614080b6a03f0fc422b8c888db3032436c501b8b62169c2d68c84a023282c5dc81071181403e273802c9fef168c7fb85eaa01b0cfc7a745d3835e174a805c3ed09614016245830d19494006025808a9ffb007c1be461b8c3619640e14ffb899e3f5e2ce859908e93f5624684449f8705a40464fbf883210b23b7c4190edd3ec67d885ea8c1310643044fa58cd21a9a7b7c473091e3dba266c20b09f9131e26384cc9f433e047cbc59108893e2623a84731ef712347b7c41f0889133626685e69ed7091c03e4f698bea134a7b2c28b08613d7e362866d05811826304842c9ebb06943574d599ab23fa27adc26920ad15261239032894b15242524f55a13a08827a9c7150cf63e9a7a2c6e30c7204fa79ac4df09f93bfe33d82c09df70d9423a4ec78af215cc2244eb9883e12346714eaf8b4617aa751c08907a53a7e0d08daa9d3b0c541804e4d9ab2173271fc67d044138be08284349c570c441794db99cca04e47514db783de3fcc0964db585f60472397c5b71f951ad635a872e9b671a043984cc5861a33126d8c67b057936be7c886e29b5b04147ea4dab84c61aba6d3cfaf066536960d08271029d368e7b8837e9b430fcc1bf4273832209cc8714d9f830e038c0964d9d884a364e1a785969b17063409645ff8a6217fa6c4cca30b99361636086a49b070fbc1a783aa8327064c6be4d819b0203fc08288da9b0321cc0808a2482c33e840b04d7f883e17042cb4d358ae215cc69a4d7d8916134a6bdc4df1f0135e6158810d059d35ce24c847c9ae30c3404482589adf0c6c1994d6d8096024a6b5c06d00e2076c12d47238e46017a6b3c07300da3d8a6b2c1011fa935862db85609a8312246a0460d8c1a197c2164d5f89220f3a402c53f100935762a185ec9ab7075c27e4d598e2a19ec110476b9aa61daa6abc1051aab427415e4d538a6e1dca6a7c2a101fe0af26a5ce4d04823bfa6a4c241047638fa6a3c7150cf6196a6a2ce2f047a3bea6a0c07300da102c1e747b180e21ec46a0815b1cc1350603680711c4d201629c88049a7b106421747859a7a040407f87849a7b1cdc08287429a7716d47d24d398832) (ReplayFast.packedGroup 6 0x4852922c08f192a3be24f5c2ef05da07d4195476f837627ac2fa85670ada486c204855b050a0bf48f146098d6235ec28081bb0512182488b910d1f8e1c7c340833524724912358c35124a918263b786b10d460cd430452578b7a11c292ad1170edf44347e387150ede2fb2929c19d1a09494679a81d90df527ae88b910d1f8e27ac7f18715247e19ec32d9106a15b0dac856524f89c6072c27e524da0ba1464925c559046d4866056819c9a0b06140c080e71a09485688886b3242946ae1fa855aa03748645d64f05849e08dc05680b50502104c2b449eb93d63f1c38a867b0cb62b8c57084992355314e80d8c529bab486c2b5429384b60974149823682130c2c0c2818102123c126dccdb91ba949264b092478a6e255a83bd077076149164ac895506aa255a52cca590a3e284a921c23b066149061b18421088948fe29f853916153f8e7e387131e7a1c5433d923d0632196c7f1891f0932247291ec94f0a6e251291dc23b0e0148e629f853916d148d638a867b24693c16037802c9df3486c2b44d459a8a3c1471b82471df1464e0559192a45f01cc917523786360c6449552359282196c48a49d586262752919d18b2436159a918d21b231540be8178180a45f0d040165223875213841a084fe8d6319ec14586b10cb6488c5168a1306aa287a358cb1b165a2bfc3588b0ea45b4424002522b8cfa0aea914c68d0e1211dc181522788163252143c2870ab5487e90f89bea44b16bc66b521996920c4c56b520186320cca304d2010c11480e3908da10ad11aee6c986bb19ad462e2b692190acd1ade2e587131e7a4894901918b0d6d489611c9116976b2f8c29b8bb4a3ef16fc90b8596951747dc5454a638632298a911ca2d1f7e2902910c0f10b2d487e64382231691487627e859309c2138c16782b1821200b2157c2af056200b2856c30b06c642b290bc2b3242d486e05680af0ab548661f48412a42f0ad401652158ab615a2909c5f5194a48462b3920f9f5200127a0c5a31e8117fe13885fe9f63168c7d850ad822635e2387d0ad0e1e15a2545caeb06422a2a906c3fd097d1c3e38782369af335e416782af0059482e602839718b9426684c89faa4130a048568236a40f170421382b50b2d481620d84a31fa5462e2f685eb0642462a901c5ed240617aa652c48b1949480e85d831914da1264535520196ba2db41aa8b7aa3ff02246af51fd86320c6c5344609975a2e9c5ae8b7b172218247f451fb86320c028fccadd064229f28fbc31b063229d2680cb8f09322e5a35bca7f0d6e2a02075c48b1a0103a607480eb0b2d3f060828fc0a3eb12441e851f385460a8453651ab95b22b8456d91ab15b947c60ce817aa317462c57151ef9a8e1afa4f5c9f513d627cc4f689ef093246aa629c5a518a547b64e1832113ad47ae7b189a3074e3db28efc02123bd47a62de8518a3cf2a240958b82a3cb0cfc1c051e38436344410a444b8b5a112a7c5c4a31f1535762d1872b1ab947868eb82c89f17106c7c5440d86b610328efc019023a46528eecdb30bd9476e18d86cb21751ade2d684a308361adc2f5440d86b22ed2202c40d080a02da50bc53b142d403e29089ea9c5716f42cb84e589ca403a225c6c71e7a106c251844b0bde048c71551d986be11128ebc1c703aa00b28eac5391739474e4d9853918f926ee29e85351375456e2d4915aa27b14f489e51d18d760af28e7c5ad0836128c35b85eea39b2aec18d8c5ca3970a8408282bca393453c63f4837906e17ba8e3c113059511fe2b8847e814f1264053518b8932462a8e2c3591f7d470e1998ce599ca0af28e0c67b0c6d46fe00e8027023946f624a84ba8da7106c24a86d3209534ce0828d32a377041482851b9854234e28dbc105229946d605784b29e833d042e551b381e204d289bd1371e5d0f8e1f18da8a363245c29c8a0ea35f043c0ee82cea35b15842dc846ea3570d541fe8fad9f5a3efa8d4c04b0305469e20d84951f1946962d58bc4a25b041489651a38922325a8d0c3551ef9467e0828d3ca21714e44984f859f0a172a5f6cbed0a7e14dc4c94bed97da14e44bc5107a216441a0bfc17f030603240475187803a00ac1b74fcd808a085a3b7c76f1f9933de2cd84df19ed3f367e685370a7225f24d6d187135946760ec8500a2b34564633519b854216a416b5199881e0f3a8cbc0ab033a1c628cac06f00da060a8c9c19d030146460bf818301920672868d0d107a1463e2d18d54a22f445c29b85391311445e4de853f182d443688b910ca31b16fc0fc84df0a313f364d2853f17f5105620a85791f99462e24e8b7ca313128c75751878a7214dc4bf51858a320fcc1be4fcd9f9a11128c1c141090546063518334a2ff0d3c7c0517d81fe0b02369c6d30d3e3e328bdc341075144de34f86d29fbf3f7c1604c038e2a19ec89b8c030a7a45e66a7893c9807353c56449ad980614fc4d651778a7a2582867c499219d45d607f8c6ca2e7011c065808a988b128c622517181f23e9a8b7c4e3039213f2848c5cb037642428b6c5a30b4a304a8b5c4db0a1145a62de8596a2cf15cc84e4f69832a3da2303c6070b9145962a182890ad5458e1448334a2c30d64216515187c645428afc05106e5457629a8c0ca2b70a843848fdca2b314e44d351578a6e285a8aac53717f1454e08290a6a2a3102c6d4514f8a72)) (q (ReplayFast.packedGroup 6 0x2cc012837d08d202cc012837d065a0be40fc92c708ba0ba2196c0b1065a389c00c8021023216dc96b8785016600941be84570156066c730807300de399c7378e590f8239aa730c0ab0336398296bc2fb1f9539d6120823d1ce9389e05980251c4e11ac1be4e279a82389a96ac2990acd389e404853710950bfe036807100de386417f8e2683eb1bf40fa4e8182723a02969c0ff1cb133961518ce49cc301c473052d1898e15b2967c30d0e314b3611d8e04a59737fc2798e0aa59302c4059855aa58f02c4195524b88820dca15bc02b00520ada115c1f90532085c01f825d04ae177c2b6856701a608ac9254f97891a0d947cb8cd0a58b096c961c0cb0119072e27181cb19a14b0618481cf04a94afe18c91dda3ba480207ec2a701fa0af295ec31924c6480295dc0cf1a214ae62cc859d08e14ade2ed856ca0cf16a48338d92a56b13dc2bb82ba80f7361c6a88ccf00f6358a959c1a104c6053a958c3c916394abe2d48ca28e8314dc3a052ad91c2041443c52ab81f217842f1859d0b3e46543c2506b818a41aa954c5bf05e54a9e03f825c8ebb1674186875ca54b115c27d52a381d200b237cc01d0df14a860ed8f34a1bb0fd486e529f85fa085294ec59b02ed3a9e0c3818b1d4d4a6e15282bc9e0309b413482611e014a6624c8eaea52f179412c4e29a45a0d04002430186420aa4180415b82b638a27bac247017a3dd294ac67505194a4e24784448e230bd4388472588161c92948cba715ce0c84543528f850208da946c3e5070511fe24c8f3d1f3611fc2f5528b8d0e1a7c944c2d90af211326d9cdb31add056e0ad8eb69cc7398c72e861b8072091c30d8f6aa50f00941b8414d81c60532942c1b5046149fe00d927ea5070aa41814e1b80d2019c70d528189f225fa835c26720d549fe0148370a4fb49bc069927b81a215b293cc02b00520adc1a25275808204728e8c0cf03390d1e1f5834707093d962828da50cca18c42924cd780aa015c16d4987807e084a114c52d045126060828db092af49d448c8957130e259c2908981011e21644c485a3244e25124bfc05103bd255e4bf897b1eca49d448c82f91262255c15089890636470c082846912f125fe7b29275123225fc4bc82f9126204142da8cd7131125fe93c846d12fd335e15089570256474466b52799eca49e417c8930a4f304ac93a89190542255c4c4831b1a4d3d9693a8919131217c42b085bb0b7224c44bd82a11eca25e4236897f0256349c19089449ecb17c42b085b912f616dc4c185bb126216842c292751232105c4b3812b020a14744c0844d1f021b241a88f64a4eb49d44c385f124ea261c38b898105f615842db89830a3a259a38bc2fb03ae49e416485df0e2e13f293cc59309f949de0808434a4eb49dc93a8982a4ef356c4c252758a3e259a939c11319e91aa635485eea4e31b1414586810dc2499a894d129086949be0228062a1cf014491746bb8b5e1aea0bcd0fb21cd05de0bc8176a1bf014c86f526d80e209f405b5263a4c61a8a935c5c508e508a627682289a4f16b46938d1aa4d30c6c4225267866a302660484bea4cb031419a52638d1a497a930c2a12429497e1518302a4bb105c224525b820e10d26efc1391bbd496615185fca3eb0aa418982d6a35f06d411b5181811247d2849c30b235d3dae05e8f6a83d301540f4424da1260882125c24b049a460292ac299039e0872699cdad054634ca929c0ff04412076184881ca48b041c110523f8612179a91ac04f06dd3e4e7f38f93044148ce080842e9947328c2e452278546485607f8d54a1af09e486b4fa3883204042178fa31fcd437613d83a499cb339490050a3a14615926adc4df1ab53ed624c8fb4802b166c00a830b1eb2075c27e858b0b26329486e82cea32701bc0369192a4130c3404481d3217900560479209081635042fa856d053a426c00a8564a413023c1b4849122de11d41b286b71f021644222810b005a47c6036807307a1467664c8721079542be14e82149fc704bc17742ed85da08041794cd580de01b405591f08f830bfc23c87c08f3f0a542ac85688e1f0d947c0436986d24672047c59b011e0c340e9829921b613f412e858b00fe3294904870e8edf16fc0fc91848d6f13841b18f8083eb088c380417f8a0213f4270836e811f07d466a9249011e35ec0bf85f50ace15b42ab85590822489c22084cf02f601bc05b417f811e1dbc2ab90af0ab2150c6bd81f5088210dc2cd8cd51e6a06ec1b184df249245bc0bf85df0bb215b48c58c950d6602ac016817b01e6050435b417f89be123c2cd817f02820cac0028f4301e61ade2cb8cf70b4216f488686b7222e172c7f192348edf023c6bd81f50882335424792490ace15a42ef8c95206e0612047ccd5011e17d42b38543221a445c7a0923f0edd023e66a916f011e177c919408f8b3607d42478cd5232e48cc2ea92491e6e023c2808f81088a164c2c2810b0f3d023e66a81f5091e49242209245030a4854056808ea4930dac8ce4cd58512445c8868fc70e3e1a0419a876fa4724922358c20505e518262c9858505d9023e047819d030907d62cd8cd50d6246746bd85011f02162c2c985850c121dbc92985f50ace15b4204855b050e02c40fa82f30f3e04bc238523f863248f691f923ca4a71ac48ce8d7b0c12491428092330bba177c9298d05015a) (ReplayFast.packedGroup 6 0x3c40778027196232bc0ff849f8a22145c2cb426984d218cc70a8267093d18ce1f9825f0042009c05b82371c06098422cc29d1c0909a670082691c06097c170c027046d09d60c8845905c23822003c50504e2053c33286270c66001a0cfc027013a140c0cf81f31c01067e4a08023033e01a40358e031c1a09d41f580b714c703546fe419f84e20f6c30c819f0d5d2506011818f031a38446fe8e0907e240c213dc27b2101209e1c68e128c33030c30c46db803e018a318c0c10c3337f42098dbc851f099c147455187c20f7c4138e108a47148c6de449f9c0a0f0e1028e068133023c05b8cfd04be0a0c13c8e031c02381403481a50db6053c0608dab0cca0264319838d0aa2383c29883c31c19001e13883d507e20f941f585551c22383c706838d0186001c24f84028827104c291c2091c0d104e70980cf1c02104c26289411ec23444701801f005e37fc96581a51b42140c7ad865d0c32381c0e182112599104e2628e151c16384c7008505019e4aec6ff92cb14c636941c386651c1e18c41f284cf0a46104c2e28f8894c737fc9658f6492cb0e2c4a9c37f067e382a4a0c3f3019e01c481046db811e141436d8e1485e338541ed80c50a06097c05a844705e237e402a818d125a380413e8e031a4218942aa85e9109524b60c6805505aa246c823902520e600440f7491b801a003c6db42f186f20bc242dc1ef1fe6367a425c4571c2117fe1ef85fe85cf37e41738e088a9f09842a743d781de488204ec1311bf101ce04e80a507ae0f641ed8e0d1c223854039834721ba20b4702483f868a33ea41ec0c300bd153e11d828c85c70b8c703452585be381a117c0691eb9026604c85051eb61994319822f0a623ddc706422f8622141413185510a9e0f8429281a51c0609fc117876103d9149628282630de6053c33286310a4908be33286311fb6149a02bc26300ae1abc819819f034a08e41178e02905f342c6fe43c387d6141467e8e03034a3d6c37990190476183c6ff8f790786382c3e88dbd041e381a391c003001e1c8a416c50307e214547008e1304c6023c2ac882d016e383c0678dbd071a001c413d2a51c19001e03583d7000d149629e8524902f08047034459826203b409b8dfb031611647084809999a497a3fac29d0ada034c10e47f3919a2fe45f48fa3160d1fbe14c92c082b7056c73247d7a0e22e7a3e4cb7306322c523c7c7850f1e14f43d847b5a5222d0c1898ad08f632b345d08313167d1e3e29e878b8f162a141908ae48f170c6c18c8a6e85ff4a4418d82fe8f0b1e144968941064225923c2d237127e0c4c4a947819516406a3bfca8306422b8a3b7cb791172041c4fe47698ed2216c08288508ed303fc080891a8eb30ee474643b5876a3a441dd8e0e876b0efc1da8e0c84d709ac04d426d84da33fa265c4cb0d651d3e46e810510e91d26082810110f51d0e20c8ccb08f91d0618c831b14d91cfe2d592be8e6f0c6c53146ab955e2c6c1898b7a8c3f2c8c55c8313170d15062d691a4877b3e9425d42ff863229c20cbc01d00560dca08ec41f22d10426089830b091e465205dc4192465023e05d83bd023a0064047806d0046009405d810909220bfa05dc08f023a02ec967875882f73ce47cc8f32823b04740cb817a877b01b403887f2832f01b403887f305fd05ee08e80bb011e008400c811701531e2c39b87810f260e5c054411d8176065c2e28d4102f60ef408e878e877b02ec0cb85210efd09162e2847482f7065c2e282450fea14840bd8826848b023c036807100de0ef439f87b5028e3ad470c82450fe61da21dec197011e1714039807100de14840bd87490f92051c41e8ebb0a5e3ad20bdcd41023b0ba423a40bb823a03fc00c80210572056408b808f01521ec4036817b1cca37f412283bd0d56150430f80bb027e370431b820f042219ec94d8e628d571ec40368dfd048a065c28d84f10d5639741008e5e82f703fc3b740a980e601b403780a91d75047608e808f00da01bc3a182e90f0a05ec3a0874e8f0b04743a182e90572023c0108019022e4b3c17f4743823a0ae4047806d00de1d0c0bd848f259e11048f882fe8e871d2429a874e823b065c15c808f00da01bc00c8021023a05ec3c2874300de0ae40368019004204740bd87850fae429c40b47d785720064010811d00da01bc0bd87850edf1dbc29787b08edf01cc036806f0152396a3a1d0a70e850ba6246836523e1023e055808f033901de002807720ed023e17480ab1a82023c0ca876f0f2e0bfc335c06d00e219aa3cbc0190046368a3b7c0ab032a023c174801900461dbc0ef830d1a591dbe6a0806d00e2095c17f432d88ce1dba047c0ab032a350417481970b8a023a17fc8051aa6255a174c0b3016202ac012859f033a0654185832b245a3292125cdb3075d065e174882f05d2065c3a98e2704960c2c8c984911012354c29d8d6b107d092e17481970fae1d4c036806f0f2e0a8c196817b259e03e43bb87ef2386092c17f432d8156389c0ce419785d2212c1748e27015605640cb806d00e201bc1968eb51b6a1f5c11187f30eed36d60ac8021003201bc3cb811725a5368e14c81de8f8301cc03683ce865b051c3eb42e9804a008400c80231b46389c2db82e9065a158471380ab05d20064059802506fa0674036806f02f600842348db4865b17742ef919285d3))) (q (q (ReplayFast.packedGroup 6 0x3b4079405781e237e4704818d082636f402980070172000c34c860f1bfa017c68540039c1203c46fc80ed00d201ac0078e031c1a000c6ff81a921ce382c01a860f203203bc40b8e00806b001c2098dbd033e20ba001c289082606ec10b8007000637f406b80691c060a2479885150ad1000e7048007006a380402b80991c1620bc003800d00060b4c0788df9015e017c307862d1b16111c644405f882636f400380b9104e017a04cc00708b2015c0348e03000e20bc00380b90132184c302818b05190266209819f1b79015e0788df9031a001c05c84131b7a014c34c860f0cca015c0cf8e0a80af03c46fc818d082636f400380b9015603b46588caf1c0e0b7417280571bfe00cc41390de80af069c41f403585a603c46fc8e09031a001c05c80af082636f46fe8d0b00ae00d46448e0a806b00d40cf838921be183c007901903cd015e00380f11bf2382405c80ed088e05240934007800e015c1f8814b1c21015e2098dbd000e03c46fc818d1c1202940c38dfb00de063c70887030131001e3198e0f014a001c0588e0104c6104c6de863101da069470180571c1600d41c4819f21be183c035800f203238340f383eb05a633f404e8e0880af0cfc0d28e0300e218cc707800700ae0dfc67e80b706fa382414082f080af029400380b11c0218c41f58e0d00d606bc1c0850301ea015c70441af800e02c470082630c62104c6de8053014a0fac706806b206608e405a81a51c0632c4657845308b64a120d2c6331c1e029400380b11c02098c2098dbd0c62014c03481a5045e348482385030cde1894308819f1c160cfc64c8da106fe383470a80b50a6241ac116855306321b94704419f806a0e2441e40f5814a001c0588e0104c618c4076826d006102962a88e15014a38441ec83dd1c1e38348148559193102962a88e15014a001c31884571bfa20b468a40f181da446a058c0f1000e03d4707827d1c0618c42098dbd1c260e340cf81f71bfe3264058419f8066017c30986050a9d03d6078827d1c060a1470a80070c62104c6de8e13102e37fc35c854f0a6219d470686111ea21f4470540b1834e001c2098dbd01e2097c05a80b101da383407a87d11c160144079c33f005903c60788e0f07ca03cc05b414b8296381a078c0070512384c04780b7035e104c6de8e13000e18c4076851507e20fac1bd8e151c2238340fc81f3026a03c4134418b8472174a0a5c27501e3063c6fc40079c0a384c0788007011e14142008e14800f09ec70a808f082636f40cf8e0104e2001c87580b71c06250413c80691eb63824839827f029637e40c682d50aa2062a13fc4131b7a0e2c705901f0aa2347c708419f84fe09ec70a808f220a0f5413b808f01da0e541bb837b1c1e0a0c0178f7103f6067a141c4131b7a09dc04783951c1e0e3430c883d0c26185431186270a4e100c2e284b708e509fe078827b1c2a001c8758e0312823d6c80c860f082636f44b284131b7a017c01a8952800f104c6de8007034a380c12781a11bfd09ee047840084db0b4c04ec2d5013906be702863107e60fac70a8e0d04da069c0d78dff1a0e380a136c3eb1c1a0fc470883f31c2a18c407681ff04da148c134c38d04d109b60c7819105cd09a6029806b04ce0f5484590df077200bc19f8f70829703b4099813108ca0b4c70885e90296049e7a18dfa81eb49b470186130c0a183c34a8053011e02dc88282850506381470a8e090c620f7c646828f063e09b206cc0d904f503ce0478e1281db03b46fc805504d232c465782e105c6140c19381271c02145470a80f31bf6019c0c380f50bf21814312827f1c120f0c702828f0636155213fc2e3024e38040fb876105c103d617181271c0207dc010851681e703cc07a849e824f0b840768df9024e03b46fc82e105aa382413482e30a060c9c3b0827904fe38147018631045d0c9e17082d301da37e401385511c2a340c70082d5064e3822171c02906fe0b8416980ed1bf2009c05a81ff1c020b541948e0885c303b46fc826901ba00a417083d507e20fac1f28e111c1a383c0c7806b0c324094223838105c20fc470880ed1bf20f540c783e51c1e186406e826907d63834035902500aa18ac31385f90c4a0fcc70a80af0036140c0318dbd1c260e34201849d0aa90b86332802906fa212c30c802906fe140c1be8427088e03b46fc826901ba32c4657818f07b24094033891b1bf63804079849e8133026470a418b8e4600c2078c3c31c0103be16a81e681db03b405a87068133026470940ed81da37ec01482e101de062c708846506f903be01082e1016e37f468580ef1c2a0e9470283db0172118470482e31c0203b46fd806700ae03c4706850308ba0d1a143c6010c4212aa078c4611c1203c4097832e81e303bc70a83df00420b8405b80b908c238241718e0101da37ec1348029070a140c28884b51c2103be17084611c1203c40778cb1195e143c143451180ce062c3b0803085c30b8c700894105c2380c0d283d501da37ec033826907e20fcc7088e150316144435749418c3219967078633a06e37f2209c4131bf9118623080f101de00a46588caf0a1e3682230c02108c2145e05c8619016e0f9470744619c2a0b8c70084610a231414709446181da37ec0c482e31c0209a401382371c0608bc07780ed00520f841ed8e111c1e11847a742e385c6) (ReplayFast.packedGroup 6 0x3ba318c35101610afe69882be8c5b0c647ed46278c4e294a315c78b0f61189e28589f68c4b0c6492f46238b1216042c78595235d18862c985890b1e16540da924c8893106c25184488c3314d455946158b52168c55c43c58b560f1204ec48f013903be13780ee8c2716b48a5411d8b3a0472308c109232d145e2bf85168c0b12348ec41ad835a4a022a4c5c50a9117e60328e1a8b4303349584555861648720d4c1a91e09154e2d385088aa31764817454f8b5a3e2a2a4c5a318a514c627d900d079d149e0648fc28a4b01347e2434180960d041e383708a4702f42a445178b0a164c2c5826c89cb044408584e48a2341f425d450ba402339c7e344bd8dc212fa257c313080112ae18c8844874b27941d28a4713f6297418c83330d4e19a425d84991479127e1ac927688cb171400a445983524a3a221cfc71f621c742a18669196615a20fdc1fb037110061548d3a874b27944fd8a5d08020e9422c8a5a874b0e9450d8a0f08d611b45198a2923423614900440194ba0c641d28a1b141e100452d846b08da28cc51485ad23421af479e85ef094628f2200ca5d0632283c2e28015149e14846c443a5874a10042218a5a880311ac5198a5513f616c489789d3215204ac94586a506650e9620084130bea102c3c98565213615b42ab83a48887297450785c508b227ec00a8a4f0a42110c35f4459880217d422c8a1b0816104c0ca80d50ad911661d98459220d11869288d7a88b329744fd8461145227942338459146511862308877141e0d5493b446193f629744f283190bea1e4c32f828b0e3a357435f8409053611820fac59d03e911862fa87930ada159c50784110812147c05b855914a9116679d845399ce4802221c71f0d0248044f244138bea12248954401898217d42b2840114b6124c2a18fb114b9100e1b28d7a880311ac24985f5146613042368a29141e10042b28a5d0a86100c35e906d1efa293c1a88d7a880716b44234401898217d488a83f521450fae1b6837300963d8a1edc53522ed0f1626d85450a150f0e5bd81071175095e94782568743074c79a83a121b50efe22082dc8777013c92543b9856e0d221d4c12b05b509e60958278870b14d44b943779f5e0b5a1adc2a90e110d3e49a912f133d0d1e02a805302790c9e398868124010bc66a38fc685db03fc08288aa85cf03fc082889885cb03c42748f8f003a045a171c5f125a90b86395868d0d163fb216ec04f218a0dca167c34906f9009e00e802702310a3e505828594020d6c50142838be640e4020927b00c509fe1df83bb1e3d09f63a7810101fe289a13dc04b0e0909d6189832116b9066e055819a84d314ec29b8c7e845f011c046409d845e123404e82690a6e30642348bf684d30274134843f091a121c22384af04f62ffc60c8c050836125413a8aa31f1a1a7c37191bc84eb179413a8a1f01fe0664737427b8a6e08ba13cc0ff027647047d3427585ee3f42136c349070108be04e8269091a121c63b8c1718d2321c2348be518ae0ff424a84bd0dc21a2c8258147168d0276134843f091a121c1178c77182e31a4427826d0dc219345a38fe70a76445c07f8c7f013a2972136d20d17c908be134843d087e1234243822f241614dc5ff8bb704da173438a871d0c9a19a425d847922ba1234406815f222e03fc04e8a1e84db14841368c0c845f1234134822f0a6e2eda117c43d087e123424385d70a6e2ffc602880d0a6a445c606809d1af609b450f916d0b8e1c5438e868b0c7619a47978bf7242a498407f84bf053e2a8c09f8d7f071208bc745426d8a3e3e0426f8c12813b076c04e4269891a235429b890c813b179404e883b059d09868fe8a7e84bf12ec842847c845f0d3c1d4422d8bea3d2a0fac5f51025072629d853517f506960e890bc833f0c4c957418b86ce3f520a5c14b0b46067c520818b18c6169463285a9157e2f4c2909167037606f411589a8833f168c2d28c650b522afc2d0819f034906be2e6813b034f18ec38e41a5855a07e40a482f513520bac3949013065640540ca82791dba3b6c11d8ece833f168c2d085a7188616a455f85a518ca20d4156837903f20bd47f191d68317168c2d48abf0b4a4634632414b8b4e16942d485a30ae616846218abf18ca20d40a58a4118d2062c79a8d7b0376014400881c906f226a40169217025e0aec1768679062207d4596418b8b4642fa0a5c5a90b462afc17a85a30b4a31942ab85590b522afc41a85a71886168415681f905de0de409780b723ae42ba0a4c309039e1c42093c25704ba179487983ce81eb0d0488440f18052007c08b40ed8202041443840db81ae235c07f8a2081af0404082886e81733ab474281391bc902c608380a59fca10d204ec36306d6110c6bc40998b3e48fa039c30b1941017e29a8b3280af088c1804035805a3cdc1af929280630334045401183a63cd2003c3c5192a007c87740039bfa001c06a8e050006099470482611c06099c70a82631c0214947a34003800e298c001866507b238441fb80070826036c22b80728007000c80980068007001c22c80070172104c6de805301e237e4704818d0006411c83990270d32183c05780351c16015c70082d5006203bc28180111b16111c373405781e237e4704818d082636f402980070172000c34c860f006a382c02b802f006637fc0d380070156)) (q (ReplayFast.packedGroup 6 0xedc7a98a60876f0c3407680f5024e224c223823905a60edc57385a521aa172c38a871d0c9a18ec061c669006704fc09d815f02ca12fc06180331b3e0f043b043b7824e2b8456c83b700222b921dbc5210a2212645764127861a03d4076812711360edc6aa85a311490ede2b985cb0e3a19a440188a4824f03d4076812703130cd482c86a30ae636c2093c5df0512049c0c482c10cfe19a418ad0f7097d0626416826509e20c542e58573057a19fc328866902be059464884bb097e06241ec83c10a46002c30d43158e2a1c74326867b0cd2059494d84bf0782186a093c82d04ca0a242ef82390b9a3f7c38a871d03761934334815f02ca12ec25f818900ea00e405e83f707b20f040e087b7024e15aa183c73715fd0c0e69e8f9d1f6d03d618480f5077a275a07ac0f501ae0c24076830313ea28dc7f386510d4e4804525430381ea0c24076826b13e6142c520426b828e3f9c327864b0ca619cc31c8f9b0dfa1ba42e585cd068e04fc25d84bf0ae215cc1c680c30936125c2418303060e01ac1db826a81eb0c34184886f01ae21c4435831501ea1c74334880310f50c5618683090a42147c439801110e903d618683090d7e21ea076c0f5061a0c2418a80ed01b50c56184831501ea110c4f7850b145903b618a8309061a035c07a80ed08860404434852b10f503b60768a2281eb17642f28309061a035c2e280f901ea110c18a80a90c4f0e9429a86268c5b14dc50c447780324a1a054c199083e11149208eb906d611dc054883488ef06644e582fd10ca051c23b431581ea03e418685e50bb20c5431687cb083e1114920836b0e7a20d407f887e8e7b03fc39e4835a42e35fc65c8fbb10691f2e186831505d918b618a830d0c5a03fc459462d861a0c5429a80ff116d14b618c88448a5712643164317a4c60cca18ac443061a08e429580ff0a1614b418a8d131b1213c448143158a160c5409085cc862b0c5c18a87150e3a1c7c346863b0cd21a048118347097e12ec3e583348a5b041429580ff088608e429685a50b96416438a871f0d1a1a048118333062a0c5c2d285cb0e3a18ec1a38669097e12ec3e5c0c5208114b618680f90a5a3ae400888cf0a6e2412296c30d00222372295c30d01ae110c07f850b11f5110e06b830d06120f0c1de844301fe2272221c30d06120f0c1de80ff1136110c25d86e30ce63f1c4524443893222921dec30901ae277c4ee830909fe0ef4144844313d113fe24c89e881eb0c2418680f5078613fc86588a489ff0c2418680f507860b4c07f8d0f21961e2a1e1c89301fe275a1adc01116e503d618690cd0b520c2407a835b115e21a420c90d922b6172c0dd84ed09aa1c54459828b0f9613fa1adc10713e6051c20c82a90b52172c38a868d06b60c1c29683a481eb035c18690cd0b520c242e587150d160f0c1ad80f516de22ac0a384830a562dda07ac5e5061216a418680d7219a0aa420f80f5074a485445b43c38b52172c38e866905520b4c2e2819905fa0f0c23bcfbb1d6d0f0e1e188b1115e11dc25d43c3828e48544f940f58b8a03e42d485cb0e2a1a3429a8537112203d40a38b6f16c23ae45c540f585a60aa418390890a5214bc1e1844503320bf47768ee507de03d2448c8ab1166338c454487783a60a642808567109f493c2b685a104ad212e0a392bc908f435c19548458666339c35f483d947e3f9c43c47498e92238c07f8a2c90772cf429a8b44906b164c2c880f7825e03da417cb55100314d45ac474396a214845c547238a6a0e921e1cb9113fe2dec1e1880c8ce317ac3384665838a074401645eb8e4622ec190887e87bf27cc7d189ee863f03fc08089da82432324290890281af0c34184846b08ce200406b8121063e0f7c47887b111c2203445143df8a16199444c431f90f2142c433412181ae2004235830908ce111c18f83df0bd6279c09089dc8bd73e8c2858a3e87bf28ac28589da863f03fc672882f22ea0c7418f85eb16321eec58885a30b96463c82c87150e261c742bc82a70c9a1a2c79e863b02ca04ec05e81e9204a3abc1ef847c8bd70c7c18e917501fe33948538d350faa2bf45958d3d0d7a1b1479e863d0cda04fc09d80fd00ba07a481285eb07be1d0a417c0ff105e20b41998b2b0d46209e1458d3c81af119c235830901ae209c41a8107214e2d247d18c6a906b03fc58d8f93184920be07f882d16323e4c611482d86661a8c352867b0ce6330a413ca2d13d2205e7d18a4081af0c34184887b061211ac186846711c6205c478889b0296035c7aa4817902e19944514817901a454c3d8480d9fca34f2400c46708d60c341848801101a22ac45c915310d1203623389ff101a43fc5bd480d88d62eb2400c309061a200440689f313de27f4090c10102412036400880d171e2de47d18aea901b20042d180ff1eaa429c56e4801915e22ac45c90c110d11ec6956810101fe28aa3c9c31b063227023c5c9d513d11d86400807c8e9f0c4c941472386320c4c448470796c60d545a947059ce2377c75440b186b202c2381c535182d1b9e1a890608dcb229458d90ff16911a56194811b03320b9c34a8a77166e2bfc35ccfa71ce21abe337867e8d2b0b9c7338e710e6e0c6c3a08a670cde19fc15e857924e210ba337c63b0cd204fc1c684be8ccb0b9c85346278c4e2782319d05d042d03be13181a11eea) (ReplayFast.packedGroup 6 0x2c6a081cfa30d2901d6058807501ae0c34184812708d200cc05482390332046c0d782a11a72237444c85b306260c7c19991c324561a3435286a702063ccc343866923ea12ec0f28229245106be0d7912f110906be69c82a310fa0b9c0d7431f8d4611f2058c03301ae0c341848469015202c444d82a311ae066408d81052386399418982f9110d02c6184830d08d200cc05480d701622c440cc811b01b60f040d7c2f91cc902c6184830d0bbe11a408d80a9020e01d401980d70332399417c847f20c20d44938925a80eb035c186830908d202a403a88eb183e2c945e680b1063e316203ac46900ea227458981070332046c73282f923e60c0c15e407589fe06ba019c0a901da035c18685e500662b8c5c488b1172e051c2348b71248a041c20c86790cfe3e6c328865f191e3274219839100ea0d441e8870680670c3405480ed00662e3c4578ae108d22dbc1e18b8b01622d421e1c033061a03b45c7846916de2b8445780a9063f18c483040338bbe00cc126c299049a159a019c0ed006603d65cf8535175100ce01985df061a11a456e80ed01ea02a414c856d07ee03fc1108daf097d03d607a88b8806708e4184830d0152062422383c31a7a1b14145863d0dc246e48cf86c50ca619b40828221058200cc44943039a6234f2054c309061a035c1ef8871015221ac2ef846910da21bc20c8303063e49c48b0842d0dce21ca1efc5df06120c34054846906060c7c06b83df13be27744ed927101750f7e18480a908d20c0c0a38a21061202a41818147061a0c7c0938a3b05c6150c39f8816863f27cc434814713ad0c0e05480d7061a0c24234830310d20f7c4eb43039f7611a41818867097244bc43243038332046c72c80db063e44bc28840a981ae0c2418680ed0bca176443c89fd147e279c0a38303074a14ac326868d0d1620f43a78fb701f228ac05490c28a5703b418480d70606326c52443038612035c0768a3f0a562922126c30d0bbe074c4279060824f03b406b8309049a0c0c5248a3f024e14ae24c8a5e824f0c24076824d0606279c0938a3f028e27f436789e713fa0c6452f430381ae03b4186824d024e0c242958aeb171e051c2b8876f16f20c0c6808bac8ae303b4126852b175214d429b8b9f08062daa295c0ed049a14ac312857114ea31b45a44571849a03b43128b2b01ae2cd42b8852b0bb22d2435c867f0cd2200a35cc41f057a0a7c67b883a8c4b14ac076824d0c4a33946354625824e14ac7c945739f26316a2b8c52b01ae03b4186824d024e14bc59a8b2b1632209c3708b2b10061b92297c2210cfe19ec32886a302be051c9008c6a8a5703fc09344ff81fe3e4a126c24d024e14ac27f8f93024e03fc27f452b89fe093406b830d0612177c2958469224a1a52295c3c315c611a456e8aed0a4734f47d5880289ff049c12680d70612148c4ef84ff0dc20a2c05d846913b513fe27f84ba8a47049c184852308d20f7a291c309024e09342ef912508d214460a384b91f46271a25cc3130d121d3a126c5df024e035c1868309224a00440cc84690236036c126847f13ba28dc50389cb062639c4199866f0d4d11fe23f8b2515e61ae4535447f8546088433d86a3078211fc05883b7152511fe55e844386260cca1e0c2a3154a0ede18991c2849b0c2457089f316a20f040588b6e824f03b418683090bbe049c44d88f1115e21bc1519125110e11a418980db2385049e07680d7061a177c1268127224a23e218ac9010a6a242a093c5df06120c340768127049a0edc221833505120c54370828b233e11f423488a32402243a23ec8992402238a221c6a30d4e0a2c334919f1006243c23488e2876f449443c424d86120c3406b80ed024e09341db886710ca0c4c19986a11e7a3ed443d43b786120c3406b80ed024e06641db88a3111e0bf418983bd86523b821dbc309061a03b4093801108d20edc43e91b911310ede1518d3911b6221418991c30a6a2ba2126c89d10e223e423481af91b20626082880c824f224c43488b9054621a469c80f588d222aa076c30d01da03d409381af031209341db80111166148472643b79ab222d2126c189035e03d409380ed049a393428f8521077a0f040a383b6878300445c543bd861a177c43b8b9a876f177c0088299174215b42b3849907ee150c25c847f0dbd09360c481af024e03d407680d7049a147c2908b9500222e4a126d0b1173106262ef80ed01ea049c1db824d044219e437e8f9b01ae3d542b8814b028e324c241852f03110936110867f0cd2302412643b781ea03b409382210cda1c7c0d7830d1f8e17347f4852112120c340088902835f03d409380ed061a06bc1db82210cf61a8c199831911910ede110867b0d4619fc32892011fce2f4a135d04d16e506be18681af024e03b4453826b16a106be06b8b5301ea049c15180ed035e0ef40a383b6877b035c18688be876f052c6aa41af81ea03b409382210cf21bf431280d717ad06263128c76824f049c06b8af50312147c2908b3100222cba0c4c0f501ae049c571830d113a03b40d78b2f0a7617347ef87151b1219340c4816504ca0e4e7b5902d209d06be07a80d7024e2b8c592830d01da13ac3e1889d088e17347ef87151b1206bc326867b0d1606240af816504ca061c7d382bd253603f405e857903d2409430d839308f9049e07a80ed024e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47dc2ea8e292026462c03184a491573bec6bd48a98bea0a64186856d22a2484a178cfc70e3e1a0438a868d06320bc491d8ff0912b263c29f8be8912314d45ef488f8bea040c20590e1038121f629c89ae90f314dc603486b935e14e463c47439f1e481a030c0610a3e1d0c4358bdc8137172c38f86810e3a19a425d84bf01364162435c86b00c2147c3a1850b15ed21ae030851f0e862d52030c74300c22ce43a180611736142c63d474380c2146c2908b5717c2142c57c42e785ce3162368c269181909ee08a886a82430f2c13d83ce820717d465340618afe018443988990a16213a030c0610206048443c85a30e861b4423381e9969a14845b9410390f204842df81f9111e07a4081845d05e60c447ed84990e851f262ee856683d3223c7e387131e7a150c94c874280c301840f4812106f617d404782510acd07a603081210a8607a47a0831922a6119c3e4852115dd118e208856c83d3119c8a9887a80c304842df81f900c2040c0f48fc70e3e1a0422e82f306220cca0f4c12122a621ec0fc806123d2164408185bf013a117417983111a2620b40dd80f9088a3fd42b483e7042d018609081f906f216fc2e2808f0a86155c2ac81e91e820c449168891255204bc05b825108c611d42ce8e2b00c2085c292866510f922460908fc70e2a19ec2d183790b8a023c2ca829f242e355415d80f9037608ac23a887d831626120f4c12106f2155c438915310f607a420f859d0a1d0b3e292844483d304848a9887b083e07e41bc85bf011e163c2c982b50566485c04e859d011e0b3c2af84450a4a07a410b455f80a23f32167c59d05720a642af830f19762612090c1210afe0b3c439d00f13ed0b3e090857f113249ac2fa82cf0a863d0418c884f93b214844f0457f83f216fc43941218242224443c81f90b7e3f1c389884f0a8615fa427cfc70e263cf444891890e8515fe081844b0e85048693585f503f215fc090884f0a860b3e45482ce909f3d0418c83111f8e1c7431d85a3109e227c2908894834f17142384121824221f407f882d0622169c79d81a7109d15fe93585f50afe155c454c4090ac915fe93585f5011e0b3c2a185590afe3ec42498193114f104405b457f90fa15fc29087d28aff3cec38a867b18fe2cfc32d81bb0456453a167c1f90b7e3fac08185190afe0b3a439c2ad05ea21ca451ca090a42290a44cca130a42294a449c535146122465bf8521169d223e5c9852116a521fe5bf8535170521f66288521179521ee5e08521186d213e07f921502760a7c427487996ba14845d0487587b62112439c2eb20263fd48f14871a11a48b2435c10d0059219e08583c2909f048c9544845a3aa257a357c0ff0d5e0af241ec1f1038e086241acc31149a43fc47e4425884a38aa413c35101f24a4a170c3211f6a12640a382e090031b3433841438212050a366c6cd0f96209c41a850b100120d62858b54904f2bfc8668b5c902f0c34044849103011f4e29a8be48f972a5439bc535152d1b960958d26860f12443724275860e29e4183827515b10c1e18383130e6e2a6a338c67117b505860b084828f87107c71547b7815e06523b7c3131b4e10021dbc2a3076d1d868b1837484b70c3412d474f8432085406880628e7f0adc16744c5898a00fc3dc46cf8d9e282a306c29906e916c620b85b109ae183234ac53b0d291cf607f8e3e8e1b0cc410f82891ae11c1e8978a948dcf14e45f146e5861a02248c081830722460a2b5c56b0db314f41c246cfa022429a366caf70a6a2bea35cc04b0db1096e044825a8d3f0fdc1eb46398c722ebc34ac535176519c629a8be28c7314ec29b8bd88c633ca479284791d95103654d913512ed0f665df840d17b50f5e7dc84be8563043c1584191811212440c182ab052504ce1eb8132818b04147aa4073822601cc2ca929281370ccc1ec80c504ca0644819853f01351896150912c8c2b0c4c9218f328bd70c3412a4375861a0dd22b9c04f235115c634f8d228ad72f6429c896e8a5f2c1429f894a8a570aa415189cc8a230d942468fa081d31674074843b0a4912e62ed856488ff417412a428f851e28941aa8a18857f496c08382be88fb01940358e208867051c8e743df8b4e18521e1cf3708890f060918ea7031e3af21ccc4110ad50dde7408de2863f2ec45f58359180d0c5e06086cd0fa10c5633885eb11490b9e6228c7084bf1674386424d9e723cfc85d4229831e3aa20f4c0412545079673a8002838317d4244840b01af15b41e780cb01ad06be17a8cf482871654210842323ae01ca081c5890b26146206bc3cf20020f2a061c9bb23a502c61b2906080eb050418b403380ea0c340768033062a02a62ef824c8067035c0768075015200cc59a80ff0ae500e6633853717f900ce01c803301da01d405480ff0a5d00e603a80ed165600cc0548447047202c42bc82a1054a0a9c07f81af058200e406186a6807303fc0d782c10fa61f54199833504ca040c37086e30c9a18e40af81650276050c05e80391b3e40940f4862f04be0e642fd40c38c76194406141af8cfe19a4081c803169102c607f87d3057a470c33f867b0c76194433486a302be059419a8143017a099457e920d097604fc24b805b038101d601980a901ae0c3418484690162040c03a412786ee0cca081c5df0332046c07f8e6505f2040c27f8a6722ea) (ReplayFast.packedGroup 6 0x146c00a8a0a83d303a403081e9151e238c5e041e983d203a406280610b8a230c28d82990d9e02a43e14835820e4532074c1e90a3e148406280e9061a21ac41a8853149921ae186851f0a4230c4429c29903a6213e1ba825d010a05fa41ac5c5002a0c3428f8521018a01845638c790b52172c38a867b214e364c29b80f90376064460340e983d2031403085c501d202a414c87c383a6436c798929e8f4b0d5418f421580c2095a0f4c1e9236207a410a873780c21c3e2e286cd802a1b321efca970a7224ba10ac1e9042a3d4c89d810710a508560308a8f21fe22020f4c0c503d2119410a4257959e14e449d42158a3e148443541e98a3e03140f481f3874a14e449141e9818a147c03081e904fa3d4a0f4caab21fe222a074c51f0a4220d2062c0c5002203a445e41cd839a3cda062c8b901d2031420180ed81da259c29b897281db14e429f8bb281d303a400880c50b3a03a407684870bea148403085c5065218ac14c85670ada150c208809903d2344417e8f4107f22b3444c9005085a0f7a0f4c0c5090e17d403083290532159c04c85c503d1026604c87ef21e600120f4c15b05fa095c0f9821481db03a400880e901da073c0f442e18b3a1f0a0f4c0e901da0c240f442d7807e085a10dc48d2331056e17e803f043903b62e280ed08e50476066910281db148407482990b8a018406280ed083e16f4194862b0b3a0bf443d8d8d116a16a48d785cb04b21c4c01f8683043607848cd82d70552213a074c0c5108a3cd407481d70d6e35ec03085c5002a17d423387370aae0ca4187922d03e903a64228f3503ae17144228015018a11cc030808f0652171417e81991af6137c3878d6d1e6a06ec35b85bd06f648b408e80e9053e1e94170815b1162229486688ba91632a8c29f893e908b1484422487b950a2b342858a6e885b16a493043df9206227c1908f40857f046c00140c5818a00440628f3503ae031479a82bf0376018489090d914fa299c49982f1155d0afe0628d5b057d0b867e3908f220d0afe06282bf0bea171400a8f35037635ec1a8806105c10afe2e280c5002a018479a81bb1af60d4443d83df0e6e150c15f88b1085a436420b8a349163093486c88fe914714e41d2487b8b8a005418783291e6a06ec6bd835109be166c2de837b1c5249e4470822d05c1214e5de853912d11cde806856485c30afc17090d907490b8629c90d91252247c48e891305c2214215fc73714e60e9415f888c8e6f14e4495891110a60afe15182be844717d486940c5818a069a0bdc22302f5031606288b901da18ce0e781e985321fbc12e803f0c650316062887b11321cdc03081e915991cde0308521153607a62d482a11aad031645c8737018a228c86581e8914703147e382990e3a19a445889f7049a150c2b385690bea0fdc25f88a290e719ec8e540c580c2168c4e78aa9018a29ba39bc8b90a421cdc43988e3a1962d32439c7370b8a0a64439824d0a86159c2fa847490e721cc458c10511611cde29080610e6d233e1ba8b64917b018436648b99172211245ac0ad03ee478a422c061116a21144af90cd1299211629c8b9d219a2cea206c845113247240308521081922e629086d8908b22e436c884491731484422c061116a432c42248b5927214e456448b18542463a177c203041e0bba455c0a921b51b8e26f833f2309101e203856c865b4244280431183ae1c42102d16f03b200b20fec4e109c609ea046c30b1949018610285f5062243a403081fd040a121c37183110b8a00542058411011a0a64054905a862307f42e28061002a08142fa83110ada159414e832d10af121c1fa8f68865b17d485186b706591b8e00d836b059e233a188c061040a171400a81fd08160c4445581bb0d6e0cb4233854900c20c441b0851f0dc6435407f8856915713f42c588a7861e07d21b0c3610f23303c29f89b6865b137c19646e3922e14fc500440997be14e44b842cf8d6e166c0478f810b22162c2c282ce83fb17140308015040a17d443b8061040a17d4204909b0aca171400a81fd21f9102603082050b8a00540fe840886c314dc29c895683fb16fc6bd84df03f211841b081fd23091026204837f1eae1e420fecf350bea07f42b68d9909be0dec47089a3038107f626f81fd06f6023c45345a18b421b8a3fec9df063227d23fdcfdd051610d45f646e3963a032c77c442d9fde10b20fec5bf0ab207f428c46af91c6287a337c08b1b323be2102c0610b8a005445588b9062208144588a590cde1fec5f08bd70ffa169404d466f8a3e22f44848c730dc619cc65a86ae862345bc04782f5055a075c7ac84fd059a138413d9234840b018445588b922de023c188866f048a1adc9249217005a1714102466f969614dc5ac43118b8a018400a88ab22de023c23a86b72492485c016866f0b8a11d435b820588e6170409788b50622337c1798205240522d67e3871f0d0223e2337c51f116a27e45ca80ff1f8e19bc38e48bd8a3e31cc9068c1290af215c29f88bc9187230c5dd90ff141923e67ec920291c714dc1d248e19f021c2c27e48d98b4215a2467c08f0a0213f41b58cb891931da429c8ae8917f0d847c048b99156171403084750d6e0d94246919c880f103c20380b691632e9c28f8b5c9157171423985c500c235ec79a805109be166c047837b115611d435b841f0756)) (q (ReplayFast.packedGroup 6 0x43e48f281dd0a12151454641dd89b6123c38986c70e36190438a867b082a1c2492c82a50c32154c7e9850d0a8e079c330869b04e636220a1c0990b8a03ec039813d083a0e9400a87ad02f6026c2e387150cf61bac3b38d0d159214ec54f808505320dd40dd81c5058213dc79b8826813303ec09e841d08ca050a039c13d0b8a01cc04c80b082872b1c29a8ace81f7171409e86cd027a10740bd809b0b8e1c4c07d829702861f0c14b84db02f6142404d909909b605ec2e3848f23ca1e420a1c0730a6a2e6c26d85090a8a2e8207dc13d0b8a00542e2814305fa18cc07d84db03ba04f4247841d02f6026c2e3871f0d021c4c341871b0c8218fc38a867b107a14340f08535108a364c3c881bb06a20e3c02c91630425211625789e0907b14d43fc4143827a10740a1811323ca4a4a3fcc539133503ee31981dd027a10740bd85c50ff2005404d85c70e2620f429a874b01f629323fcc0730a6a21f2319c1dd027a10740bd809b0b8e171431980150e261a0c62684af167501ce0eb80728f871d2c4fc80fb17010a5e0bd809b0b8e1c4c363868323ce2e0c14b8ba283bb04f4186841d02f6026c2e387130b8a1fe404c82fd053200543e188930d8e1a0c095844d03ba106c6a647c38e2a19ec6c981bb0f8611ca41ec53518951fe609e830d083a05ec04d85c70e2a19ec2e2829901320bf41d28d9303761fde12a825d1e62261a3dac3650a0104f609e841d0136171417e8eeb0f6e0e0a3c8c7150cf61c4c20a914681f7436407d8f52889f14dc885413d827a075c20e851709f907f666882e903f90a5e0ee844f089a15d428485e9175507f60fe8f96827b04f4058813d052e188689885818a6a026c0cf847f8a72253214bc13d10ea026c0cf894f0a7a2cea09ec41d0b8a0a6409e80a903a60974122815a827b17142398581053210740bd85c5100204f414b847f0c4214dc2fa817b244e48545388a6514d215dc205911f0aa518862fa89cf13a2272426c853b0aa618844e2447f8a6a222214bc3a5111a489c539413d8b8a160417e841d02f6026c2e387130d060a5c3c8813d037614d423f89e1146212bc4fb413d885a171c14c871d0c761c6c32087b509b614340f0821300b235246c482d502791f0e12e81f5007e0fe23dac9f9033e278a3c8c53511ce22cc257889e852f026c2e387130d060e9414b8f528c43102c88f45818b8a026623981cf05320c2412e85f5090e07d419480050132414a224c2f5107906461868190873317d41cc42918b5a1122084c5810c4101ce148810900e515462eb85508ed3138445f447d80ce11f2302c4210c091cde2ec8292874302a41d0426f84de24b2319c09b0b9a1c4c341853d0e6e258220ec6330b3a13742e282fd0136365c2399005002a10723b3cac90a7a24f23b2d11321b103ee01d86830542335c07d4737927a2674257894e8d9f14e43b44633834e171423984dd0c66171417e809b090e1b3c6cb85f50e1f0c3c65546cf8c661b3c0588f5301fe217a367c4dd0c66448c26e86330b8a0bf404d83a50b9a1c3c38a84031e6a492433d81bb01261b3c6c98e45111a01e454f470f8136300c2e646cfa2f22182319c5c508e613742e282fd01360a642fa856d099e3baa14bc0ff11d222dc25788a08523042485641f783ee0a44109408381060a5a2fec01f010e013c868457f81362b545d5819f168d137626e83090c6513766ad857f060d108e2ca84230842475c166441d8652026c3c78f1088030d641ab8b00860f026c43a80b1060e14f43c28d88860f18ac68742db864210020eec12b2511053e1a8830681f703ec341812b1a760b6c0d0826f029e19742fd84dd083a17f20e6c5df04a901ce0898073252607740e6424d8a8a0932129c25319dd19be03f80b685cf433c173447f881a19b438f85cb0b521694563440d8cb6364c5374409a53e3cc412a43618a6a21ea042c30d010a069217fc47f042d0b3e17f87b482f716940bd42b1811e075c2aa4257809219ba074cb6d06262c3a062c0e903aa071c06240e986161ca4168810f055d031618582b1055e0b2a02fc05f165d02c605889390a6a24f2058c5390a7a2b2204dc06101d21c3c06280b104ae03a407680c50162095c44780b101d2031412b84090b4a0b3c29c87670eca25b404d8954859f1fe43fb8bd501362d62074c0c50162095c04780e9059e0cb60eb82d78aaa13f42c99092859f0314058884504af0184122c3090fde073c14c8f31042b0b5c12e417b8b4e16a455a40e9818a147c030817b01d202c4422848d06ca1444280810d059d07ce29f8537136d03a606280e90a3e0d82074c245018a223a058c1f301d203140588a0d0a36282c10a906106ca1b3c2d0421583e646c4058c1f300c2171436680e9018a085405881f3117908560f980ed081a08542d2832c842b07cc062840883e703a406285c50a42147c10a8a4d002a148428f8a4d0162147c0f942158a3e148406285c50e6e085400a8c790a3e148403085c5002a2b1c2d485cb0e2a19ec43c851f0a420184563829921e20dd20bdc2570f2214dc4c18b6702f62c2239bc0e9042a031439b80b18162168614c80a920c2074c2d0825c8e6f147c2908061158e10b447e4215908a031428f82150b520d84196c0e906ca144407c832c842b147c10a41e9861a213a074c0e90e6e07a2367c5c5141a) (ReplayFast.packedGroup 6 0x140410a8329065a110a10ac0410bbe08541848d5b01a1073e9178f62833f108c222410986ae10041ac85210212067c5af41099542362453d40c5818a0c8418d8ada818b299418c8a7a80830104084859f018a073c11685830b1e3f2c165811308e1073e13d81d7039e2612062c0410212167c039846b0f020ca4162822d1a82102c0028227018a0e9c01f89a2858b0424235827b03ae2004039878108ce0ca41b681351e1909ee02081090b3e0b242c78ca4821309ec40e87ef0212091213dc04104f60054068427b9f9610242c491c684eb14d46334261966e2e641898ac484ab187c130832123fa2b7a10ec51f0a4230c210cc8950a7614f44bc417da58a095209ac13502fa30d20eac6ab23f20c6418d8a6681f7087407d8218838f20143b5417d86aa0d64605413586ae0d645f740d180e6030a049c135033236e2020c093038e010406880d302f9071e92a80930b3e075426484d1038e0b2c2c785e6838f024c0ea859f0992134426781c683ab075404985f3042a1c5c194827506520cb20eac32900e61e0477041c79ffe0ca43db844e8127024c96380b3033212c47708ee90f461f1469287da8127107420482d1038e075c0ea827b012618144c2409385a20754220843f058a024c045840f1eee0f2a162c2d1058a071c0ea827b03ae06642cf83c720720e8c221842508e63f2c2db928c89b702d46d4442580520ca4212832d865a3b821e3c43f08820b440eb84da865b0f1c77542d185a2110421f8501065a010401f80d309b50cb616482d1088214042c7843f0b3e0cb426d91730439136e1e98984889f0c1c2f344438652066413ac2751dc110760e79255008200fc20ac0d104b9102623784750b723f2a1e3c2cf0a3a18aa1e2d04318c50106688806300820b421bbc3771d550c1e2eb80051c520c1a1e1c4791be50eee1e390c904b10abe1578dc8876b0ed43ac8e8a86c332641e5432f80520dca196c56304390abe75983891d6109ee157827a850312341e84231850208c2183c3d31b510ba6014801f02310b5e1009184852f313c63084a3190109ee13d82ca84e714d4565424d816a0cba112c04f077600a408c42158b6e0bec2b042139972485c6bf41cb8e4a44247b687b7082503367cb82e906ca123492090d100920f0c0e5808b015e03348848f8683ef16942d38b8083cf169c8b541c1844a3a720bfc29903f208520a7cd3d1f7e03e40a740b78cd60a6c95380b682f700442d04085810a05fa041c3291b1901ce041807315122b542858a7280e705ec109807302b6020c227415b8bea102c6a081c10446040c84d829d07de02da039c1e70b8a01cc019817b0106026c2e687150cf607dc0ad4213810617141268213089e09cc13bc1d703fa11d2139c307049b079c109c17b0136171417e827283ef06ec0e98535111245f44e7417b8b8a0054183808300e617140fb83608107020c0bd90cb0afd05ee109817b013616a404185c70e2a0a2c4b0824d116e09dc5bb8101086a0d4429e8f59173909de0bd808312c2084c43a81d70a020d9491c424d8426020c0bd87eb065a21d2109c17b013616a404185c70e3e1a0438e86690e2a1a3433d8073074a0a847d382bb01f2084c12682770c2a472c58b4277a396264a126c467049a446430a8b3b16662bec75c920d16150936221894e84270e947d380f912c2472c88c8b77173a3ae491c417b83ce01cc019809b0b52020c2e387150cf617141d28d930376056a041c5a9042605ec04181d70a020d4426e8245049a026c13b85c50a7214dc14b888f08e90a5e5f687fb0202216213bc1d703fa14e429b819f12890936109817b0106075c280835109ba09142d4824d0136171c38a85390516256493b8854849b137412281d703fa14e4923417b8b8a0bf404d821302f601cc126846704e70664775424d82361b3c743417b810601cc2e281d3002205ea109c465010507de0e98011027a05ee01981f6810705ec04184dd0a6a21d429c89af049a26d20ffc7fd1495020e04d85a90b8e1c5433d817b0106472c891417b83ce14d40ff8f390e2a19ec04184290136084c6c08fa702f5084e041809b0b8a0bf42148d951b2e401423a41ff810616a404d85350b8e1c6c389871d0c823cf431d81ff09ba2e6c10988b302022e842a283c51a320b5409d4213839e0a6446741ff813616a42e387150cf6472c4fb41f785321022041c08303ee079c2c041f790ea079e26e824483bb14dc58340838c42026c2d485c70e3e1a0438a867b0106421c29a8a251b263e9c0dd8d810ec24402041c073013616a42e3871f0d021c5433d85c505fa07740f3853503fe020c0bdc19f13c1020e20f859d0066364c7d381bb01f2020c0c5806307f20cd40bd82890b7a07dc8d7825483ff18b421690e483cf0774039809b03ce07fc03985bd083e167404d85c505fa0a646b888b51b2e46ba0ffc5350066171417e85a90b8e1c54346829902f635c40dd821f20ce3ccc4f041e7813601cc29a80330b52171c38e86690b8a056c0dd90671416286490684671485077604d85a90b8e1c5433d81dd00e600cc2e2815b8532056c12e41dd837614d420689f682f70a643fb407380e6069a0a1c535155104f66b582d681f709dc0ff4099a1261552046c59f011901ce09e85c50d9a107409e80fb0b8a01cc04c8143002a136c0bd809b0b8e))) (q (q (ReplayFast.packedGroup 6 0x2f821dec5850b261ac43044345a1de3d448bf4185830a06040739274804f0144013427f84fe347472542e7868a0b9c62843a79b421c842b24399865200121b0c73f06f90d1617383c4865f0ca4002839100110cb688886b2862340d40c2430b80360cba184ce6d1bb604e475242fb87060e0405786da82931ed40a442f59f2e0522174c48709a50b468978472859b018439342cba02a3fd412c42b18b820ac207bc2b501ed0b262dd85f30ac1043608689a6858f15141d242c58b7e35ec0fc86e285873e5469e42b79d4647fc1a883911ae5079600181e5048e39ea158c2b51fc503c60788604853b123c0888573252509ce1ac8a1481cb0ad4072827284f7197c218427789f614c41e8417d836a05f2139c1f92271077e02681de81ef109c07b41c5838a0744433866484c3135c2a94245809a1bc408b41fb8046072c12282571432098412b81cb048a018446681fb160d098612b81cb048a233450c842d1539095e12b8245039614dc368809b0a5a2cea12bc023039609144fb88b301fe10b454280611c9a2b920d7c1af0525094e0fc84e8848b091429d8702848b14ec03980610d7e1c7c340853516d208be9008b0a845b041c16084f51f9107ee07f8e4c83b7139c0fd413d83b604f2112c023253d0876057885681b7056406d41f3856e0d320e5cf350291071e14c82fe810b1d74042414988ca05220d7c047038d05260d781490046026c2a485c70e2a19ec0e58b0f143e494c46a41cb8a921abc29b890d244e2d1a0d7c17b013605242a485c70e261b1c38d864103e6072c0d741f383e614dc29f899d240a26920e5c539228a260a0d7cc0f17f648145fa4149829205ec88b414982f6026c0e58467043a05244d68499035d08760a489ad0a6e14fc24c89a48427106c92c41cb82f6008c04d8bed220e075c0e5853911a1080e1b58363042507ee15981fa83fb008c88341d7820e34d485285c68397447443041c782fa08bc0568236835f25f429c8bfa834f1bb431a407997de01e44ca407f80fe42d20adc345023105262e6871d1f7a26b2090cb0d072e2caa08cc1ab0f3504562da81148093012412940cd81f2033208ac663234d043603c8bfc80df15ec257402780960a4a011c023225e01ba011c023004e0c2c03781490622030a013c10d00de0bd40a4802702b61022086c06f004e04540a4810c822b075c0fe410fa4fa085a086c02301850236364844c809f080c0d78062804f0234013912f011a009c0a4804e81a304d41ec40998fae3202046c2f500dd013e011910c80631be41a284e88047008c0a4807280471374011803103ae01cc17a81fd055a1ca444784088063008c7ac802303ae01cc17a8cd3009e0ab439480310232039442189ea8063008c0eb807305ea334c027810d09fa071c65c402583ca39ca011c4dd00e601841568099130a069c04680310046009405984e910e235fa018d273091a1704156859f021e045408680d1207200c4090835f07a2081c6ce4121889200b2068c10f021a045424692730b820ab4090802b06be03441e982570e2106be80982ea82431704156802d23c207c42ef884705d5043e302822c811b01cc0d3898500c202641228121035e0234087821d00c6081a090cd410912102c090822505d2072a122c099081104862e082ad0b3e3f4411685d91b3a0482116c59f1fa2334c2ec874323ad069e4c281a724d601cc04c9273111d079e63f8c7b03ce3142068c59f022a0434068421d853a067a068c5e50bb20344274802d0b2e10ec8f840d186be0d341408031191500de01b815081330bd4039406f813201bc6ad82448133009c17d806f03ae01cc3c084fd0b2645bc6ad8329046a0264068888f221902660eb809921260ac4036827b0eed034601382fb00e6443401382fb04ee01ba055c2110ad901be01382fb00e61e04055806f043a087c3f7921e80df02ac01382fb00e61e0411680d10fde087c03983330d461a34180806e81a3009c17d80d0845b009c17d8073107502ae01382fb015508765a48ad70d123cca10cc2610e821dfa10ad1cd1711067e90d839881eb43ec63e40ab80e603d2049c3f5096901be1398ad2808334549468564804f009c0558093033e102c020830900de085435c8f771ec508563c783bc833f010401380ab06520c2418581990f1e3b82055c1d709fa164c166409380de085402085df24fa024c1b6918703ae03ea049c0410bbe0854037927d0616009c2ec859f033e11dc37c927f01f60b0c41f80ab0b7211b404940ab80de01042ef8215033e11dc93e86f901f6167c2ec927f058620fc05584670b85067e0eb9249045902ae02080ab061606641de40ab80e61e02037cf59004e010418485e50bbe01bc7e585b90b0e162422282cd235a1e3c084832901550426688820d08c502ae09b837680df01041858309042a01bc20485e50156102c1b040ab90021e3c19480ab1e1a04d410e851f0f4902ae3c783291e3a20043c78135021208641aa87f280df009c0208329061617940cf807300de01b405587810ea60654694427b9a963c1a013c027009e010416382150616177c116822588820892116d16f0fea018c07d402780820c2c1168027058e08542ef87f50d5a03ea116c041058e08542ec85df0b3e0454116846d08ce170c3fa874f00c603ec21c81b0845b0104163830b0332) (ReplayFast.packedGroup 6 0x7a62ee92310f9103b68978015015203b46bd8501037608340f48974841b026c1e287150cf6196c57d8539128507a689786e681db44bc00a80a900f203b41b2912f08e902a68b781d320c222ac054829905264a3c46c408582f60f7c82f858b010a01cc54c410d8be2074c212810c82f705ec57b41d780c21afa0bdc17b03d21c1c5aa8bdd03ae19ec102c6a32401075e0f481d717ba0ebc8e58bb908d2015c2518bce83af2f7416982050e561cc433d868d0d0210347998ff1037618540eb420597ba23045aa81ff86321cf20f4cbdd17b6200403090b103d203fc46041e996aa2f745ed85a3100201842e4871f0d021c5434691ef03760c648598ff10802075e10f82890bd625ba0bdc023141502162f8887703a61094042414fa49e0b8c94788aa82830a2c345814e82430e948418141148a00440904141828205ec030912f149105ee52589f500be05ec4e685b3257d05ee02f852b13ea273452585b30282141418d8126828305045248a4b0b5627d40ff8ca2828317c409082e3053215b41f483a12079022e069808a8243228c48f410988ee066207bc2af02723a5c1c48e8e80bf017c08480f7078e008c4ef810520a20d448308140821304840dd81090283252c29c8b328213017c07b8108824305ec07b83c7113a041c0dd8121166a17c407b83c700be14041a8914d224a47ca090c0f7078e008c04d81d713bd03de0908b3500be2bd401189df01ee29b42d481411662147c2e387150cf643c48b882f48283008c3b289de81ef017c07b840300be004429740f7824211cc02f8b3102422cd403085a50b8e1c5433d81490376008c4ef82c101f2144458282bb0af21f1435b82050d1603dc59981411e922c920cfcf6b02a205720cac3591c5d048602f8469024105ee01189de824317c435b80411ac20b5c79a410d82f6042614c81e881ab249c082899481970bb443440bba26e469a049c3b304ad024626f85b709fa35ec2f886e304023582045c3e71a22140203cc079011602442368460812301e423585f5008101e604580cb0bea035404980791afa042401184d3090e1ec40488537143a2ff405d8bee81231ec41d28c67012230ea084c08b004617d403c85650ada048406a80931afa032c26984870f62046c084810d17690486911917b075504367498e91071a371203cc015041a11c406a80930196067c045802302361ec40848339032a10442cd8078817720340904091901a2d1203cc7b1023639bc263803301220afc03c810d08f2415405d419f81160d14065802301aa067c106c6b708ce3d3a0cfc11b0f6239aa0cac90b11e20e5c46940cb8116072c0e980150212026c10380230196229c08d40cb804600542fa808b0396042404d82070e1e166c2fa85e5090e4b4410580cb1d0d0426049808b01aa17d408484fd0a02138402283e705d20dba065c0231191024e04585f5098215941fa809308ce118485140938bea1304049856481170354209840b0bea022c235911521360fd4273855a811700540cf8f35081617d410680cb032a0da4045420d833e03542fa840b08263cd424483cf07da428a0cfc0d50826102c2fa91eb1b3215b206ac5f5099e15b406a824f0992067c011820b115608341fc8cab002a0c3a0cfc4cf033e17d42b6846b099a3584020419f81aa17d42c28561099e452206ac0d509fa11ac79a8516832b17d421240d5833e035400a8194833f3cd400a819f0329146e4a889bf0632258a065c0cb1ba9146641485ec857f1ec415f4509820203fc4e34185807e061227bd265097d1126904844889cf137c6448f8089bb164427c8444829f10640a7444fa2a630da12dc491061a0224227825a878f13742f884e7131a0f1c6148011207d0f1e273898d053215b426e84e7131a0b8c1f484e7131a137417183a1078e309a26ecc2d00e62c4c26e8b71185630b40308c2f216614a4166c3190599139e29c8c2a89bb008c51143c7985e2dc41e3912f05c6137455343c796e230b41e38b1289bb150c85d87310d02480458944d18046045a23bcf6f08e9118e011811a88b333cc67885e6889f060c10f90c688470a8c2e6909d08461c7a226c023144911260e981ca88870dd422c8d70887716dc92b4425a41221da20ec41d1681108e0dd86810ec101d603a80f9044219e433d86fd0d461c34380407589220224186807503051076642841d0846196c33d842488472e9418c84230e021a34212c6a30875108e0dd821f048626e421182b904b6109221dd201174910965d28319084a295a213c31901124804351867b0d1a088485b925e884b1cf44834423982214dc641441d8046295a1d5c3ef1b060eac7c0802b003e368a207c49d0d6a184a1b9c0230749079621b8372804b079401244098b8a018417e40d981b20fd42694401a476181a1ecd18d00e506ce0d9822087a30c8437242d789be16dc16b422d851619ec1164057969e2f2c57880570a820c648ee8057178a15145e343c78a3614b202bc05720922f0a06fc0df1ae1015e16284df20be2a441e38bcb0b5e2f1c2a1896b15e2015c1908fb2878f008c50283c71792026c1e89049178646348338a9087a32f1c0dd8f3507a10f1e5e383c707a314d45e143c797962d3c2db8023140a137c008918d0a3225ac54881e105423dfc342867b1b2606ec0de8f3517850f162e486bf0b4a)) (q (ReplayFast.packedGroup 6 0x179a026c04d061a03ac002c06b00ca01a48158005197e020c6644005a0560aac044901d2172180c11b84db0009013601185f308da11ac02680ad0f05013602680790e461e32026c105009a1d7c03c8086815b1f7440787bb20461a3c34384af224a1e9a043c1050a7a01343e34083a1923d0a03fc07f0c9e3e443608083020e40ea041cd650f0d01fe03380650fcd011e8118046809b333481140498e6614e43a6404780461e52021c539109100d66488734805b00d4016848f0066060c0448469004e01cc0218178806b009c194844108ce00cc247802d083e0a740238035022603e423480270b3a0bf403987811e1a378c02483891e1e01fc37f83e508b60ee4884918080932d6c5f38a9918da2842023d06500c6031c0c0403588d2009c17e80730f02020a016c02d02163d0a016c0270f5200b40138073091e11a423380330f02010c01a8089198a0c4490c90071ae1010e2348014806b009c194846905fa107c9498371008a0dda016c46900e6107c949860506c605e2013c043005a009c05680470b82107c2ce8035009a082c024815b0baa15441a09210809300d40138469015a00b4021820b010e17540188061083a159c2218048810f010c2ce848f0b82011c013804d0066008c38c83490389013601a802d004e02b402385c1083e1674026815b0baa082c2b685671ea2483a026c0350086123c0168027008e1704019841f0b3a119c9498611243244440ba81c5041601341a680df1b5101368c086b30ab60da201ac02d004e02b402385c1083e167401a8d7f06960462024c0f50a3a2ed2021c02d004e02b402385c1083e16740218d7f0232056c233802305ca03c4222829903d1010e2e08467033200d410783a2806b010c1fc40319b2e083c103402d804e07440fc841f008e167402685c1004e06ac0168031004204bc1778035009204441bd859d0b82011c09782f3091a0ac42338199004e107c105803304be06ac169860301ce03742818239088e425c25883cb0aba021c75383c11d35021e0438de11ba237642ff8dd2810f021c7698ed71db23b547808316810f021c0f6866120e63dcc33a812d1d420304146408784c609c476f4049808e170420f802d006600c40fc812f05e6123422282cb06560f243cf4035891a042c01a4031809a00cc016848d008e167417087c10ac634b2016c41f008e16740268cf90b82009c056803308ce0dc40168445006214948c984d0806302b420f80470b3a0134233802708d20394287836907ee05e4600806120fd00b624785dd004e00b40248108805b00cc013841f008e16740268cf903f217040d58087041634b494b80310059021e02381f90b8200cc16582ea809b009c7bb80470b8211741778076804f009c019817e80631704097860305e5009e026841f004e062c08e4027809a107c01384450bae00c2013c0ad00661be401380f28063013405680470b8200cc20f859d1afe00c49498349010d01361dd80ad008e170420f859d01c635fc0b7804d0362094a026c04d0b82011c17980e31afe05bc01980ad083e167421f85e7033606d40be419b82fe13a20b7c04701c6013401985c10b3a00ac21f85e702de0bcc301817d9fea07320b7c59d01c610fc01985e720ba0a640e640e3809a00cc1d7844105a6111c1ce84a1073600f402a817d00560cdc149816f20560c8c6cf80e30c5e17ec0d081a3073e41741d6417d82fa36847bb906f094a0ec20bec39b07f20b4c22385031eee001416f907b073e129419181a10762098c42d41119afe13941d5404d8066044402685d701e600742fe81ae809b044409785c10066107c2ce804d02fa1342026c04d035d05f624685fc815b02b40e980331a5605f409782030a0105f602380ad1afe138c0be8603115505f60198047015a35fc0e9906106d60ebc1de82fe815b162c82f408789d20464026c01d02f9011e2c9808720d211a405680f9008e0ad4156804d033606ec7a18817034a01840bc41a582f23f7c871419b815a0134088c111023b00cc079c299075e0bfa026c0ad055a0ad415981170afa01340fd8178815b021c23382b30066107c9498f7b088a177407981d1015a4b0c084c11d0ad903ce149803f038d021e04382b3056a042403680f28213119c1598087055a00cc220829302123ae430292170f2e34b2084c03305660a4c056c2990351021e1598033004d011e15980ad08d2119c0198027034a011c084404d8066107c043818b009a0a4a056c58f0066167405688130b1e02b43ae8198815b119c01980ad0336485a056c033033209640ba80ac84b317740cc80330c0a464429380ad833a40d405683a0833718440cd41a9835209621ddc047006606921d7c03f082a018a01ac41f088a119c019808919aa331401a9037206a0eec1e743ab8882118a1d0c62304b10e5e1108fa712550dbe2848885020a21921b4c20b0ad10d1603c8638822b008c09040bb8da602ec23d8114868717c4874433986b246ea187c2a10d863e9a17ec02305f90c0e2a1909485eb3f2407c819103764ad2174c0610b910b5e03085cc85a311a416842bfa24a0ca2157c2990445095e29a817a843f169c2e3871d0cd2337210ec3031f4d07960808522829b0d0c0f2407f861a01fa027c1870299010e021804e816f0c3405b420d87d20872076c07902f5021604280ed02f5) (ReplayFast.packedGroup 6 0x8c3918345019a06f43e98385212a14d42a18afb059a2d62066c023019a1c5416b40cd8cf61c8c29a865b15f5031e239802708e902b603c847281470a141ab82728143105c13d409f97f214dc62f40958046285a043c5c90e2a19ec04382c1019a020a043c5c90e2a19ec32d889b21fe2c42041c09b0b921c5433d865b165201ae29b8b0280cf2f4c5c88023148201ac635814b0b961c5438e871f0c9a19ec31d868100ce23cc6a780ff01fa489c82c813b066643540c6826503760c940498697202e418c0cf406780d6019c00a8c6280cf01ac635852100ce008c520853d135214d42118b4680d72e440358c43225e2afc3b78b2c80d700142238023148220c42358b9118ba11a4612810500d218dc35186e102760cd419984f7097e12ec0c7826507f60a1a034c1052141019e29d8bfe80cb11548d9404d809a09041238d68809b34fc11e8d428093117c09b404781f2096a01ac141056e1b846594005800a14d401a8715008d00d6011868d00910016002803500e601340338069109a075c38a868d01050136002809b009a1bd433985cc809b0014039804d0e96019c03580650ade15d42bb82e90e2a19ec346868b010e3cd40dd84830576008c3c44087806a01a442091fb0f8d01960028073009a1d2c03580690a66150c0328841010e1c540eb4087806a019c034868d19d61f1a032c3d900090136002806b00d2169483a82e910821c5429c85370c9a1de4405920919221d52024c3a520461f3a01ac047006a1c52023c0050087026c2e640358d1a008c04a4005800a008c3be8049008600d43278f911a9e44bc3d04035800a008c3be8065009203fc0338162800b011c002803500461d5a01ac005008e0124021806700ca03fc0ae864f1f22353c897875a800b01340118043000a021c09080350be2194c32886e90d4e499a043c04900ce019407f815d0c9e19447c886a7058201fe1248334809b0134024804300ce019407f853d02ba193c7c88d4f225e01e43d5404d80460124021846b00fe11b43c14049800a0124023c00500ce01ac032804710661d54026881908320582026c043008e00143aa883300ce01ac03284691042106c0b04047808e010c033806b010e208c04f83c7009a192c7cd848508d2206a026cc910099027e21480ac812b1df481187b2810f01340218087013e01e404a409f80ce01ac4158c8f090a2054233881e812b019c0358535104a323c2368810810f010c002806700ca1b5c329867700f2021c29a816308da008c6c0408780ce01a43f4808399d61f3a023c00500ce01ac04187550e8a120436b8677008d020e64880870c950136002806700d601a439c874d008e1a4432b853520ea1d1c3a58f35254206ec83c8734808f001403380690e7233ac39d4043800a1d44648864b0dfa011c3ea4005800a1f5400287ed00461e54021877500ce01a481190790d1a06ec3518761100e14dc4244043808600160268004801f0414636400d820a0f1a002c005001a0be4033806b00ca364472180a11d810016006800500ce01ac03283990652003c04187d90f3a0c6c7628e4902e205cc2f88cab23462612041c00d001e0ca41cc806700d6019404187af06263b14724817102e617c465580dc8107003400783290732019c035806506323b140508e48801f019c03587b30fe21f8c3d090890d26199c24087e0801b402c0348083001a003c0328e3b02e635d404a400d800a019c034809f001a1d8c3af8ceb0d1a0812006c00d0a721f3a006c005001a027c0338069060a1a34351853924021fa204fc7790a722132006c083001e027c05180df001a031a06fc31b06421eca063c7a106321e72006c06500d2003204fc06500d2028c06380df1c6e003404f40df80ca01a40068328818f1f643f8806500d238f47d48e37062600343d740a382d242e4050c1730129020e041800e813f17a43f887d906261eba04ac171192d003e002800f046608d405a90aa801f17c42cc85f92056019c03481771d69003617c8e34800b039400280e300ca01ac0348e39001a39248098cfc801b01ac0718065000a003c72a80e708fa400c70b80df1ca20034051809f0142031c2f484470fe21f644058313025a14dc0d3400f81ca0014071806b00ca3ea4724800f088e01ac032847d2006385c04a837f00523d0a04ac095014601ac03285030a2a09bc719400f800a019403580e308fa3ea472480e52006385c06f8e511912393c68a800f1af60b9a007c06500d601a471c800f0142140c28a8e331ca60b5427981ef1c624064127860f1c821f446df92bb1c59039e03580e300ca0014664830d2345039600280e308fa01ac03280691c7202d40a240e381c601940028069197e0c348d18f7881c743cc80a808301be0014033806b00ca388c7128e1f018e17a423487f10fb220cc40c8313191e1ebc36b86771c3a408c17b8798818f17a40638839092a20ca06fc3f10961037642085351099031e3ef882106321ef2002c005205617c43ae808900ce01ac06387d91066202c40c8c8f0dae14ec33b8841204604f43cc40c7800a40ac2f8875d011202b404386df10061ffc29b882a815b019c03580690fc6208c02f83c71f3e33aa002c5f10009021e03380690dfa021c3f0883319d61efa043c6fd1f36019c03580690902120c66387d8800b05cc1868599000a)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec1a3813f0276186c02e818d02ba054432186470c8a409c0a980e3025a0c942538ec680e301c403c8b8a806f052c02d807b01fe01cc29082d71fc21c5438e864d0cf614f477f863b01fa06ec0df8093027e04ec02e816502be01f40c380370c2d01ee00b802313e628fc0a590590512021451c8095044601c202dc017004621bc478814b0b961c54145805b010601ec46b90d51aaa06ec2bc843106b23cd4476408380e2119c02d801711e2008c4378073058a23b429e885d00e2052c11582990376088c041405b802e016c47288f111de01c404288ed0a7a14ec130885d0606232a042c07900e1016e02d846700e1016e00b88f1004621bc03d90a711ad005e042807108da01ec011811b08d6021c00b8c1b00d218dc09d813f0246016417c8ab1054245341a8838b1ce2055c07b4017804601c4235846d0236021403d8087096e0334029805b00ba0be404786370d461b2409d812b024a04a45408aa5110e34cc6d6912d1a6a105c35e86c50aee0a94329815f02a2190c3248645002e18a41a9833d24ba0f7425480e3063a0cca066c07108da021403d85f3027e18dc892808f80f619ec7d3828b1b5a2a92043ce650f6e055c0438dc31ffa3d82043cc891a2d02168978023010a28bc4378071139604ac2368a2101b6449c6b2408588d601c601180850116023c038886f024228e40338087139635bc93486a3145e0a2c0088469093e2882038c085225e023c042806700e223ac44382a1063631b4372807b08d22392038c06701a2021406a8abb00e22ac42348aa5045a1a8c066407181fe01c206ac06722ea023a068c08f010a022c476917515790336033808f240229aa047c08f010e2a0404288af004627cc13c846916f9023e0438a8100ce22bc01189f301ce041c0cc811b06522b841908e66810f44bc042c085171e008c4f988af21fe039c0398b8d013614dc29c853516c2256c5c58027080605240fb81bb010d0216042808f165214e40548948811f02145948535164d0216011808f010a28fa047c08511e207fc033408580e60b5c229806680f703fc08288d680e309e466e86e10cf60884535405781163102026c2690e063032022c02314a5006600c8070805704fc0348636803300ac03d804d00ae00642f085e30bb616642ce859f041e00fc0c287b1011e08240878084805701ec02680570032178c2cc859d0b3e033c107906500c600fc00e804504ba021406a82310055021600c85e304ba17842cd85db0b32116466c8ce119d2000c2798247136501ee0268057003217842f185db0b3a167c042820f00f60344832803f04ba333c6c38d5108b2091c06640d18b3e102203dc543009a3d0402b8085041e033c031803f0036082403d8131013600646678d871aa2358c0778d0880f7015c00c82d300c201ea066c997020a24a2042c09b019a021424985431fee015c2f085e30b3a167c0c28748819b013402b80190bc2178c2ce859f007e083c0c28093011e33840018cd90412336c1318392811f16742cf811a810b3f5c02680570bc2178c2ed84d301a6083c089841303f501367eb859b0b321674026840b002236541b68d8f013604d202bc59d0b36015c2cc804d011e0db202bc04d1ff6004402b8085071634da047c40b08e902167fd8d2e80e300642ed856680af01342cd85990b3a3f5c205836d193e034404d8ca8809b006495b402b803201346608cb7047632f2010c5151a0600ac1bf4019a572015c2f085e30bb616742cf837b04a20064010808f2556477c08f845880af166c2cf829900ae01c4036808f0f2e35446bb8ccf04824b243b9877b0ee215146dd4057852a09441ca83f3097100d624c8034802303d40088085105d004608680570022022c3e5401181da033418d801102f614d408c8023074a18e403a8afa823314d401183a522ea2312066c08502f6033444841118a6a0dca066c0f5021a03b402b808b05c605ec2a18535152e03345ac410d97ca021412b40f5a25e015a076c057011615aa066c31b0d963462042c08b00af043402b80ed019a01ca02bc0f500ae04441698023023214e40428916823302141d2411180e6043207ac05702f6031c07a4057821a01cc01182d70e2a1c7433486950db214d45ea8be5074a0444462822d177a009c66e8056822301cc01183a505ae1c54145867b0dd6026c0448119177a429c0888cac82332f94039809b004e087c02b4113807e1ab43dc411188560bd2086cafd17a2008c5088b5b021a231c0a392bd17cd043600a8670821313c42779056812310140c98d7d07de05dc6af408b811617c403c809108d246b410584cd1e6a13841d340918be20244020408b8be215b404585f10ada45bc2b3912f1a06085c08687692406053c6bd807908060d440dd83f7021246ec0118121074a14e448a878507ad04360ec85f10ada159c03c918b021a35ec90d410da01a11a437d410983aa039c1eb83c681eb22ac14c81d320ba0892079c0b3096503ae11f8f6681cf450407583c716f6039c24c8b6e81cf03cc14c8b7901ce2dd45bd85ab01d60f1c7d88f850a860fdc2b440338be20a641a1803321ea462a079d04d16e62ddc086913e81d701e413540e796ee44fc29a835a814b0f1c090805f020a0292002c0051d3d039600285f681c7001430040df800a1a6200bc005002d03760029032819b) (ReplayFast.packedGroup 6 0xd7c088871309aa13a404080f7002d04762fa81f103b606e42c5810323560062089c0ed081611940398023008e27dc0778a528223047403f40f588ca011c07e4081821a119408780ed06ce048c03f807306be485c00b81f905ae1c4c233844b022501fe2328047021a01cc16b871f0d0249ac016811101022e7403f89b0810314e42328047021a01cc040926b005a005c16b871f0d021c7433487150d1a0184008802312421db44af89ab135e25342d282a31f0612fc19a81c1092e126c07a4081821a49ac0168111037601cc0fc80ed021e0d7c1b3837b2212020403182170512119403982d70e3e1a0402380fd23923fc443a4123824603b42fa840b0aca0434076858303ea011c23280730b7e1704087835f0022123c2a1812509263ec40f34125881617d40418d410826006435c80b522120f3a091c0730b8249aa07bc0f718a1043e086807301da048c7bd80f9005a11940238061021e393407e4123a4d603b408fc4fb0e4904766a080ec82231194023807305ae1c5433d8023022103b62e28015002e043403982d7008e261401686d101da14dc5ce8453167503b603982d7008e03b45f94119806e01cc0308030822303f432d8924821b043408e8118821b04340888047089d043608891530219047622480a8823301cc08c91530221046608c9143132d046616b81190a72039c2298b1682330b5c073871f0d0248044a34113808e2dfc1788b1e8223008c313809b821e02a4011807305ae1c7c340809a821f008c023810f13c2008c22483a50a72244a087c023008e043c02284492265043e01180470a1627dc22488fe821b011c58a850b01cd026e1d28539122624549008928809b026c02390ed009a47bc0ee8b3a81fb11fc59d40ef8bea03f2023c53b008e14d45b480470e06026c35f871f0d02011c29a822e808f044403982d70e2a19ec3898017021a196c02384ed01ed011e03982d70e2a19ec088810d0d1a03bc023828b0022005c8e2810f00e60b5c38a8111021a19ec929410f81de14d446f802711d10436077807305ae043401380170a6a2c840768b46821b01cc16b87150516004400b91c50a6a2c5a07ec2d70e3e1a047f89165059903de2d3821281eb0ffc06e40ef80e60b5c29e83db0a6a26f4229894e8103020410d40ed8e261b1c14840e985a6031407440e386aa004204ccb9f01c6320459e809901da313c14b85ad064e17ba076cb3d002e3204076884b120103b60778c8101da474a077cb3d002e119c0c48c3481db05e40168c6f002e30d40f280351201038e0118a5081b70fcc04a40d59b9611e46f640d1861a3412066c36d00a20c2c0e7409190fe022c0488b84808f196c11081bb008d024643f8465115a01cc011806113e203fc7268ade8033006404840a7803207ca04ac01906c1023e00c826c810f00644544085803204ca041c019200901f600c927880d700647a64067803205da02bc019194900e600c85e6806f00642cb40338b6a0ea200bc039011600dc5c58017002200dc073835900d62a0457082a9004646dc4f94017806e2e2c0338057004600dc4f980390022005c234846b01ce0ce429e81bb12b61834019405780d600dc5408b7d004627cc150803908da01ac01b8a8117120f44570403780ae00dc01c8023011628e202bc023006e015c03589ca80af006401c801700ae01f42f88f4d006e025203ec05705a600e400b839906860b8c14c844307c5015e01b853d0046247201bc07d0a7a00dc25b80670072020c150831b019a1b942348056810701ac0424037806e020c01c846d011e00e201bc08300d600e4053808b006e021c61040a780d6019c0668aba810f00e4082808308d6427c02b4085806e00e2041c53d00fb019c01c801700fa020c0428087005a033406880a7225e2aea068c06b1579029e0418085002e021c0168067019a00e400885f1225e2a949388194810f01ac0538067010e06ec04f8ab1095629aa04fc2a1063648aa043c0170106029c043848f010a0c3403e806701a22ac46208c6d01f2027a068c0a700ce1274255824b14d5029e0418c3f00d62aec10a82a11b4e34ea04fc53b17e202241888374810f019c0668aa51f822ac2042c08300ce26840428999014e3f04125898b126e0b4401c408580ce00e4234912f010d020e01c8083010a11ac4cc408580ce020c035893706360a8401c8d3b08da1a144c0898a810701f400b848b00ce0ae4042809f0a6a020a04fc1c9010b019c042809e819b033418d803906661a8479e90bb0a860f5c1fb9114819b0c6c1e3867d2395023e0458c58810f24dc007898a810b005c186848b084e2c9a03ec08b007101ae897803980ce00e403980850a72021400b8087011e01f4593920900d501f60478017010e00e416b87150cf6033432d8221037603e40c881cb00f903360478023010e021400b8a392412455a047c5350109021e4a4895b007201842964085807201845c6852d1651020e00b830d1652109c1d2407d8072005c04d8c5f0d7e42c48f7871501f206ec346825b22a901ee121830080e347bc91e40398072005c13a8c612412456202dc3590021005e00b8010806f022c55e401780b6005c01b8b8f00f603fc5958ce500cd00de02d807b01fe052c01b807121aa20b482c85cb085a489c90a81bb04ca1c54389871d054a0a9c049864d0d8e)) (q (ReplayFast.packedGroup 6 0x14e2db804680971584023402f8ba2011a010c4f101dd000e01680cf1cfe3a5c0108209041e39e473b8263034200fc00180bf048e3dd437992b31d32140c64c86dd076a0e4a010c047019e39fc6e380c100a603740108e97002600b417c805908ba115c7468e571d2a0cfc36a836d032e063c8af802f0096157c1d98d031cee000c74c824704ce411206ece97023a011c091802d05f2371c02c80dd1d19048e02385f3019e15b208ec02d041239e41078e770342033c73f82631d2e00fc00180bf048e1bcc74c8f752566140c68a40cf808e00b4067846b08da08446e38e9700a2016427d8e8d067e0faa06ecc89222204dc18440cfa06a39b2010c45d008e395c01682f91cfe371c060805308ae3a540c780cf1cf208040108e771d32099c1f080dd047208ec2e98e7c819f011c74b8dc700b23a3419f802d0ba211ac0098ced03c2085c385830903324a747bb8d5e8173044c46d409b9e8a12fa045c79323d901be073831b138d017e089886c809b17c4023403d8e5e011a016c02d09f63b9c037805f017200f42618513009900f60168ee700de017c05c8199222212b404d402d808e017c03780b900463b9c2358013005a05d488890c51bca3c6402c837f1e2600f48848d5e80df1174023813700de11b4168406f808e0b24237405f9dce011c06791d10be611ac031801f08da024c1c0400d808e2e642f8808b18e244940118c77158a048426c82a1001a004c624805f00de046620d8016801b0f1c02d83c7024200348a64117955a011c0458142804f32241be801f1ec2009c00b4113808e044c0858051225e2aa2089c10b008e039c0899175011630da089c04701161132088c46b008d043e17c80468217042c086c02301f2039c5168aaf0e920edc58d410b8046039c07c8535074a2ab43e68c6c81f344bc02340f7810a00aa07ac2a3054229da06ac05b2299028e051828e801b0034090402789f60df400a802902a9005600a80ad01aa03d402c80271b9903d679184791d910356040807f01a902b6056808100fe37ba056cdf500b23c9a00ac0ad0c62021400a40f1810212f2015c105005503be277905081db47949468f0d010a3c3a06cc167033101e61a1804680a3022c023c05100f2004c02340d781c63df2054c2c30a9d01e6028807908e9026e0b3804d8136005a01ec70b1e6a0db201bc2a10b5e049a009c01308d2014200acecd1e5a11e4795401388d200540098eb9015200f2009c4690026110435b8079002a35ec17e81991dc63bac390807f05fa00b60cc8ee6804f37c423c8df4802711a40169249005a004c75c80270079004e06b810b006e008c0138539009a004a06bc02d0046005408b402d88d2009c016406d80da19ba063c3ef1b51026e04d8f14817f02fc05e8e7e81873a1c06191e51d05030e03f928d1d0902ce02d85b0815b37dc1e18dce80e311b4038409b9e2e11e4761409988e217cc049c47108761582008c38f002102161c4801080bb01740084081871a004203fc387002101661c58010808f022c056402187e60082021c0b301b1004e01b85390a6a011c0218012809b021402680c30e7a016203acf091d7e11e478540738d5a11142374025804a0ed44ab407180f20142037c5b500dd01861fe801080a300dc29a8012808700540544037806e010c05480150087026c049803700fe010c028831900c201d40404061802e010c03f8051063200dc039843300c2119c013809900e1026e29d8012813301fc021809b049501ce00b837300e60624028407580ea0dca009c0130131030e009851a813b004c1a7409b802631d2049c0131829021600988628103004c485407f80262ea2039c013187501c60098ad280c3004c62a40598026258a028c013168901360098950808f004c49340438026321a01bc0130186005401b403d8026443201bc013168a008c00983a5121613fc00b40318a3a0042016c0c3002700b401b8199008e043401881fb004603c4039806105a6123404984290b8a010c8ce850303f23b647688ef3034207ac2398457007a1974330844708ba3bdc30e8f731d5208a41ae80130259010e1a8802d006e066408680430e3618fc0398061002217142398441071e016422e8704806f00b401881fb021a123401b85f50816035c086802d006207ec01180f1020608348844031809a01cc0308023006e00b40868031114d0136039804d006e00b4011824500e2008c026803712fe0acc0d68051029a49ac2e0811880e3013408680711ef649aa038c037130901360dd8037021a01cc030804d010202147c084dd013a01c403f408580e60b5c38a867b00c206ec08685c509f2026c15d829f006235fc2394081809a01cc16b87150cf606ec07c82c100ff00dc0fe404d821a1adc246840306ca467201bc02d006e07ec0e981bb0046013201bc0730b8a0abc063402d81da04342478037005a022413b4037824603b4086810f06be0d9c0398111242e00dc11a85d3046640240db80b51c520bcc6bf8084806f0434076810f00fe119c01b835f016a21c424781f5020612d40924037821a01cc076810f06ce0d7c088921701ea01fc091846505ae1c5433d80470816044c32d8221037603e408e8f3701ee00dc040895f01de26d207bc07f021e01cc03085d9098a081a040c10d00fe03d403982d708ce011c23280ed021e) (ReplayFast.packedGroup 6 0x26a00dc43522520a2c07840158016017c004812101f201446c0874906de0404025853d0b5e214403c80dd07ee150c28c84be8013044407c80090206088c00e801b01160ca411380da8013002c028802706da044407c808b0652366c00e8033002a0bec00440338016014401380f906520db404580051ddd00c634f8078805b23fc00580e70062048402889f7005a03744ff8543081e0244017801709323eb2018c00b01f2270c07389ff02220abc04889ed01ae1af434182db13ad00b61fb80788053002c08640278016028a012c00b1e3a0b74744401f81ee12fa009c0591ce1002e07c800a8023126400b400b801612dc0088005002602fa008c013002200940698063003e3d3a012c0130022007401183a3004d005601180268023004400584b7002646d47e780f3009a03aa008c013003a002c19480110b1a16442ca84370872019400b8421004a095424a8015015a1c12012c009002b00948c2808e8023008c0058329009a0054247848d087e10f40148011001100a60458315018a03fc0308e6c802b00740098023001612dc19484fb073202540578137002a00a4220926f06123bc40408dd68053004c0398008802b004c00e802309f60e6404a8137015e005c00584b704aa125477a8029088a01cc83d801480531104937870501023772008c01b0ad9002e00580710431002e0098011012201c40058c48804f0f9404a401180e2045403891f3001a005c2d6841b024e1aa42f785710e59002e00580dd0a86476c028801300922aca005c0710016014400987f900e214d4005c013156e311c18d86cb1f6a005a003c0e3236d00062a180dd00a203e40588023058e0044013800b0002135c15085ab0a8600a42f482d5005a1c2436484510122004c017800701cd00b601680e7082e02440178006805b004c08c809080530044000802905421a14016802f0026039c15091b68053004400585430052182c398887301ce004c03880911a3603744ae4029802200a2017c01300b6039a014c2a10cf63e9c0148013005b34ec0484029820a039a008c0270a0a000418d8da7244a0ccc35186a50cf61a746c98fa709ea04e40084027804e002c00082a10a8600a4073805b000f0ae406e8007229900a6000803109ae0a842d5801301221434377860b0065002e29e80018a8a00040288b9c8003014418d86890002027c2a2807b167500062a1800100a203744af4001854215342d5831b00520154000800b012e335c35d868703861a9432c9295066100a618d82a10a9615342d58da71efe489428381e30a0a092c0c783330d461a9433d87090d3a0af46c980e10076070c32a80df01ca017419d8010804f0c6c01b4025841200a200ec0c10051006e1088028803336a41cc4007820a2452002c0050332055c3db81110986009a002c005000e133c03c40098036002403f80851bd500266f480591e41001601480070986133c004810f00320e64002802d02d6015a00dcf1b1bce020478e40058052043c00c8399000e0ca400484cf022204dc261805300e2008c0288503007e03bc1048211041e3d841e6801d003608d400b8f43112e00bc3188025012a0f54002808b020a0752002c0751e06391c77e80bd000900be014810f0652008c091827f1a8a02a200cc007022213ea004c029000e133c0388051005e00240cb836d00d602240668736801300a4028810f005e00640048098803300a4029800700e201441b6802305ba1324267810f007200640c18f63016a176403e91088073001c038805106163d0a00cc029000e01c4028810f099e0db46b3802305ba1324261802f0072176400c81028073015c0c1800986820e62003c00700260144004802305ba3354014801300a20db490c802f206a101a004c00708ae00a4888802f0012124400b84cb02da36a40558014801340dc0148007222200bc1bc800902d621c401c40098046002488891090052005c00a803f04221bdc0c14009802644448629109002e03648328014800f00a4003832d2222043c07484b300524444087802300a600f41838094800f00a4237848f222200bc02984b301860024044803f007a019c0038076801300a4087802307a60a041c891090c0a029c81c800881874444644403da03a00fc01e4003800610bc362863d027e030c0428e8e815324c44c4897b12f204a405440c38006020409f40998192019c80040498052043c27580b10052043c01185350a76037403c854307ee0e9454f82af1586103c25f8ab70dc2004c0348116805303e40148049023900f627d8c89005b005400b402980a20264014846f002600f401480bf002600f417d80231b720efc77180c3005a01fc77540c3802600f494640bfa2220e0a04cc0bf0239024e04480d10c1900a604c802902220bec1c1824d01da378a014c02300e200a408d81110186012e3a4836f0636032c08080e68053024c04c812d065e01c406780230052012c2c280831f0236e48df81df01f500a609684cf0986026408884fb0702005c0148f43002904b608882fb013301c40888098825324640828978812701c408880cf01264792074cff90339022e045878b13fd031607480c51545049e24a84a30019049608988dc8247075402d862a808f0afc023411d9f96011a077c283008d03761718046819f17cc02340c18b9e011a05fc5b9008d))) (q (q (ReplayFast.packedGroup 5 0x476c2a180dd0059000600780010026007c00680f9004e476c2a180dd0a7a0082007c0f900120034000801d006a003c5634035803a0124006801d001e002200ec009000231ec00e8ad08017002c0524033809a011a017c00b078d00b60058c328057002c89e402780162aaa010c00b1321007e0058c30802f002c5544013801630e2008c00b1879001e0058c368007002c001801106da002408d80070226041c02d80211d1d001e0018011001a03e40038009020a14ec4418c6d11a9001e005810a8007002c00880090172000c4668007054203e444440038016046c6c080110172004c005811b1b02004405c836d001220d4734857902ae000a009c00b00020024071831f0056001400940118016005c008801f11ea000447e8005001202e46c0811b005639c402c801a803f00040088017003e23f200bc0f90016004405c8009020e00b40138009020e2b045668523002d00b60058001002202e40168ac7003f001400f402d8012041c013c21d002d004600880270332002c0008125001209f408d80211ce1009e008804d02220102008c0050022007e0888413203e047a008c00b02160014004805b002214d4084800b11ee1f3400d40118a6a002c00487cd023639c2006c00d0022002400580e701f20bb429a8a890542189401380908023056400f8005002221d4014c00b0922024a013c00b01ce00bc8a6401f8016039c000800915ce03e41518ba7150e0b3c2d781052396202418781b30cf23d6c341865d05b2405c406804e802b443c1cb4011801a004429a8b68802314ec006cba1009a00045cd80050fca003443a80110912088c0818043053500460058b93001a21d4073800117360024082800500d21b84008811b097e00ac0408e70802300d400b400d96ca2e72000c009002a0a8400080110166002c26b82a1001a14f40148997002e021c05d83c68023000400a801f0016039c29e80f9002230744cb811100f20f1c1fb81d507ad007e00080150012007608282a101a90036005801101cd0006005801500a200040738011186d0006004801505420144082802700023144088800d229a01a4370801e800300240348051000203e400e40278b660a8420b812b1302023200ac00b01f2014400a8acd00122aa40008069003b1cac3158d18802b002c07c81170012016c07c81051c5e1b143368221009229da008c00123b5002607c801100a2011401680090242022c1eb83f70a7a01e4494401180a224940088015001204840288079002e0fdc01a8499004e3eb2008c00b0012048407c8a2d138e01bc2d78011106d005600580090242017c0cc811b002a39c400d805900fe) (ReplayFast.packedGroup 2 0xcc008853d0f0a0414005801b0049004607c805b022200440de810518da3d7c29a8417156d004607c805b020a0054636867f01420272007c0070012016c07c80f5236d001e0008003001e001c29a8010801f00340078013005e00ac018831b0091004e07c802b01ba0abc04185570031003e00680f9002e)) (q (ReplayFast.packedGroup 1 0x3e406e82990052155c2ac80c70732020c05b806d0351002e00080070006002402d800b01ba155c2ac80b7037646ea005c00d001e001c02d800901f2) (ReplayFast.packedGroup 0 0x8c0288009001a001c0058001020a472467280fc8003000c1868001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27389 : (runProg 6 (evenMask 217) (s27389,get4 s27389 0) p27389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h96 h99 h100 h108 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4524 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z998 84),(R Z5352 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2053 u56 56),Z5732,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨Z288,(R Z4954 u100 100),Z288,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5435 u96 96) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5862 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,(R Z7128 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z453 12),Z5045,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5532 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6196 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3824,Z7587,Z3824,Z3824⟩⟩,⟨⟨Z702,Z5262,Z702,Z702⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z5620 u96 96),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4619 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5374 u109 109),Z1025,Z1025⟩,⟨(R u121 Z2117 121),(R Z5762 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z6926,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4975 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),Z5462,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2412,Z6000,Z2412,Z2412⟩,⟨Z3614,(R Z7191 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R Z492 u76 76),Z5202,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1566,(R (R Z5555 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2680,Z6284,Z2680,Z2680⟩,⟨Z3866,(R Z7789 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z814 1),(R Z5285 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R (R Z5642 u96 96) u127 127),Z1894,Z1894⟩,⟨Z3018,Z6592,Z3018,Z3018⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4691 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5396 u109 109) u127 127),Z1082,Z1082⟩,⟨(R u108 Z2177 108),(R Z5790 u109 109),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3443,Z6986,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R Z4996 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5488,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2485 108),Z6058,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3710,(R Z7356 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z599,(R (R Z5222 u93 93) u96 96),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5579 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u54 Z2795 54) u56 56),Z6356,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,Z4080⟩,⟨⟨(R Z885 u20 20),(R Z5313 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u54 Z1940 54),(R (R Z5671 u100 100) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3060 121),(R Z6733 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4933 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1132 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2226 99),(R Z5826 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3503,(R Z7070 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z396 1),Z5019,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1373,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z6126,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,(R (R Z7444 u16 16) u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5243 u96 96) u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1744,(R (R Z5600 u96 96) u109 109),Z1744,Z1744⟩,⟨(R u120 Z2914 120),Z6440,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4200 u93 93)⟩,⟨⟨Z917,(R Z5334 u93 93),Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R Z5701 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),(R Z6792 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4439 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),(R Z5356 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u120 Z2064 120),(R Z5739 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨Z293,Z4960,Z293,Z293⟩,⟨Z1182,(R (R Z5439 u96 96) u117 117),Z1182,Z1182⟩,⟨(R u126 Z2388 126),Z5956,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,(R Z7143 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z472,(R Z5050 u127 127),Z472,Z472⟩,⟨(R u126 Z1544 126),(R Z5537 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2634 u35 35),(R Z6226 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3835,Z7699,Z3835,Z3835⟩⟩,⟨⟨(R u7 Z719 7),(R Z5267 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R (R Z5625 u96 96) u109 109),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z6528 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4631 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5378 u117 117),Z1046,Z1046⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨Z3388,(R (R Z6936 u16 16) u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z317 7),(R Z4980 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5467,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R Z6022 u116 116),Z2425,Z2425⟩,⟨Z3619,(R (R Z7200 u16 16) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z500 12),(R Z5207 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u54 Z2723 54),(R Z6304 u16 16),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3881,(R Z7815 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5291 u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),(R (R Z5648 u96 96) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3022 57),Z6620,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4715 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1089 54),Z5401,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5801 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3449,Z7003,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5001 u100 100) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1336,(R Z5495 u117 117),Z1336,Z1336⟩,⟨(R u108 Z2493 108),Z6080,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3718,Z7372,Z3718,Z3718⟩⟩,⟨⟨Z615,(R (R Z5227 u93 93) u109 109),Z615,Z615⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5586 u93 93) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2839,Z6368,Z2839,Z2839⟩,Z4100⟩,⟨⟨(R u84 Z894 84),Z5318,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1963,(R Z5678 u100 100),Z1963,Z1963⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6762 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4939 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5422 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2271 108),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3519,(R Z7074 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R Z5025 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1388,Z1388⟩,⟨(R Z2556 u117 117),Z6138,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3764,(R (R Z7450 u16 16) u28 28),Z3764,Z3764⟩⟩,⟨⟨Z680,(R Z5248 u100 100),Z680,Z680⟩,⟨Z1757,(R (R Z5604 u96 96) u117 117),Z1757,Z1757⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6450,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4208 u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R Z5339 u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),Z5711,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,Z6851,Z3231,Z3231⟩,(R (R Z4455 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R Z5361 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u120 Z2076 120),Z5745,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩,⟨⟨Z297,(R Z4965 u127 127),Z297,Z297⟩,⟨(R u84 Z1209 84),(R Z5445 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2394 126),(R Z5972 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩,⟨⟨Z484,Z5193,Z484,Z484⟩,⟨Z1553,(R (R Z5543 u93 93) u109 109),Z1553,Z1553⟩,⟨(R u99 Z2655 99),Z6244,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3854,(R (R Z7739 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z725 7),Z5272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R (R (R Z5631 u96 96) u109 109) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4295⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4645 u109 109) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),Z5384,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5774,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z325 71),(R Z4984 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z5473 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6032,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3654,(R Z7270 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5211,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5567 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z6328 u16 16),Z2735,Z2735⟩,Z3886⟩,⟨⟨(R u65 Z851 65),(R Z5299 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5658 u100 100),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4921,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5406,Z1105,Z1105⟩,⟨(R Z2215 u35 35),(R Z5806 u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3456,Z7024,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),(R Z5008 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1340,(R Z5502 u127 127),Z1340,Z1340⟩,⟨(R u108 Z2499 108),(R Z6096 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3735,(R (R Z7409 u16 16) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z625,(R Z5233 u93 93),Z625,Z625⟩,⟨Z1712,(R (R (R Z5590 u96 96) u100 100) u109 109),Z1712,Z1712⟩,⟨(R Z2848 u56 56),(R Z6394 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4115⟩,⟨⟨(R u84 Z902 84),Z5322,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1975 u118 118),(R (R Z5685 u100 100) u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u108 Z3116 108),(R Z6780 u16 16),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4945,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5426 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5842 u127 127),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3545,(R (R Z7080 u16 16) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R Z5523 u93 93) u100 100),Z1392,Z1392⟩,⟨(R u54 Z2573 54),(R Z6162 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3799,(R (R Z7459 u16 16) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z686,(R Z5253 u100 100),Z686,Z686⟩,⟨(R Z1761 u100 100),(R Z5610 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2940 57),Z6472,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4236⟩,⟨⟨(R u84 Z945 84),(R Z5343 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5717 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6869,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4587 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5367,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z5752 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z6917 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),(R Z4969 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5452 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2404,Z5988,Z2404,Z2404⟩,⟨Z3609,Z7166,Z3609,Z3609⟩⟩,⟨⟨(R Z488 u76 76),Z5197,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1557,(R Z5549 u93 93),Z1557,Z1557⟩,⟨(R Z2661 u116 116),Z6260,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,(R (R Z7761 u28 28) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5277 u109 109),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1882,(R (R Z5637 u96 96) u127 127),Z1882,Z1882⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4671 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5391 u109 109),Z1076,Z1076⟩,⟨(R u108 Z2166 108),(R Z5782 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3434,Z6976,Z3434,Z3434⟩⟩,⟨⟨Z334,(R Z4989 u96 96),Z334,Z334⟩,⟨Z1288,(R Z5480 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6048,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3689,(R Z7298 u16 16),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z548 12),Z5216,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),(R Z5572 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6344 u16 16) u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4067 u93 93)⟩,⟨⟨Z859,Z5305,Z859,Z859⟩,⟨Z1928,(R Z5666 u100 100),Z1928,Z1928⟩,⟨(R u121 Z3047 121),Z6708,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R Z1126 u118 118),(R Z5411 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2222 108),(R Z5817 u109 109),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3491,(R Z7053 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z370 71),Z5014,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z6114,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R (R Z7421 u16 16) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z652,(R Z5237 u96 96),Z652,Z652⟩,⟨Z1726,(R (R (R Z5594 u96 96) u100 100) u117 117),Z1726,Z1726⟩,⟨(R u120 Z2858 120),(R Z6412 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4192⟩,⟨⟨(R u84 Z906 84),(R (R Z5328 u93 93) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3199 126),(R Z6787 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R Z5431 u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z5853 u117 117),Z2310,Z2310⟩,⟨Z3563,Z7102,Z3563,Z3563⟩⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R u84 Z1429 84),(R (R Z5527 u93 93) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2596,(R Z6176 u16 16),Z2596,Z2596⟩,⟨Z3817,Z7503,Z3817,Z3817⟩⟩,⟨⟨Z693,Z5258,Z693,Z693⟩,⟨(R u99 Z1805 99),(R Z5615 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2947 57),(R Z6488 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5347 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2031,(R Z5726 u109 109),Z2031,Z2031⟩,⟨Z3318,Z6884,Z3318,Z3318⟩,(R (R Z4499 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4535,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z999 84),(R Z5353 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2055 u56 56),(R Z5734 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨Z289,Z4955,Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5436 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,(R Z7129 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z454 12),(R Z5046 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5534 u93 93) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z6200,Z2613,Z2613⟩,⟨Z3825,Z7597,Z3825,Z3825⟩⟩,⟨⟨Z703,Z5263,Z703,Z703⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R Z5621 u96 96) u117 117),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u121 Z2954 121),Z6516,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4623 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z5375,Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5766 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z6929,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z310 7),(R Z4977 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),(R Z5463 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,Z6008,Z2413,Z2413⟩,⟨Z3615,(R (R Z7192 u16 16) u28 28),Z3615,Z3615⟩⟩,⟨⟨Z493,Z5203,Z493,Z493⟩,⟨Z1569,(R (R Z5558 u93 93) u127 127),Z1569,Z1569⟩,⟨(R (R Z2688 u20 20) u56 56),Z6292,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3868,Z7803,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z817 1),(R Z5286 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R (R Z5643 u96 96) u117 117),Z1895,Z1895⟩,⟨(R u57 Z3019 57),(R Z6596 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4695 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1083 54),Z5397,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2180,(R (R Z5795 u109 109) u127 127),Z2180,Z2180⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z341 7),(R Z4997 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1319,(R Z5490 u117 117),Z1319,Z1319⟩,⟨(R u108 Z2487 108),Z6060,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3713,(R Z7357 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z603,(R (R Z5223 u93 93) u100 100),Z603,Z603⟩,⟨(R u65 Z1694 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6358,Z2825,Z2825⟩,Z4084⟩,⟨⟨(R Z887 u20 20),(R Z5314 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1951,(R Z5674 u100 100),Z1951,Z1951⟩,⟨(R Z3069 u127 127),(R Z6738 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4395 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4935,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2230 99),(R (R Z5827 u109 109) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3505,(R Z7071 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),(R Z5020 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5514 u93 93) u96 96),Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z6128,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,(R (R Z7445 u16 16) u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5245 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R Z5601 u96 96),Z1746,Z1746⟩,⟨(R u120 Z2924 120),(R Z6442 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4203 u96 96)⟩,⟨⟨Z932,(R Z5335 u93 93),Z932,Z932⟩,⟨(R u71 Z2007 71),(R (R Z5703 u100 100) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z6839 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4443 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4551 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1007 84),(R Z5357 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u120 Z2070 120),Z5741,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨Z294,Z4961,Z294,Z294⟩,⟨(R Z1203 u20 20),(R Z5441 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2390 126),Z5960,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩,⟨⟨Z473,(R Z5052 u117 117),Z473,Z473⟩,⟨(R u126 Z1545 126),(R (R Z5538 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2635,Z6232,Z2635,Z2635⟩,⟨Z3837,Z7702,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z720 7),(R Z5269 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R (R Z5626 u96 96) u109 109),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4635 u109 109) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,Z5380,Z1047,Z1047⟩,⟨Z2145,(R Z5770 u117 117),Z2145,Z2145⟩,⟨Z3390,(R Z6937 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),(R Z4981 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),Z5468,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2427,(R Z6024 u116 116),Z2427,Z2427⟩,⟨Z3620,(R Z7248 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z503 12),(R Z5208 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R Z5564 u93 93) u109 109),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u54 Z2725 54),(R Z6308 u16 16),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3882,(R Z7835 u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z845 65),Z5292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),(R (R (R Z5649 u96 96) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3029 57),Z6656,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4716 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1092 54),(R Z5402 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2212 u44 44),Z5802,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),(R Z5004 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1337,Z5497,Z1337,Z1337⟩,⟨Z2495,Z6084,Z2495,Z2495⟩,⟨Z3719,(R Z7375 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z620,(R Z5228 u93 93),Z620,Z620⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5587 u96 96) u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2842,Z6380,Z2842,Z2842⟩,Z4103⟩,⟨⟨Z897,(R Z5319 u109 109),Z897,Z897⟩,⟨(R Z1971 u118 118),(R (R Z5679 u100 100) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6771,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2274 108),(R (R Z5837 u109 109) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3521,(R Z7076 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R Z5029 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5519 u93 93) u96 96),Z1389,Z1389⟩,⟨Z2560,Z6148,Z2560,Z2560⟩,⟨Z3776,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3776,Z3776⟩⟩,⟨⟨Z681,(R Z5249 u100 100),Z681,Z681⟩,⟨Z1758,(R Z5606 u96 96),Z1758,Z1758⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6452,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4212⟩,⟨⟨(R Z941 u20 20),(R (R Z5340 u96 96) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5712,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6854 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4456 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4571,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1017 84),(R (R Z5362 u100 100) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2078 u100 100),(R Z5746 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3357,(R Z6899 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z298,(R (R Z4966 u93 93) u96 96),Z298,Z298⟩,⟨(R u120 Z1212 120),(R (R Z5446 u100 100) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2401,Z5976,Z2401,Z2401⟩,⟨Z3595,(R Z7161 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z485,(R Z5194 u93 93),Z485,Z485⟩,⟨Z1554,(R Z5544 u93 93),Z1554,Z1554⟩,⟨(R u99 Z2656 99),Z6248,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3858,(R Z7743 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z799,(R Z5273 u117 117),Z799,Z799⟩,⟨Z1873,(R Z5632 u96 96),Z1873,Z1873⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4647 u109 109) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5386 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5775 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z326 71),(R Z4985 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6040,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3656,(R Z7285 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5212,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2745 u61 61),(R Z6332 u16 16),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4055⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5659 u100 100) u117 117),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z6680,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5407 u127 127),Z1114,Z1114⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5810 u127 127),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3458,(R Z7025 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z367 71),Z5010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5504 u117 117),Z1341,Z1341⟩,⟨Z2504,Z6100,Z2504,Z2504⟩,⟨Z3737,(R Z7411 u16 16),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5234 u93 93) u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1714,(R (R Z5591 u96 96) u100 100),Z1714,Z1714⟩,⟨(R Z2849 u56 56),Z6400,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4116⟩,⟨⟨(R u84 Z903 84),(R Z5323 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1976 u118 118),(R (R (R Z5686 u100 100) u109 109) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3119 u116 116),(R Z6781 u16 16),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4946,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5846 u127 127),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5035 u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1393,Z1393⟩,⟨Z2576,(R Z6164 u116 116),Z2576,Z2576⟩,⟨Z3800,(R (R Z7466 u16 16) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z687,(R (R Z5254 u100 100) u117 117),Z687,Z687⟩,⟨(R Z1762 u100 100),(R Z5611 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2941 57),Z6476,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u84 Z947 84),(R (R Z5344 u96 96) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5719,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3302 126),(R Z6872 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5369 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5753 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4971 u93 93) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),(R (R Z5453 u100 100) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2405,(R Z5992 u28 28),Z2405,Z2405⟩,⟨Z3610,(R Z7173 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R Z489 u76 76),Z5198,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1560,(R (R Z5550 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2668,Z6264,Z2668,Z2668⟩,⟨Z3862,Z7771,Z3862,Z3862⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5279,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1885,(R Z5638 u96 96),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5392 u109 109),Z1077,Z1077⟩,⟨Z2171,(R Z5784 u117 117),Z2171,Z2171⟩,⟨Z3437,Z6979,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4990 u96 96) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5481 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6052,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3696,(R Z7301 u16 16),Z3696,Z3696⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),Z5217,(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1668 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6348 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4071 u96 96)⟩,⟨⟨Z864,(R Z5308 u117 117),Z864,Z864⟩,⟨Z1931,(R Z5667 u100 100),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6710 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4927,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1127 u118 118),(R Z5413 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5821 u109 109),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z386,Z5015,Z386,Z386⟩,⟨(R Z1365 u28 28),(R (R Z5510 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z6118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R (R Z7424 u16 16) u28 28),Z3756,Z3756⟩⟩,⟨⟨Z657,(R (R Z5239 u96 96) u109 109),Z657,Z657⟩,⟨Z1729,(R (R Z5596 u96 96) u100 100),Z1729,Z1729⟩,⟨(R (R Z2877 u117 117) u127 127),Z6416,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4195⟩,⟨⟨Z908,(R Z5330 u93 93),Z908,Z908⟩,⟨(R u7 Z1987 7),(R Z5696 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),(R Z6788 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4951 u127 127),Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5432 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R Z5856 u127 127),Z2313,Z2313⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z443 12),(R Z5041 u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1435 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6184,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3818,Z7513,Z3818,Z3818⟩⟩,⟨⟨Z699,Z5259,Z699,Z699⟩,⟨(R u99 Z1808 99),(R (R Z5616 u96 96) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6492,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4252 u127 127)⟩,⟨⟨Z958,(R (R Z5348 u96 96) u117 117),Z958,Z958⟩,⟨Z2035,(R (R Z5728 u109 109) u117 117),Z2035,Z2035⟩,⟨Z3319,Z6885,Z3319,Z3319⟩,(R (R Z4509 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4540 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),(R Z5354 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2058,(R Z5737 u127 127),Z2058,Z2058⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨Z290,Z4956,Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5437 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),(R Z5868 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R Z7132 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z456 12),(R Z5047 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5535 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2620,Z6212,Z2620,Z2620⟩,⟨Z3830,Z7634,Z3830,Z3830⟩⟩,⟨⟨Z704,(R Z5264 u117 117),Z704,Z704⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5623 u96 96),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2955 121),Z6524,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4627 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,Z5376,Z1038,Z1038⟩,⟨(R u121 Z2123 121),(R (R Z5767 u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z6931,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4978 u93 93) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),(R Z5465 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2415,Z6012,Z2415,Z2415⟩,⟨Z3616,(R Z7197 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z497 12),(R Z5204 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1579,(R (R Z5559 u93 93) u109 109),Z1579,Z1579⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6296 u16 16),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3875,(R Z7806 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5288 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5645 u96 96),Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1086 54),Z5398,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z3446,(R (R Z6999 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4998 u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,(R Z5493 u127 127),Z1322,Z1322⟩,⟨Z2489,(R Z6064 u28 28),Z2489,Z2489⟩,⟨Z3715,Z7364,Z3715,Z3715⟩⟩,⟨⟨Z606,(R Z5224 u93 93),Z606,Z606⟩,⟨(R u65 Z1695 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,Z6360,Z2836,Z2836⟩,(R Z4091 u109 109)⟩,⟨⟨(R u84 Z891 84),Z5316,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,(R Z5675 u100 100),Z1954,Z1954⟩,⟨Z3071,Z6742,Z3071,Z3071⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4937,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5420 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 Z2233 99),(R (R Z5831 u109 109) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3506,(R (R Z7072 u16 16) u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z415 65),(R Z5021 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5515 u93 93) u96 96),Z1376,Z1376⟩,⟨(R u121 Z2547 121),(R Z6132 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,(R (R Z7447 u16 16) u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5246 u96 96) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1755,(R Z5602 u96 96),Z1755,Z1755⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6444 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4205 u100 100)⟩,⟨⟨Z935,(R (R Z5336 u93 93) u117 117),Z935,Z935⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3209 126),(R Z6843 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4552 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z5358 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2071,(R Z5742 u127 127),Z2071,Z2071⟩,⟨Z3341,Z6895,Z3341,Z3341⟩⟩,⟨⟨Z295,(R Z4962 u117 117),Z295,Z295⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5442 u96 96) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2391 126),Z5964,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z7147,Z3591,Z3591⟩⟩,⟨⟨Z476,(R (R Z5053 u117 117) u127 127),Z476,Z476⟩,⟨(R u126 Z1546 126),(R Z5540 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2637 u35 35),(R Z6236 u16 16),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3840,(R Z7733 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1837,Z1837⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4291⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4636 u109 109) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R Z5381 u127 127),Z1049,Z1049⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5772,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3422,(R Z6940 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z321 71),(R Z4982 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z5469 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6028,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3621,(R Z7252 u28 28),Z3621,Z3621⟩⟩,⟨⟨Z519,(R Z5209 u96 96),Z519,Z519⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u54 Z2726 54),(R Z6316 u16 16),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3883,(R Z7846 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u65 Z847 65),(R Z5294 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5652 u96 96) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z6664,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4719 u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1095 54),Z5403,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5803 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3452,(R Z7007 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z364 71),Z5006,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1338,(R Z5498 u127 127),Z1338,Z1338⟩,⟨(R u108 Z2497 108),Z6092,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3722,(R Z7390 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z621,(R Z5229 u93 93),Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R Z5588 u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2843,Z6384,Z2843,Z2843⟩,(R Z4107 u117 117)⟩,⟨⟨Z899,Z5320,Z899,Z899⟩,⟨(R Z1973 u118 118),(R (R Z5680 u100 100) u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6774,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4942,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5424 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2280 108),(R Z5839 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3522,(R Z7077 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R Z5030 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1390,Z1390⟩,⟨(R u54 Z2567 54),Z6152,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3789,(R (R Z7452 u16 16) u28 28),Z3789,Z3789⟩⟩,⟨⟨Z682,(R Z5251 u100 100),Z682,Z682⟩,⟨(R Z1759 u100 100),(R (R Z5607 u96 96) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6456 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4229⟩,⟨⟨(R Z942 u20 20),(R Z5341 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5713 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6857,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4575 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5363,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2083,(R Z5748 u117 117),Z2083,Z2083⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4967 u93 93) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5448 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2402,Z5980,Z2402,Z2402⟩,⟨Z3596,Z7164,Z3596,Z3596⟩⟩,⟨⟨Z486,(R Z5195 u96 96),Z486,Z486⟩,⟨Z1555,(R Z5545 u93 93),Z1555,Z1555⟩,⟨(R u99 Z2658 99),Z6252,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3859,(R Z7754 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5275,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1876,(R Z5633 u96 96),Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4648 u109 109) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5389 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5777,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z332 71),(R Z4986 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6044 u16 16),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3663,(R Z7295 u16 16),Z3663,Z3663⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5213,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5570 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6340 u16 16),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4059⟩,⟨⟨(R u65 Z854 65),(R Z5302 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z5661 u100 100),Z1925,Z1925⟩,⟨(R u57 Z3034 57),Z6688,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4924 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5408 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2219 108),(R Z5812 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3488,Z7026,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z368 71),(R Z5011 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5505 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2507,Z6108,Z2507,Z2507⟩,⟨Z3739,(R Z7412 u16 16),Z3739,Z3739⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5235 u96 96) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1723,(R (R Z5592 u96 96) u100 100),Z1723,Z1723⟩,⟨(R Z2850 u56 56),Z6404,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5326 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,(R (R Z5689 u100 100) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3195 126),(R (R Z6783 u16 16) u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z247,Z4947,Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5429 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5848 u117 117),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z431 65),Z5036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R (R Z5525 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u54 Z2579 54),Z6168,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3805,(R Z7480 u16 16),Z3805,Z3805⟩⟩,⟨⟨Z689,(R Z5256 u100 100),Z689,Z689⟩,⟨(R Z1764 u100 100),(R Z5612 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4247⟩,⟨⟨(R u84 Z948 84),(R Z5345 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2023 71),(R Z5721 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6875,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4484 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4603,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5371,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2097 57),(R Z5760 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,(R Z6922 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z306 7),(R Z4972 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5458,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2407,Z5996,Z2407,Z2407⟩,⟨Z3611,Z7179,Z3611,Z3611⟩⟩,⟨⟨(R Z490 u76 76),(R Z5200 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1562,(R (R Z5551 u93 93) u109 109),Z1562,Z1562⟩,⟨Z2669,Z6272,Z2669,Z2669⟩,⟨Z3863,(R Z7774 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z5281 u117 117),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1888,(R (R Z5639 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6580,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4680 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5393 u109 109) u117 117),Z1079,Z1079⟩,⟨(R u108 Z2173 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3439,Z6981,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z337 7),(R Z4991 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5482 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6054,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3707,(R Z7304 u16 16),Z3707,Z3707⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R Z5218 u117 117),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1680 u35 35),(R Z5575 u93 93),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6352,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4072 u96 96)⟩,⟨⟨Z882,(R (R Z5309 u117 117) u127 127),Z882,Z882⟩,⟨(R u54 Z1934 54),(R (R Z5668 u100 100) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3058 121),Z6713,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4929 u109 109),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1128 u118 118),(R (R Z5414 u117 117) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5822 u109 109) u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3500,(R Z7068 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z387,Z5016,Z387,Z387⟩,⟨Z1369,(R (R Z5511 u93 93) u96 96),Z1369,Z1369⟩,⟨(R u57 Z2524 57),Z6120,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3757,(R (R Z7434 u16 16) u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5240 u96 96),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1737,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1737,Z1737⟩,⟨(R u120 Z2912 120),Z6428,(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4197 u93 93)⟩,⟨⟨Z910,(R (R Z5332 u93 93) u109 109),Z910,Z910⟩,⟨(R u7 Z1992 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),(R Z6790 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z4952 u93 93),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5433 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3566,Z7113,Z3566,Z3566⟩⟩,⟨⟨Z446,Z5042,Z446,Z446⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5530 u93 93) u100 100),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6188,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3821,Z7531,Z3821,Z3821⟩⟩,⟨⟨Z700,(R Z5260 u109 109),Z700,Z700⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R Z5617 u96 96) u109 109),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u121 Z2950 121),(R Z6496 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4263 u96 96)⟩,⟨⟨Z961,(R Z5350 u96 96),Z961,Z961⟩,⟨Z2041,(R Z5730 u109 109),Z2041,Z2041⟩,⟨Z3321,(R Z6886 u16 16),Z3321,Z3321⟩,(R (R Z4511 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),(R (R Z5355 u100 100) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u120 Z2059 120),Z5738,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3333,(R Z6891 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z292,(R Z4958 u109 109),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5438 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2386 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,(R (R Z7135 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5536 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2626,Z6224,Z2626,Z2626⟩,⟨Z3833,(R Z7658 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R (R Z5624 u96 96) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2956 121),(R Z6526 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4628 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5377,Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z5768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,(R Z6934 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4979 u96 96) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),Z5466,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2418,Z6020,Z2418,Z2418⟩,⟨Z3618,(R Z7199 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R u12 Z499 12),Z5206,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z5560 u93 93) u109 109),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6300 u16 16),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3880,Z7809,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z840 65),(R Z5290 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R (R Z5646 u96 96) u127 127),Z1898,Z1898⟩,⟨(R u57 Z3021 57),Z6608,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4707 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5399 u117 117),Z1088,Z1088⟩,⟨Z2189,(R Z5798 u117 117),Z2189,Z2189⟩,⟨Z3447,Z7001,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z361 71),(R Z5000 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1331,Z5494,Z1331,Z1331⟩,⟨(R u108 Z2491 108),Z6068,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3716,Z7367,Z3716,Z3716⟩⟩,⟨⟨Z609,(R Z5225 u93 93),Z609,Z609⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2838,(R Z6364 u28 28),Z2838,Z2838⟩,Z4099⟩,⟨⟨(R u84 Z892 84),Z5317,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R (R Z5676 u100 100) u117 117),Z1957,Z1957⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6743,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5421 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2269 108),(R (R Z5833 u109 109) u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3517,(R Z7073 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z418 65),Z5023,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5516 u93 93) u96 96),Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z6136,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R (R Z7448 u16 16) u28 28),Z3763,Z3763⟩⟩,⟨⟨Z679,(R Z5247 u100 100),Z679,Z679⟩,⟨Z1756,(R Z5603 u96 96),Z1756,Z1756⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6448,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4207 u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5338 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6848,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4555,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),(R (R Z5359 u100 100) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u120 Z2072 120),(R Z5743 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z6896,Z3351,Z3351⟩⟩,⟨⟨Z296,Z4964,Z296,Z296⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5444 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u126 Z2393 126),Z5968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,(R Z7150 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z483,(R Z5056 u127 127),Z483,Z483⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5541 u93 93) u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u99 Z2651 99),Z6240,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3841,(R Z7736 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1842 u35 35) u44 44),(R (R Z5630 u96 96) u109 109),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u121 Z2960 121),(R Z6538 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4292⟩⟩,⟨⟨⟨Z35,(R Z4644 u109 109),Z35,Z35⟩,⟨(R Z1070 u93 93),(R Z5382 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5773 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3424,Z6950,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4983 u96 96) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),(R Z5472 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6030,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩,⟨⟨Z535,(R Z5210 u100 100),Z535,Z535⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5566 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2729 54),(R Z6318 u16 16),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3885⟩,⟨⟨(R u65 Z849 65),Z5298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5657 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),(R Z6668 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4720 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5404 u117 117),Z1103,Z1103⟩,⟨(R (R Z2214 u35 35) u44 44),Z5805,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z365 71),Z5007,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1339,(R Z5499 u117 117),Z1339,Z1339⟩,⟨(R u108 Z2498 108),(R Z6094 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3733,(R (R Z7401 u16 16) u28 28),Z3733,Z3733⟩⟩,⟨⟨Z623,(R (R Z5231 u93 93) u117 117),Z623,Z623⟩,⟨(R u65 Z1704 65),(R (R Z5589 u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2847 u56 56),Z6392,(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1974 u118 118),(R (R Z5681 u100 100) u109 109),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u108 Z3107 108),(R Z6777 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5425 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5841,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3524,(R Z7079 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R Z5031 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5522 u93 93) u100 100),Z1391,Z1391⟩,⟨(R u54 Z2572 54),Z6160,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3792,(R Z7453 u16 16),Z3792,Z3792⟩⟩,⟨⟨Z683,(R Z5252 u100 100),Z683,Z683⟩,⟨(R Z1760 u100 100),(R (R Z5609 u96 96) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4235⟩,⟨⟨Z943,(R Z5342 u96 96),Z943,Z943⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6860,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4576 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5365 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2086 57),(R (R Z5749 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z303 7),(R Z4968 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1220 84),(R (R Z5450 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2403,Z5984,Z2403,Z2403⟩,⟨Z3608,(R Z7165 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R Z487 u76 76),(R Z5196 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1556,(R (R Z5547 u93 93) u117 117),Z1556,Z1556⟩,⟨(R u99 Z2659 99),(R Z6256 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3860,(R Z7760 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5276 u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1879,(R Z5636 u96 96),Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4655,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5390 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 Z2164 108),(R Z5778 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3433,Z6973,Z3433,Z3433⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4987 u96 96) u117 117),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1282 u93 93),(R Z5477 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3668,(R (R Z7297 u16 16) u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5214 u109 109),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1659,(R (R Z5571 u93 93) u127 127),Z1659,Z1659⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6342 u16 16) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4060⟩,⟨⟨(R u65 Z856 65),(R Z5303 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u54 Z1927 54),(R (R Z5662 u100 100) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3046 121),(R Z6704 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),Z5410,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R (R Z5813 u117 117) u127 127),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3489,Z7048,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z369 71),(R Z5013 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z5508 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6112 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3741,(R Z7415 u16 16),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5236 u96 96),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1724,(R (R Z5593 u96 96) u100 100),Z1724,Z1724⟩,⟨(R u120 Z2857 120),Z6408,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4191⟩,⟨⟨(R u84 Z905 84),(R (R Z5327 u93 93) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),(R Z6784 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z259,(R Z4948 u117 117),Z259,Z259⟩,⟨(R u71 Z1161 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2308,(R (R Z5849 u117 117) u127 127),Z2308,Z2308⟩,⟨Z3550,Z7090,Z3550,Z3550⟩⟩,⟨⟨Z436,(R Z5038 u117 117),Z436,Z436⟩,⟨Z1424,(R (R Z5526 u93 93) u100 100),Z1424,Z1424⟩,⟨(R Z2584 u58 58),Z6172,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3806,(R (R Z7486 u16 16) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z692,(R (R Z5257 u100 100) u127 127),Z692,Z692⟩,⟨(R u99 Z1803 99),(R (R Z5613 u96 96) u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨(R u84 Z950 84),(R Z5346 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,(R Z5724 u127 127),Z2030,Z2030⟩,⟨Z3317,(R Z6881 u116 116),Z3317,Z3317⟩,(R (R Z4497 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4607 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5372 u127 127),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z5761 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3380,Z6923,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z308 7),(R Z4973 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z5460 u117 117),Z1235,Z1235⟩,⟨Z2411,Z5998,Z2411,Z2411⟩,⟨Z3613,Z7185,Z3613,Z3613⟩⟩,⟨⟨Z491,Z5201,Z491,Z491⟩,⟨Z1563,(R Z5553 u93 93),Z1563,Z1563⟩,⟨Z2674,Z6276,Z2674,Z2674⟩,⟨Z3864,Z7782,Z3864,Z3864⟩⟩,⟨⟨Z811,Z5283,Z811,Z811⟩,⟨Z1893,(R Z5641 u96 96),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6584,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1080 54),(R Z5395 u109 109),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z2175 108),(R Z5789 u109 109),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3441,Z6983,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),(R Z4995 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5487 u109 109) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6056,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3708,Z7344,Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z5221 u127 127),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5576 u93 93) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6354,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4076 u100 100)⟩,⟨⟨Z884,(R Z5312 u127 127),Z884,Z884⟩,⟨Z1937,(R Z5670 u100 100),Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z6725,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4931,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,(R Z5417 u127 127),Z1129,Z1129⟩,⟨(R u108 Z2225 108),(R (R Z5824 u109 109) u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3501,(R Z7069 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R Z5017 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5512 u93 93) u96 96),Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z6124,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,(R Z7443 u16 16),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5241 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,(R Z5598 u96 96),Z1743,Z1743⟩,⟨(R u120 Z2913 120),Z6432,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4199 u93 93)⟩,⟨⟨Z915,(R Z5333 u93 93),Z915,Z915⟩,⟨(R u7 Z1993 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R (R Z6791 u16 16) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4953 u96 96),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5434 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5859 u117 117) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,Z7123,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z452 12),(R Z5043 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1461,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1461,Z1461⟩,⟨(R Z2611 u118 118),Z6192,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3823,(R Z7537 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z701,Z5261,Z701,Z701⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5619 u96 96),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u121 Z2951 121),Z6500,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4268 u100 100)⟩,⟨⟨(R Z969 u67 67),(R (R Z5351 u96 96) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2048,(R (R Z5731 u109 109) u127 127),Z2048,Z2048⟩,⟨Z3322,Z6887,Z3322,Z3322⟩,(R Z4523 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27389 ok27389)
