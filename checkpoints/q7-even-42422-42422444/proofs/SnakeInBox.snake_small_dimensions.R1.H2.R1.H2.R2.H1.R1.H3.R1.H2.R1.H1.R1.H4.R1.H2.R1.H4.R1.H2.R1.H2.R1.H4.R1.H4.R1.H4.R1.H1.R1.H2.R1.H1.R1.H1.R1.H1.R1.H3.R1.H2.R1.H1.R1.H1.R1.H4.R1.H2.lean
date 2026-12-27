import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733701544968220) (lf 155653) (lf 155653)) (node (lf 1499305) (lf 9150639002936354357302) (lf 1499305) (lf 1499305)) (node (lf 8781650092566125297862) (lf 1130511268944838682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905574121688)) (node (node (lf 95118293049477) (lf 9150395800859894513704) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 981890278594658368) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 138004280098878) (lf 53332287348821) (lf 53332287348821)) (lf 3260715)) (node (node (lf 117110136348821) (lf 7084369473998944649260) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015575691422) (lf 8634085152666482901082) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401054597152) (lf 7969849198544423469064) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3441003)) (node (node (lf 6375858207) (lf 8855301945472603127860) (lf 6375858207) (lf 6375858207)) (node (lf 50033081294923) (lf 1130491476795719692) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 7231979448788838760480) (lf 16175194319) (lf 16175194319)) (lf 119856096297018))) (node (node (node (lf 1597579) (lf 1008892084880883740) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 981896874993221690) (lf 58827026571307) (lf 58827026571307)) (node (lf 8855446076609906966672) (lf 1130514567882424352) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195139)) (node (node (lf 1302667) (lf 1053934678895444008) (lf 1302667) (lf 1302667)) (node (lf 134152566751396) (lf 8855392030659290234956) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272277) (lf 1103496271203270726) (lf 15101272277) (lf 15101272277)) (lf 3277119)) (node (node (lf 14496825492) (lf 8265006130714777223212) (lf 14496825492) (lf 14496825492)) (node (lf 5033746499) (lf 16107044964) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 5682263784414951669772) (lf 1859779) (lf 1859779)) (lf 3187075)) (node (node (lf 12953329823) (lf 9150593965840568942644) (lf 12953329823) (lf 12953329823)) (node (lf 129206509461699) (lf 1103503963892465676) (lf 129206509461699) (lf 129206509461699)) (node (lf 974965) (lf 7969849217236121141290) (lf 974965) (lf 974965)) (lf 1117009265149542484))) (node (node (node (lf 11074084997) (lf 7896161312436369653788) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 1117012562409111610) (lf 3020251149) (lf 3020251149)) (node (lf 48933972369477) (lf 1103496268921569316) (lf 48933972369477) (lf 48933972369477)) (lf 3293449)) (node (node (lf 663569) (lf 7896161319033439420456) (lf 663569) (lf 663569)) (node (lf 8120606761) (lf 8634040113371674230868) (lf 8120606761) (lf 8120606761)) (node (lf 15101305051) (lf 1103500669920936016) (lf 15101305051) (lf 15101305051)) (lf 3375437)) (node (node (lf 981870491076804746) (lf 1116987273641754668) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6778691653) (lf 1130488177992351752) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365787955398) (lf 6051252709085342334988) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 918826692289069096)) (node (node (lf 15235063971) (lf 1116992771199549494) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 1130512368053829652) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1044943978355015748) (lf 2023651) (lf 2023651)) (lf 1117021359777448042))) (node (node (node (lf 92368641532036) (lf 6641602578033813061672) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449468971) (lf 112163071557696) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 134705745051690) (lf 52232775720983) (lf 52232775720983)) (lf 3293463)) (node (node (lf 945853788618653843) (lf 123156577386536) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4362575917) (lf 136353669906516) (lf 4362575917) (lf 4362575917)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (lf 3277151)) (node (node (lf 121506840682637) (lf 100067638165556) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430036163) (lf 1103496267042521096) (lf 14430036163) (lf 14430036163)) (node (lf 9224435015574619766954) (lf 8191237155624174780436) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 11543085063)) (node (node (lf 95119098552483) (lf 8265096208204882935862) (lf 95119098552483) (lf 95119098552483)) (node (lf 5302214727) (lf 138001863180310) (lf 5302214727) (lf 5302214727)) (lf 2007253) (lf 6641602571436743295004)))) (node (node (node (node (lf 155659) (lf 98966515908636) (lf 155659) (lf 155659)) (node (lf 100067236446370) (lf 136351656640566) (lf 100067236446370) (lf 100067236446370)) (node (lf 62128917192781) (lf 1130522264061280282) (lf 62128917192781) (lf 62128917192781)) (lf 1007675)) (node (node (lf 7527046280383705464964) (lf 7822239234749645635624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 9150593972437638709312) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 1103492972534120516) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 47832447049751) (lf 9150404810258172526636) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592289) (lf 8855491117547673960538) (lf 4362592289) (lf 4362592289)) (node (lf 123709890896033) (lf 7969876220142187741192) (lf 123709890896033) (lf 123709890896033)) (lf 3408241)) (node (node (lf 14966595743) (lf 112162266251316) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 1103486371706159116) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913600174) (lf 8191210140623480274976) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1138746))) (node (node (node (lf 873787397950750852) (lf 1116978477548388380) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 1117004865827602490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 1130525562998865952) (lf 5839167571) (lf 5839167571)) (lf 3285391)) (node (node (lf 1695903) (lf 7527136365566029725736) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1103503967784779846) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 134699302215688) (lf 15235326147) (lf 15235326147)) (node (lf 1603345245797105732) (lf 7010429357724455305228) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3416479)) (node (node (lf 15100813469) (lf 12080414772) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478226456714) (lf 1130534357749841932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1007715) (lf 7969876249829001691198) (lf 1007715) (lf 1007715)) (lf 1117010364661170262))) (node (node (node (lf 13221601413) (lf 9150548916650155622428) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 15033172026) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 1130525563267301412) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162383)) (node (node (lf 10805715081) (lf 8855392010868080934952) (lf 10805715081) (lf 10805715081)) (node (lf 33539064422427) (lf 119860995244116) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 1103512764549021776) (lf 15101305045) (lf 15101305045)) (lf 3539277)) (node (node (lf 18143888236557) (lf 131952938975276) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 7674701295563557027852) (lf 136905372803241) (lf 136905372803241)) (lf 92368305684520)) (node (node (lf 12013887651) (lf 7896071254737473241142) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 1103500665894404116) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1044953873959813188) (lf 2056403) (lf 2056403)) (lf 6346436651858344083484))) (node (node (node (lf 614411) (lf 8264916056523206393896) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8634031095177303195712) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1103489673596534846) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 46732801187861) (lf 8855491090059883266088) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9150566962934502342742) (lf 4094009373) (lf 4094009373)) (node (lf 8265145767599913156766) (lf 936823494652641288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440993)) (node (node (lf 990878240020267148) (lf 1008905279020417076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270597) (lf 1103503963624030216) (lf 5973270597) (lf 5973270597)) (node (lf 15906726061) (lf 855771894291628054) (lf 15906726061) (lf 15906726061)) (lf 864790088797028363)) (node (node (lf 95119098552453) (lf 8265105215404137693238) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731143) (lf 134704133701654) (lf 7449731143) (lf 7449731143)) (lf 7986667575) (lf 7527046286976412385308)))) (node (node (node (node (lf 548899) (lf 7896026204447548293148) (lf 548899) (lf 548899)) (node (lf 335881) (lf 981890277923356730) (lf 335881) (lf 335881)) (node (lf 132505178595533) (lf 1130534358689366042) (lf 132505178595533) (lf 132505178595533)) (lf 208915397509180)) (node (node (lf 253969) (lf 8633895973994342301736) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 12885721152) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1130522266879852612) (lf 8120901717) (lf 8120901717)) (lf 3522869)) (node (node (lf 10256777044239291965446) (lf 981879282807029804) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953567392) (lf 1117015860944076896) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976714698912) (lf 7969885227341442498568) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391859)) (node (node (lf 999903581619609754) (lf 9150539922645040398388) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 7674737335355692335136) (lf 132507192107241) (lf 132507192107241)) (lf 1053947873035026439))) (node (node (node (lf 2483101701) (lf 7896071240443822080028) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 14227767354) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 1130496975964553252) (lf 14698586323) (lf 14698586323)) (lf 3416479)) (node (node (lf 1140957193) (lf 864783494143279144) (lf 1140957193) (lf 1140957193)) (node (lf 4362526773) (lf 1080976068271964236) (lf 4362526773) (lf 4362526773)) (node (lf 12765696388194831515674) (lf 1103512763877933126) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424585)) (node (node (lf 50031738740763) (lf 116559775957036) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 138001460928574) (lf 14161633475) (lf 14161633475)) (node (lf 1908963) (lf 7674512144379207122956) (lf 1908963) (lf 1908963)) (lf 3539325)) (node (node (lf 15101075617) (lf 131953475846196) (lf 15101075617) (lf 15101075617)) (node (lf 1495239061920104516) (lf 1103469879568367636) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 7969930293024530235454) (lf 811059) (lf 811059)) (lf 14630871130))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129753983303820) (lf 1117021358502264890) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237781) (lf 1130507971483648042) (lf 121510599237781) (lf 121510599237781)) (lf 3293455)) (node (node (lf 1204243) (lf 963862685945610280) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 123159530176596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 127557845344344) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 33537051025421) (lf 7527091336166825705524) (lf 33537051025421) (lf 33537051025421)) (node (lf 116561454579844) (lf 1103486371437723656) (lf 116561454579844) (lf 116561454579844)) (node (lf 58830516477995) (lf 8191237151226128269324) (lf 58830516477995) (lf 58830516477995)) (lf 1116985075893731368)) (node (node (lf 55528894275619) (lf 8855301946572114755638) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898132620) (lf 1130534358286712852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 1044953874094030918) (lf 1728691) (lf 1728691)) (lf 7084306414808068325404))) (node (node (node (lf 1663115) (lf 6715425583125804515368) (lf 1663115) (lf 1663115)) (node (lf 4362444841) (lf 8043744292016778559552) (lf 4362444841) (lf 4362444841)) (node (lf 135804250415303) (lf 1103496270666399806) (lf 135804250415303) (lf 135804250415303)) (lf 3178785)) (node (node (lf 99516339626131) (lf 131952670539816) (lf 99516339626131) (lf 99516339626131)) (node (lf 96111964126363120197550110) (lf 9150593984532266614870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 7674566185375712411656) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375461)) (node (node (lf 2214846487) (lf 1116991671687921716) (lf 2214846487) (lf 2214846487)) (node (lf 5973270537) (lf 1103512759717183496) (lf 5973270537) (lf 5973270537)) (node (lf 1080994218401956012) (lf 127557845057558) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 12080021511)) (node (node (lf 810742502202319010) (lf 9150566945342316298294) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14966989007) (lf 16443572246) (lf 14966989007) (lf 14966989007)) (lf 2023639) (lf 8633850931400998748188)))) (node (node (node (node (lf 1335429) (lf 918820090991296540) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 1116998268757737530) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 1130507970812559392) (lf 132505178579089) (lf 132505178579089)) (lf 2007261)) (node (node (lf 1187979) (lf 864783491727310888) (lf 1187979) (lf 1187979)) (node (lf 4094074901) (lf 9150666030031676768320) (lf 4094074901) (lf 4094074901)) (node (lf 14564384981) (lf 127556503167044) (lf 14564384981) (lf 14564384981)) (lf 3277113)) (node (node (lf 14563844233) (lf 1116987273641410604) (lf 14563844233) (lf 14563844233)) (node (lf 1581216) (lf 131956428636256) (lf 1581216) (lf 1581216)) (node (lf 7181475939) (lf 8191291192222633558024) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 10625612834976808796176) (lf 117659824472116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 120410282221763) (lf 1103496267310956556) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990184) (lf 1044949473765752868) (lf 132507124990184) (lf 132507124990184)) (lf 1117004867103031372))) (node (node (node (lf 4630683653) (lf 8633941003393546321948) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 1008926169741606970) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430134467) (lf 1103490771363348516) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 139273) (lf 7822338313941447966760) (lf 139273) (lf 139273)) (node (lf 8120705079) (lf 9150666036628746534988) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029675162) (lf 1130522267282505802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195211)) (node (node (lf 85232590957989897410068490) (lf 117659287601196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6778560579) (lf 1103463281693196296) (lf 6778560579) (lf 6778560579)) (node (lf 1908935) (lf 8781316788803793485836) (lf 1908935) (lf 1908935)) (lf 1116978478823964700)) (node (node (lf 2885984291) (lf 954863182198292534) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301387) (lf 1130496974890811412) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 1044953873557159998) (lf 2007267) (lf 2007267)) (lf 136347495727111))) (node (node (node (lf 1122313) (lf 128653330300956) (lf 1122313) (lf 1122313)) (node (lf 385067) (lf 7822338327135587500096) (lf 385067) (lf 385067)) (node (lf 9002984002601856041108) (lf 1103496269324222506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162391)) (node (node (lf 10403094675) (lf 8634058103580927934504) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 9150639019429028773972) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1103512765488545886) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 88521223397525) (lf 8264961099116549947444) (lf 88521223397525) (lf 88521223397525)) (node (lf 5839118407) (lf 1103490769484300296) (lf 5839118407) (lf 5839118407)) (node (lf 131407411765419) (lf 6051252713483388846100) (lf 131407411765419) (lf 131407411765419)) (lf 94567328596012)) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 137999715434518) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 1044957173836922968) (lf 958565) (lf 958565)) (lf 8264898035527627112476))) (node (node (node (lf 81000833945388945089052676) (lf 7896017203845363302440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908652483279650832) (lf 8855401031261475225664) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1108004270019068102) (lf 972881981371777086) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195173)) (node (node (lf 12147925125) (lf 8633886968994110799916) (lf 12147925125) (lf 12147925125)) (node (lf 106115691372703) (lf 9150639020528540401750) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 8191093033839028895752) (lf 53332689952801) (lf 53332689952801)) (lf 3506533)) (node (node (lf 4228112411) (lf 7896071253637961613364) (lf 4228112411) (lf 4228112411)) (node (lf 5973352457) (lf 134699569823756) (lf 5973352457) (lf 5973352457)) (node (lf 1648379043718479918) (lf 8191210137324945391642) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 12214255627)) (node (node (lf 810742502202318980) (lf 123157516910646) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (lf 8121147481) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 286725) (lf 8633886960198017777692) (lf 286725) (lf 286725)) (node (lf 1433763) (lf 128655075131446) (lf 1433763) (lf 1433763)) (node (lf 1712209) (lf 1130512368456482842) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 9150566950839874437184) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 1130534361105285182) (lf 5973401685) (lf 5973401685)) (lf 3522861)) (node (node (lf 117110136283269) (lf 7896026213243641315372) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 8781505937789120135176) (lf 123710025179345) (lf 123710025179345)) (lf 3162479)) (node (node (lf 86441664369572614550798358) (lf 9150449850652492824628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 58829174317131) (lf 1103472078054785036) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194287) (lf 7305766425083811184672) (lf 16175194287) (lf 16175194287)) (lf 123151745236999))) (node (node (node (lf 1335443) (lf 85768618328092) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 112156897542202) (lf 32438613270563) (lf 32438613270563)) (node (lf 1080987069898670224) (lf 1103496268653133856) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3219847)) (node (node (lf 1433739) (lf 1080956277062320168) (lf 1433739) (lf 1433739)) (node (lf 134152566751380) (lf 9150539935839179931724) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885013) (lf 1130517868967493702) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 14496727176) (lf 864785693166534700) (lf 14496727176) (lf 14496727176)) (node (lf 13356277955) (lf 16643981412) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 5903624713299868942348) (lf 1859747) (lf 1859747)) (lf 3219847)) (node (node (lf 15100813471) (lf 123157382692916) (lf 15100813471) (lf 15100813471)) (node (lf 129207314768067) (lf 1130525561656688652) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007735) (lf 1044953872214982698) (lf 1007735) (lf 1007735)) (lf 14228217940))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 14630469690) (lf 4094009381) (lf 4094009381)) (node (lf 46734814781461) (lf 1130517866685792292) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 9731940489) (lf 8265096200508301541416) (lf 9731940489) (lf 9731940489)) (node (lf 8120705065) (lf 9150548947436481200212) (lf 8120705065) (lf 8120705065)) (node (lf 14832853205) (lf 1130525566220091472) (lf 14832853205) (lf 14832853205)) (lf 3440973)) (node (node (lf 981871590588432522) (lf 11543543852) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6778560517) (lf 1103469878763061256) (lf 6778560517) (lf 6778560517)) (node (lf 16712081641) (lf 7010483400919983849484) (lf 16712081641) (lf 16712081641)) (lf 954855489308098600)) (node (node (lf 1400995) (lf 12214288438) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1130514567077117972) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7969930296323065118788) (lf 2023635) (lf 2023635)) (lf 15704612970))) (node (node (node (lf 106507) (lf 6715389554328785485864) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 138004279935018) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 1220629) (lf 1080956277062664232) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 981902373222563926) (lf 4362575901) (lf 4362575901)) (node (lf 123710025162959) (lf 6051198663690790535176) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 864790088797077556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430101703) (lf 1130517864806744072) (lf 14430101703) (lf 14430101703)) (node (lf 9224444022773874507946) (lf 1044949472692011028) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 11543863340)) (node (node (lf 99517145063587) (lf 954863183272247350) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989323) (lf 134703462531094) (lf 6375989323) (lf 6375989323)) (lf 2007221) (lf 6715389547731715719196)))) (node (node (node (node (lf 548875) (lf 819740897981153308) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 918839882200645690) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 1130525562596212762) (lf 7584096337) (lf 7584096337)) (lf 2056427)) (node (node (lf 7527046286980976582794) (lf 7896026211044618059816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 1103496271069052996) (lf 8120901719) (lf 8120901719)) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 100067101294636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532541) (lf 128657491050586) (lf 532541) (lf 532541)) (node (lf 123709622460577) (lf 8191237149027105013768) (lf 123709622460577) (lf 123709622460577)) (lf 3457393)) (node (node (lf 12819095707) (lf 7896161325630509187124) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 855760903269236748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 8781505950983259668512) (lf 1974385) (lf 1974385)) (lf 954868683447631936))) (node (node (node (lf 1089541) (lf 10469457948) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 13690830906) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 134705744969760) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 1695919) (lf 7822284270745919422504) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 1008918473428697164) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 1130525565549002822) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 32437673631771) (lf 9150503889449974857772) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624729795) (lf 134700107522068) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105700) (lf 7231790286609372577804) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441021)) (node (node (lf 106113677893777) (lf 9150639001836842729524) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634058123378647646346) (lf 134700106694676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007699) (lf 1044942878440718398) (lf 1007699) (lf 1007699)) (lf 14362435670))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 136347495727162) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 134705745002532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211535)) (node (node (lf 14026940553) (lf 9150539916047970631720) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 1008922871475208276) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (lf 3178833)) (node (node (lf 33537319477275) (lf 136350985551916) (lf 33537319477275) (lf 33537319477275)) (node (lf 116561924366530) (lf 1103475376321282056) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880488) (lf 7969849200743446724620) (lf 136355549880488) (lf 136355549880488)) (lf 1053934681110429736)) (node (node (lf 15235113123) (lf 8043645207327418089526) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132676) (lf 134705744871444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 7969930297422576746566) (lf 2056371) (lf 2056371)) (lf 6641584557038233780252))) (node (node (node (lf 1155211) (lf 8633850937998068514856) (lf 1155211) (lf 1155211)) (node (lf 1564847) (lf 8855392024062220468288) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151174) (lf 1130511271360757822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490077)) (node (node (lf 10182836931262867980292) (lf 9150638995239772962856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 119861129461846) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 7010483398720960593928) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473761)) (node (node (lf 990879889489035404) (lf 98962757861428) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294601) (lf 1130525561388253192) (lf 4765294601) (lf 4765294601)) (node (lf 16175177933) (lf 891820483057057814) (lf 16175177933) (lf 16175177933)) (lf 864790093830291508)) (node (node (lf 99517145063557) (lf 963870382527004726) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449862223) (lf 138002668584982) (lf 7449862223) (lf 7449862223)) (lf 2040055) (lf 7822194192156302082076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404801462079504412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 1008911876090232890) (lf 11342749833) (lf 11342749833)) (node (lf 132506252353743) (lf 1103472079396962336) (lf 132506252353743) (lf 132506252353743)) (lf 2056429)) (node (node (lf 253963) (lf 8855256902879259574312) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8855491103254022799424) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1103503967650562116) (lf 8120967257) (lf 8120967257)) (lf 3178809)) (node (node (lf 84023517546408279781031942) (lf 1008900880973905964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581246) (lf 15033204832) (lf 1581246) (lf 1581246)) (node (lf 1013431976446263456) (lf 8191246156226359771144) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3252619)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (node (lf 113813212455107) (lf 1130512367516958732) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192107217) (lf 7674701308757696561188) (lf 132507192107217) (lf 132507192107217)) (lf 1053947875249963072))) (node (node (node (lf 4630585349) (lf 8043645193033766928412) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 117654455763002) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1103486373316771876) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 2214731789) (lf 8855301938875533361192) (lf 2214731789) (lf 2214731789)) (node (lf 3691421737) (lf 1117004865827799116) (lf 3691421737) (lf 3691421737)) (node (lf 122610379350219) (lf 1130534361642156102) (lf 122610379350219) (lf 122610379350219)) (lf 3457353)) (node (node (lf 85231410240267290920763402) (lf 8043744281021662281772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 134704134053968) (lf 15235375299) (lf 15235375299)) (node (lf 16577847529) (lf 7969660049559096819724) (lf 16577847529) (lf 16577847529)) (lf 3383707)) (node (node (lf 123708011454609) (lf 136351522422836) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104460) (lf 1130491477332590612) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 111830139851395718072385586) (lf 8191291221909447508030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1053965467436007520))) (node (node (node (lf 73735) (lf 1116978477548732444) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 15704342586) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 1130511270018580522) (lf 121510330671253) (lf 121510330671253)) (lf 3326223)) (node (node (lf 1543675923) (lf 8855401018067335692328) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 1080980466318475348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 1103512765085892696) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 18143888187405) (lf 7822239241346715402292) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 1130507969201946632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355992209000575549514) (lf 1044953870201716748) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 11274616843)) (node (node (lf 29140078370853) (lf 9150449851752004452406) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854107422429315212) (lf 137999044263958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 1044949476315889738) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7527028272577902870556))) (node (node (node (lf 1155085) (lf 7084360464600666636328) (lf 1155085) (lf 1155085)) (node (lf 7583670313) (lf 8265105220901695832128) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061571270) (lf 1130517868430622782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211553)) (node (node (lf 117110136283283) (lf 136350717116456) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732417495893935505438) (lf 123159664394326) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 4228128799) (lf 12080070708) (lf 4228128799) (lf 4228128799)) (node (lf 5973352517) (lf 1130534357481406472) (lf 5973352517) (lf 5973352517)) (node (lf 1957999) (lf 6051252716781923729434) (lf 1957999) (lf 1957999)) (lf 12080021515)) (node (node (lf 774711505958748292) (lf 119858981978166) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040730831) (lf 16846225430) (lf 16040730831) (lf 16040730831)) (lf 2023607) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597573) (lf 954848888547131420) (lf 1597573) (lf 1597573)) (node (lf 127554691563656) (lf 12885426234) (lf 127554691563656) (lf 127554691563656)) (node (lf 1080987069898670284) (lf 1103489671583268896) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1941725)) (node (node (lf 1302673) (lf 918826688061063208) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 131954281152576) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 1103512763743715396) (lf 136904298930391) (lf 136904298930391)) (lf 3309881)) (node (node (lf 14563942537) (lf 11543199788) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1044949471886704648) (lf 6778806339) (lf 6778806339)) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 9150566944242804670516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206375243971) (lf 1130517865075179532) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124990160) (lf 1044953871812329508) (lf 132507124990160) (lf 132507124990160)) (lf 963886877818667092))) (node (node (node (lf 4630814725) (lf 9150449837458353291292) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 119853479051322) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 5435957257) (lf 918826689671823400) (lf 5435957257) (lf 5435957257)) (node (lf 8120623145) (lf 136353133035596) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956933029609626) (lf 1130525565817438282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244363)) (node (node (lf 711654513434574986) (lf 8634058105779951190060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021443) (lf 1130484879457419272) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859783) (lf 6051225687487578062860) (lf 1859783) (lf 1859783)) (lf 774711504212951080)) (node (node (lf 1351843) (lf 963870381587251254) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 1130507970007253012) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7674737355146901635140) (lf 2007251) (lf 2007251)) (lf 136347495727115))) (node (node (node (lf 9740061023700435124228) (lf 9150666010240467468316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 516143) (lf 7896125303430559924288) (lf 516143) (lf 516143)) (node (lf 9003002017000365523092) (lf 1130517867088445482) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211543)) (node (node (lf 14161191059) (lf 119858042454056) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 128657088397396) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001951) (lf 1130534363252768862) (lf 53332690001951) (lf 53332690001951)) (lf 3359067)) (node (node (lf 88521223397517) (lf 819754094939258932) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027664488512300269574) (lf 1130512367248523272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498250) (lf 7010483405318030360596) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 981879282806915079)) (node (node (lf 55528357404677) (lf 112162400469046) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436465223) (lf 138000118136854) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 1071984269159415896) (lf 958549) (lf 958549)) (lf 756690506016423964))) (node (node (node (lf 81000834017446539126980612) (lf 8264952085320225423400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124825265393434640) (lf 9150548936441364922432) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1108007568621101254) (lf 1130522266477199422) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3309861)) (node (node (lf 14295408773) (lf 9150395803058917769260) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550638) (lf 128657222615126) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 7231979435594699227144) (lf 53332287299617) (lf 53332287299617)) (lf 3539301)) (node (node (lf 6375596059) (lf 8043645206227906461748) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658427460) (lf 137998104707084) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175194347) (lf 7674728324857902694426) (lf 16175194347) (lf 16175194347)) (lf 12214951990)) (node (node (lf 12282306723) (lf 1080963973644058678) (lf 12282306723) (lf 12282306723)) (node (lf 14966972615) (lf 1130496975293464602) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 286727) (lf 8855247889082935050268) (lf 286727) (lf 286727)) (node (lf 1499299) (lf 9150666024534118629430) (lf 1499299) (lf 1499299)) (node (lf 6510223437) (lf 1130514567479771162) (lf 6510223437) (lf 6510223437)) (lf 1007723)) (node (node (lf 6346382602072256233604) (lf 819747495050919976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 1103490773510832196) (lf 66526426882133) (lf 66526426882133)) (lf 3178801)) (node (node (lf 7822230220957683957892) (lf 819749696892747820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532543) (lf 1117012562409193562) (lf 532543) (lf 532543)) (node (lf 123710025179297) (lf 7305793433487435923464) (lf 123710025179297) (lf 123710025179297)) (lf 3285391)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 1130493675819008012) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 7674701306558673305632) (lf 16040943823) (lf 16040943823)) (lf 136348770959418))) (node (node (node (lf 1597587) (lf 1053928081825677340) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1053954470104891450) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898653840) (lf 1130517866417356832) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3252619)) (node (node (lf 1695883) (lf 1116985074618155048) (lf 1695883) (lf 1695883)) (node (lf 1098977826827436180) (lf 116561923440716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 1103500669249847366) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 14496825480) (lf 8633941012189639344172) (lf 14496825480) (lf 14496825480)) (node (lf 13624713411) (lf 136355146301546) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819)) (lf 3375485)) (node (node (lf 10805813393) (lf 1080962874132430900) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 134705744805900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7305793463174249873470) (lf 974947) (lf 974947)) (lf 1008923970718318603))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 123152013983802) (lf 3020201997) (lf 3020201997)) (node (lf 48933972254741) (lf 1103500666968145956) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 10805715085) (lf 954855486690852904) (lf 10805715085) (lf 10805715085)) (node (lf 1405158271735988264) (lf 117661971955796) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14832853197) (lf 134705745363024) (lf 14832853197) (lf 14832853197)) (lf 3457357)) (node (node (lf 1286173) (lf 128654404042796) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145129) (lf 7231844329804901122060) (lf 16175145129) (lf 16175145129)) (lf 963862688562855976)) (node (node (lf 1466531) (lf 7527136373262611120182) (lf 1466531) (lf 1466531)) (node (lf 121510062301325) (lf 1103496267847827476) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 8191291225207982391364) (lf 2023603) (lf 2023603)) (lf 1117024658312331376))) (node (node (node (lf 221195) (lf 7084324435803647606824) (lf 221195) (lf 221195)) (node (lf 1433771) (lf 8265096213702441074752) (lf 1433771) (lf 1433771)) (node (lf 52232641470535) (lf 1130534359763107882) (lf 52232641470535) (lf 52232641470535)) (lf 3195163)) (node (node (lf 46731190509587) (lf 1116985074618499112) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 8634058128869695373398) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162911) (lf 882780298318888968) (lf 123710025162911) (lf 123710025162911)) (lf 3375457)) (node (node (lf 990879889489084564) (lf 918833285130829876) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117661570228418) (lf 1103500665089097736) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175177963) (lf 720660604922314774) (lf 16175177963) (lf 16175177963)) (lf 98965375107124)) (node (node (lf 99517413499043) (lf 9150539923744552026166) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 138001997414422) (lf 7449731147) (lf 7449731147)) (lf 8121147479) (lf 774704901707366428)))) (node (node (node (node (lf 286739) (lf 7084369465202851627036) (lf 286739) (lf 286739)) (node (lf 335909) (lf 954868679756480570) (lf 335909) (lf 335909)) (node (lf 101553901350691461298487312) (lf 134705744920602) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2056411)) (node (node (lf 7527046286980775231620) (lf 8264961092519480180776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170915) (lf 1080969471202197568) (lf 12148170915) (lf 12148170915)) (node (lf 6510288981) (lf 1130517868833275972) (lf 6510288981) (lf 6510288981)) (lf 3375413)) (node (node (lf 10256777031044682629126) (lf 864785690750566444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575905) (lf 131956025983066) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976714764496) (lf 1044942874816839688) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3482023)) (node (node (lf 14966579355) (lf 8265096207105371308084) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211025) (lf 7305793446681575456800) (lf 7584211025) (lf 7584211025)) (lf 963875882702389312))) (node (node (node (lf 872488965) (lf 7527136358968959959068) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1008922871206674490) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 138004279853088) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 927837191354318986) (lf 7896071247040891846696) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819292339) (lf 9150593979034708475980) (lf 12819292339) (lf 12819292339)) (node (lf 12765696389844703002698) (lf 134705745281094) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342663)) (node (node (lf 32437539397651) (lf 8265096202707324796972) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161600707) (lf 137999045009434) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 7305577262904345001996) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473789)) (node (node (lf 123708011454621) (lf 128654940913716) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058124478159274122) (lf 137998641578004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007667) (lf 8781532989073698357310) (lf 1007667) (lf 1007667)) (lf 1053962168901124186))) (node (node (node (lf 13221666949) (lf 119857237147676) (lf 13221666949) (lf 13221666949)) (node (lf 95119165653132) (lf 819258) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308436063486509076) (lf 127554355683364) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244303)) (node (node (lf 14027071633) (lf 116559507521576) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 8634085149367948017748) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1103503968992739416) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 15944730714125) (lf 819754092120686644) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1130496974085505032) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 8191210129628363997196) (lf 1925227) (lf 1925227)) (lf 1116985074618007559)) (node (node (lf 1351717) (lf 8265006136212335362102) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 138004279754772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 8191291226307494019142) (lf 1859795) (lf 1859795)) (lf 6715371533333206204444))) (node (node (node (lf 1269899) (lf 9150359772062875484200) (lf 1269899) (lf 1269899)) (node (lf 1958063) (lf 9150539929242110165056) (lf 1958063) (lf 1958063)) (node (lf 119311441748167) (lf 1130512370872401982) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 12147925139) (lf 128654135607336) (lf 12147925139) (lf 12147925139)) (node (lf 35738356244535) (lf 1008923970986836054) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 7231844327605877866504) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490145)) (node (node (lf 1302559) (lf 1053941275965210676) (lf 1302559) (lf 1302559)) (node (lf 5973352519) (lf 134705744773128) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 936856480001851414) (lf 16175177901) (lf 16175177901)) (lf 1053941278180196404)) (node (node (lf 99517413499013) (lf 9150548930943806783542) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448523) (lf 134704670638102) (lf 14027448523) (lf 14027448523)) (lf 16712130775) (lf 8043555121041219354652)))) (node (node (node (node (lf 1138821) (lf 100066027552796) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 105559827677242) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 1130493677161185312) (lf 132506252353741) (lf 132506252353741)) (lf 2056413)) (node (node (lf 385055) (lf 9150404808059149271080) (lf 385055) (lf 385055)) (node (lf 819754100241744018) (lf 9150639008433912496192) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509781) (lf 1130525565414785092) (lf 123709622509781) (lf 123709622509781)) (lf 3211577)) (node (node (lf 10805747849) (lf 94564711350316) (lf 10805747849) (lf 10805747849)) (node (lf 12953567392) (lf 128657893703776) (lf 12953567392) (lf 12953567392)) (node (lf 1013430876934635680) (lf 1044943974328483848) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375481)) (node (node (lf 53328528793629) (lf 8265105214304626065460) (lf 53328528793629) (lf 53328528793629)) (node (lf 120410416455883) (lf 1103492968776024076) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074449) (lf 7969849213937586257956) (lf 132507192074449) (lf 132507192074449)) (lf 1116998270033264704))) (node (node (node (lf 1409392645) (lf 8265006121918684200988) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1117010363385823290) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1130507971080994852) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 139277) (lf 9150449844055423057960) (lf 139277) (lf 139277)) (node (lf 8120623157) (lf 9150639015030982262860) (lf 8120623157) (lf 8120623157)) (node (lf 122610245001371) (lf 1103496271471706186) (lf 122610245001371) (lf 122610245001371)) (lf 3490121)) (node (node (lf 85232590831888008332066826) (lf 8634040091381441675308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1103458883646619656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040927431) (lf 8191020978444014092300) (lf 16040927431) (lf 16040927431)) (lf 774704907143184412)) (node (node (lf 8265006124671624773776) (lf 864791188308705334) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1495239061920055308) (lf 738671711003901972) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023669) (lf 1044949475510583358) (lf 2023669) (lf 2023669)) (lf 1117015862219309152))) (node (node (node (lf 188423) (lf 10469802012) (lf 188423) (lf 188423)) (node (lf 129753983254668) (lf 16107044922) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002018649834406084) (lf 1130512369530224682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157)) (node (node (lf 1812111379) (lf 9150548923247225389096) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 1117009263874310228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8265136760400524181660) (lf 134705745477726) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490133)) (node (node (lf 33537319477261) (lf 7896026217641687826484) (lf 33537319477261) (lf 33537319477261)) (node (lf 116561924366468) (lf 1103489669972656136) (lf 116561924366468) (lf 116561924366468)) (node (lf 13355992209000575549482) (lf 6051225691885624573972) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 11275427880)) (node (node (lf 55528357437477) (lf 105565330604086) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898083468) (lf 137999446966294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 1044953874765119568) (lf 2007157) (lf 2007157)) (lf 7822176177757792567324))) (node (node (node (lf 42334217805837) (lf 7527082322370501181480) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834157) (lf 963875880085143616) (lf 7583834157) (lf 7583834157)) (node (lf 999917878962176198) (lf 972881980969123902) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244321)) (node (node (lf 12147990677) (lf 7822230229749414133804) (lf 12147990677) (lf 12147990677)) (node (lf 11732417495893667069982) (lf 1117010363385938006) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018385) (lf 7305649318299359805448) (lf 53332690018385) (lf 53332690018385)) (lf 3424613)) (node (node (lf 6375612447) (lf 7527136372163099492404) (lf 6375612447) (lf 6375612447)) (node (lf 5436383241) (lf 1103463281961631756) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929871) (lf 7010483408616565243930) (lf 62129856929871) (lf 62129856929871)) (lf 12080734260)) (node (node (lf 810740302977712260) (lf 1008906378800791606) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893198023) (lf 138004682096662) (lf 13893198023) (lf 13893198023)) (lf 16577650871) (lf 6715425576528734748700)))) (node (node (node (node (lf 1204363) (lf 963856087936090140) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 954875276826345530) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 1103490771094913056) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 137455329968348)) (node (node (lf 1433745) (lf 1008898681950650408) (lf 1433745) (lf 1433745)) (node (lf 93091568025196665124454420) (lf 136352327729216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 1130534361507938372) (lf 15101272279) (lf 15101272279)) (lf 3359035)) (node (node (lf 10738630792) (lf 7822284272944942678060) (lf 10738630792) (lf 10738630792)) (node (lf 4765294659) (lf 1117021358502264932) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1044953869933281288) (lf 6778806307) (lf 6778806307)) (lf 3473785)) (node (node (lf 10625756967207516225552) (lf 119858847760436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129207314784459) (lf 1103500665357533196) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507124957392) (lf 1044957170347261988) (lf 132507124957392) (lf 132507124957392)) (lf 1008922874092453972))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1053962166686400570) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1103492970386636836) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 270353) (lf 9150503887250951602216) (lf 270353) (lf 270353)) (node (lf 4362510377) (lf 8043744303011894837332) (lf 4362510377) (lf 4362510377)) (node (lf 9224362949183415074970) (lf 138004280197194) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260747)) (node (node (lf 8043492070650799079562) (lf 9150593961442522431532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5704884293) (lf 134699301388296) (lf 5704884293) (lf 5704884293)) (node (lf 1958087) (lf 7010456379322219577356) (lf 1958087) (lf 1958087)) (lf 810740301231980584)) (node (node (lf 11476967587) (lf 1008906378532044854) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1103489670777962516) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 7969885260326791331908) (lf 2007219) (lf 2007219)) (lf 136348770959460))) (node (node (node (lf 11342520453) (lf 131951865233436) (lf 11342520453) (lf 11342520453)) (node (lf 909359) (lf 918839883811356736) (lf 909359) (lf 909359)) (node (lf 9003002018649834291348) (lf 1130522265135022122) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227927)) (node (node (lf 12013756563) (lf 8634085125178692206632) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 9150666041026793046100) (lf 4094124061) (lf 4094124061)) (node (lf 105784551419033653416149022) (lf 134706148212846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391835)) (node (node (lf 86322065875085) (lf 8855256909476329340980) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151171) (lf 1103492968507588616) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023324234498218) (lf 8191210134026410508308) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 981879286095626284)) (node (node (lf 55528894275589) (lf 7896161326730020814902) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 138001460477974) (lf 6376005711) (lf 6376005711)) (lf 958517) (lf 9150341751067296202780))) (node (node (node (lf 112710479126669) (lf 810740298614734888) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161132335120) (lf 117660629778496) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1108007568553951430) (lf 1130525565012131902) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162411)) (node (node (lf 14295670933) (lf 98967589650476) (lf 14295670933) (lf 14295670933)) (node (lf 105565935550622) (lf 131955757547606) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457315920) (lf 7305766411889671651336) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359083)) (node (node (lf 4228112407) (lf 8265006135112823734324) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061658411016) (lf 1130488178260787212) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507192090831) (lf 1044949473094664218) (lf 132507192090831) (lf 132507192090831)) (lf 105557411708935)) (node (node (lf 12282355881) (lf 1116992771199893558) (lf 12282355881) (lf 12282355881)) (node (lf 16040714439) (lf 1130507970409906202) (lf 16040714439) (lf 16040714439)) (lf 136905708437736) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 548871) (lf 9150395794262824747036) (lf 548871) (lf 548871)) (node (lf 1499311) (lf 131953610063926) (lf 1499311) (lf 1499311)) (node (lf 7583965261) (lf 1130517866014703642) (lf 7583965261) (lf 7583965261)) (lf 1007707)) (node (node (lf 7526974222789667537028) (lf 7084369471799921393704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 1008911876358930496) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 1130512371275055172) (lf 6510288983) (lf 6510288983)) (lf 3211569)) (node (node (lf 47832446984211) (lf 8633895976193365557292) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592289) (lf 14630551642) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 7674728314962298044424) (lf 123710025113761) (lf 123710025113761)) (lf 3309935)) (node (node (lf 12819112095) (lf 9150503893848021368884) (lf 12819112095) (lf 12819112095)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 7969849211738563002400) (lf 16040943791) (lf 16040943791)) (lf 475147))) (node (node (node (lf 1597603) (lf 1080949679992553500) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 1080976068271767610) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1103500666699710496) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 1433759) (lf 11274764328) (lf 1433759) (lf 1433759)) (node (lf 134152566636692) (lf 117661435084876) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454570708) (lf 1130522267014070342) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 118757994430600) (lf 9150449846254446313516) (lf 118757994430600) (lf 118757994430600)) (node (lf 14161584323) (lf 136355548954736) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787)) (lf 3391869)) (node (node (lf 12953329821) (lf 1116991671688265780) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 138004279689228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 7674728344649111994430) (lf 974931) (lf 974931)) (lf 1008923973604081750))) (node (node (node (lf 11074117765) (lf 8265105201110486532124) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 1117015860944044090) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308436063486623812) (lf 1103503965503078436) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244301)) (node (node (lf 14026940557) (lf 8634031081983163662376) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058732671016) (lf 9150566961834990714964) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14832853149) (lf 138004280246352) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 18143888236565) (lf 9150666019036560490540) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1103472077786349576) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016041) (lf 7231862344203410636812) (lf 16712016041) (lf 16712016041)) (lf 981877087072370728)) (node (node (lf 1859747) (lf 7822284278442500816950) (lf 1859747) (lf 1859747)) (node (lf 121509793800333) (lf 1130517865612050452) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 1044949475913236548) (lf 2056419) (lf 2056419)) (lf 16644137080))) (node (node (node (lf 352267) (lf 7895981175048344272936) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 954868680830386240) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 882809988421550142) (lf 65427317907527) (lf 65427317907527)) (lf 3244315)) (node (node (lf 46732801122323) (lf 11275108392) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074909) (lf 8855419057754612645974) (lf 4094074909) (lf 4094074909)) (node (lf 1008928926708973774) (lf 891787497707847688) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408225)) (node (node (lf 990879889489084556) (lf 954862082686664756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436399685) (lf 1130522262853320712) (lf 5436399685) (lf 5436399685)) (node (lf 15906726093) (lf 855768595756695574) (lf 15906726093) (lf 15906726093)) (lf 864790088797028359)) (node (node (lf 99517413531813) (lf 116560447045686) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 138002265882646) (lf 6375989319) (lf 6375989319)) (lf 8121147447) (lf 7084324429206577840156)))) (node (node (node (node (lf 548883) (lf 7822239228152575868956) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 963875879145439290) (lf 2751766537) (lf 2751766537)) (node (lf 123709085573325) (lf 138004279803930) (lf 123709085573325) (lf 123709085573325)) (lf 1007677)) (node (node (lf 139271) (lf 819747497869492264) (lf 139271) (lf 139271)) (node (lf 12148170899) (lf 1116998268758032448) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1103500669115629636) (lf 66526963769429) (lf 66526963769429)) (lf 3424565)) (node (node (lf 10256777044238822162438) (lf 954857684640153644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532513) (lf 136354072559706) (lf 532513) (lf 532513)) (node (lf 1013431976714764448) (lf 7674737322161552801800) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359091)) (node (node (lf 14966841503) (lf 954862083760619572) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 1103489670241091596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713616) (lf 7674728328156437577760) (lf 202317723713616) (lf 202317723713616)) (lf 105562445217856))) (node (node (node (lf 1409359877) (lf 7822284264148849655836) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1117009263874179130) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1130534359092019232) (lf 14430150867) (lf 14430150867)) (lf 3350935)) (node (node (lf 1187857) (lf 8265006128515753967656) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 123158993305676) (lf 135252682399922) (lf 135252682399922)) (node (lf 12765696389844703002650) (lf 138004280164422) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3408201)) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 134701181263908) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245796859940) (lf 7453151215494289850380) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506557)) (node (node (lf 12953329809) (lf 9150666023434607001652) (lf 12953329809) (lf 12953329809)) (node (lf 1679437) (lf 1130488178797658132) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 7674737351848366751806) (lf 811091) (lf 811091)) (lf 1117012563684425818))) (node (node (node (lf 13221798021) (lf 9150593952646429409308) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303844) (lf 1080992560946430010) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510599237829) (lf 1130534359360454692) (lf 121510599237829) (lf 121510599237829)) (lf 3260687)) (node (node (lf 936836693155217544) (lf 8265105207707556298792) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 94905178124558541550665770) (lf 9150593983432754987092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 134705745428568) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 33537051025429) (lf 7084369478396991160372) (lf 33537051025429) (lf 33537051025429)) (node (lf 112163408068740) (lf 855758703843328008) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076604459) (lf 7674728317161321299980) (lf 61030076604459) (lf 61030076604459)) (lf 1116985074618007563)) (node (node (lf 55528357404707) (lf 864791190724673590) (lf 55528357404707) (lf 55528357404707)) (node (lf 8707800064226900869260) (lf 1103512760522489876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 1044949476047454278) (lf 1859763) (lf 1859763)) (lf 756690503197851676))) (node (node (node (lf 1400971) (lf 94569274638376) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 1130514569895690302) (lf 122610110881991) (lf 122610110881991)) (lf 3522847)) (node (node (lf 14295408787) (lf 9150666016837537234984) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148511) (lf 8634085150467459645526) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926440472734) (lf 7305631303900850290696) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 2214846491) (lf 1080962874132086836) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 138004279656456) (lf 5436399625) (lf 5436399625)) (node (lf 15906480301) (lf 936857579513495574) (lf 15906480301) (lf 15906480301)) (lf 1116991672963498036)) (node (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448519) (lf 138003608223766) (lf 14027448519) (lf 14027448519)) (lf 16712130743) (lf 774704904525938716)))) (node (node (node (node (lf 1204357) (lf 864776894657544220) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 1053947873035026490) (lf 15637749897) (lf 15637749897)) (node (lf 123709085556881) (lf 1130496975696117792) (lf 123709085556881) (lf 123709085556881)) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 100066832859176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 134705745264708) (lf 136903762043093) (lf 136903762043093)) (lf 3227961)) (node (node (lf 14563942549) (lf 1053936877918699564) (lf 14563942549) (lf 14563942549)) (node (lf 12953567392) (lf 9150666047623862812768) (lf 12953567392) (lf 12953567392)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (lf 3408249)) (node (node (lf 53330676293661) (lf 9150548929844295155764) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206509478091) (lf 1130514566540247052) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057856721) (lf 7674728330355460833316) (lf 132507057856721) (lf 132507057856721)) (lf 12885426187))) (node (node (node (lf 2483134469) (lf 864776897073512476) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 14362001466) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698602707) (lf 1103489671851704356) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 2214731785) (lf 105564391079976) (lf 2214731785) (lf 2214731785)) (node (lf 4362526761) (lf 128656551526476) (lf 4362526761) (lf 4362526761)) (node (lf 9224371956933029675210) (lf 1130517869235929162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162443)) (node (node (lf 85232590957989897477251082) (lf 8855401020266358947884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 1958121) (lf 1044916486805815308) (lf 1958121) (lf 1958121)) (lf 1053928084040663068)) (node (node (lf 1335331) (lf 918834384642457654) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1130493676355878932) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 8191327250706466537534) (lf 2056437) (lf 2056437)) (lf 15033524320))) (node (node (node (lf 581639) (lf 9150638988642703196188) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 16643981370) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130514568553513002) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (node (lf 4362575931) (lf 14227898452) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 138004280361054) (lf 1826911) (lf 1826911)) (lf 3539285)) (node (node (lf 10478020867438799962132) (lf 8043600170231632674868) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 13355992207350703931434) (lf 7010456383720266088468) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 810742500255236140)) (node (node (lf 55528894308389) (lf 7896125297933001785398) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 134701180551190) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 1044957173300052048) (lf 991349) (lf 991349)) (lf 7895963154052764991516))) (node (node (node (lf 80999653353768227677749252) (lf 7822230227550390878248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583834153) (lf 8634040102376557953088) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568621101266) (lf 1103500668712976446) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3277089)) (node (node (lf 14295474325) (lf 7896017206044386557996) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372719) (lf 14362116182) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 7674584199774221926408) (lf 53332690018337) (lf 53332690018337)) (lf 3457381)) (node (node (lf 2080595991) (lf 7822284277342989189172) (lf 2080595991) (lf 2080595991)) (node (lf 5973254153) (lf 1130484879725854732) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929839) (lf 7231844337501482516506) (lf 62129856929839) (lf 62129856929839)) (lf 954863185889493046)) (node (node (lf 810742502000967812) (lf 9150593966940080570422) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (lf 2039929) (lf 810733698726395932)))) (node (node (node (node (lf 1335435) (lf 981870486714007580) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 963882476215304250) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080978823360118928) (lf 1130512368859136032) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075)) (node (node (lf 1695889) (lf 92365688094760) (lf 1695889) (lf 1695889)) (node (lf 99517816152213) (lf 8265096220299510841420) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885015) (lf 1130514570432561222) (lf 16711885015) (lf 16711885015)) (lf 3522875)) (node (node (lf 118757994430600) (lf 7896071249239915102252) (lf 118757994430600) (lf 118757994430600)) (node (lf 5033730115) (lf 1117024657037197412) (lf 5033730115) (lf 5033730115)) (node (lf 1925347) (lf 666609712141336588) (lf 1925347) (lf 1925347)) (lf 3506553)) (node (node (lf 10805829789) (lf 8855446060660679245876) (lf 10805829789) (lf 10805829789)) (node (lf 120410416439491) (lf 972854493581082636) (lf 120410416439491) (lf 120410416439491)) (node (lf 132506990739664) (lf 7674701312056231444522) (lf 132506990739664) (lf 132506990739664)) (lf 1053958870366240852))) (node (node (node (lf 10000343173) (lf 112160655638556) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 1080983764853276730) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 5436088337) (lf 112161460944936) (lf 5436088337) (lf 5436088337)) (node (lf 8120705077) (lf 8265105231896812109908) (lf 8120705077) (lf 8120705077)) (node (lf 9224371956382669815962) (lf 1130534361910591562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342667)) (node (node (lf 981871590655615114) (lf 123156845821996) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6778626117) (lf 137997836271624) (lf 6778626117) (lf 6778626117)) (node (lf 2023623) (lf 7231817308207136849932) (lf 2023623) (lf 2023623)) (lf 864783491727163403)) (node (node (lf 12013838499) (lf 100062269489206) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 1103490770289606676) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 8191246189211708604484) (lf 2056439) (lf 2056439)) (lf 1138788))) (node (node (node (lf 11342585993) (lf 136349911810076) (lf 11342585993) (lf 11342585993)) (node (lf 4228243499) (lf 9150503900445091135552) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130525563669954602) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 14161240211) (lf 9150593959243499175976) (lf 14161240211) (lf 14161240211)) (node (lf 4362575925) (lf 131955623329876) (lf 4362575925) (lf 4362575925)) (node (lf 123710025195735) (lf 138004683096174) (lf 123710025195735) (lf 123710025195735)) (lf 3473755)) (node (node (lf 88521223348365) (lf 9150404814656219037748) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165251) (lf 1130514566271811592) (lf 13893165251) (lf 13893165251)) (node (lf 9224444023324234301610) (lf 7674728321559367811092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1053936880133685292)) (node (node (lf 88253503491431971867082756) (lf 8043735279319965663286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449747535) (lf 134703328296982) (lf 7449747535) (lf 7449747535)) (lf 2040053) (lf 92369446043676))) (node (node (node (lf 112711552868493) (lf 8855247895680004816936) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161132302352) (lf 8265123235300205346880) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1777753) (lf 134705745215550) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 99516339626117) (lf 819749694074175532) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935485086) (lf 136353804124246) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315872) (lf 7674701293364533772296) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391851)) (node (node (lf 6375596055) (lf 864790091213045812) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 1103469879031496716) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 1044953871141240858) (lf 132507192090799) (lf 132507192090799)) (lf 116557561364538)) (node (node (lf 1433769) (lf 12214632502) (lf 1433769) (lf 1433769)) (node (lf 16040845519) (lf 1103489671180615706) (lf 16040845519) (lf 16040845519)) (lf 136905708437720) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p26229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c11040938c26182c04986bd00d6087c135824f0443070c11d421f843e05b435e8093049231940338259031e336c7368bf500aa061c61780bd012e1934312865d0c92187c342818b1822035c053823d0376088413c8c9d84160824499c2a90215088610f8187061e30ba10fc22116e6084435e8933185e2f44608821f055208845b98053193a187c32c8bf51cc205dc0854c9d8d7a024c1108b73017209246328259047a1a1473f4bd182b63a225d4c02f00b5088635e80470442084c030493384d6064c73246bd81260c7e309860b04a209540378267063d088604986130c16026404e822104a219a612a831f837a08ea110c09b013a02ce17f80c50631024e0fc8c65012602cc1208ba9018a07e463280b3012609045d4806b047e313c023808502b630440a2809303f231940598241175201ac11f8c4f008e02140af8bd101120964033860d01aa0c7c5fa805502ee0884085865d0c4a193404b86691cda32fc66d83d91cf919a6306860b1c5a0ef41dd8cb3193a0d9c66546298e46192a003c1350cca19a431186290c961af404b800707150c7e059860d0182332c6fd8cdb17ea135c048808f0166061c04981f918ca019c306860b0b9216fc73082210216196c3118665026604d411284ab197e38b4659847d08d22bea110c0b3030e0aa410fc26b060102ce04981f918ca019c6178e7b1d16026c050818f0316336c5fa8c111cda39c406b821f016602dc05f8ba916e6332c01e8089075e0eec1e18cbf193a12ac18f8135071619a438286bc843f0154033860b1266025c10f822114a524ce06b805512653a360338259061e02f40cc80971cea19c2745c26b1cc93a263068e8780da04fa738ce71029201ac5d44e8381ae025c499c6490c96193430f86230c4a19c4332865d033604d426c810c8fdb062c72e47618172042c02d82278cb21c8431c40938126082c4a185cb0b6e089c15082a300961d6e0dd81f2844f082c0f888fd03ae313a049c7610126089c37f40938c1a1d743ad809303f2319430585c90b7e026c0c7818b030e336c5fa8c1101ae1fb465f8e2d1265089e18c8bf504d60c0c0fc8c650c1a1d84488860b1276089c3ae875b0126019c2e485bf1ce6332c6fd80cd19b602b41f78933996611f423489328ec33a0c13587609d073a0c37f4e858e661c3a741c60d0c1617242df818f0316336c5fa8c11095632fc7168e8319651d8618181f918ca246c3058945044e1d8404980671d0a063c0c38cdb185e39b405e8e789d0b0c0c0fc8c651236182c4a282270ec2019c0498e7319961d8c30685c90b7e0c646fd80cd19b602b41f78cb317ea3a0e23e8469127107e6305806f03f13a061dd83a89cc3034406b8e609cfb37ec66546ff84d60bfa32bc7290dfd07e613382368127024c73e8c1083e307c400c81f8812739ec617816d012602444a1860d00da04fc0a18159028a056c00b802301a22f445d4803500ee191432386230c4a1a1c32b8e81041607cc62781d701d53a060b68095012239fe13582ff060609e273ec17717e939ee0b88bf49cf309e473bc0970d0a39d639086489ce7183430580c104f21a1430f8649012e0f641ed8e6a8fdb30446178e711cda019430a860d0c1612ac49d8911044e1fb409a816702ca199433480450112188c31483af0c961af41c58097063e02fc64e83c3199539c60a2814702922f445d48e6f808a0212736c60d0c160f9c1f18e6b996638b465f4e69813602741804e6784d61c2e0dd82088c6718cc3854e6586320bfa731c0431bf9398672e8c109cbf030c0304e5d8c1a0bf6036814285f70bf405382fa9cb706c418c4e598bea0a4415744978bc2125c2ff4e57838a071e0e385d280fb134c03e4e55894638e231ac6350e3d394e2f0861c9beb017c0924727825e055a318c6310e4e37d2728c5fb0bae38fc38b4e4f834a05aa726c0f51c8f178c72346378c6e392e39286109c93390427e4e4785160a8a722c5ef1c71390e27f8e418dce38fe31887270c2138f605584ee8d1f1784217849909a203dc22b41c18c2207043474e3b8bda127c71cc5df0bfd1b4638d86d09c6f033418c4e358546012c0f94e338bbe150c2f585fc8db71ccc36d46d98e661b62718c71b0d1d01f60d5807d02cd10962fd84fd0e321c6c374441b8836027c2124e2f8bb6120c214844688f70cac23d4e2d80e20fd419583ac9c57178c1504e2986da3452713c6ab1c4b1c1432f4e23814a00a2710c5d90a5e387e30886f503831c6c39541bf837e07042e94e1d87ea0d9270dc3ff0159386626583d09c2f0fc470ac18909d1384e01283270652041414f85d29c2312a46fd8df89c1f132c1ea4e0d8ade1872300c5df0c01382e2838e0987e2108a703c0a7036938163058a529c0708640304e0181da0794014447b80e20fd41d2447588f6170c23a4df996be12ac5b544eb80e20c946fc44e789d602a42734dff87de108a6fec0cb00c137ee0c4850707e213b26fcc3b707da0e926fbc3ef06c937d62eb86109be7134c30e4df1895a184436d8def8e661c926f6c269046d37ae0e182329bd31c5c379c7290de5379e265861c9bcb17442e1818b055d12c630383850961378e2198435005115de2ba8577012d378630384d9085a12b26efc48b092629ca6eec48b092627a2449c2b90586224a2fdc5d70bf52ab6203840b1559) (q (ReplayFast.packedGroup 6 0x1fb45fd402b816a018c12e826b0632305c17f816d031e062c5ed8c5f00562fea39ac093000e0c7c135861500ce098439a831905f60bfc154816d031e062c0b388e904823a8c1f580b504823a645ea8bd3061e3a7a751cc2918163a4474fc1490fcd3a6602a826100ce025c32686250cba042c49d80d7181524ee02a860d0c16042c088800d01ae11a449d8c031c5a3012474cb8116f62e8c5be80bd00aa0fac4684735812609840338007063e09ac309860b030e0bfc18082a90e6a2dec74c823f170a3a7c2cd8b9b0b1a3a8459b821111d208944514ea181921d7274fc60d1bf62e8c1f5817f1d3a2cdc0208dfc9d3b015405c8211012e1924326861f0c4a18e432e8e9b80b600040854e9980aa0c0c13080671d163a0c5cd80cd1d36084474c8b369d37182c39d886b015a153c1f68b969d3308345d38b851c0701047014e8381820f7c7414e7f9cfe025a745c1770b8e2df239ac2410e6a21bc73ec8d9041a03245ec875d8082018239ac2410606019c02a8e7d02ee21bc1088735019a032474583df16c51cd605a824104c2019c3068e99015a1d743ac812f034e1cd274cc0d702ee01541eb8ae49cfb171c4378211041a2d045fc80c9008239f2747c0b5006e083403b82791cc31914708c7230d0d234606b8ae48b8f069c74440b380e20fb4056402b87d605247304007800e011c135806b043e024c059802b02da063c0c5818706320bec15485c711a2084c10a8bf319ae0fac7084e8d94e2025a708c05502be01ac12e8e111d2e08f40428c63028a3a32708c05517ee2d1406b80b915cb2b9404b48d18b8e01ac10f815f0376011c0e685c90b7e09747088e8f0a7211f40f9823d1d2a01544688c2919560fa474b48d187d6015412e815f0c063a5c5a28c1f017211a473c88d106160dac7104e97817a0c3c73c4e9597aa2fbc05e830f07d60012749c30f183d3a461878c289d1f0c6445b8e75861e30b2708c04700c129c632e87130c99171e18c806b043e011c10585c70a7201842e485bf08fa183446c805504222d145a08b5b169a2dac18783e908d2283c538812f1d192b963278e250215171e105806103f708445b7402b84d602cc003804700d6087c04982ff015a0c0c18c8bd1005608f40af81fb1cea39f410583d70b8e16fc572854107de018446c805504223a2a572c20b0a72018446c821100aa0f5c306860b0b9216fc5ad8b4d1d160fb41f88e1116be11f45b5854f08d22b92745c25d011e2d8c741c0970b1a39fe328827d0c5b18b43454e7d841608440308b409ceb082c03088d902ee30fe1088b4091b3084459f41fb8c26183430581fb1cde0a846fd83f70b3623640bb8beb17ce16342a78a4f02622c2246cc60b180e30142c6854f11d21d8610a8c0e85430a84605817f17a50a860bb817b17dd07ee0af83d70b8e16fc00280c1017207ec5a68c5b1c060fbc2a041fb817207ec109821516dd07ee05c860d0c1601845a0808f07da38445af854f11b1001612e860d0c1609e473c8685000a015402b861f17b62f9433e8e2d0456153c5f3415f80ca019c5fd408f818202e45b1402b8376011c2e585b702be0a8c0fb400784d601ac10f80930c26172c2db824f000e023c17f830106060aa415080b3063202b45e881fb02be00ac3b088fd0536172c2e480e1175a2ebc12e817700ca0f5c02a80d71cf2030405c869300d617242e38b3b178e00f41f683ef0112388c1e183348ec32fe461f8760805700ac61f823f1cdf2fec0bb8bda987f2f640bb8bf88057184c127831900562fe43b0c065187d057e035815f1cdd1a4e02a829b058a042c7328692805701ac11f8bfb17b6015406b81a7010a00ac01e8761169930fe1eb8613049e01ac2e585c917b22fe4618805501ae39d40448085075e057c0708e2306360e4c0858c3f0cb6153c31186b9071939d602a802b007a1d845a44e658e4219620fdce7d007a3992047c61304d601ac10f824f0126026c0b6818f0316061c0fd806704c2023c5ec8bf9182a312405e83eb1cc22ede0358145028e02140228bb69cc30154741493380aa00c405b822180b6025c73a8638811f024c135806b043e07ec0dc81870316063c0b680a90c26093c11f808f06320bec1548220811f01ac306860b011e02f4060893b184a3a04610422184c2019c306860b04422fdc5ea8c2901ae01541f5893b012e30843268e2d0c4a307c32e846902250886187892883f7061c0c5818f02da2fec5ed8c5f182e097403280d700aa0fac05e80970c9a189432e831912660bea003c61304d601ac10f824f0126183430580190046009c3f681fb1cfa026c054816d031e061c0448085075a0ebc0a2822100461fb403382611cc20834003493b84c2019c306860b07ca153c49d822b0cfe188c3258097017a2fdc2558c28800f2fe460a8c49187e035c05e80069cfb184c135806b043e093c17f8e7181660c640d380849ccb08341088b489cc308345ec41fb84d639840fd86bc844308845ed4e618032184c135806b043e093c049886f1cca39845ed80b3011202141d78e7101520bfc73dc1a7063102ce04d80b29ce301ac013860d0c160eb401187ed04d6087c5fd8177003202140568145031e061c1104e658c1623b2730c225114d1af617d82498602061c18c4221982e2fec62f8c57017a097403280d7000f0fac2558006843f) (ReplayFast.packedGroup 6 0x18d631a86d48e331c6473b41ef830e16dc2e58eb50fda2f441518023002e0c7c0f746dd8e521b7238cc0eb0c161c6415d8b248e33182c3e1860d161603ac2db85cb0b7e0acc2ff89ad093e12941518afb09ce2c5407680f509b2050460546cf8e361c62328c651012d03ae30580eb11d9087e5e98eb5175904fe39486ce81d703ac75e87250ebe3b3c5ee80550ec230640b8813f014e02a40c68c7d11f2087c62848f9817a182c033825911f2320c2c4858b1bde0f9c483c53d18d923e61f58b7c827f3b3c5ee8761183205c402a87250c2a18343058143027e008c01280d902d6241c62888f9165a320c5be83d707ca0eb46374b7d84b2019c74b4b2d98322f7430a85bf0c1617244a283f307fe0ff46398c7d0a2231b423e84f908d22bba4a2c6130c1602b42c480c70a8a167a47cc7250c1a182c05583ad18de09b4628825900ce23e4641490797ba05c402a860d0c16195411d80830156095c13483a9190631bc03488f987ca3a5a3b0c7251d9e1d845ee80550c1a182c0c28143027e2f44011802501b205145c68bbb00c602d401a80770c8a1c8c325868711f208ec055825704d20eb413d8c8318de16341f28c73012e37ec0bf8c7c91f316dc2e585bf0c26182c1288925055e0a8c48382b111f11d86306860b06060c5c0c28143027e2f4401180d9028a2e345dd8063016a00d403b86450e461a1c13c825704b208ec628475f9d7a2ff43b0875f0d7b0c0c35e8e048ebf3af45fe87610626182c3af476183fa03ac392860b043e25143098761049d1d7e35e8a168e4b184c305806f00d609443af46bd8c1639dc1768a9681d703ac70242d38c2610542cd40eb81d63aec169469d86323ae2169c2d30d3a1ccc39282db165a3b1a075cb7d1da21af476b80ea9d9331bc1f28c828cab01b43058ed281d70aa47648bdd00aa01b411e85b70b7e182c76d8c35042606ec10a8b53047217f47668c510172090402d8b8d0c7639c43918bbb0caa034c07582b1056a2a5276dc2a91d9201b411e860b1db6397405382371db13b6e1548ec900da08f4305802304723b6611f8c509daf0aa41898ec99d923b560c583008d7b3b445fe82a91d921af2769c239046e008c0538e5c85a70b4c768c2eb1d9f182c1898305152d2df62e585bf0c160abc50142d385b616dc2e585bf0c06182c16882d3050e0a1450189ad05462df475a82ae96fb2ff45be8eb881d701b43068e71177603ac0a2813f0282026c00b80849ce301b43068e709d9b01b4306802d005e2e345dd8e7181b205740a04b7d9d9208f4120823f16fa2fe4023806b1ce13b2e0d3816a9d9309bc0014ebb8316000c1378eba8c6f18dc34e4ec78c061842762c60b04de0fcc2ca85889cfb2fec2a78c049ceb39d40014df99bf22d0273ac26f1cea0bfc75e83190b7e172429e85371d8611f44378e7d19ae24e42348cae9d871834309860b1bf60ffc2cf85889ceb061c18c85371cea24a2760c3f301593afe1b78c5a9d7b000c1378eb90632061c75dc20106013ae610082fa9d6f030c3174eb581b21fb2753cea71d6a2ddc0a38b7c9d6b054c0a48bae9d4f2ecc5fb814d17013a0e7418bd302de2f52740cea71d022e1a759c50308f13ac6306860b18ae38b462a4eaf8c1a182c1d48b93075e3ab601680789d57042c5ed4ea9817202d459b4ea7848a09046184ea58cea3a8e389863c96bf18343058b5f1c5a2d6a74fc055012e29c40894e998182025a74ac7330d39023e05c80b5011e024459b4e8f81520c025c9c60d0c1601c471683a917260eec6514e8b817a02e45a24e858c162a5a741c17102ee2fda708c67f1c2209ea740c23f170939de3058a029cdf1c8c3224def9cee09ea5cbc5b30c2237bc38749498b663a14378493b9c3e14aa395c72b0c2124d619f8e208ec705bc0a4809700f21cd632487210c8519f605a824504f518be035803d0109189630a803d007e05a2048c3ed0121188e1f283e9193d187e04b862f0ca507e6326809683671c4c354409180d618343058e8080570c84003c46906b50016011823a8007024c1358007063e1cd4015800502da0bfc18c830302da02441308067041618340d982410ec609e434286870c3e188c33e864503f237ec06682a1015a3a240ac83ed028a01dc00180350456153c5e141f982da184c2cd89490b1a2fac6638177042a301c6218e89028a3a3a0d9c31902da3a2c5bd4005812600ac13080670e6a082c003831f03f209ac3068625030e0bfc1808303055200145bd81b3047e2e141098b371d3a0f7c1f58b9b1bf62e8a0d9cb7b00aa0984033860d0c1617242df87631d062e6c6fd80cd174602b41f683ef172e2e4c23e854f08d224d2002c3030c1a090400283d707be0fac3b180ad019a06cc2768cc291d300b405882208c4b0c7c0fc826b06320bec17f82a9031e062c30a816704c2019c10588e9048202d47518e9507d6015404b864d0c4a197449d400580ce090405a80048b8f38b4655402b8e6a001c18f81f901262e1c2e3802b016a018c12e820b04d6061c74f82ff06020c0c1548bdb000a3a741228b4d042630c22e3c007063e07e45c3826b012605b417f85c700551cd6003831f03f209ac0498735170e097403180b50056061c17f830105522f6c74c8e9f15ca171e2e38e6e95cb01545724e9f8c1a0f7c1f58c5b1bf6317a74cc0d101ae))) (q (q (ReplayFast.packedGroup 6 0xc0c98317061e2a6a099c1930d4e2eb40af816d014e014c309858b0d3a3004001859b0b320c5c74d8133047a093c12881bb042a024410485390552066c04b8e7f0c9a0c243898bfd1cee2f720cdc62319660f8465f41338b16064c3538bad0c2a18f4099807302ce2e141208ecf03362f725c2c61503261a9c0398167175a2fec6288149061220f231ec0530062083c02d863d0e261a2413d8ed71db104ce5d686a702da026c0298e351dca2f6461a8bf9170a2edc61882cb02653b9605385cb0b7e06ec10a82af041138d662482151c693b6e3248096980314dc02c81fb18023b8412086130a6e167c29e858b0d4e2eb40af816d00a632bc76d8ba707c2024465e4ee3812231ba770c537175a318a600c537175a318c30985370b3e2eb47708251012214f434e858b0d4e057c0b6805304b230040c78edf1dc60c246018c0507c239fa600c53d0a6e1a9c5d6815f02da014c6008cab19760f846f74ee384b2184c29b859f175a3b8412880910c16162c0c986a702be05b4029860d062e3b7c18482cb1cfe284450b838719793b860c98e75062e3b7c767c309125130fe18482cb12191a7661f858b0d4e2eb40af816d00a61a740018e9b04223b3a71ac5b70b9606ec71a81f08d3b1a9c5d6815f02da014c29b8c010d3a3b3c74dc25904b6314234ec5c90a7a16fc26b847d032614dc6008bad0d3a0c6417d82a91d3609645ed8c5508d20c3c4564e9b8d4e2eb40af816d1d3a3a6a76dcbad18c60964767c0970c921c84342830f04fd300602c81fa972f183430583e307ce31bc7168c6c8b8f171c65d4467864a0dac600446588ce11945cb4eaf8172025a756c4ab0a9e2c2a752c60d0c160f941f48ea49d1b153c62847298312063c60c47118e521c442d94e778cba29da702c60d1d5e0bb45214c6b8c1a2a125f0c03100b5199e75186888267035c03286670265066e0c986a7032218345f08c73033631ac1b5837718da31ec237850309cd2f861b7837917c231b42378c7a83371a9c5fe80d700ca064c0c880b702da02a404d80531c0a043432c87210c8619c473b819b09e610741d783c31d5a2e3273bc09b0142051c0a48bbb171a01141e180869c0b02a4306845f09ce140c63d84630ce631b25f0c0a906de0dd46368c6b0ce70c8c1b246678c1a199c33287130e461974339810d0336117c27984e68d4f2f840c2818d175a3b3c3d28c3f0d4d1e9630a860d0b7e182c2e4806700c601a460b8b8718ae3ac4716809108d211f42888c5b09f21e92353cbad030a062c0b680531cee314460b80b704b6025c5f08185175a305c05b818b18a21a9c7024e779db61a9c5f0818b02da014c73b80011d9a042c12f8e8c9cef3b6c76786a717c2062c0b680a90142014c306860b1cee050401280d1075a042c32f87050c9e1aac04b825f04c231bc641853d005631b276dc18500b23a2a73bc18500b23a2c12c81451d9e05b402980971cee090476d4e778d4e2f840c2818b02da014c30685cb0b7e193432787130e0a197408580d31dc239dc15789f29dc32e047388bb29db702c476786a717c2062c0b6805300ee191c32287130e4619743258111012e11a412f826118da14f46414ecf975a1a9c5f08185031a062c0b6805318fa30a462f80b700ce097c76780971c0b192432687210e2619c432e83071c093b3e0c680a9014218343058ecf197638b41d68cab064a0dac64a46a797c206340c586a7055631f2767c3e107ca32ac29e8cda8d4f1a9c61fc3eb07ce3ae473646a7975a2f840c58ecf0d4e1aa435587210e261c14321864d0cbe3b6c6288c3f04c2320c76fc53719013b761318c649db70aac5f04ed7861209fa769c2ab18dd3b3e5f0818b00a63b3c155800781520284306860b18de38b41d68c6d0636001a767cbad17c204a44d6818b1d9e153c768c2ab18a13b3e5f0818b00a600ac763853d055631b2763c2ab19053af6659853919bd3ae629e8537195d2f8609489ad175a2f6c5f08be70a9e3a6c5fa4be181520284306860b1c5a0eb45f2832506d62f8274dc53717e5198602986410cc23a6a75ac3eb1cd93abe30689f29d4b30847168c1e9cef19dc32f816d0142014c306810b0222034426c8141028a066a702c16d0142014c306810b033203440a28140987f062c0c28c19016e063463e816d00a618343058c3f1776034c086846918da38b4637806907c6025a61fc18b030a306405b818d18fa05b405480a100a6183473880d9171a05040318145012e0f8c1ee83e71d5e31ba35ec6bd142d18a600980970c521882605cc1105963192604c1f517ef06f412846ad8d461ab239ac735012d2ebe3258096975b01bc3664b7d9d4a0662596cea30c8d29de06b810a91f310b426c84ae8f871364589475f9cba03640b546cd8c161d7a075c6cd175e03ac3e18115187d1f0e3668baf0e3203ac3058bf711f226b45a0811906322f4c1878c0f0f8629da4d6c21101d523e661f85cb0b7e172408c82af08f214f400148ed86de301a3f6c36f18051f0e60484630a72300a366c0e301d6185430586cd057a0b043e187ed02ca0c6454a8839094603a453447ed823630fa3e1c0e30c2a16dc2df860b0b92115c2ff8ad9152a03a442b81a702c91b3607185cb0b6e0a8c366476183621452366c60b1359187e30f86cc8ebf070c132823a8e4b005c01e816b0281) (ReplayFast.packedGroup 6 0x1c4c32e81311d720bd630680070d4213c422f805305ea2fd2350c3fb07fe32ca2bbc2610262001c3068577198e1a8427688d186e20dbc65c8503196d1a861308577198e04c41f88e7e8aef04c4309860b0aee32fc1ff826d0b1230ec4a2457784c2097c032817900a6025c32687130d52192c391867f0cca04c4099836f000e014c30682f309e2117c1ad42f387e20ffc66542619dc20bcc13083e9175a314a130c2f304c605e40988065000e014c30680970c9a1c4c32e8bad04c231541fd838917b509865d68577000e1834276837106de09822bbc3f11d7d0e261c484f085e73b845d68c6484c3316c2818c5c82630bcc098860b0c1a38b4655836b06de32542758cc2826302e409882f319b632ec1f280650252001c029857718fa2eb462f826104d60c0415482a111a232ba2bbc13105e6336c5d68cc718bd0bce098857705e61a8405880bb000639ca350c57702621a84179809304c201c475a817b00ca014c306860b012e19243908643000630441b78c73176e39ca5c2c24117090bce0bd8065059602e475a825f00a60bca5dbc24107da2e165db87288127024c64145778d4218345d68c01170a13ac2bb4729805a01ea350c4ab0e521a841358c6e8d4312ac65e8c570e52095c0988eb502f6019402982cb01720bce04b864f0e0a1a841794cbd8e52028c3664729826212ac65f8bad18ae098475a817b00ca014c757813109562eb462b817b000e014c32687130cba1ca432787050d4232fc130817b05960bce18282f28e5331bc18082a90e5129de1fc860b0d171a2c2c4413184da29dc1f981310c1616242ca8cd694ef04c4661813106de32ac29a8cd68e5329dc657413184da12ac003860b197a182c09885890c262512098c13109560ff41fc8729193d32f61f985890d1630ee1f9860b0b12165465e4b978b12251629b859e8ec7090461f468b8c1a182c61d43dd8c26182c0378237047602b40de8e84826304c41ee868b04de3b1c63e468b97de0194003860b1d8e31f418082ff05520c0c5d68c5f0172084412c86611d3a1b8c1eb868b0b12162c13f43dd825e04c403280530ec60f74201894504ae09bc1348e7318a22e5c058802d04821cd403b494587ba0fcc003860d0c1616244a28c3b80e23ab41d4494587ba0fcc30585890b2a12ac65e43dd8ec6185430686130c160f7403883f907520eb419283d500e625141378e7306de30424a2c6130c160f74038860d07f20ea430a83ad064a0f5400d80271cda38b43b184ab000e02b403f894503e63b6461d836f18863b746394c3b982230ec76ec23f1ce93b6675f8eb087bb1d8c255813100ca001c6578c6f196e09bc18083dd05522eb462b8ecf84b23a72763c2cb175a317a756c41901591d8e1658763175a3002742c0c704a939b6037860b04d208ec013860d07f20eb23b1c2cb095604bc0988065000e014c306860b07ce1d8c7428403019a0fcc5d68c571cda01c41d480b1005a02b41d7807904ae1cd2742c4ab000e185430686130c1639fc03883f907520eb419283d5018a0dbc056826918b51d8e1f384ab00ca014c306860b1d0a100c1f98bad18ae305c7368071075202dc01683af04b61d8a742c4ab0c2a1834309860b1cfe01c41fc83a9075a009c19283d500e60dbc7368269047539fe1b78cb6800f02e40034e7d88be043273bccdb08d22fd2739cc7d18e62e342558ee29cdb317c5c38c5b0956024462b4e6b8c1a38d61658a428ca7194c04b4cc7859608be305822e995f2fbc2558be698a73ac41f28c6497e7188c5f94c2d8c1a182c7354c118c1a182c6368c7d1c5a12ac6374c019d6212ac62f4bf398a209846414be188d204325dbc3af07512e165d68ebe8e53172426b85bf06ae11f43068a43146e12ac2348be68d4f26b434ece7d18210e462a783908c47097c76e457786d6314a1c4c45f05eb035c08642f18a6e0dbc663422f8a9e294a099c25f0596003c0088139071208ba003c6a7175a057c0b680a90142014c306860b000e14dc29e82f104b604cc0c482f5012e193438986a9195e335c5f9802b08d232f41ad831b07590bd665783e719ad04ce0038537026630b2178c0070a6e04cc61680070a6e061c640400782661a9c5d6815f00a6183430580031d36001c2bb8bad00063a6c09982f10c460bd231ec2cb1435188e1f2862285eb1a9c5d6815f00063a6c0b68053012e193c38286a10aee0bcc17a8bdb05962f4a17ac6a7175a057c0018e9b02da014c04b864f0e0a1a842bb82ab05e90bc63538bad02be05b40298c2f181606245fa8cdb1cda025c32787050d423b1c178457780a61a9c0998003175a3a6c18285768c4718343058ea507d60fa40c485c68aef2eb40af860d0c16001e3948bfd1906314463e8bdd1d5a05b45cb80970c9a1c4c35480068aeb11a474f4133861e04cc054860b014e16240018193062e188c2bb8bad1d361a9c0af816d00a61834309863d0aea30446328c0b187e284450b8251042239e473983871996024465f45758d4e2eb40af816d00a615d231ec6a7175a057c0b68053190615d62ba82111cf115d63058575152d15de5d6827504e615dc62888b7047e320410a8c348aef09d47428275143609cc13a80a90c16029c2c486a7175a057c0b68053181608942bb88b70c92318c10a8721186218e45f046238152182c05381330b12)) (q (ReplayFast.packedGroup 6 0x18340368007028603640688025004602e4311813700a60164034838f012e0f5c0cd83e307ca0f6466d8ccb072313c46fd846f023d0e3e00689ad175a04cc02986490c9a1c8438986390cba3af42a78c5517723aac01782a900b60434105845f05e308240558364826f08a400689ad175a02e409a81fb0c1a001c311835703360e3c178836f11a204dc27642f18c1a01b4003814301a2188c00689ad00a601a409980970c9a1c4c32e82f11cfa13c21c7c1fb0c1a01b4003814301a20d5c0cd800d135a014c1c78069012e1934389865d02660e442a78e7702190e460298be118bd04ce0998bf4871f014c62b8be71976019c234868085e30dbc09b42298452001c30a860d05e201b4744814301b20e0413680ad019a031c0b54383800e18342df85c902fa05cc0088bd509e213b4282847885e3003429b8c0e8453001c029860d0c16029405583d707fe0ff405c80110452050c01180d101b208ec74d82f1193e2f945e08069005e0bce04b86490c9a1c8438986390cba327402d42f187e60bc2114c00d07e60ff43f68c0683f7003435341378156029400689ad000e183430583f105e60fdc6038cb70286153c011823b18b504d60be8bf517ce04ce2a78bda800b0034003860d0c162ff4628806d000904c600680070c1a182c6028c57000b00140a1401182fa06045f7400d817200440018011001a0f5c098800700b2183413782ff060204d409b4011826218340088e35026505ee1848a10826700340bd8eb5026618343058ec9012631f471683e9075105ee008800d000e04dc29e826d14ee05ec63683e118dd05ee30583d70b12001c53b81310c1a0b2c61d8a3d0f020e0c0568419144104de00683d7070103567028c6a8023003409981310c1a182c7708eb5002204dc1f483e5027237ec1d483171d4a38b406a8c6e8273183430585c6826f18340498cdb1bf60c5c61780d5861231aa008c00d1d6a04cc306860b1996330c1f483e5075238b465b400d801a000c00681330262001c02c860d04de0bfc180801104b203541f981359d8a080418c81fb0e8e033405640d5855201941c08beb172629c406b81770ae90046003800d026600441f98ec507ba318a008cbad18b50036099813100ca014c306860b02f62eb474d80970c961c8c332867f0d72003406a81371cd631cc0498c6d1c5a31bc32f854f07220e3c0078011075e04d41158145047a09045c680c7011504de06a800d026605ec0328053175a3a6c04b864b0e461ae432487210c8604c4306860b026e31cc0498a4f18de01c404883ed170a2e3209bc6a101ab2eb40988c510c1a0c4c1828a84801b04cc0bd806500a62eb474d80970c961c8c33f86651dc23b7c136813302620194003860d05961e0409c8137001a03540a28229047a090411f87ad07e602b429b80c7174d1eb65e38b9b18860e04025809f010919662ca8c8082f705e40b7865902f50f7613383dc826704cc1eb83db07b20e22099c7ad0006100c30987ad0b3604c45cb87ad175a2fcc032805302620dbc20186130b3628fc0bc80970c961c8c35c867f0cca04a43068132947f1834305809318da31442c68e2d161104ce6168c65181604cc51f840707151eb61b7840300ca04a400387ad04de0c041548bad07020ffc1fe82a117ca3b3c62a47ad86de100c098860d175a0e041fe87ac972f16345cb43818c26182c1c04b0998de153c5844b978c1a2c325c9c3f307fa328a538c3ff07e6330a527c321072128963068a428f5b31b471a8c5482f705e40bd8c7c8d4304c4735465f8c1a182c0378e8d0f590ea630683d7000e13b40cd8ca309d6140c6438377194d097e39186b8845b01c41d44131817204c4003822d04d6000c17f85371d860c62116cbad0cbe08b4306860b18da38b429e8e9b1d9204c4306800704be13c422f822d00ca014c5ee80d702ee1a0604b8a710219197e098860d000e097c276822d06de1a0400183710cbd1a061ab860d0262001c27684f10b7e184c30585c904da162429b8eb30b3d196630686588cbf31cc2818c7a8cb331cc6fd8c188aef127428a42f58c1a182c130c0710759097e116813107f60ffc12f800318d9097e116813107fe0fc41b7800318e508b605c8261059608b412f82f48713184c305840307be30b41c0c26d172d0bd6038860d0c1604c41fb83ad064a38b4643821d0252185430983751726328c03982411bf6094460f816702921f9212fc25f026208b41ed80710c1a182c1fb83ad064a001c17a84ec84bf18340988007045a0fdc27680710c160eb419283a9075e38b4130825f02f2019402980970c921c843218381190e00cc1ba8b93048201ea1c0c36f05eb0dc41b58c910a063232116c1790262001c029860d07120f5c27884ed08be13cc2bb822d193e2f9c06b810d0cb21c84338853d197e0f7c65b8dfb18420c240ce422d826209841c485770c1a001c1eb84ed09e60b2c12f817900ca182c1f283d907020e1c51286a105ea332c32c865f1bf610543908705185e293c3388681033a09d411646a184da1a82600c2eb0c1a182c6518dfb183e0c5c5dbc309142d1a86309860b0b12105465185350b3d15de306800707ae13b41f088d08713098412f81790262019400380530c1a025c32687130cba15dc3508cc7193e0fec1c48be68d4315dc130825f00ca05e402980970c9a) (ReplayFast.packedGroup 6 0x182c02b879117ca14f4099410b80d200147458b3f168a01540be830903222cec0698199031a2dac1f180970c92193439087130ce219740ce810b021a0aa426c80d48333001459f805500d218347448145033219d433b87130e0a1974327810d012e117c1eb83e309e22daa0c8c005169a184c7388b3704a205ee120892882bf034c0854139804a005c1a8400d801a0352008c03f00da18543068724801b0e144ed4007800a184c5d6800717fa2d045fd800d04da0044109831317f2093c182823f125100465fe85cb0b7e0c4c1828bd3055e0aac1048887037608345fc4007802205ec0088007175a314463785cb0b7e184c30582af0272024c2a7815f186a093c11f820d10d5057e0028ea116a504e65d68c510c2609b410481bb186a093c11f820d10dd004600882cb000e172c2df8313055e04e40c8819b02be2f9a0c8cbf5060a0aac4da413984da172c2df82af01aa14dc7618caf0272057e76982f0827312ac66b4011975a00145a681ab000e00145d68b4d0b6e172c2df8313060a2f6c157811b022a3b442ff82a313a6221c160894e800f2eb40af80050c26182c0038b5318de314400880930a9e04e4065817b00c200fc020803d0c4a093c7408ea70fe105ee0028b53042e320209cc00718de2eb4628815f0022024c2a78c19062e184c305859b18e616341878a928023182c136801107e619642c44011826a30640b780bd175a3a6c29e8c6d00ae025c32787050dc2314459886150c1a180c639838107fe144463e84ab09f2004451c84dd0aa20b241668464800f0c5c5d680071842315c184863c800f0c5c5d685cb0b7e184c1148139000e032c0bd82cb03220184109824f055e066c6178c4f047e30fa0bdc0cb062e2eb460b830902f600f403081ab842e318a0bdcc170c2a059c1c78b86800f2eb418b8229000e085c09c817b059608bc66f4007862e08a45d6813902f60b2c0c8800700c21854306809b013e07ea0bdc6130b360e42003c1ab000e0b2c6148309075504e618b822902f22eb474d815f0c26182c136853d0272100c1f985890b1616540bd8c63059606446fe820b0402084c06a824f07ca119c1c482a1017a02d45c0446787c20e1c60043e580ae3a4c3be43898196185430685bf0b9201ac317808902ca105408c857485433a046f741918c2a1834309860b007e00f431280431d4e0f4c40f8825070a20620bdc26d07e6032c18b8bad054201ac0c880ac82730c5c1148bad1d36057c1c0809f07fe0a840d5803d0c2a14445d6853d07ca119c0bc80610416080410980d502f604e425580c1047e3a4473c4229975a00143058229071209b41ff83810b1216545b7457588f2139a233c3e107b2328a0bdc60d184a330c62d84ab02f50f9630a851100ae31546558ca3183e0b2c27c8782827318346188c49182a0b2c255813887bb01bc6f6419b8c160b2c0cd43ad860a27521d5c60d0c16284450b84ab0a9e336a1d4c4f3033908de03786130c1619a411b439198ca305c62d83090b1a2a6a1c7c14910790e26002860b16e62d345a2854f05962eda1c1c03d05e7151403042f1860a26d2150c6150c2609440b382a105960bc42558c290ec62e8a178c60d14222444184824117010a863068b87182e317c0a48309095620ca114c0050c1a2d345a28df902f70b2c0bd421f857628620fdc4ed0aee13c20f7c3d91d3106ae30a85110c1a305c62f8c5b061212ac27c8a7e8337153c35e413989f228e2098c3ef015903ae1f880ac80b31cd403d401198fa306430a860d0c16144463984f91601003634e80ea800f0b2c2558a24800b0034002800700210036002800704d60bfc5d6800d06322f4418f8e751d7607bc740400d975a00343068e83054204e40fd400d800a001c00680118336000a006c0b9000a001c13582ff175a00440068e7b1d110036006825917f50046002800704d60bfc029860d002201b4744814301a20c640d580ad07ae016404b806700d204c202cc005000e09ac18082a900a6192432687210e2618e432e810b000a00340298059043e23645d44011800a001c135830105522eb40068c0503f6057c5e98e9d07c214f46014005801a001c029860d0c1600445fe8bdd00da050c05c8023004a03441788c6f1c5a0eb463680ab07ae0fe41f683f7000a08ec5f98c7d00ce05fc114809685e300340088bdd17fa183403680070286034401180b91d9a26b40348bad18a23a6c2a7809304da04d409b817f02e231f460c813987fe37ec1c0413780a60bca09ac3e1120d0046003860d0c1604d47168bad1d36066c008860b0c1a38b4038837f001a001c02985bf0c26172409b8c2d18063ac405c814300ce00941d683ab07ae0fb41fb83af012e328c2cd813908fa19242c68b970e422bf436584d9081904de305860d00e2001c0298137028602e401280d1075a0f5c1f683f70452025c033806317b6317c5c38bd10f4908a6029864d0e2619741b78beb17c2330a0cdc60b07f209b43458380802300441fb8382826f003409b846705e904de00683ed11d904d600689ad04522eb409a8229175a07ec306806d000e050c06c80d1004a008c05c8623026e014c02c819b193e2f9c5e18c57005e019c178809707ae0e2475a8cb7072232ea178c0530c92193439087130c72197402d810d0216082c22f82a905e1066e1148bad03f6)))) (q (q (ReplayFast.packedGroup 6 0x24462c6827e920f134c041816a91f325cc172891a91db0b9c41548d990360b8c50648d188521204224483381ea0a8a37ec4d10df9207e2e287ed81fa0a8a3d6c4c9071d1e9606c813a8f2310c41c747838aca18723c0c1cd1c550d56026834e86970d2c00d83548efb031c044476380920d361de832506991d1e31285508e6b17b471c4733898610c422b4731827e1bcc29485af088d1cbe21883888e5b182c30e47298bea11f2392c28b0e311c8e21783908e4310bc22b471b85160a9238cc5f5055d1c4e2f1861c8e1f1b9c27e470d8bea126423b47078da21122315c62b0ab51c160f386a68e07040415246fd81ee115a37bce4b050a3a5416a46df8c061b7a37ac101054d1bbe1338ed48ddb01ac06280ac80fb134c03e80ad00d6059a371c4c507c91b8602480868dab08b413083251c1d1a8606686a08d9b062406680ea8d97178c0fa46c78a3e0bc2362c4cd02d51afe01e80868d7b15bc1e946b981ba04ea099c30902e604ca35bc4370982137c1d6415981b206140ac813a8d6b07c40f9828d054508ae11f81b90455042e293810a8d67133c729432d865e0cb42e946b1864e0d32354c42f071d1a9e1458e2a82c3058430e46a58ace1162351c01500c11a8628381b48d3f133c30e4697831e1a5a34ec5890d37147c22c4699805e016a31bc32706a10b3e31b82ce8d2f09bc70d469387f60d92348c4cf08ad1a2e2cb861c8d070c8c23783648cff0c8c1a6467b804e0d3a33cc1bf03e519de2ef861c822711a40894675837e07da115c2591c2208aa337ce1f0a590ca61918350864f0ca419385d28cdb033420e4035803600d202cc06300b119ae0268e128cd305c4499466581f2380232fc25b1dad0f8e0348a4e80570f8c015465d80c61ca2002c0051bf119661bc8e2880b7014c02d45578c0a155a2aac6050aa9154e3028552895b181c256452d8bb214b203dc06300f508ae033822a80ef018c03b438d80d20e321adc05706b5044e02a8112821b0154086410f80aa043a088c05502210e2e034838a80f3018c03c429d8bba0a72226c5db0899112e2ed844a8893176c22442cf8c120b3a257c607095d0b5630482d485a3182416844478bb6111a297c5d90a5d14a62ec85288a57176429546558e361ac2327c71b0de9193638986968c971c8476d46498e421c0a322c7210d6d060e35281828c871a9434f463d8d4a1a42317c6a50d0518ae352866c8c4f1bbc37646258dde1b52311c6ef0d8d188637786b48c231bbc33546038e1a1b122ffc70d0d6517f638686f6897f1ccc25f45c78e661bf22d9c6e30e0d15d6371869a8ac71b8c33d45618e0a1a622afc7050ced12ee39184ba8abb1c8c33c455b8e6218422a8c72f0c2113763968610897f1c3c2d941838cde060a009c62b002512f63138012897718840094133816e014c09944b98c0e23e224bc5ed092d12de0658dfe88cf033470543a580e20e92046c06b011902260358088854b178c15243a780e20e9a232c60b0ab908ee037823a846701bc119423580de08d222ec06f1bd508e6037823888af178422b445b8c1a12e222cc60b0ac1115630684ba87cb183425e43ad8c1a12da043c06b010d02160358084811701ac04543ab8bc211721c8c5e108b10e3e2f084548713178422d43878c16157a1c0c60b0ac50bc6305855a8547178c15142a78bc60a9a166c5df0bf904f6036813c827701b409d414180da0502164c60d097d0a860028b5e846f0cac70e422f8196380a114c00516e507ee0028b6a83df00145b3419b800a2d8a0ccc00516b506460028b5682f700145a6415f800a2d220a1c00516a504d60028b6e82672df402d410b8a4a00a206ac5670c39025e2b7824e8127141c70b4035804e07da008c4ed09de10dc25e400d8d461afa003c0070626172c2df82af17ce3b4c1d68c6e800f001c09485cb0b7e0abc38c806d000a01a4008818517a23a240a28159001a2f745a98b8d1776015406480b5006a2eb4628854f0482024c03b826d0a7a04d432380ad18da1c4c1ff86a9005631f2006c011000e06145e885cb0b7e0abc189861303222eb41288097001a084c74082ab121500360038313002206145e881290b9616fc1578719012e0644306806d0286005c0fd82ab0019025e3098bad04a22dec5ed830502f5004603480070252172c2df82af0e32042c008820b012e2f7460c805502e22eb41098e9b18a230d42a7823f012604d474b40978022082c003810b00d204a42e585bf055e1c64189861301aa0e1c5d682131d36093c099815f1cba029c04b8c15182e0c14155823f1201025e0be80551d3604a42e585bf055e1c64189819b1ce2025a0afc17d1d3604a42e585bf055e1c6418980d101b2025c60a8bb3060a0aac349409782fa01541558096826701a45ea8199061204ca04bc0bd061239e404b89b50c9a08943898bb90cba057a008c0070216001c00881ef013601820fdc6150c2637f41e841ef800e004403686150c1a3a240a180d91cbe05aa085c31300da00145a9825b0d9a042a0d5c063016a091401b8076833702f411b83091d0239e20cccbd517b205cc05e83091cf208f411f865517b5064603481851d1205640a28bd1000a183459f8ea9166e2cec12d805502fa00d40c880770c8a1c8c32581ef012e2d8c1f18dfb16d50646002823d048219545a64133975a) (q (ReplayFast.packedGroup 6 0x3a4616088ae9ce70afc7394e8d818e021a745c6250899276615889d89d130aec4394e87857a22f2742c2c1115121d61618874951b0fb45464aef85ce2152240c481091a2bba240c48116293a0e2d485288e8f1d1c2264e8188521c1a600c345180139fe19583f5074d39f63028e3e9cef0afc4f24e7585622792739c2bd11bd27c615889f09ce3220415b895e9cdb39b44c94ae3885610a45714e6d94de0afc5704e6b8c0a146449d4e5f891617ea72ec5e50bce27ba538c64f14e1395e13083ed07a92a1e54382b913e927ee15a89fa8e031c043278be09ca7175c2ec89a68e1f1b743874e41858621da71ac2bf058222da714c01b03e9389e15f8e1f856a271a65dc2bf1975272e15a89ca9c3b0af44734e1b887200a270bc44d088e0a6c2214e1392ee0ae44a94cdb99b625fa4acc95912f9255e15c89569c23067c056496f8b4a17ea476c2d911d9200e4b788029c1f17c42394e0d8c4a1be2705c2b114093816066842292b30ae44ac4e018c4e14026ffc2e705be20ea6fcc80705c6260a6fbc2e710bd37ce24e84729bdb102c61d47098e12163a6f5c5eb0a81363e15e82b1112d36360d083149ab710ec2e94d57809e0d426a1c5190aae1c0469ec64f17c91b9636d86e4951b0fe42cd48e3951a0af447146f78bba1bda678c5fb0bca2662677c3411c5d33b6246899498871204074819718862342674c0190475337e2ee80e90e0d28061588a0099af335c5484cdb8572256a66bc2bf1645332e16c82e71041331e0cb8c3a92df0b641738824900b201416e896e99870d045384cbf8e2e17ea62ecc5d12c60b743fc4157832e055a65ec487158132ee15a89ce9973070c132823a81b303640824cb7832e2a62659c98112ba0ae44d746f785b2182437b4caf85b20b9c16f88169957179c4b0496b92d60b744004c5d85c60b5c3fb496d85722582401c96d05ba200a488c0c112211a1e20186868e4f0b74393407b806e01ea32fc0bd0cbd0f8e1f083e28057015c0154c35831a31725cdc18d18692e062658b808bdb17b45cd46a183121a821c1c0c307051976058865c994f18340a080250c163a1c05482610316001a3c4c6090f11328e01e8e5e88bb099422e4c9f809e0d3a64ec04703ed325611683a708620c941c44c91869e0e3a341c3fb0d0532362ee860905b21372643c1b10a1d320e0ec82468f6f151c3db4c818046005c0fa4c7d87fe31ee0c784ec98e7012c08248d991b20b5c16e882e98df0b5c16e8830946f212c16e8a3698db0d145384c6b85ce0ba447d4c298ede1ef439c879901d20d145de46ab8992115a343c36f185119663438d1b0cb23472343c6870d5501de01680768d7f030c35f4c658862116a631c5230051317e1918df68473070c11c4077816201dc02d40b7816e016a62ec3f7096a13b262dc5670a4a0e6c1784c5798ae316c3f081d70fdd316e0e981d51001315e3e487db03b21f2a62ac02f0172016a629c4cf071131462dd85b508f9313e1b38d18989310ac2234c43827e30fe3738500987739042804c35896a04f2618c171017a1a02617ce2706b530b6234810c985337041ba8dce984b33b4678836719dd187e1b38ce880f7091403d440d8c3e103231ac6350bf51a1e1b8836f1ba915762ae8686801f003c1ad4c2182e2067260fc5e106a130666c6836f1b1d1aae6e783791ba1002635581b31c4a07e4004810c982f17342e08478982b178c6f94c1182e2347a607c32107152c260bb8b08981707642974c0783260472602c1170631300e2628712980310a42234bfd8bd638e25fdc5ef05992fe65ec870e97eb00641044bf38b0a147c2a04bef9cae08225f5c0c502b602125f3c5e31c192f961a08be18a3214a25eec33f0a512f6e0c38a3e97b312345eac3410e61110e2d784430a592f1e1748bc697a714a41d88bd18c461be25e3c0751787137430183b497830124046469b80e201bc34d4bbb80d601bc1264bb983ce09325dbc33707212ece1538ba9822a0c625d3c76f01d21ce23dbc5eb05991ec63db84d90f612e8e20284fc97370294050807100da170c27782c8972f064c18c4735894a38e224dc49b0e692dce2658b72970301c40358021002a159c5c04b93839a38825c6c625088d2e1e26983d0970b15ec2cc4b738ad62dca5c0c35107a52d7e035806f16bd06b6035806d03592df626484950e4116ce2bc85b30ca12dee6ac81491a492dce038806b082a0f42295c5190a5506b626681ad02cd12b61c284ac96df10ac2244b6b80e201b42618b6a8daf18f436b4b6b88620f925b3c02d00b52d8e26e86330b1d2d7e2b6825096b713742fe85288d3b1a741c34b5780d601bc12841cb8c120b6c0e54b538142028c1808312969b079c12948c580d601b445cc8c51172356c0a68d428f4712443d148c5918a35d25a4c42307a12d1600e80150bc617840824b4180e201b421b83e4967f01ac03684cd0352059a59dc63508911c1e383872a966f1d1c2234b318bae17ec38b86f31c7e16a429548c59aae054c69e48b9828e052469442cf918a0cfc45c41cb844a0b3a0e4c1c90396174a584c0d70d012c0607c82a69527061c0564a7786823882538c5190a59293e06680c51a6101de5968076947f01bc13380ac947b159c2324a2581a6035c6904a1181ba0bf2340c0550d0126b629085f30ba524ce2b7807f04a1) (ReplayFast.packedGroup 6 0xa446ad4f9f8b8617140704f9d856226ca061c0c301113e6e08d816a92b33bcc4ac4f9985720afc4b04f978856112a7cac18f05fd3c2e1f6841c93ef3c2c4fb4f93886210d417e4f9189a203dc77f4f8f8af6160c11d4ae995d22a727c6c43906693c8e2fa8f229d0f3a1c4c34e859d0a25d24d6c28b135915fe2bf859a99cb12446724a538c1218145294f8b8c0e18245214f898af611927c3c0711f0d393e07a8e4e8ebf18743af816688ab004422a4f2781363c9a7c3c325005128b6249849114593e1616d82d911f93e065708f8116350436069810c9f072a341304f5f9ebe2aea7c0cb2515763c5c5874f7f87fa11f27bec26704753dee17a80069ef317441514f0b89263c2a7a2c09b1e893c1678283e49e8711a45844ae994ae0bb4504489785860ae444b4ac79e862ba456348df9196123446f4f7791be101445e4f758be60a442e94f7386463d827b8c897114e0bb445b4f6f886239ca7b6c8d5057a29ea7b5cd6d12f23da616088ac9c833c1c72089769ecf365411f8da09ecb027404d82fe9ab717d46ad4f6388b215fc11940f181e200a27b0c28d051e00a276fc18f0dfd0a461488ede927b24f4246892e9dbf0a4c0144e3587e210726bfcda31b720b2c6bf4d6d857e3b7a581caaf070a2c0a6b5c41d0b3513de6b68d6a833f13dc71a88f3057a2a720b4c16b02d2067c17e4f099e123c4e2488f129ebf0cf45704b8781062e1a7aec0f5054d3d6e39484a69eb33c3c7ab82bf056227de4fb89e49eaf3c44536848d15113c462488f109e132b842468b1a9c2306947084e9182ce045c0b444f789ee26ca35ec4d30d7939ce26383ac9b1f220c6c788b69b0f0aec44e4d6d9ce63a445444d6b934221ec161897c912b10146b5487190e222526b5c33d091a370a396c5690e59225644a8d8690e33c244384ac18922122c5604ce58916298a55ec49109162af22abcd6d19ca0dbc6b5421d843a0dfc2ab4f5583b2075c4364f538a9615027a8c5c51c712b9e215842915cd3d3e54d82bf13613d3677b8e2a9e9715c430e4f49928e07644d74555843a15527a3c5810b353b2620a8ec89e433c847254f45813e13c27a1c42b085a2b0a7a0c417081e02b279fc2bf1351336e54882b913fd32ee65d8cda9df7181477d4f3d8be2174c631c52118c5071e0e380289deb0cdc77a4f3b868e0e2279cc04f069e3cde01381f29def078c0f580289d27220c15a889692db25b415a82bf13a939de54b82b91405361677b8d849c3f0ae45374e0b93662a741588a0893b3276452f4c6d822e11e2500c3451d1631b24e5c439135925ee74989a092af25ec15f895692f7272c4bd4909924e242447d49ab940226aa4f8ce0b135d27664ec8986933727c44cd47018e020ae473b89528e03387c4bb45558e0215526f4c5fb1bd214aa799c6f3027e14ac79984489e6b1b6438a486f83b221ba36fc6df07612fe62468bf890df21bc47e4ee389a63b8a799c0e3039a0a9274ec5d91d39155628c855497f3102c5fc470988162f643844f31891a3ab2781c3451e053cbe2ec8e6a9e5b38342974f2b88ee11e41fd84ec9e53027c2774f2781521072792c3f704593c8e21c85d29e431b6c2574f1f8c0a2c9278ec5e50c6a38ba78dc33d1c5d3c661588a7a9e2f10ac1c2848d067a101422383b10c061b4a78ac42b09613bae2d38b369d131814775487190e20ae4744487190e20b0c4a74f1389262b424fbc48d13ed3c462498a649e1f3c344d0848d13213c36249849113193c2e24889e0912b225415882b311693c2615f82c1056a221a783c2bf058222aa782c3f709dd2d260358071013202945a44f0388522cda578caf1091a124c7814af19e0a12445784f05957e122c5674af189062bc2781c48715851c3e25c84d90e1d3c062f385e512a93ae62f38e509ce315040ff85889b67267426c89989b0f39c44c14d85930a0b8447e44fb830e059227bceb9130913d627a8db309f6362227ac4f709ea361227ccd871b6213e46db4eff80da01ac0b44efd8bce17944e44ef9870a3be244ac895057a274a72bce5707a527a62f285e713d13bee72586db09610e9e19283a69df313643878de09def0b7c17289289d9703dc7654ef5884e0e3a779ce93056a0afc4e64ef1856a27ca777c2b513f13bb62a382cc9dd7181c5854ee98a8e1802773c1d905ca388275fc6071d7d3b962518b249b9b179c5014dc584ba39e268ccdc51b9a0dac68c4ee38ad619da2d6c5ad053938c671885b105393b8617287f2838f17cc0e34e939d262a224f8c9f115053b7e16188789dbb0ae46ee496d92da261276dc49908e53b6615a82c1111d3b5e26880f707113b4e6f485fa9da30ad44ed490985622422767c5f10ba53b362618431009e012c1c44ec98ad6166a763c56d0b353ab61a08eac971b2e3437c4ae988522ba2762c2b513fd3b0e2468341088d3afe2158b369d7b0d14398487d90fa0aec4ad4ebb868a3ab675686d3088d3ae616188829a7b181469e4eb58b6a16e42a04eb3951a08b2745ce8b0df121be0eb886e966f176c59b4eb1856a2052757c5f508ed3a6e2f98e9a9a7b34f43954ead8bfa2f82755c2b912fd3aa6023808c9d4f0afc41b4ea58a920b3274ec5190c0a2d6a74dc543059939d617488fc9c4f011c0434e139c26264473a8a6c9c27389c7094e998a322f72749c2b113ed))) (q (q (ReplayFast.packedGroup 6 0x179c1218e508af309741ef858d12221a143248578a01b333c662811b01822db410886990cce24427f8c5df0402152a7bfc1af03620c4c0c3846f1f423db6189818706023da613583129e1f212c18981871e1e028c1804f0f862606bc0c3836308e709ac0564363834616d42dd836319a61a5c2394363823633b45b88cc906c60dbc6584ced8b6a16ec34b8f7e9097069c2f085e313322b14074884a844f1a640698227021d315e6628c4b16da2b0e1b78375201e32b24d0c36f195920c64d78ccf198a102c24e89a08faf177c561883101d22afc16081a70fad2afe0d3841290633db415f8f688dff0dac64744b78bbe178c2de88710e321bfc6768ff08347068c8068831157e038c23f8ced1fe206bc8058fa10bbe17842f18f0f096e315a7d0c5b50b7611dc23c83fb0c3216f438c82f7015a3e847954ff1a01606d4757c0c9024533b630c85b50b7a177c2f185bb1dfe069c0d288710e323abc23c826b07f63fc255fc831201a068c2ef85e3158633b455f81a709ee123c7b64abf83462b0c4188abe99db17842f18ced13152afe55f848f0825409e25a8e14a047199c13f501f8926230a80ec0d3021d20c680681b1034611fc2de85df0bc620c443886ff0e3120c680681a90362068c2f184131ada20c25e8c3b517a214ba806c0e318c12b0e2ef85e10bc6230456182c11315318623f812098af27dc15982b5119525260a98c56896f177c2f085e31e1e03a42468491109d0fb62f1804103ea06f40f88617194609421ddc3bb018e0fb420f42cb929214a20d1c1a30596318429c900d1cb601748088c97096e0dcc662500d88fe038c09381b12019403e64b804f202131860d18c61063131fe61c836f1881318623f85b50bbe17842dd8c0d8362111623c8af08347407402e81a32022111480e805d0346404423f80e30b6a177c2f085bb024211e457881a90825111623f85b50b7611e481441a3a03a017c165847f01c618642ef85e10c2e178c6068c97088a0da41b98e13195a331409084b707de107c0d181fd1f463d02606c217203927c61b88c8490930f0c1a5477f87861b82272c5df0bc627c2209c5df0bc62122165d00d1cb6403480f847f2046409c165841309c6403c05644e38c32068c272850e8827186427184130a190b2e2f0806d00de0054010854506a2325c6068c6118fe1114165877ea01f403423f80e30bbe07f4807902b10be177c2f085e3136640b60748ae0a057177c2f085e30e0140a62f08ce50bc60afc248898aa04f177c2f08aff204b1244562502388fe403437fd0210dfd1c062488700a04318640d1818f0a1d21264cb85df0bc22b0c0748848959f213c0748ace9f87402c2da85bb1f8602b280fc05f203b11fc0718122a037178c2ef85e11e1e24f40ec901995aa123458850158922405280bc1af0631395e30c85b90bc2185c0378015004201ac0388099014a2d0422c83511cae1072239c3fd08e540562498acaa027010c19450118bc20ca2807c1a902413fc670880ad031a3fc2806c5df0bc23c22805c5b50b76062423b4ba781c618642ef85e10bc63bfc5d387a09d83160c7604abf8bc2178c423899501d22afa418c5e10bc6298c4bc80e910614026142822505a9401e2b490058a3e1192801cbef055a174a0e2c209038a38aa800c46f046d2fbe1358bee9fff0a0471547318e6232fa6adc57316c519ee00c867a8abb356c01441b9817209640dc8031047e083c13c855d03bd3f9e7f2820f1fcd3ff621785f508f13ede2f0860d1f6d10962f284d90849030e30d8250807b00f40614f7b9ef60c94003470d885e1c327fdcbe509223b4a7fccb7d099212547fbc04d071d12b621684ac9f13147c7c44ff589a20e227f9c57b0d8d3fc630c81649fdf09ac1044d7784d208ea2a4c5490c0135162ed8e3e9a7f34fc0a681471a8934fe69f81531aed3fb669583691a59269e472888103b221b20e9c1d303aa269a7f2c0311fc93fae010834e9fd30724119413d895204f27f3c66704f1359e0b98d669fcb083c02d4fe383b22cc27f0c09b0152107a1d3c3ed074d13e600b84f89fbf0a1c1684fdd831a04ea27cc025069d13d627a84f88387070c13282089fb707c43ad8fd98516012c15144fd87d60f7c27e4fd78ada093a4a8cfd7138a0afc4a84fd785720ad44ba44ff89b213fa7eac04f03ed3f4e7b0802901da0a8a598c5d9166216942d1893a935b178c4d64fd18c16159c33b4fcf81fa0a9a7e6c2f706253f2e1a084911f933b4c297457d951a15f417842f983420be41884fc787460eb2601c60d18053f160278f869b1f363c7e282b3057a27527e2c985056e25827e1c6cd07de11ca7e0c06f00d6093439d40eb8196063c0754fbf80de0994056411382fe044a632c4c318c93ef630482dd1ca13eee09f86ae8d3f15ac34f4fb9850a0b641684fb7898618727dac1a702493ece074844c9f63179c6f44faf850212fa59dcb3b0bf537fe2b68598995f391c0fa4c5d995e31720abc2e302ad37e66ff8df8922309744884f898aca3e2235ec0830d7901ee05a807a8f23130c3c84e538bba394a1e7c5ef0e69002602a8008879b0f3c30d83cc961301945844fad8bb238fa7d5c1e71c553b060668ec09f53073429746ab89421aaa7d3c60905ba38fa643c4a1190d3e960cb84fe9f4701ac03883d29f4301b403883e49ab7) (ReplayFast.packedGroup 6 0x26060ef8d291a6e14dc69c8b33157e34b41f485cd9a3e01940bb80d1045e2b9229fcf9f0af215042e680e08a7714ec29f85d2845f09745968d3881d7083469240bf957e34b44d08d2307e2032c05f8d331822140c2118d37045e349410689a11a4602f42ca8d3904ba0fa41178d250b16032c02b80d71f7e349c033823f1bdd02fe69b80bf042e398a05fcabf1fd902ee05d80bf01d5221e0e4823a815302a404d842283bf02f405c80eb9a46268467040d781ae26040758d2d03be05b629c821a81d726044438e6501ae05b469481df19c203ac692416d82da062c0c78d1f144a30b469a48878c72221c67089819512035a443c0d71a6e0854692830781723f920efc2151a6d03ae05c830504b63f9c11e823f08ba349a06bc0d71a6e077c5968d391a3e14e407540d79a3e33846038d23030e34a40c48d35030a34845968d3907d6098c06b41df8136029c4c040eb9a5a0fa404d87d71a560aa41b38d31045e349407583071a51035e05c80d700ca05b41558ae482230dbc69640eb84d62684691817103be398c0758d2b1a6a0c742348c2f022121ce1b38d2a860f0aac4d08d23060e0bac0e68171110e1c6c69b82170622096c10688730e7e015c45881d91d2e0fa4536488793420c441068a89110d2cce1558d1e934334dc29c89a11a592cbe1b78ce0965b14dc69b497d86de0dc469885031a650f660b9825b0c9509f602b83d900d202fc1b38d2b00862b3c608864b0ce21a140ce840b061e09fc13e820d047a25f46924acf84ba29b20cec30f03392afe29c8d369513085c69b4a6d8a6e34e24d0c217023634cc06487d706d234aa4c0cbf500c10e9e1db83a692fb084c3ad495d88ae1bf43d24949929234241b78dc292930d9c1b58d169253335c4d4410f8ada043a176c9ff15220bb4526447188e211b42e9487f9252242c176891a8f3f0c245a8476d94da20ec07489828e6f1cdc3cf80e90ed90d3602485e1069921262f0884890970134082483188be13cc25347d7808601823c7c10516711d9602490108ec70b8c66345098a1219b23acc9e714620bb453747578bba2f1a393c36f06ce3432376c02706a11b8e0cb87268d4710bc76745ed8bda1d9416d87568d3703d477f46998812140232ec429090a1122314c06b00de2d322f6c2d905ca1d622dbc07100de01b422a82c90c36173422c44558c1a0294050807100da11522bfc5690d3515e62e285cf0a8115de5bd8d54895f35046b9814d1ab104b621684ae825704ac09686288ac701c403685c30bda13041f241df81321a8a009c0130ac6077a25bc1e71eb9104e2f2829886c7009421e86e31fba0eb214cced317c106960d380f7120d043e0f3824e8023043c0d282c1057e004407186190bc20c6414c8f0701d213940b587d085330044071810f05360d8a0d2c10f05360a6400880e30c32177c2f086170bc6104c18c8a7b151e29b40d280e9151220ec0b584e5068212dc023857719161d8c1a88027193a2e1c1a545778bbe0c6430b840b1532167c10c811c896f177c2f08a6d151e0d045978e2086c70d8c25b8c4a89cb328c08e4413821e0a6c008841301c612de08e821307d9104e1878c12834b18642bb410f834a00440d180e30c32185c2f1810f023a0fb465185b7189605ac12a8ba5129230aa087c3190c2e178c1b1859f18563314667830f093a043c4c04363842e0472113c34517c107f65b689a1198906962f189988023104c0fe80110bbe17842bf81a515ba03a442d81a715323fc427241a5802207f411384130afe0a6c2ef81a5093a3fc42a58363096e069c2058ef2896f177c2f0840b159d0d8e10a8c40834b068c00881fd044e15fc14d8ba701c633048058c450b1a334c1b181a50af20c4c10a84b6834b177c2f081a5035e29b4074883a86c7089c80581a300222e9c07183631d5e15e2324cb2d0cb915fe2f185df136515e61378697015a0ff4628441383fa15142db4363860a31da113c011174e16e42ef85d50c2e178c4cb8af508260a6414d8e6b15f2089c2bf857d1c21089e2ef80110bc6265c55f8a7b056227b47f881fd8022177c2f181fd132e1f5c55f8a7b056208044f641fd8c2e167c00881a303fa0a6c667811b18ad07f62ef85e31061043e205897c802315e4008810f0bc62612087c10f0b1607f47f885e31f3107f608782c30af2178c11381fd1ad9089e0d181fd0bc6333c662840b093a21ea0fec1a303f9043e16185790346185c2f1810f0b3e21fc0fecccf0236315c0e6821a821f15e42f18999057215e42f1810f1fe22572087c5e31f32185c2cd85730b6e0ae416185790b7a1c640fe8215042e0d8c0878b470172089a087c61704aa178c34c80d3021e389431f8c550c922cd21b1c18700d603141b186ec8d33185c2f1825516f2192612288fc844f2d1c1138bd68b6f177c30b854b0a6e166a2bcc2bf056a00442de85e10af229d44e7878f14ce1c64074826b106e0694324457983460a6414d8b308023212c1898187060606c40d7857905ee3e840c381a30c3216dc2ef85e10b7619240368071014a00447ad853d0a72403466e4649830e068c30b80ad19da0d8c2cd8ff1201915e642585b50b7615e408d84771efe11e22bcc6171e1e15cc2cd85df03460c0c806854b0416068c12e857916662d845f480b90d3218e43208e650c5a085480e82791882)) (q (ReplayFast.packedGroup 6 0x7c40fa856d17ed165e1a0833f1541163e1688fb905b623f22a9c48709b2392229fc53f0fce0b5c3f2453f85c20b6c40b44ff8bb61d1a25ac13b028206341d642cf896a22ec19e82ce8973013431b44b586820b3a045c0c5011502de05c80b7061e408a258c20f026512b604c80a103691146741872a886b0dd468e40db81b6386a1d9c1af1be90a9626480fd08ae174421984351dee0a920e3c28b135a071a0aac56d1f6d01160228e8c82a30114043414b82960544251849915fd05460a584cf02a2128c55d415182a2052c26184c908fe055425184051df22c3a0aac4a316350546772814b8296130c58584cf156e132458a847f09322bec2028424829712d40a584cf09863a240a884c908a2113c5818aa908fe12642738aa70bca136421684250bf61c5c38a871f0dba1b6431384b908d613fc0a383671ac1054626484c3099e2c0c2eb847f070a10143b18a8502a22e5c61d415185ba290a0a5c4b509863a240a584cf08fe054472882dd145505462f28499154d052e2618e8902a210140a584ad160d0546264861b02a2100c2038b19162614645ee86f10b8e154c2b9859a82a313240a883b1067e2c4a0a8c5d70c06137416e8a488297130c744847f080a175c0a583b302a2169c2fd8e510e3e0554700415182a230ec0a48efa82a305540a885010dca12c20a5c5d70d861b0430186cf0db61bac26e85fb0a02052c2d384b0896b2164267883f0992214420284c3109a0e1442a84ad867e14645e9446392b225ea1fbc48f1ca10f9e1e2868a87c710242c743db8ad6379a1ebc60b0f050ea62b6859e874f0d2462943979fb21a9a18ec5a70b461c1a184c49d04020814353830908720d8423c430984fa097a17ec52106c2150213ec04b0082048a12fc02901da32ba11fc56f04a908be2648514845716346eb41df89b22bf20cec18d05f904de2e185d1055d044e4a483751a2104461c286df095903ae19b829881c30a1417381d920120894641814d0539037e24c872081af121460040d1866e3ea205fc5c5106502ee0c784ee80d3031c042400f84de2a4a006c3970ace1b1a004c009023a003c0068a4e805712242478a62801f0024670800f1a622afc088400f9a6e003c29c8d2c801f00ac136826504d634a412b80ab0012338429881ff040e080c0348d2f0176003c7c483a680d334e41f48d2700ce0024670837f0a9e0e04034889106d634ac05f8d25049a08fc43540bf83be00246708053009e07cc11e88a1060a0bbc73c406980120844670402b8012338406b800d1a6202cc6978abf1a5a08440068d3101ae0dfc0158d3507e23efc0568d27165a34e42a7806907e20024670897d084501a65968d371a4e077c2c5859704560e1c69282150e9500ae5968d3901be09741f0806903be0024670805303f206cc0158d1e801b34dc29c800c8017096400540bb86d634aa007c3b7083d00366968009165d002e11f827a801334dc0708d3901a2038469c80bf1a622684691827d1a5e0fe468f800d01ae002422f84691a6a002c0328d21173612d436284e880172b3c68f80551342348c0b880bf1a6202ec1ed864b0ce200242348d3508be038469c827d1a5e0fe406b819d09e613ba004c9a11a46347c05f8d3101762b3c1ed81710012002c0078c3080172b3c68f80bf1a620f6c4d08d2302e202ec004800a81c32afc69680bf01c234c205fc539159e077c5968d391a3e268469180bf1a6a0fac0b88d2d01d611a402180091a560c741ad40eb8196085c03040e19342348c13e8d2f06ae21cc00680431f0e06ec0758d2d1342348c12e83db00ae02ec54480e10c5a347c0b8830f0ca20c6439f40e19342348c187891081bf05fc68f40d18a6a34b2057c41f0996108a00bc56904a9003606b801d004a2afc69680e11a4200341eb83e907ce0f841ed8d391a6a34bc69884b5074a30d41368f40801b044c69a801704ca349c1368d3900ce08bc0ef8d1f00aa09ac694817d0ca6003406f864b0ce202ac06880d7015e348c184868102fa117c1d484e881bf03846908abf1a5a12a425a83e31a5d02be00b82651a4e019c11781df1a3e01541358d2902fa194c006826d1a7202ac0898d3501c2348455f8d2d015e117c2318d330a0a04dc70a8d2f09520f8a057c01703be347c1358d2902fa099469380670a7d005e0578ce101c2348406f8025002e00740118b7716ea2a241048f750a6234da057cabf1a5a0dbc057413787ee409a057c1131a6a02bc0708d21157e34b468f8055045e0344012801d0046035c69886cd07e2348c0568171019633842e6845f08c634cc28184e9095212d4697806906422ebc09b825f006600c41c58d2b1a4a0ebc64f45cd822634d40708d21157e34b468f822f01a21a04034836b1a5e34ac25a84ea815f007406b80af017602b41f88d308227077c0708d210b9a044c15486ef1a4e019c68f817f157e34b4234853f845e034434041139a3e05fc55f8d2d08d208bc06881130cc61ab40ef853e8b9b077c6948abf1a5a034468f8b330226198c356817f08d208bc29fce9f0017002c1ad443b8ab235da149c3e71e8503860948abf1a5a007401180d7130209ac0ef853f04120aa414980e1087e10ec2e683d707ce02b47a28d348a7f04a40ef8d1f02ee019455f8d2d00aa08bc5968d390a7e2a241f4821519c2192c69286391fc9) (ReplayFast.packedGroup 6 0x2a8418982671d1d0506189814106321b84128414184ce1ffa088c0ab0601024e72d87ed0b8a395414785d101fa0a9c410891307220e247fa8c530932130c0a08111155207ac0468425149628a44148a351482246419f840509b201d46a78d510012024c69f442581fa0a9c08887ed122620847238b53039a174407e8c53072211fc24c8389098617fc1478425143e11ac77b4425880a10922ffca3b14421014374446b8bca17ec38b86dd0b9e17442358de106ae0dfc19a41118fda174407e89130712130c1c8849908fe314c41085c51caa0a9c0e68e47144e17fc2018425149628a451a8a41067e04442978a510de21b6c474837f1bc110963748a3b084a28ca374c7271376287c2f386e88e4f17942128a210dd30cfc7e445ff8fda174407e89131fea0a3c1c484c30282314c41085c51caa0a9c0e6872701fa0e4423f8c531c8e1ba42ff89bf0576227a374c4050dd226da2ffc0fd1c8e17fc5b3833f0dd30aec44d45ff944626dc37483570bfd1c9e5258a291052101419f8bd11af605346af4687948a1a1c3938d14948b346c6e3836b1b9d289e723841b0a9629145138dc716ce0aec44f833f11352d9e4db833f137d289e202840b144d29165258a29067e10146e3491381fa1fb42e285cf0b9617442f0891314732aa480183128dd3124c4db89bf1f921ba42f284d71db626ea511c5e705763f2444f491381fa0a9c02788211c8e2d4c3f6828f169a244c01480fd066e1fb42e28e55051e17444a48325144626f448a8a4b080a208c5e084930bae01d45e38607173e28ec22784b4922703f4153804f066e20847238b530fda171472a81cd051e17445a68913123200a44a489bd145220a4202807517a1244e07e82a71c8e2d4c3f6828f0ba22d3448949bd81fa1344329c1a70ca605aa489c04f066e07342498fc5005225244de84050dd2244c5e884d709a23dbc0398168937b26dc2f38fc89227124c2ec852f1f9217f42d185e709ba23fc174880a904303f472387ed0b8a395415381cd0ba226f45238b670bce0cdc5228b751f92244c19b847f0e661bf451c88210c0e0ba47104b7581fa1fb472385c51caa291c5ba89bc96cf1fb407e8e47137a171472a8a4716ce2dd65548d8696cf03f415387ed0ba2171472a8a4707223fd4410847f12260ba452281cd16612d3614687ec8daf0b9c36b4b3389a20eaa2bbc11b0a2112be2bb84af02a6051c69d4b2d9b66268a585c2d9121d084e0dd804104262a4c5858b2d04262cbe7508318965b01040308f6513592c7e6e48dd106ce375236bcfb301d21b5a585c0410376084c0fa4b0381420bfa431c2b910c515762fa8479182e17242e8855c928f09c413b894695ab17642ed8ad48abb3c8c2ae429380ca0a4a53dcb03161629ec15d88ac96170ae415b88d49607222c4f682c3139126b62f988b185160aba21fc60d0ba610f621f843d0051087e17182dd136a087c44c47d18fa227f444782c3139d1f463e888e5056e2a3a3e8c2bb057222c23e6c7cd0fa2203415d883a8fa30adc16188128f9b1f343ee82b90fa10cc619889ac95fb184c5d6825095cb3a1c52f49d1890a123c46748ef8576274245ac8ef10da09d445a4acf8bde395255fcabf05be0b9c4164abf92ea0b8c3fd417985ba0b6440341778c12295a0b7c16f02ee05c40be8d7482df2afc0b781791ad12afe6b38d649553079c1534aa186260c640d7800e8a4f149429380fa9527018404e82088fcb0b643f24a8990de29b64418a4f83aa075c47e4a43886e11da315c2e9121d07e6033825903f1055e3158156944b120c7178fbb06f528162ec8fa693f715145c2467d80f6398433e49d9885e037c24c891101f60c8c1c749a1802a3faa4cdce630249231646287389303275415d88b692fb161c36341e992e620ac0748a3083c307840f48028816302c45b347ad885e1eb243ace85057e21d24bdc4150b3d25be65c824c92d325444ec4827962e32dc42d46d78dae0a72402c9a513f62c7a3ffc5c50b7a172c2e888868fcf201416c82e7104d1d1e66587470ffd12d625a83e48e8f332c16e896881bb03740a0446b8bca10b426c85fb1e6a11aa34fc5e10d3d17a62f48a088bff0dec35785ff0de61c743f3411189b2101408840fb81de03ec01446a3819a1d1a0a5c4d102950e662f086a286c70e641b1457d8aca15f24acc3e1181d255e2b78c0285fb17c417e4949899e3cea488c4991ff923a62b28ff2917710bc7fc477f818e1dfa450c5e3185122462b28f6290e715b412a486f852e21ba061c1f103ea06f406146e1818a1b82435c95713352166265851483ef012c0fb45b3830216ca089c11312920dc41b683691a0d044e089885906ee0dcc68748599b760de46824113822636f2398c345091e1cc2426c0fd01bd205e2eb872b1ca2193c2d28bdc8dd3124c5d186e70dd21bcc36787e792de2f723c1c63307c5171e2b685c704a91c1e2ed87068ec704bc790474787e6003a39fce0d0a511c862648c868227044c6e546ed809e1bb40fb46ef86960d440248e188dd732cc37589d1057e2812375c2b1056a2a62372c96d1c15018e031805311d11b7e2f884788a47147c291823a8db3133c1c746c18a1619b2356c28505b20a72338cf511c55198e0978fde8ca700f408e4651839a3d72325c48d0682385a301c34109fd173619b84128b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x89611288b3044a079c7e78fab0b9e27741a5870514a617142e88aa901f2175c71f871714522a1c01187a30bf6179c3bd4a8786c23e346f984df1e49277611281e71f9e1c144ee8e5b1451277611287051cba294c0f38fcf0f2339443c8849109162772522c54512de14e410b83350776044a510c21b19721afc5dc459d8a8a167250fc56b0b3d287650f8e5094070d0419f8a1c8b9b122c2e640d181a20422485c1cd1bd1089610082248f57028c58142a58c1a2d0421b8f3c844b089472e8a53054a002472886b789164092152ce5d0d6e122c2488a1f0f560a9456246b794a63942112ca21150e396c4778cdb0d6e29141a08a031386242c75f8224950f124435bc8ef13ce0ae472d8a6e844b08944f986b71a8529162f385fb0e2e291415c8a96948b1bcc5f28e1e9443294c5108a2994a63c4c72885a70bce37344f38ead13fd288624c800901fa0a9c39181cd066e388454389ff09263ae2355c0fd1ef21aaa50fcedd1bbd03ce0798ef7054d28566a28a6280473d840114915922a23d416d8966922b0b94585482381ee13440b247ef8fde208c17489148fdf0b6c16e87ee93d727ac41182e3142922ce2b788b293d70b5c16e883680473f4c0118f4c91df03f45be48b383ce32e41274893912623bc45947f783d62c023f0ce750fc20b6c3fb4995891e12144ca49e393c612144f54903913e240a491cb6f0cba2baa0aec15d023922662b68a291fad221644c888490c3291450f47cb9442248c41b47c98f960b9c17287c88f971f2c1748860962310dc1d68e7f08e923e63d282a281ff3e1447c40f181fe07ac0f180f081ff38ac15380ff1ec103c67b080f1054523fe58882e105ae23fa588c9b505b62402582c2bf1391225e44b89808b670fac2d9489985760ae444c4af59452093a062c0c504a10b561438225025e0b52359c56f0d65194e26880f70ca50d6624c842f099e0d6407d80de95673d8407982a292470ba449147b98f7227da223c5ab088d2ac64e482bf12a92a8626084b48a13142418c4a6585d20b943fb4a4585ae0b8448a459d8b3a0c4a521c33d156128ee2488a6693a30ad4755459d85f60c6472d830183420c0405585830b390eae4e883aa947338dc21044e1898213842884a358fbe0b8c45b4a338c1228c2015c02b14e612145324a299c4e0942513c1231d4204821d4cdff07521a8e35183129447106420880ac94430b8417187ee943f248c16d8a14921b0b9c66f48bb8982187229fc53f11760b74174890c93d30484092803f1bf908be25081b1045d275e04d809f09d926f604d8f28937721bc441481d85c620724dbc84b023925fe47388c1858226a22e9c3ad0c32174a1d5c8c10912230a133c2670a45040e30b859e81e7040c0794347899e0d2422b838f068e03ea1a4c4cf0866378c07d834907550f96277818d07c91c6e127871b04a122ee171853e8f5b22ec3d6497b9fee115a49ac8bb092a1eb61a787ac922710c448940f381e600a2489c5e10c1a3b3433a49039d4e200244fc2e305ce25fa44dc1cd01c61ab2332c28b1c8e1994715485981b603b479e459d8b3216742b5866c854b128415248538ad625ea410c4950f5920461748fac8fdb137c52147e9882a216235bc37f0d6d1eee2b58c148f730ae47ab479185723392399c34b06691cbe2658be68b0f16142c380ac87eb16145f983f50d8d1c9e12881bf0e37011c0fa47038bb22d6a0a5c04f1bc5002607e800902951bc607e871a874f03f47234291874e0a42374c09d1c0d13ee08583808317062c27d42c99cfe0b22370c1cd0a551ad61a286b50ca91b2607a89068cef15bc33b46c3868a1cc435ac5a50b4e2e3429446559d7a32fa328c4d31fa118be6028aa88bff15bc041825289b719442954425887a3f1c01443b589321cca1d2c4c501a90e263038df086b30d1c36c40f181fe03c2177c51f0ad211741c042498b4616ac59d424786322f540c98c3e8447040438185d108ad07e61b58d908307130c3974141866e1e42095c083047d04260808f791fe903862ed8e80812715b4389402f8de21bec74a862f0c7a0382004c7ed054e09241478ef715520a9c0f587ed0ba225244de808d0636050424c84a3094211fc0e68e470126082c1d284250bfe27f43dc87bb16222acc57a894110a6101403a8009005e0cdc1c484c3160a04bc387402f80ea10141da86c30d921954317837d06f6091c0178c5506b2096405c82231d4607e409584db05de065408481828bff024c554814109460a9c3f685d1129226f42128609039a24d455d446b8c3609a2212c2db05ba1fca1d2caa90fda17444a489bd0282126425080930c12391c2eb83a50bca179c4f489eb13ae240c4088405067e2f1a1d2c2a715521fb42e88949137a050423f80930c12073472883a505b60b743f4833f0fdd0e963048e5105b60b747e487ee829710943f685d101fa0a9c0a5846b0711052e212814101fa1fb42e885c50b9e172c5a682a70bc2186c26784c303e6006c0a58269074a0fe4055823308c911ae02786b4884b17843f685d10b9617142e780fd1471092607e8e4716a5050607e8e4716a603f43f685d10722115c26786fd169a0a9c72385c5051e013c7b98fc50b9e050412482150a8109262128249062510960558aa084d30bc422c82691fd1050630d804f0b9e07cc0a082f108b2) (q (ReplayFast.packedGroup 6 0x104e16f896087ef004c4e289cf129e087c40682e7067e3a7210fc9cd0d86271c34789c91dfa122410f438f8e2e1b3c379845080270ae400942d580d60942009c013152d087629485af0895004e15c801281af01bc035825280272a444b6801301ae053c10e8a6e85331ae447c421d8bce3fea0a7c4cf109903ae24c842f0db1035e15c801301d6053c06b822711de18142eb853f09ba17f4537821d14c1089e24e81a901ea1b1401e811e843b089c548414f8572053a06bc2b90532035c10e86050bee175c39582bb0c9e1bf43e888ab044e22a20a7c2b51309035e16a821d01d6004c2f380d7105a17ea06bc5e70e2e0e3c37980d71ff61bcc06b85d7106e28ec0a78a80871f127426084df16210b5614c84b713010a662fb8969043a179c4e885f70e02087e19f8298843b0874075801310420cdc4778e9d13a1087607580130d1e23bc62e416b85f6001a075c2b901d617dc7ab816b043a004c075853f092620d449086050bee175c2ad84630c8603f41da82d4843b0ae407580130d1e3c420b5c2b902d6087400980eb0bee3d5c23f85f701fa2aa439183371d3a1f420b5c21d02d603ac15c821f11b2123c492421f8bee03f4554821f0f99087607585f70926118a0b5c2b901d605ac25b821d091e0aec457421d896e004c34782bb115505ae009868f01d617dc231848f1c2503ae2f3821d071e004c0b580eb13d5053e09f814f16dd03ae2f385fb0e2e37a40e68655093203aa1c7c6050bce39440b580f50bce1bd42fd87170de6136a0b5c16b0bce17dc23189d11c261cc44a8416b8bce0874009868f0bce17ec38b86f302d5004e15c8012868706a436440eb8bae03f47ff80ea8673122c42040d1932a262c244898c802717dc00980d105131bf43e840d18512004c06885e70bee175c1a183390e2e17ec24283498dfa29ea1a1c2bb06850ce630283390852207450a43438dfa22aa19cc5190c0a1bcc388852b05021e020a7c6dd14ba39f40a78f148513004c35583f6836f132407e8f7908ad004e2f385f7002627447fd8e128027274415a876b0ece1da44bc80d10ff20aec1fb84c9094218142f385f70bae122c2098de90bf60cdc19f834306721c5c38a838f12d21bcc1a48427036e0a244088012884f181428c85291dea12fa1fbc0d10bce0fdc15d86571bbe18142fd87170de619742138a1d0f962f9440c44279bbe17ec38b86f3099a04fc3028427143919762fb87d117ca22aa32bc3f71bbe03442f386050bae17ec38b86310a7e38fa318c0fd0bee2aa47e7890b0fa1133653a8be514c5109e55480e30cba23621fbc0d10bce377c15a87f90bf61c5c2eb8fa712c505ae3f7890281d7146430286f30e222f842138bb681a303440d484cd01d603d40b5811d0dfa328a075c2b501a2179c4bc89d1091617dc7fd8e1301ee12840758b3281af245c53340d18bce034401582bb0c6217ec38b86f3027e035c43083f681af0aec06b86318bee118c37e88ae87ef18142f385f707ee384c53386e1054d035e2f380d1005617ec38b86570de6035c45986f50a561f8c0e68f5d1b09035e2f380d1005617ec38b80d70c6229d206bc5f701a20aec48785e7005617ec38b813f0e2a0ad430285d711a2038c37a882f01ad243e70988ab01ea2aa448749179d322962459c13f10c3038c07a82b512ee23444bc463194b63af453140d19bbe179c068821d8bf61c5c302863081a3179c2fd87170cae1bcc07b85f70dea14646f48be101a2073419b8d85043a3a644b446f58bee21844e88aa90fa1024e30684c10125034606886f491433d84715483984e224da412c273123d1ffe2b6809d0ffe093a06bc97912ea035c4bb481b85c60b7c3fa42d594fe0b5450947ef9d322afa3f5c40b15551f8e6f485190532073419b821c8f470b8c16b880a8ec70b8c17087e28c5f177c31746c3891e1b0a1d2c60d074917a62f285e88d7b0b6c532422389a2088a1b1c4c506c51ade2eb8ad4886710cc4a445a18c121d8a184c5f10611097e12f81f488a3176422845538c0e154a110c05304410c762d0831c838f178c0e3462f968a228205bc211016d12c601884b087b302f41ec462b9f262572209c48b082517fe05c8fe68a4303347e142258c5e24f210ec5ff043a1af2090c201044a1bf400481210c56148472d8a2d05b618be2488493125918ae09086fd00121ada090c6fd1cf61bf40908225001218ac290c6fd0fee2d4c0118361087217c4317847882431bf400485f70a4203d40d38e5b094e0482290c6fd044a0024290862b8fe218ac4ee87ee8a431bf43fb8b530046148400485f703ce3eac72d88b30f461744253834b148918ae3f582dd0c551fae40d82db0fd51fc63f882e905b620923f8c91705ba1fc23d1c1e71166288237ec2250f4611fc41c853f1066174437e8491121d20e60f384b71f9e20b624888d8903b31bc40e88388f4708943d1853f105a39347ae886111fe07347d847a3844a079c25b8fcf0f4623644f589dd9ff6169c756490f921e247416d8a0c921f0b8416b890e920320341748900905f146441749b5936a0b744064925906a0b74509483998de283a417c4291f5e3cca416c82d124a0b6c50b482d85c20b5c48b4819923a0ba441746558ef6195446c477b8ef6282c16e882c8f471e8c50b82dd10711e8e17182d710491dee17182d71031) (ReplayFast.packedGroup 6 0x132411d44fb86961a1a202caad1572101458b423b84762d4c00484db0836021427d82a7054607ac1a58f6106c2085434344fb96a602142f184fb00960a7c0f1885889f702142f88e2b0436174429c84fa8477150c15185e30b8a174411d45438012136c20d80f90a960c6408b843489f731b418c44db810a178c18c84df0d4e391c1cb828b022e136c5af82011fb5137e7b6831889b706ec2ae80db0a75123e0278574886b196433f84348827123c209836b06ea36ba247cda719f60dbc6d243998c16147c1cc4435886a123c1bb83731a35123e68683791b8d088e29a859a810b39ec042414b89120d2c4d0867b0202088c0a58456886b372421a8dd489131344269834a88cb1a8c18c441399fa0d9c67f4085801202121f3c48900e20c9455943a987520c621dcc557091e187c67342999ef20e420cdc4cf07a502160cd82a7175202120cdc21301090486038839b004502564be82330d49021604a80850d4e2d4c3db8299035e06840ff80ad02220c4a042c0950fee04840cd8e5b0f6e129c578808505322d4c0d781a100460c4c292826b015a161c1af83a10a82316c2e187328167107c1f980b3014a13ea0cdc215012b066c04a4279955a2ae456e8895162d025609080950bc60f5c18c81af036215942bd88e904f2166a1c3cd0b189e344a180c465070e01c408541ef822a0a9a0dcc04d06a1048609081ef03722ea472d83190626391c18041b983de0ee418c821b1c560f9c35385c5059a0a5c0dc43b9824207bc1f383b9040216721f3c2a30b8a0b3408e81b1094e048a1dcc12103de0c64025875b07532d7c1d4427987723c2a0f7c1ef04f22eca0f7c1210a8a178c0f786a71c5617442e585c504772fbc18941ef8826396c2538123009604842098e5b094e2bc40f785e306260c640d781bb04d608ec29b81f31d8e15b412883e71131104e2a18120876709fc333805a824304845d982130241066e5978bb28243396c26f80950436048420985cd094e025426f81e719a2021420987f103362c92042c1e70fee082c181829705520b142b0863f09b60ecc04244df9cb6137c1538121180a19c420985a7163a215c57c8ad914a20d04214860905ba2cda26fc5a7039a048426f85cd97fa025472d87b7094d066e6e68e50812b066c14b8bfd012a1a9c153854b03720a6225fcac1164902560cd8bfd0a960254092419b897e066a2bacf3706a1137e57c8ad907ee2c721eac3d504591206733831282430484213c213176509e610c8b2e8243048413c821b052e109c2fb81210d4e0a9c13c848103730c0c0d8811715e234746cd81b90386368a240c5f70533396c253812484f3169c2134121884e17dc2d384df024202560d884a715e2347404a827d0eb5025610881b1034208f40f280951cce070c1048299015609b46bf8e050902228a04ac0b904220c0c14b82a9058a19342ba8d710d12198404a827889bf049421385f709bd169e2fb81210a95137e72d84a6884f396c26484271635136e68e80b11aa5110649784411281133667a8cf706ce33ca264c4c9054e301433844c98f6e17ac71c84bf8632045c1898e471ccd123e1ba836b1add1226026804f054d066e60282a68333066c0c88367033112066ed858d1ba9063e0c78b1888a3173c19a444186823a2c5f2442795c22bfc59184291e61077e7028318831f077c586411181563a3a05dc18f022202ea209c481197a2b321fbc3411e5a33ba1a4c5db09ba17f41a085290b5e2cda1a1c33d14490c1618e8e50844f17942448e508027004c73b421f8ffe021c4394013802627fc18280130bae087c69e89e6843f087c1a4896d060a004c1138343082613344ea4227843e004c11384bf099a0fdc4e285a70bf23aea113c22708250fde7fd84be869325b41a483050c0a004c1fb89cf13c6394417084cd12090fde009896d06920c1410f86050f22109c0d480f51eba07346308de886870d0c47f4305843e1aac65d8013043e0fdc18286050bae3a7471f83370e2e208455885e51cbd0fde250868f01ee2ac42e68b3285130cdc075421f92da004c30285d7043e23fc395864f05122f944b684510026271c16183f6843f11444b6821f002618142eb84c909b6123c4e689f50586146474e84df111a392c22085f91f5e3eaa247c013043e25b422884c909b6123c14484df8c0a3cbc72881cd0b4e0a9c071870689b718142eb89c70eee278416188890aa22aa425b8fab0c22038c07c880f13721b8c7b0836313bd132625f84cd139a123c26444cd85ae0b0c21384b7110913264ee89ce897f271c17182c3101e12dc444445192da087c00986050bae053c1a48ddd0bf618c438b88ff1c7d0fde00984be869317942fb8348860b206c4a782e71019087e1fb821f051317dc144421f87ee004c22883050586181410f84270bee3cbc0e682a701c627dc0098e51063a12fe37e888888a3004c1fb821f084e17dc1448f2f039a3f3a213c7a31369104e3b18900860b27344e289cf0d86271a10fc3f70026175c07a821f08260b0c4198f5d0502073479789bf111e2aa448283050395104e009821f07ee0b5c47f84b70586221210fc9c5043e273a1fbc6050026175c1fb8413103613742fe84268827104c2fb846312a232ec3618e1288270fdc00986050bae1a3c209872b0d9e0afc4aa8f011cbd109e4a88e991975))) (q (q (ReplayFast.packedGroup 6 0x31d45a7837718cd023604685e30c2a158c0798570811b021417d808d05da037429f855b0c8627fc42a8a4d0cc62c1a0dbc4a51dd10536059808519b62c8a079c023087a00942ba40b381e602bc35580850a7e02cc77485d900263c7c39586d10c9e2ba41cf8b930bb20a9c71580e30502087416440f3815e1aac042847f093a1294059853f00263c7c1cf8e9d039502ce057814d036e3ba428f87f70bc60d2c13481e30532130416882a301da0a9407980231c4602641b280b30a2a045408942d18c1617442e2828f05a10a660e680850a7e3e2c53b829884d302140a68ee9015e06dc2ec851f0c1614fc3fb82a71c56038c07685d10b8a0b447c5872b0da209a414c84910682112c2158b0e8533279c0428e1f15c10a1e57484910eb109a61a5853f05f60a64574839f1b51053628f8085015e1294250847f0a7e09a40e6814d0c12168c0bb8a031f9105360a6839f1c4109a604280af094a128423f860b0a7e1fdc1538e2b01c603b42e885c505a20a641cf855c844b0d0410e41eb8c160a9c71580f90ba217142e78268815f1edc05741cb95b22ad47818af882af292c4fe8b1d050e072a079c021004a147c1d1843d096a186c20f40af82ae073404280f30a7e07ac057822486c7169c1b1801d1fa508960bb86b7164a1cac591864f19862b82057c5f9015d07ae22080ae81bb18245c5882b145601d448d40af810a055c0e6853f01ba02bc2368b24815f021406e8ae902ae03cc17d80af0696106c0f582791b62369c1cf901883d7021429f80f302ae07340f181eb01ba05dc05783e708360d2c11284a687cf145c29286050f7a3f4a112c60b010a2ba417d85e3088a055c0428ae901e60bec14f8b2307ce0e7c10c8daa81bb02140ab81cd01e614fc17d8013044a02bc06e846b1e1231e2235c41b06961ee46d48db1029a136c2058494815f182c0f581e30bc604842b380950b9e170429282a3097202bc7e940958ace025206ec0f3094e021429f8157039a004c112834b0836147c04280130c160bec2f180dd088b0a8c2388119082503760ab8ea908fe03cc04280130c1607ac29f82fb0ba21714147829f05a23e2c06e814d07ce046c45c885487cf07ac0428413023a12b41f3422585da3c24598415782ae38ac14685cf0b8a0a042e585d1054e038c04280f30a7e089435b844115d205dc22282c9164a072c7848602888b021457480f901da0bec2e6826905a211ec7c38b23073e11146d4439f867e0d04551422582ae38ac2e785c50502172c2e882a701f203b407180f3073e05dc0428ae90a7e1adc11282c90e56193c5928be5164508960428ae905f609a41a5841b011a09e46c98db11a920914112439f810a14fc009826905a21ee414c42d18bc60b4403883a300450b4623584b482af11fc71585cf0b8a0a042e585d1054e03e4071808501e614fc1cf86b708822ba40bb815704d22c9416486030397292c0e5894085931934497415781e602141538e2b0ba2172c2e285cf051a129c1cf844102ee2ba435b8119050203e4071853f05f6178c1a5855b0c8617e42db815702520b2423e8413096638d404c8fd2859311bc164415785a2291c4148157143112ce23e8335082612cc30845b781e60e7c22085f91f01110604285f900250e7e07982a701c603e471585d10b9617142e78119073e0214574847f050214fc17d86b70b6e09a45928b23088234f432645b7854e04641a5841b08af05b4209439f810a004c134841b010a004c253847f0a7e0bec1a58299073e104c23785b707cf0d84011439f85da18c40a642999f160a62134c5e30242159c13442998bae38fc38b814d0bf60c7456b414d902e0d2455240f3810a0bec07e8fcf0546078c0f585d10b8a0a3c1f38e5515d2115c0798433073e3aa406e814d09320a647b98478829b14ec2738d791aba35340a6885e873f10cc26185c9096a0e7c64a4457895a23121f3c0fd05460a3c2e88fcf03c60214009865907ce11fc24c853f0cad0f9e15185cf0b8a172c2e885e308ae0a6430d83e704d119665b585c901e5195e72e8f8b1ca10b8617482e11075195612483048c9b2b640e58a2e8c6f1ad43bd463184921d6230fc01315d1035630580d48c2b183445d441f88b225f411940b39fc2107c055823301651846345821a8c0b176449d45f988ba3e222e6c56511220bc22e4c02509860e8c25a45c38c0e182452045a786c6131422a80288b3b2bdc3e18b068aeb0e8c550455d9f1613fc57043818a4a0e022abcf0508b5150e3048a4c8a772c6c58784d915fd00fe01f82a6884f093412a8569110d0216213808489bf1d043a4874b14021d0a26dca4315a51256565833d15550f5619f8341153d021672d8084872f125441083230f5908ee30a860d0c26182c0038f7b07a9021611d85cb054618342df85c9010a0c4c18c8187022e3caa12fc54b026908ee04284df0d4e0e5c26d870503ca08ec5af825e8477137c35384db03ca08ec2b78705010a17d414583970bc6002431b825f015f01ac0578b4884bf0a2c2f189cb04bd02be0388099014a02bc1e644db89be13261cb86a704021d6a236cf2f164510d6248901e8477021471d808509b6106c11d83970992150c14585e30a7611b429c84348a870a2c2f1842f0a751326042823b0bea0a2c1cb84db0836178c00486b10d0e136c2a582010477) (ReplayFast.packedGroup 6 0x281438b43dd8942266c41043c990de2cc219ec34106790f1e76c887c877f16b471043a395de25aa1cfc39f1d250e863aa82c10ee90e7e16082bb12c10b2e2ec82ca83d707ac33a426384c616ca1cdc2dd0b410e4e30685d285df0bbc363438190ea2b921b2c7170e3a1e0c3fd8fa712c90d8e17382d90f9d0d7e58a86c315b50cf62488f1c866b14e4488433389220cf4134c5d704d21c5c2fd85a31dd509a609f8268805700ac16183aa865f17dc0cf42c98862130c16442d189260b42195c4d11d950c064d882d914a90bf62f282c111ad0bb63f086bd05ce1f92170c42f093217d479542d189162bca164c62b0aad0a9623f8fb485330b9c16c880a851f1824453428d9dde268a143c6b90aad0a0632480b084f306340564269888e38fa119c023119a121446b422d89223122112c085043f008c44b4219856e2a720abc157116907e63a887450e86121426f41c7887a071a0f5c0230bc619e20f3c4990e45055e4a38a99128e055a0f1c0ed01f200a20e5ca5f152a0e1454141b78fb61f643ea86c30fa505a63ec82dd1139055e1398926829b218c43240238402008a087c10f10760b7450c40bf861e02fa0a5c4070fd504862ec866e821f0b8c16b88288213005401083511f450406109812281e301a41e540dd94360b7441e408d85c2249c170808c817f309460c837503f102262638a1080ef236431b89ea807b00b405b4023807a008c07a8f5d0352084c08e403d8046021403b80f100de005400e803d0d36186c180801309a6131c7c887b70f821ebc3cc87b51e2e1e8203bc02300ee00f40808089017e0c8c06e40bf810a004c17d8109017e2ba4591815715c102262b2852501120bc47d5832b0af104062a280768113006c012802718b615940e58301074208cc04e8d6a80ef00f404482fd00ee008c0428c5b00260bec3db8ae901ba0c8c0848af1094e36e206ec57910650226087802280ef037419783230046042403b803d010a0bec1b0835f0836022400987b715e2129c57482791b61022600d80250042009c17883810c3615a4119809d014e022409084ef08490376011814b010a0bec06e8007029a178c080414d81ba008c0a68832820312241a5810115523d2a0a6c5d108a1037601e8333029a008c1928333007a03720a5c03d0a4a052c178856908ba0e020a5c14b007a14940a6c5471bd5052e01e8023064a149406ec109021e03742a0410f842a3d7206ec5c50be238ac25380dc807b14f401e407780e20cac078403d810a0bec011803d021e001c3dd807681ab137427f8b370bfa110a03bc7b7010a0bec0878007004600f426981450bc6082c5f380d5182a004c1ee8ae902960f241e08b27106603d47ae85d10b8a173c14781691ce60ffc73882191636102c6cf8d4919fe090403b414b804620cc07a85d10b9e3bfc19a80f0821f00f4011814b021e3b8c2df8ea4821f008c03880f1004e10ec01e814b021e02141cd8013064a042417d85e315d220cc7ae85cb05021adc164814d03c6055e1a08daa8297008c03880f107360fe41368588824303d40b4403d804600f40ab80bf817e3a9201ec121010a0bec0118833096e3d742e7828d02ae17340098ae9007a052c0db81e6807b021401188330b9e12dc090828d02ae17340098ae905f6021441985cf096e0a342e680131eba03d400385e303c6079c4d08489007a047413685811c21079e0848f5f1b55078e2c881b7091218720abc0231eba055c06ec41b029603720abc08500463d7407a84b705f6048400385e302ae2684244861d0ae2078c01ec03d1f35078e08e81ff0b0a38420abc10902ad072e29285cc8243008c7ae84b700e203c419281090036178c0908156836f165410c841282430fe403885450bf2160c090822d1c221df47938593098e1d7a0abc41b0a6e048610984fa81bb044c10c8044815f405480c408d85c61fca022cb1f008a371c1b68dc0808b0dcc1b48dce80471edc04680231f56172c3978044812b14dc10d4045811a2aa407181e71f9e021417d834b01ba3eac2e285cb0ba22aa40f385e303fe109c35f804508ad008e0468fab0b9602bc0428be70fee15bc3148023051a0d8c0f38fcf1552038c17d80dd012a004c09081570b9e17440f38361066a0efc4b74121894e2bc4273853b1b6d025604681e70fee02bc7d585cb17ce15bc31480230b9e17440908c5b012a055e1e3825481bb0bb45748759050e0d0422686d30c4a17f438f85fb0b4a14a2057c08d03ce3f3c7d58aa9010a0bec3fb80af0026087c574834b08363d7c6d38279155a045c4138d80815f1fdc04685690c52008c0f38fcf1f56173c2b485cb0e2613541d182f10ba20d2c04ac53d06690236057808d012a12942a44095811a02bc04282fb0fee178c06e8b7307b6105404a856b00461834003801307261b545748eb70285037604280af0d561adc04685f9029a15141a580dc829b004c574815681bb02140098ae9015e1aac17d839f1b5502ce3958a710395025635587f702422e040f5802303c6149404a408d815e06dc042808d0166004c05786ab0d6e2ba40ab86ab0d6e294c29f872b0da2193c0098ae901ba0734079cf2f1649037635b82a71c56038c1408225059102ce3fb81210a3e07ac0f18094811b02bc355808505f61fdc05982ed029a129433886011c72078c10c834b011a)) (q (ReplayFast.packedGroup 6 0x12c14585e301b63cf41098134805700ac068c02900461a9c0e68e4d1c8e03f41128f2f11b20b7c51a86c305862982015cb570052008c72380fd01da1a9c025810b0cca0a2c2f1860b1e4600ac72681cd01ba2cc2014c3e31cb60f8c73d83e3012600a4043856f0be60be412a824f00fe06f47df40298402024c1f180d100520e3c6408c73144e11fc09d856f039a17cc17c8319035e046c09a81b70e32396409b85bd0e36081c44383f51f7d06de2f982f7036e0fd405641b796620d1c40189dd05b904ee0e681b6805300a4043856f099e035c19e402992220d8424c8c81071e09f4102802881a308041f180930bee04ec06881f5010e129c6cd856f0be60c0c11e82f904aa093c03f8ca31a3a17fc12d82051f7e36e41fa8f7c83eb080409d85f7190231cc2538a2682770f8c049813b010e15bc06b83390be60be412a824f00fe07d41888291022e10ca0fac5f3147e06f61fa8cb882770804144838f02760ce42f983e305f20a4411581af126606f40fa80fb00820472148c311022e04dc14882ae8457024c100838f02760ce423f81cd07c60bf4598413b8402024c1f183a9083632040e685d905f20b2423f8b3106be26f409d83470fce1d1c6328cf106ca36cc115435f88fe0be41c781cd06260bf62f982f7073e0d7a164c3e305f2080404982c91f16139c1688dd905fa0d1c596439f815a15a41fa4363868223221a3c2c106c50cf610289d8867308141a342e18e1a126417081890426049219ac38f01ad08b67e680ac81270cd4049849d07ce1a9c3928213061204940d887aa81270f9c04283e70d4e073472380fd01c6393419a8201073e024c19c87890afe08b219cc39f066a0f9c04986a7039a391c07e80e31c9a080433283311d1208b6116833d0da618d42fe85e50a562bea116c5f719ca2af425f85190a56181437c82e30c4a08b419c43318c160cc4474440794d20b0c463423399ca0b0c11943e7866a396c1f1c201065d0cd619a828b1c560794723804b07c617d438c82070a7202143d580db1f2a11f21f1c39f16be0cd472380ed01fa0a2c71581e50096038c2f182010be6318c042843f07030e041d5c5e514fa0b0c46b4381805617ec38b813f067b248c53782c311990cd6100839f16be15b419e833507020eac197433d84020e7c5af856d07ce0e0419e83ab86320c4c17c82f7035e288c7a380ac867b3dac19e8e40870308041cf8b5f07020c6418982f905ee06bc73d80ad010e0f8c1d543e784020e7c2fb83e7033e0c4c359853700050f9e1f380871cf60cba1f3cb5f0ada0cbc18c831305f20bdc0d780ad07c639ec57a43e3837a3df4291857c87570c640d78898873f08042fb854a85fb0f9c17e8e50836f2cc420f82c105ce06da1c7c01f002a07d203bc07716610e062fb838109ee1b0c720435f900637a42f28a3684933944598829b04910cce30481e917690ba62c3800c85af1cac7188604853339ec0ca40d187560b04068428d8dfe3292144c0271c5108961af8ab6832b065410fc5f7015e225a0cac085032a0ad410f8e5b0849087e0ca82b50bce25cc7de8808832b396c0ca849313f10656112821f1cb606544b089f91386182464682271ca217f44f785a5051214a2112c21f12c220544e189e70c1203a4182421f85320a320cac195044a087a06ec0dd05c60b5c41542df95160b8c428422d868208b2112c085032b08940ca8ed0805f00bc2954225931206564b68225032a0ad41738e5b087627e20cac39f05be396c1058cab0ee61dc44d182ed057e26c421282e90bf61c7438f86330c4e0f8c34c84fd04ba065216fce5b010e07342128b30857f15141d442259d622022043c087057e008c11282c311cd0afe1128f3f010d0ae644f82df1001021e0438a91044b0894353808718ba101c04382b914c20afc4c442b9844a1a9c19982b9057e10941c743338572021c21d8a8a857308941998397087a0afc37882b9133110f6043822506660e5c15c8a7c866710f411280870d4e0ccc720443d84020892213c78d090a1e2a203c6a704490e5e1cb891087f312a423d4225810e089444b42b989160e3a133c267056a2c12133c97905722552112c0870bee02be01186e4810f08943538087118202bc4738087844a021c13386a705820fe411286a704ce0b0440442dd8ffa0b744b34267844a021c05783630d4e220a043c2250d4e099c16089890876396c05782250d4e099c1608087133e17dc2a5841b080e08346cc4087844a021c2134267815e22fc133843b89260e3a133ce5b015e2382043cb5f1fae21cc18c8313035e061c17b80ad010e099c2be8ce8884f02bc72d8225084e1a9c4d18493085729b45984225815e08941cf442785820f2424988e0851b253416e87f4815f02bc01189a9056a08044ff40af9cb602bc249802304020a32212c493134506560ca8e96815f02bc47680af004620241fcc2dd12e505062b289fa815f02bc72d83f9071e05043048a2a82832abc2eb84dd056a394411385fd13b61694553852905f212640a082e087f3008c1c78988815f0fe472d85f7015e0fe42128aef084a0fe442a8ad701d21952212c3f9004626a21fcce5b1e26109421382e707f220fa213cb31071e2a9414d8654871f0cfc1c785fb0b46205a212c0231cb6107e4d189930d8626221fcc6b510890f9e678880912e6) (ReplayFast.packedGroup 6 0x26cc043803901a2020400f802f01ce0b6452b40e7803e080401781a702ee039c0eb8e210276038c4838f5e81cf176446588a505b2156c0bc863d068a22f4095889b120d02060d3832b1046069404080e701ee00bc100801f1fea152c33d8405083632bc6b1829b1b31039e6f28f92810f00bc04340d1805e007c06881770bb2012c39586d109ba17f4073884f0c96210a073c02f003e012c10088f303ae40b409d40d1803e00bc0bb802f003e03446fb85d90276181471080e30b5e0cdc42f81e7030614ec072ca5707362c3a068c02f0402007c0eb88f2807300e4017801f136500e6017801f0402055c068802f01f6007c0178177060608047aa82a901ca04ec3028e210072146c28e80e704e62c9a073c2c70e9a1d3c465869501ce12ea072c02f003e252a06ecc6b1dc1035607488ca81a3007c01789b3003e00bc09b820103e2252c7aa854b189a039477380e3066e060c0f384e70a763672028c56d151a23a2017c051005e02142f787ab11610146719820101a200bc1c78bbb159e014407f40d19c660f3c017820101a2035419a861b08a903560178071159e005404c8bfb040238ec06a8061071e00742f68e7b020a14dc1778a8903b63cbc39b40d1805e2b3c1e782011c76035406e857f01a21e743d381750f65037605080a509d200540108351013201841c78a4f039e07cc3d883410f35035639e87430e8a05d41a08cef0e961b4c2fe8c0b0e7615a419a402f879e00ba045c5d901aa08740ea81b6805f17bc06e8e33005e38e43538085039a393423f849f027e051c2ec808b0c1e042a09fc3a715a1022e1a483f705c6211a017c5ef1c7200bc06e8665004e391c07c80ed01c60e9c726820108fe127c09a81f501162b7c5738449027e1b9c42e818f1f49022e1d386a7039a09dc04541f58d4e02140e683a71536080453781f903e9037671980dc844b075c79740dd9c7603720f4c48d03f10376567802f0402391423f80d101ba2b444d18af301e3075c1fb40dd913a230c43d860904490346722847f047a034406e80f113620c040eb81e8844b0b641a440f19c8a11fc0fc40dd9c8a11fc2ef8adf13262b140eb80dd05b228c206ec40b0bb2154c7978ac915b60e94552833f01e1034610088f1040223343a988d70682034421480dd166d087659b85af0e0507e61a08bd908161abc108837c80ff01fc067402f899200bc0288acf1c6603fa0fac8ab07ee22b207fc2011c7603fa0a3c3f714e503fe04580ff057a09c447b83f711e903fe07f8a6b07ee29e207fc273123a0fdc48f40f18bb203545198e20805f17bc722847f1caa00bc0788085028e03fc0f4c5d90215051e042891514663884797833f15b6194455240f1810a01461008a88805f080401780511c8a17bc72a8e3b08fe38cc0788af307ee2b42078c08505da17640788a3302170d0406a40f1810a0bb42ec810b0c0a156c18a813b0b62190c17581e90b1e17641a4884515be051c6f6408b91ae0fdc4664051810a2a22017ce331c8a046c08b81af0342064c100808503e217bc72a8e3b08fe2fec18185df003e0aa418982f7015a00bc17682050a6e14e4298845d055a293c19981db01e207d421f80511e5e38841a08acc80a30ccc17681930bb238847218c3b066e135c201805108020e5404541f589ce07d40f940f1832628f41a581cf0b2e03c41ea402f832607c43e482c70ac218fc4dd81f905d200ba0fcc34b01160b3c6a380b119e507d6596818f01e221440748ad0805f294c0fc81f51c420d8c078889d0fb221a401788dc83f321bc0fac34910ed07ce1088cf883b7084467141cf842233ca07dc01f01f5071e4a58b2510be26cc0178a56837b1a441a783908337007c3e3402f83b200ba0bcc5d91c421cac14d864f0da208720bac42909063ab2068c34101a104de07d88fb05b625c207dc2e505b22462078c5d91bd9035606a85a90b562e3429640dd8b5216ac39f8ec281a3102c5fc8bd90e12123435786e709fa0df4280805301720c340ba8dc481273264710404b82f2295a014c4cf01e2066a00fc0290096080400a801f03e61a9c1d0404b812602140498e5b01a2012c06e843505823c32072c1d90275037601480d101ba0bb409b40d181a2012c78940d18096082c06e8093060600a415482ed166203444c987730ee223f4162880912e609a40ed81cf0d2a182419d84bb01ca0c12068cb3101a203ec14d831d126103ee06882491261012e01480fb00960b4207dc0dd0052012c17680fb05da034449f8939044e06de304891a8277176416b4137879210aa085c349132503ee4d1899912e6182411340dd9cf6024a068c2e51fc5024e01484c907c5021e100819e8097012c102835880971a3c1d385f5072e021c48982e0805706ec07d402980520214025806f005615bc16a402b8052012c2fb87ab0e4a04dc01586ab0d4e073472380e3004615fc0fc82c3084e37a43c9404b8052021401480931c8e1a9c0f2810b026e178c015804b004601dc06881cd01b904de01183aa81bb08cc6f48fcb080d01de265872c809700a404280930052391c35381e5021603b472680d1039a012c01181351f16037403b8ce505860b3c71040d180561aac014402b80520214015856f0ad2034209ac60d038d00ae0148e4701fa1a9c0f280e30046024c5ab810b0056255c1c0410b81da)))) (q (q (ReplayFast.packedGroup 6 0x207c72a41eb8bd6395400189f9000607ac4f340f18006254c0f4895a81b7036c15980031c7607944ff89e701e227ba0f5c1e913fd07962518bfc83b7069c41140c39946030a06ac1db11b6000c4f980d50566267206ac1db11b6021406a41db83b61edc58741db804626740018ef081ab0adc54240b38ab20f32057c0d5110102a605980af015102ce00180b3111506f649483411cd9062e1f8827881bb021401c406581ba062c3b980230ea6019415b87968317037403282b10f2d0376001877880cf062c0564065810a1e1c3b9806500ce1bda052c0dd033501c65e2858d179d01be03780710146029434e403983b600e2093c32306a900e65be842f09320ed40f381e5024e010c0de83231c1e275c01c87d683cb079c24c8b7d0d1e10bc0f28043019206f40da8323031211d20f2c4990245076e07e81ac83af1c9c127419597ee0952045cdf9032a022a0eac5e915fd0586125816083a7013c0de41cf86960d44024823e8187095402080c283970b9c74e41c788a6048a0dbc04f03d502ce00180b313d906b600186e4834b000c6c740fb819a03ea072c0e5065d066e001821e825b04b44d7400d8b0a00320ccc00310d505ee0018f5882f312944f4851482bf068476041578006118a0a6ccad06d6325a090c5190241052e00981cb10d625a41c289aa817f02fc4af4147800625a209fc2cd033d04d60018fef062504b64d2812b81ba3d3a085c0030dd5041610c8a0881ff2ff407f81c3020a1c2c136810b200e004c479410b81fe070c17d8f71020a368408582411a96011c3ad410590e23d7407f81c305f63dc47b3810504120274085824d012e0544153410b829a21b2082cfc10032009c45040ff83862ff417d8211041a03fc10981051a023e2430f40ff90e203fc3e8410583862ff417d870b042609b46808ae90026224c803827310fd03fe7ae8d95032a2ba207dc5071c6903e632f83d90d0903de1f284e681e712a413040ed895213aa074c2450501039e5e68bcb0c3903960018299078d0376001829881b70acc068c003141103160118ea103dd02fe40980e913c902ce1608954815f0acc15d89968153235415a88788143000c13389971e3227b204cc0031009023e4d3808f03a63d5447d408f91ca074c4a0402581ba31ac40340078036009c04c80250b161834309860b175a3fbc104817b0286001c54680a704da019c1bf8eb3011e08a42cd82a1082a015c276826303f5009600d80990c1a182c01280271fde050c00383131c5a3e1c7b8820d0332057c1dd8afd0eb502666518061013e032c734823a812717ac39a408d80060bea043c06b00e20f4203ec53b0532167201cc003015d00760018012802b005443388ad04ea234a00ac015104a29e200ac2771071000e00180150f7d000e00e80230072000c74d807c80070074011803900fa0074043808d0cca00e42f982cd0d4e17cc71c85390a6e084c1038015079e03f472685f30bc6045c4d682ff0152000c33580bf15210236264801c80db239c0368b22810f391c00e407d802a239c03e806d85862a4201cc085003b0054100801d079e00e200ec201002a01b473d801c810334641c3836f06ea36fa03bc0c515e9007600a8201007238cc100801d002a38ec01cc97f16450076100801512fe01f400a8201003a01dc5678080803b17bc01c80151c8a11fc72a801d0746150c04680930aa2189404c808715d902665cb8c3b02962c82049c60d098a19da046c5ef1c8a395423f80150a862b5c57189a9121a2152045c89f057220da043caab1e362b2a040cb1310aa2bdc4d48a9115ae102c62140398072020416080151351020600a820111cd00e601c807d802a2c8a03bc8e3134901b65488e1d135100e600a8e330f6e239c5908273128500be10682110999007e2e88286803b176c2ee898e802b0054017819a802b005400e8309002a393400e802f0bc6007c0368e470cca03b407c80fd0d4e009c09a85c3010a00e41988077039a043c2ec807c80ef0f6c429853705a500e6100802f002a0074036801f00ee02147268e4701fa03b407c8665004e04d42e186a7039a043c0408e4d1c8e03f435381cd0be6178c305866b007101de0428e4d1c8e03f407680f90cca009c09a85c30d4e178c03b81cd021e02067978ad9097e0d2203ecf5f024202cc28c84be8073152c7af8092803b005400e80391c8e1a9c0f681e500fa036c332872506c23b7c394403980720734017801d003e0054726808d01023cbc017801f0bf22c92040c015005e080403e828b0bc61324723866501da03e435384390426097c79e407d802a39340178015003e01b472386a703da079407680fd026a2b1c29d85d901ca217a036c4c9002900e63538014803b021400ac02f0402007c01c806d002a007403587510ede0e3c0eb82bd0f2a1e1403e81ad03621ce425780e3020a1ab45b5822f0e421a343d783dd09ae1b6c097812d0f5101f600f8201005e00e43b78751057a1e541c7876f0ea2075c0438b5f01320054030806d0f0a0b6405280a3014201ac04081a706560a9403e87a11ebe022a040cb5f0101021e3da80a501321f142a5842308163662028c42d071100e6100802f033e396c100802f033e00bc00f89b31cf600e40178201003e02040258319035e0be4116805111e6075c07940818bf2071a01cc02f003e) (q (ReplayFast.packedGroup 6 0xc64104407b96d20264628849d07de117c59e817f0bbe17842f18e5701522d0c08b866d16720ebc086865b1cde01ec5aa81bd019a0c4c0d0847280f717843b283231aae2cd403d8b468153177c2f085e303260c3c18c811d14de24a41a081ed16a9028e6428c8b06de2d5204cc0310132151408140998062185c2cd8103013214d462840998062026400f86170b36177c2f1857b0146039447240a38bbe17840fd88cb02ea23aa04cc5df0bc602a204ac5df0bc2068c22f8af080b3185c2f181bb026101260248275021501262ef85e303322a3a018c0310bbe178430b85e300b2025404c8b6d16c214e429b821516b22dc412a8b4706ce16345aa812d021604e4024829b1cf61e3a04cc095047a016401885df0bc2185c2f180990a7214dc10a825518fe028c6648ca104ba0fa41b583710bfe322c183830306160d2c0e7834d0c7239b41d7831b196a191475f838a8147177c2f1836f196209742c685ff0606042a04cc03100b2331404c8cdd0a7a07f204cc20b0b7216d42b980a30a81025602c820b0062026404a85390a7a331466e80a381462b0c62540a38b1a09742f08375192e0d2c3b283af0cfa2e9204ac031013201640fe8537042a31fc04a8cb106de332204ac5b90bc2185c04a8ca107d20dac6458307069618e431d83af0c8a39bc03d8b99069a0bc465a823906420e342a78c58812b177c2f180948133016401885df0bc62db45b08537042a2dc45a380958b1a0264031c12b1e91016603180310a7214f4662805919b9018e01880630a6e07f2031c5b90b6a177c7a940598b1a013e00f88f0806300c402785df00c602542a5805916ca028c5aa836902da2d62051cb4716ca18642f0861706960f0c08482550406103c20b902108e501662ef804f00c602542a5816d04161784103820d00b2329204acb6d1896333c026820c80c7025401bc31903ed00c601b8095006e00c45b685df0a96013c5a3847f062e17845a1879f14de2d440b9820b04b62db459485df0bc614dc29c8b7116b20fa402b89290146090c1a440318b6a178c0188063062604fa031c031009e086a018c063006e013c2ef854b0062047404ac5df0bc20334233850b0846129c1f78c508063045c0b683170416177c2f085e3012a06f405a8031190902d602983070c7200c46348c1b19360fa40f440318bc2178c1a581390786212c0a283070c7639bc01881ab171204cc5bf4063809e177c2f08c4b1866152c105816d18720dac61b834b076e0f0c61e8b8307c22f5c12d817d00c500de0f8804f0bc2081c01b8b65194a083c02cc36b191e0d2c1e183af01d22e7201bc5e1041a2d445ac825b00ae0da45aa834b076e0f0c1d78b5d166a0f8401b80b5048a01640b981811686119c5b4420d8bc20ddc1b88c8506960f0c10783af01d22e42103cb4718720dc462241f1809e07c42ef816d0a95080e2f08f13203507c65b68ccf009b0fbc30c8617040e19cc808845f009a068c073419983b2260a01dc20316aa00ec5a341318e3607c2027c1cd080604c4106804f16aa08641ab83ef03be16d42ef85e10bc624a4736852f0df21884312837b08fe05ec24180a103463e5c3f68198843308540a6404f809e083410a8b6c809f17841a585e3041a013c01a823d003e0ebc1e18281042a2e92027c04f183d065602785e10c2e178c0f882890d960d4c1e18194826304c4106c5e30bbe000c240819e8263177c2f085e3037a0c641898187019a08340018b53042a09ac0988eb483bf396c0ef420d866e186430b83f3041a08447d184648423177c2f085e3037908361048e5b147108262ef85e10bc624a47368345028d081e1bb8c96840700cc0188c36811f023c62241fb8bc603920fcc2ab13a501f62ef807c83ef177c2f181ac83eb177c2f1890883e7039404741ed809a0ca20f5c4cb0211073e6ab81ce81e305fc07840b38b2a02ca0dfcca310e506de246834882b717840df81b703ee0e4207cc15b0d41019603280f883d301941ec41e380ca08820e2c06518610586032840c81e3019434040db80ca12f2068c0650cd1028e0328e9680db23cc00fc0d1010a01b415d82b70146007c54e40a381a2082c001802f8e16071200fc00301a2080c055809d014617ac10582fb0bc6036c03687350846007c1518e2b03c6084c0038327065a07a200fc0d10b96036c00185eb0e6a02ac04e842303de080c05382fb059a38ec29c81610c3603c40f5802f1eba007c7c540f181a201b4105800301e22f9c549834b03d1058600180d10bd6172c39a826d0416070c2f1900514a600bc1278251053e13940b086e8805f02ac00180d10bd61cd471c847f059a14e406d81ef013a108c17d806d056e07ac1538f5d01c6046429f802f066e13fc53741eb80da082c109848f03d3104c15583b881a301b415d80d11366079406880db136201b406882bb1366264c5fe84a5135207a44d14089813620cc0448e4e81e307b458040db81b6021407841059e72079a078ce3300da0aec10c40db80da034415d8e331365034616080da80db01b4105800301a202140cd8105093612940f789ef13ce120c07f40d18416000c4b080e501b501b6001806d01e238cc503406d841603440f5820b00d907ae04280e481e3082c00181eb010a039406d895f03ca03c20f5c20b03d601b603680a501a103c607889a283df) (ReplayFast.packedGroup 6 0x17842f185df001e396c00180350eda02fc2ef85e31f3900d62f080010bc6177c0078e5b033e017401e8351063604e44258329006a000c0458e6d125208442798bb1177e02f4187805713a6260c41d8283008e11fc24e86d701422eac0ee81d1020e30842af80da808f2cac2f185df001e396c2b986190baa14543f4840316c6042a01ec00f0bbe178c2f08e5b1cda00c4000819f00be084430c803b18360c3c3b68bbd0232143c34b802c807700ec00040358002178c2ef85e11cda08441a586bf171e00d460d803b8236045403d40358002178c2ef819f00ba1784187876d10762ef40a480d917fd00c62f0861703d62cfc4d0862e801f177c00780010bc6046c18c81ac805b000c2ef8c1b17be31a418781f8801f000c00085b50bbe17842f185bb005a017c0078af102f60c4c5a9869708ed003e000802d00be000c2ef85e3006202944948b53001d00c6000802d00be15cc018806b006a003e000831308ca0c6434b8115001e33345e48bed07fa00442348ca4806b00042ef85e10bc608440ab89291cda323c384834b02160f0c1c1810280630004016805f0c2e2e7401a803104a900d600180010bbe178c01a8c45048a23ec0fa829b063204545e44035800200c67018cce805b007c00085df0bc2185c2f18ca307da039412a88df011d002e00085e120250006000803b001600d41b8837706f200c401684151941000601d800b08fe000401880470a0e049201dc00b08fe00c42da85df0bc2185c2dd8af108f200f400580350b6a11fc2f085df15e216ec23c804d1e2600c400f854511bd00d601a800b0062185c081859b16c20db429a8b58806b002c23f8125000218642ef85e10c2e178c28380fb15e205ec0848f690a41002e00085df0bc2002c5b2805316b200d45aa836716c2140c2538e5704220c64189826b0d9900d601d801f006900ee2f0834b0062185c1e18078806b178430b834b075e002c01885e30076355c01a828904a2050465c403b966a00c42c58617168e095433e825904ba2d2c5b8857b0471002e2f0800b0076014c647834b0eca0c8c1d78b9d1aae02640748c4480a70004018861700b2140c01e403b8002002c02980310076105402c8539199d01662ef85e108de129a029c031008f185c01ec223020500ee0198001001600c42c580fb007a333c61385950076334a01ec3fb0c3216ec800846f0a0603da005c0010062162c2f0800b06960534016837500660dac65080fb0b2a3074658803b84ba02da016c5e1069602a40a680010062162c05180fb0a0638d42ca8c1b018e326c5c7825d0079002e005802d06d600c40a6837519421654658825d0b16007c019805b06060842016c0a9029a178430b86190212000401885df014632142818419017216542538c9b08be09741f48bdf16122ffc0c5802d0416083c61b826500b100b65ef80310b2a326c12e83af0002162c016803b186e016c068867d0606306c07c8b8e805b00c42ca8c9b04ba02e4000858b0bc2178c0168b8f008e014c11e808304f603643448bbd1d463152029c04700d22fac0ae402d8c32185c0398c3507a5002e1d785e10bc6002c05883c3172200b4140823d048a1bb461c402d8416083c0ca8c388017178430b86190212014c000803106de02bc01684150a0a3b2405a86ef196a009c18d83e100ca002c6204065804e308c00080310b16178c1448fd5041601fc032869718e1002e61180b9075e014c00080310b16083c18380650c72190463886450c5a1a5c137838d001601fc2a6823518b102d661180010bc20c941a681b91aae2e640678bc518821a5c0a984b118e100b601680b18062185c03cc59b0a6e040a016c36f015e0f0c00085e1027218642f1802d033a37ec74889b6805b0f0c05c83b70bbe1784253845f027218641d785bb095212d40a280b5172a00b403c86471d460c1c0588c3d0416065205ac3e10642256435d81b306b502be00080310c3216d42dd8cc107e210541db847901ed02a6146837713e102661078539189501f600f85df0bc2178c07287dd11be02bc5e4407b991e2ef424181a2800301ec04c80310b1616d42dd807d08ee31441f780010066007c24e8e5704220c0c18c81af034202b412b805b81720eca000c031013201ec2da85bb00fa11dc628805b08be02a405c801f17be05fc29e8c9b04ba0fac078800103c502a603e8c510bbe17842f183231aae05b4072806c80b70fbc2f0801f01520ebc02d8c930eca0c8c6ab8ba101d2311a02dc5e3003e02e42c585df0bc200cc02d8cd50c8216543168cd904ba09fc18181bc815317841a586c10152324a03ec07b013200c403e80b5199a033465485df0bc2129c1b584150696324a066c0030bbe178462f84a7046e324c47484151cb6004c7af40b580fa01ec04c83711952317c1bb8c9280fb01ec04c80cd00fa02d41b88be2816b317c1bb8bde80fb033403d80990062177c2f0807d17da02d4253836b082a0d2c5ef40cd813200c430b807d08c211a405a8ca50a7a14e42cc40b58bbe178425384030bbe17842f184151cb6051c1a18e6c80fb02d430c85df0bc2178c2dd800301420c6403e84a708b6056409140b59cb6177c2f180a080f718642da85df0bc2178c2dd8b69167a01ec5b2847708c22bc428781b1014101ee04c807b0062177c2f084a7082a142c1a58b550153))) (q (q (ReplayFast.packedGroup 6 0x23a2021ce5b00fd006e00d84cf109a125c07583370d1e037c00780430ade035c1ac808180c6011c0258e9c80c715bc06b82310a4e094c1de8458808b03ac19b8497001e02b474e85f9008d010e00d84cf109a009624b80eb066e003c05680991c420114007401b8086125c347808103ce008407180fd0c3601e43038063004a006a031c68f092e00e412a901702a1006e00785d90aa2188c00d833f0762365c74e80bd06fe018c0238d5b0d8d006e00d813b010502f66cb854503e5020624b80dd0d1e020424b804a81670b9c02c4081892e0cdc0078e9d008e13e433d8003052a0e6203fc4970359011603f803c808710bc02180790932037c01081270dbd010e04083f90932373c6ea804506e20c941a780431a3502066e9849700da020424b800f067e371c1918499085e1b7a040c4990166125c00780811b8e02be19f806c81031a3c6ea893508a613e41a780431a360dc46e7811f015e35f42558dd707f6062404040af830a04f2029c0af00a502de0ec803c816b021401e40b3885e25ec64840a3890e1c3a050c0710812019a03fc1d90081015e24180e0806301e4018405582d61a7a029c05700aa014c3ab807e8123019c26c8068811712a42784081895213b203dc39d01a901e626180d480bf130406a404d8c1a0352024c02301fd00de00180fe804f0a740ec800e803b0a14141805e8037020c0ec808a8033000401c4011803a06b2003c01f00f1000672d8e7b057e00dc0028085001e15b400c80a30696064400884d50036166c2cf80070ae6129c2bd8533086e011c2aa800080370c4c15f801b003215b471b8af5038608147be401b803200142b6834b057e00dc0518191002223a4546850880330afc00c8005010a15b40e7802700361c6c2e3877f1f1e166a00cc005075e0afc01b8085001e02041a0807b009a01241738225008e02d400c4037810a15b401b81be810315b40c8801101020f144a2859a810315b40c88011098a0afc042825110e60a24040859b0b3e0f340598f82810315b4128841908220c4c5ed8318800f166c2cf8535022500160018e5b02aa03542b68313057e02442cd859f04de31f429a85810102004476a8007063e0bd4002408198fa021406180b70142020422781c681230afc0aa8e7b01220c4a05bc42f0932383a048c0d5022239a463d841d0d66329c18f8091000b328c00240b580da133c032400f801e2c8a00ec00f003902c600781d4815f003c7bb40ad801e04da012c00f0049012e007804a8153003c08740a5801e1012051c00f1ebd0286007853a8133003c0bb4095801e3c7a047c00f1bf1022e007892a8107003c4c3407f801e1f7203ec00f10b501ee007899080f3003c4794071801e2c9a036c00f157501ae0078a5680d3003c57f4067801e2c6a032c00f15c1017e00789c080b7003c5174059801e217a02bc00f11790156007886c80a7003c440404d801e232a024c00f1085011e0078b248083003c4a5403d801e26ca01dc43101a900de65180411811003e001800e806b060c06a4031875a0352016cc6501a9008624c86a8803b008c03640018002075a00cc00107ad004e00081c88023000430e400f8336003c14c8ec4801f021414c89a88017007c7b840018022003c00085e10c2e002c2cd80130032010c1948035195a0db466240138016004423f80010c320dcc10883190ec2045404a8bc48017004423f80010bbe17842f180cb0026002c1f7801d02f608447368491090600ec01880a109c611cc016401d80260fbc000801108fe003c30b8319034e396c0ef811500fa15142cc4013802211fc2da85df0bc216ec00980190422303418c40138002084c00080430196004c0008c4b05e600d200cc5df0bc6325c01a80191cb615140cf4019802200042ef85e10bc602540bd8ba91779004e0018011001e00042ef85e10c2e178c021834b06a2212462d82550406396c7648013009207d2008c0110032333a008c011001e000430b801d00321664010800f0c2e000430c85df0bc233745f88cc5195a09741ef80550b1a03041b38c970696046c1d781191856039c0b880d302c220c40e240218196140c7044019801e000430b80350b36032c2a28018803b004402c8683200211bc1fd85050a061a4c0138021008e396c30b86190796003c2dc82f10002177c2f085e300be080400e81ff1ebe02b464484e1029500460088001006e046c667401180220004065803d003300040308019008f177c2f18135033d00f610b80008023003c00085df0c2e178c2cd803d008e117c08d811906320044038810a807b00f400786170b3616d430c85b90b7a16ec66984770a1a33346608ca50b1a063c11b8392807b00f4667835718a2011e00086190bbe17842bb84a6807b003c30b859b006b00042ef82170a95003e0078e5b033600042f185df001e396c0cf805f0bc239b41088619006200d40d4803d023214542878697005a21240b3826d031500f600780350352177c2f185e11cb639b40188001033e017c10886190d8a00f428883f3109200b41378066807b00040078035035218640b285df0bc6178472d8e6d0062067c02f83ff031a09b40564035801e177c2f185e11cb639b40188001033e017c02e80030b6a16ec01e81390652212c01a811b08f202842418bc9194a2fb405f84690556333434b8c76806b) (ReplayFast.packedGroup 5 0x1403380710816028c094812f03b60162003c0030012006400980ad000e0034023803d003a005c19b8e9d001d005e00c80990bba156c31e803501c6009a003c0170026001a00bc01900763b5c19b8009002602b400b800f1d3a003402340178032194c009c009007a004c16c806a8027003c004803d0bba0264002801300da029419f8bc31c4201cc74e81cd002e011a009c04d0d660062006c00d0055001e0078005001200f40368041014201640ec8075067e2f42002c003000e004c2a2856b0b32160c00c8b53143e288c0078141008e14642c08001016200e40048005015a394c04c8025007a076473d801d053a038c6c6815f086602ec76a811d005a01740798031005210b419b82ca802700640038009000a02b472980010026011c474837f00f600c4048805080270064002800903e6003c0568f2e800f001c0a0800900320014056800f007201b419f80b7002500e600c8005008100ae2678001007601ec07b807b005500c600c800100d100ae01d80308013002400c4021814e38f200cc011016a00e400c8a4900b600ac14b804b0132008201cc0111cb600e40334027804e010201cc00f05b218240db8064805739ec008402581320702010c1b7001d006e00f808d00063dc40a140199cb60042009c047012a0482000c4970072126400d80190d1e004c24b842f0002009401580ef00861b64010841b0c360c4c18c8b571752405c0c3807703c2044c1ae8a3e8087004c015833701c6125c042803d0d1e0734007852f0df618f402583be8057125c042803d0d1e004c0e6800f03ce0cdc04c80b31c4100960428499002610bc144802503a6079a012c013010a0a241c7802a8037125c72d80388033004c00c8023029e03f40824019892e004c0e6800f085e02b424c8f2f008e182c2f8815a80273f3c03f8013080608bc24b80190026029420184cf003615bc043868f1f9e00f400780eb01be0d64033833700c6102c02381cb00f9006e7e7807f0032004c2018497045e009405240199f9e01fc0098403045e1a3c7e78053092e00040224013892e006c009808500321a3c07e80a903ce0cdc03c4019829e23bc20d40138036125c0078003085e00643478043011e01540758337076e0f0474e816b008e01bc28f835908b217c400940558086006400d800301d60edc02a404380321a3c24b801b001e03ac19b83b70782010c00080ad1d3a23a402340439cb603ac19b84cf01be125c0078b4906b2020401240198036125c021841b003201fc3298053892e006400780af015a003c04c8e2100a6082c0f940539d3a011c0a0805280f3125c0078e9d008e037c0f3807901da)) (q (ReplayFast.packedGroup 4 0x7c3db809311c1002600087b7003e239a003c00108162ff423f8246800b079400040038006000471d800b0002021400f80070012008c0f78011006e001400d800d022e0a9c385809d015609b43748e33084623c4009800f002a123c1a5848917cd00566d6858d1b4d004e681858d19fd003e1b583751b6a14e46d7400d803e001400780070012047467580f5001a35a405380ab04ae008413687a51b12362c0b78d7501720fac14981e31b0600cc3398d808023000401181c3001e0214003800908fe0044006809d014e02ac0108013036a13d46c48d69024a38cc21084610426025c00a401381ea04047ae40118002008c00f81ef0012233c2418ad0801f00040c98023003e0a3c00481ef010a001408e80e301ea003c4678ad102d2015a007c023116e065c3ef400d804600ba005c08505f500260498000800b008c00280cb001100160118ca3000a3d7407a80c50eba02240b1400580460014004c75d007e0182002c0011c760004064809f0136008c00289bd0116017c0bc40058002002406481ef0046000c0428513000a2b4400f80490906233a002c003010a0bec01180048013032404d81190546046400180231946021417d86b9000e22e400f87de800f021400180230015001600584f48003004472d8019000201a40358019000e) (ReplayFast.packedGroup 1 0x200142f580031dda0692002c0010f6e38cc02780010f6e001400f80090016001c466400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26229 : (runProg 6 (evenMask 217) (s26229,get4 s26229 0) p26229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h36 h46 h52 h54 h63 h64 h75 h76 h83 h88 h93 h94 h100 h114 h115 h127 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s26229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4946 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u115 (R u83 Z952 83) 115),Z5504,(R u115 (R u83 Z952 83) 115),(R u115 (R u83 Z952 83) 115)⟩,⟨Z2024,Z6264,Z2024,Z2024⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z290,Z5086,Z290,Z290⟩,⟨Z1235,(R Z5626 u114 114),Z1235,Z1235⟩,⟨Z2243,(R Z6596 u52 52),Z2243,Z2243⟩,Z3522⟩,⟨⟨Z485,Z5209,Z485,Z485⟩,⟨(R (R Z1605 u93 93) u127 127),Z5819,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6852,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),Z5349,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1873,Z6044,Z1873,Z1873⟩,⟨(R u115 Z2857 115),Z7453,(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4972 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z5534 u93 93),Z1027,Z1027⟩,⟨Z2080,Z6328,Z2080,Z2080⟩,Z3319⟩,⟨⟨(R u71 Z324 71),(R Z5111 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5714,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2281 76),Z6634,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3610⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),Z5240,(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R u1 Z1672 1),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6885,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3866⟩,⟨⟨(R u76 Z790 76),Z5401,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1909,Z6090,Z1909,Z1909⟩,⟨(R u57 Z2933 57),Z7656,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1079 24),(R Z5564 u93 93),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2138,Z6382,Z2138,Z2138⟩,Z3357⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z5148,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u28 Z1409 28),Z5757,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2377 126),Z6674,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3671⟩,⟨⟨(R Z650 u93 93),(R Z5301 u114 114),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u36 Z1726 36),Z5968,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2660 115),Z6932,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4148⟩,⟨⟨(R u65 Z847 65),(R Z5429 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z6144,Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z7801 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4716⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5057,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5607 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z6486 u52 52),Z2196,Z2196⟩,Z3428⟩,⟨⟨(R Z436 u75 75),(R (R Z5177 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u62 Z1515 62),(R (R Z5788 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,Z3754⟩,⟨⟨Z693,(R (R Z5326 u63 63) u127 127),Z693,Z693⟩,⟨(R u115 Z1805 115),Z6010,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2770,Z7149,Z2770,Z2770⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z891,Z5466,Z891,Z891⟩,⟨(R u7 Z1990 7),(R Z6204 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4951 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 (R Z964 u67 67) 83),(R (R Z5508 u63 63) u127 127),(R u83 (R Z964 u67 67) 83),(R u83 (R Z964 u67 67) 83)⟩,⟨Z2044,Z6280,Z2044,Z2044⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z296,Z5092,Z296,Z296⟩,⟨(R u57 Z1251 57),Z5636,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,Z6606,Z2248,Z2248⟩,Z3547⟩,⟨⟨Z512,Z5220,Z512,Z512⟩,⟨(R u24 Z1614 24),Z5832,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2495,Z6859,Z2495,Z2495⟩,Z3827⟩,⟨⟨(R u71 Z740 71),(R (R Z5372 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,Z6066,Z1888,Z1888⟩,⟨(R Z2875 u127 127),Z7458,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4977 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R Z5540 u93 93),Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6340,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324⟩,⟨⟨(R u71 Z331 71),Z5116,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5731 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,Z3645⟩,⟨⟨Z599,(R (R Z5246 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5875,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6892,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3875⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1921,Z6100,Z1921,Z1921⟩,⟨(R u57 Z2942 57),Z7772,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5027,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1108,Z1108⟩,⟨(R Z2159 u46 46),Z6392,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3382⟩,⟨⟨(R u71 Z365 71),Z5154,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1455,(R (R Z5767 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u126 Z2386 126),Z6686,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3679⟩,⟨⟨Z654,(R (R Z5311 u63 63) u127 127),Z654,Z654⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨Z2710,Z7004,Z2710,Z2710⟩,(R Z4168 u114 114)⟩,⟨⟨(R u65 Z854 65),Z5434,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,Z6154,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z7813 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5066,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5613,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,Z3446⟩,⟨⟨Z459,Z5187,Z459,Z459⟩,⟨(R u62 Z1520 62),Z5794,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2449,(R Z6759 u75 75),Z2449,Z2449⟩,Z3760⟩,⟨⟨(R Z703 u94 94),(R Z5333 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1820 36),Z6018,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2807 126),(R Z7193 u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4263⟩,⟨⟨Z902,Z5474,Z902,Z902⟩,⟨(R u7 Z1996 7),(R Z6214 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4957,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 (R u24 Z987 24) 28),(R Z5513 u93 93),(R u28 (R u24 Z987 24) 28),(R u28 (R u24 Z987 24) 28)⟩,⟨Z2059,Z6292,Z2059,Z2059⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z304 7),Z5098,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2256 36),Z6616,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3570⟩,⟨⟨(R Z518 u12 12),(R Z5227 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5841 u114 114),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2504 u128 128),Z6865,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3835⟩,⟨⟨(R Z754 u75 75),Z5380,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨Z2905,Z7469,Z2905,Z2905⟩,Z4453⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z6356,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3331⟩,⟨⟨(R u7 Z335 7),(R Z5121 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1395 28),(R Z5740 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2320 u46 46),Z6650,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3654⟩,⟨⟨Z615,(R (R Z5276 u63 63) u127 127),Z615,Z615⟩,⟨(R u65 Z1703 65),Z5918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 (R u83 Z2643 83) 115),Z6896,(R u115 (R u83 Z2643 83) 115),(R u115 (R u83 Z2643 83) 115)⟩,Z3879⟩,⟨⟨(R u76 Z803 76),(R (R Z5416 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6110,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7787,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5041 u63 63) u127 127),Z87,Z87⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5582 u93 93),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2175,Z6460,Z2175,Z2175⟩,Z3388⟩,⟨⟨Z387,(R Z5159 u114 114),Z387,Z387⟩,⟨Z1470,(R (R Z5773 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u126 Z2393 126),(R Z6695 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z660,Z5316,Z660,Z660⟩,⟨(R (R Z1762 u100 100) u114 114),Z5994,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2738,Z7013,Z2738,Z2738⟩,Z4184⟩,⟨⟨Z873,Z5440,Z873,Z873⟩,⟨Z1974,Z6168,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z7828 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4908⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5073,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z1193 24),Z5617,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2223,Z6582,Z2223,Z2223⟩,Z3469⟩,⟨⟨Z472,(R (R Z5191 u63 63) u127 127),Z472,Z472⟩,⟨Z1574,Z5800,Z1574,Z1574⟩,⟨(R Z2453 u127 127),Z6788,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3775⟩,⟨⟨(R u7 Z710 7),(R Z5338 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1827 36),Z6026,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2821 u114 114),(R (R Z7288 u52 52) u75 75),(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z912 u114 114),Z5486,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u71 Z2012 71),(R (R Z6226 u52 52) u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u115 Z3058 115) 121),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4968 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1012,(R Z5519 u93 93),Z1012,Z1012⟩,⟨Z2072,Z6316,Z2072,Z2072⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),(R Z5102 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1300 28),Z5650,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2272 76),(R Z6623 u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3585⟩,⟨⟨(R u76 Z587 76),(R Z5233 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6875,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨(R Z779 u12 12),(R (R Z5389 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1902,Z6082,Z1902,Z1902⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7559 u52 52),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4987,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),(R Z5559 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z5138,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u28 Z1401 28),Z5750,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2344,Z6660,Z2344,Z2344⟩,Z3663⟩,⟨⟨Z625,(R (R Z5284 u63 63) u127 127),Z625,Z625⟩,⟨(R u36 Z1715 36),Z5958,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u115 (R u83 Z2649 83) 115),Z6900,(R u115 (R u83 Z2649 83) 115),(R u115 (R u83 Z2649 83) 115)⟩,Z4116⟩,⟨⟨(R u1 Z817 1),(R Z5421 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1952,Z6124,Z1952,Z1952⟩,⟨(R u121 Z2951 121),(R Z7792 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4685 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5053 u63 63) u127 127),Z141,Z141⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5598,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2186,Z6474,Z2186,Z2186⟩,Z3422⟩,⟨⟨(R u65 Z418 65),Z5168,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1507 62),Z5784,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z6706,Z2402,Z2402⟩,Z3716⟩,⟨⟨Z679,Z5320,Z679,Z679⟩,⟨(R u36 Z1770 36),Z6002,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2761,Z7068,Z2761,Z2761⟩,(R Z4200 u93 93)⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z6180 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7849 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4914⟩⟩,⟨⟨⟨Z269,Z5079,Z269,Z269⟩,⟨(R u24 Z1203 24),Z5622,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2239 u75 75),Z6587,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3489⟩,⟨⟨(R u76 Z480 76),Z5204,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1585,Z5812,Z1585,Z1585⟩,⟨Z2463,Z6803,Z2463,Z2463⟩,Z3782⟩,⟨⟨(R u7 Z719 7),Z5343,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1836 36),(R Z6034 u75 75),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2850 u51 51) u63 63),Z7367,(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),(R (R Z5493 u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u28 Z3081 28),Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4948,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 (R u83 Z956 83) 115),(R (R Z5505 u63 63) u127 127),(R u115 (R u83 Z956 83) 115),(R u115 (R u83 Z956 83) 115)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,Z3124⟩,⟨⟨Z293,(R (R Z5087 u63 63) u127 127),Z293,Z293⟩,⟨(R u57 Z1239 57),Z5630,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2244 36),Z6600,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3534⟩,⟨⟨Z486,Z5213,Z486,Z486⟩,⟨Z1606,(R (R Z5822 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2485,Z6855,Z2485,Z2485⟩,Z3818⟩,⟨⟨Z728,Z5350,Z728,Z728⟩,⟨Z1874,Z6046,Z1874,Z1874⟩,⟨(R u115 Z2858 115),Z7454,(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4973 u93 93) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R (R Z5536 u93 93) u114 114),Z1028,Z1028⟩,⟨(R Z2081 u100 100),Z6330,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3320⟩,⟨⟨(R u71 Z325 71),(R Z5112 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5715,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),Z6636,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3613⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R Z5241 u114 114),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R u65 Z1689 65),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6886,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3868⟩,⟨⟨(R u76 Z791 76),(R (R Z5402 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1914,Z6092,Z1914,Z1914⟩,⟨(R u57 Z2938 57),(R Z7683 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1087 24),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2145,Z6384,Z2145,Z2145⟩,Z3372⟩,⟨⟨(R u71 Z361 71),Z5150,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1412 28),Z5759,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2380 126),Z6680,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3674⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1728 36),Z5970,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u115 Z2697 115),Z6937,(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4152⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7808,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4720 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5058,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z6488 u52 52),Z2198,Z2198⟩,Z3430⟩,⟨⟨Z440,(R Z5180 u114 114),Z440,Z440⟩,⟨(R u62 Z1516 62),(R Z5790 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2432,Z6734,Z2432,Z2432⟩,Z3756⟩,⟨⟨(R Z699 u94 94),(R Z5327 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u115 Z1808 115),Z6012,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2771,(R Z7165 u52 52),Z2771,Z2771⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z892,(R Z5467 u114 114),Z892,Z892⟩,⟨(R u7 Z1992 7),(R Z6206 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2998 121) 126),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4952 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z5510 u93 93),Z970,Z970⟩,⟨(R u36 Z2047 36),Z6284,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z297,Z5093,Z297,Z297⟩,⟨(R u121 Z1265 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z6610,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3550⟩,⟨⟨(R Z514 u12 12),(R (R Z5221 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R u24 Z1617 24) 28),(R (R Z5834 u63 63) u127 127),(R u28 (R u24 Z1617 24) 28),(R u28 (R u24 Z1617 24) 28)⟩,⟨Z2498,Z6860,Z2498,Z2498⟩,Z3829⟩,⟨⟨(R u71 Z745 71),Z5373,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z6067,Z1893,Z1893⟩,⟨Z2878,Z7460,Z2878,Z2878⟩,Z4432⟩⟩,⟨⟨⟨Z35,(R (R (R Z4978 u63 63) u93 93) u127 127),Z35,Z35⟩,⟨Z1046,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6342 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨(R u71 Z332 71),Z5117,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),(R Z5732 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6644,Z2310,Z2310⟩,Z3647⟩,⟨⟨Z602,Z5266,Z602,Z602⟩,⟨(R u65 Z1698 65),Z5883,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6893,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3876⟩,⟨⟨Z798,Z5413,Z798,Z798⟩,⟨Z1922,(R Z6102 u75 75),Z1922,Z1922⟩,⟨(R u57 Z2943 57),(R Z7774 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5028 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R Z5575 u93 93) u114 114),Z1121,Z1121⟩,⟨(R Z2161 u46 46),(R Z6394 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3384⟩,⟨⟨(R u71 Z367 71),Z5155,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z5768 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6688,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩,⟨⟨Z655,(R (R Z5312 u63 63) u127 127),Z655,Z655⟩,⟨(R (R Z1759 u100 100) u114 114),Z5982,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7005,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4176⟩,⟨⟨(R u65 Z856 65),Z5435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1971,(R Z6162 u52 52),Z1971,Z1971⟩,⟨(R u121 Z2960 121),Z7823,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4905⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5069,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u83 (R u71 Z1172 71) 83),Z5614,(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨Z2210,Z6572,Z2210,Z2210⟩,Z3456⟩,⟨⟨(R Z461 u12 12),Z5188,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R (R Z5795 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2450 u127 127),Z6784,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3761⟩,⟨⟨(R Z704 u94 94),(R (R Z5334 u93 93) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1822 36),Z6020,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2812 126),(R Z7265 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4264⟩,⟨⟨Z904,(R Z5475 u114 114),Z904,Z904⟩,⟨(R u7 Z1997 7),(R Z6216 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u115 Z3046 115) 121),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4964,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 Z999 83),(R Z5514 u93 93),(R u83 Z999 83),(R u83 Z999 83)⟩,⟨Z2064,Z6294,Z2064,Z2064⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z308 7),Z5099,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5647,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2259 36),Z6618,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3581⟩,⟨⟨Z519,(R Z5228 u93 93),Z519,Z519⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2505 u128 128),Z6866,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3854⟩,⟨⟨Z758,(R (R Z5381 u63 63) u127 127),Z758,Z758⟩,⟨Z1898,Z6076,Z1898,Z1898⟩,⟨Z2907,Z7534,Z2907,Z2907⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4983,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R (R Z5553 u93 93) u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),Z6366,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨(R u7 Z336 7),Z5124,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1396 28),(R Z5741 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2323,Z6652,Z2323,Z2323⟩,Z3656⟩,⟨⟨Z620,Z5277,Z620,Z620⟩,⟨(R u65 Z1704 65),Z5935,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2644 115),Z6897,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3881⟩,⟨⟨Z804,(R (R Z5417 u63 63) u127 127),Z804,Z804⟩,⟨(R (R Z1948 u46 46) u54 54),Z6112,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2948 57),Z7788,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5045 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5583 u63 63) u93 93) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z6464,Z2180,Z2180⟩,Z3390⟩,⟨⟨(R u1 Z389 1),Z5162,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1471,(R Z5776 u114 114),Z1471,Z1471⟩,⟨(R u126 Z2394 126),Z6698,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨Z663,Z5317,Z663,Z663⟩,⟨(R Z1763 u114 114),Z5996,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2740 u54 54),(R Z7032 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z875,Z5441,Z875,Z875⟩,⟨Z1975,(R Z6172 u75 75),Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R Z7835 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4910⟩⟩,⟨⟨⟨Z247,Z5075,Z247,Z247⟩,⟨(R u24 Z1195 24),Z5618,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,Z3470⟩,⟨⟨Z476,(R (R Z5192 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1577 u63 63),(R (R Z5801 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6798,Z2454,Z2454⟩,Z3776⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1829 36),Z6028,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2825,Z7293,Z2825,Z2825⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R Z913 u114 114),(R (R Z5487 u63 63) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2013 71),(R (R Z6228 u52 52) u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u115 Z3059 115) 121),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4969 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2077 u100 100),Z6318,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z320 71),(R Z5104 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1302 28),(R (R Z5651 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2274,Z6626,Z2274,Z2274⟩,Z3586⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,(R (R Z5852 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R Z6876 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3861⟩,⟨⟨(R Z780 u12 12),Z5395,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1903,Z6084,Z1903,Z1903⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7562 u52 52),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4989,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R (R Z5560 u93 93) u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2125 121),Z6376,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨(R u7 Z341 7),(R Z5142 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1403 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2345,Z6664,Z2345,Z2345⟩,Z3665⟩,⟨⟨(R Z646 u93 93),Z5288,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1720,Z5960,Z1720,Z1720⟩,⟨(R u115 (R u83 Z2655 83) 115),Z6918,(R u115 (R u83 Z2655 83) 115),(R u115 (R u83 Z2655 83) 115)⟩,Z4124⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R Z5422 u93 93),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z7798,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5054,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5599,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2187,Z6476,Z2187,Z2187⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R (R Z5171 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),(R (R Z5785 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2408,Z6708,Z2408,Z2408⟩,Z3733⟩,⟨⟨Z680,(R Z5321 u114 114),Z680,Z680⟩,⟨(R Z1791 u51 51),Z6004,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2766,Z7073,Z2766,Z2766⟩,Z4221⟩,⟨⟨Z883,(R (R Z5463 u63 63) u127 127),Z883,Z883⟩,⟨(R u7 Z1984 7),(R Z6188 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7851 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4915 u114 114)⟩⟩,⟨⟨⟨Z270,Z5081,Z270,Z270⟩,⟨(R u24 Z1205 24),Z5623,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2240 u75 75),Z6588,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3495⟩,⟨⟨(R u76 Z481 76),Z5206,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5813 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2472,Z6848,Z2472,Z2472⟩,Z3783⟩,⟨⟨(R u7 Z720 7),Z5344,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z6036 u75 75),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u115 Z2852 115),Z7372,(R u115 Z2852 115),(R u115 Z2852 115)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u83 Z945 83),(R Z5496 u114 114),(R u83 Z945 83),(R u83 Z945 83)⟩,⟨(R u71 Z2021 71),Z6248,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u52 52) u64 64),Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4949,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u115 (R u83 Z958 83) 115),Z5506,(R u115 (R u83 Z958 83) 115),(R u115 (R u83 Z958 83) 115)⟩,⟨(R u36 Z2041 36),Z6272,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z294,(R Z5088 u93 93),Z294,Z294⟩,⟨(R u57 Z1242 57),(R (R Z5631 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6602,Z2245,Z2245⟩,Z3545⟩,⟨⟨Z491,(R Z5216 u114 114),Z491,Z491⟩,⟨(R u28 (R u24 Z1611 24) 28),(R Z5826 u114 114),(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨Z2487,Z6856,Z2487,Z2487⟩,Z3823⟩,⟨⟨(R u71 Z733 71),(R (R Z5351 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6048,Z1879,Z1879⟩,⟨(R u115 Z2863 115),Z7456,(R u115 Z2863 115),(R u115 Z2863 115)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4975 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5538 u93 93),Z1032,Z1032⟩,⟨(R Z2082 u100 100),Z6332,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3322⟩,⟨⟨(R u71 Z326 71),(R Z5113 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1339 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2287 76),Z6638,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3620⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),Z5243,(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R u65 Z1692 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3873⟩,⟨⟨(R u76 Z795 76),(R Z5405 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1919,(R Z6094 u52 52),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z7769,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5020 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1088 24),(R (R Z5566 u93 93) u114 114),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2151,Z6386,Z2151,Z2151⟩,Z3373⟩,⟨⟨(R u71 Z362 71),(R Z5151 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5760 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u126 Z2382 126),(R Z6682 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3675⟩,⟨⟨Z652,(R (R Z5309 u63 63) u127 127),Z652,Z652⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R u115 Z2699 115),Z6938,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4156⟩,⟨⟨(R u83 (R u65 Z851 65) 83),Z5432,(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z7809,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z5610,(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2200,Z6492,Z2200,Z2200⟩,Z3443⟩,⟨⟨Z447,(R Z5181 u114 114),Z447,Z447⟩,⟨(R u62 Z1518 62),Z5792,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2434,(R Z6756 u75 75),Z2434,Z2434⟩,Z3758⟩,⟨⟨(R Z701 u94 94),(R Z5329 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6014,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u126 Z2800 126),(R Z7173 u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4260 u93 93)⟩,⟨⟨Z895,Z5471,Z895,Z895⟩,⟨(R u7 Z1993 7),(R Z6208 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57),(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4953,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 (R u24 Z981 24) 28),(R Z5511 u93 93),(R u28 (R u24 Z981 24) 28),(R u28 (R u24 Z981 24) 28)⟩,⟨Z2054,(R Z6286 u52 52),Z2054,Z2054⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z298,Z5095,Z298,Z298⟩,⟨(R u121 Z1270 121),(R Z5640 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2253 36),Z6612,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3563⟩,⟨⟨(R Z515 u12 12),(R Z5222 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1618 28),(R (R Z5836 u63 63) u127 127),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2501 u128 128),(R Z6861 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3830⟩,⟨⟨(R u71 Z746 71),Z5375,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u24 Z2888 24),Z7461,(R u24 Z2888 24),(R u24 Z2888 24)⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R Z5544 u93 93),Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R Z6344 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5118,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u83 Z1378 83),Z5736,(R u83 Z1378 83),(R u83 Z1378 83)⟩,⟨(R Z2316 u46 46),(R Z6646 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3651⟩,⟨⟨Z605,Z5270,Z605,Z605⟩,⟨(R u65 Z1700 65),Z5890,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z6894,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3877⟩,⟨⟨Z800,(R (R Z5414 u63 63) u127 127),Z800,Z800⟩,⟨Z1923,(R Z6104 u75 75),Z1923,Z1923⟩,⟨(R u57 Z2944 57),Z7775,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5035 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2162 u46 46),(R Z6395 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3385⟩,⟨⟨(R u71 Z369 71),(R (R Z5156 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,Z5770,Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z6690,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨Z657,(R Z5313 u93 93),Z657,Z657⟩,⟨(R Z1760 u100 100),Z5984,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,Z7006,Z2719,Z2719⟩,Z4181⟩,⟨⟨Z864,Z5436,Z864,Z864⟩,⟨Z1972,(R Z6164 u52 52),Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z7824,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4906⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u83 (R u71 Z1174 71) 83),Z5615,(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z2217,Z6576,Z2217,Z2217⟩,Z3458⟩,⟨⟨(R u76 Z469 76),(R (R Z5189 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1554,(R Z5796 u114 114),Z1554,Z1554⟩,⟨(R Z2451 u127 127),Z6785,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3762⟩,⟨⟨Z705,(R Z5336 u93 93),Z705,Z705⟩,⟨(R u36 Z1823 36),(R Z6022 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2813 126),(R Z7267 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4300⟩,⟨⟨Z907,Z5479,Z907,Z907⟩,⟨(R u71 Z2007 71),(R Z6218 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3047 121),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4965 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z1000 83),(R (R Z5515 u93 93) u114 114),(R u83 Z1000 83),(R u83 Z1000 83)⟩,⟨Z2070,Z6296,Z2070,Z2070⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z314 7),Z5100,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u93 93),Z5648,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,Z3582⟩,⟨⟨(R u76 Z583 76),(R (R Z5229 u93 93) u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5849 u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2506 u128 128),(R Z6867 u52 52),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3858⟩,⟨⟨Z762,Z5383,Z762,Z762⟩,⟨Z1899,Z6078,Z1899,Z1899⟩,⟨Z2910,Z7535,Z2910,Z2910⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5557 u93 93),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z6368,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z5125,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u28 Z1398 28),Z5748,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,Z3658⟩,⟨⟨Z621,Z5281,Z621,Z621⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨(R u115 Z2645 115),Z6898,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4056⟩,⟨⟨Z808,(R Z5418 u93 93),Z808,Z808⟩,⟨(R (R Z1950 u46 46) u54 54),Z6115,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7789 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2183,Z6468,Z2183,Z2183⟩,Z3413⟩,⟨⟨(R u1 Z392 1),Z5163,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,(R Z5777 u114 114),Z1472,Z1472⟩,⟨Z2396,(R Z6702 u52 52),Z2396,Z2396⟩,Z3713⟩,⟨⟨Z666,Z5318,Z666,Z666⟩,⟨(R (R Z1764 u100 100) u114 114),Z5998,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2741 u54 54),Z7054,(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z877,(R (R Z5442 u63 63) u127 127),Z877,Z877⟩,⟨Z1976,(R Z6176 u75 75),Z1976,Z1976⟩,⟨Z2965,(R Z7844 u52 52),Z2965,Z2965⟩,Z4911⟩⟩,⟨⟨⟨Z267,Z5077,Z267,Z267⟩,⟨(R u24 Z1197 24),(R Z5619 u114 114),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2237 u75 75),Z6585,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3471⟩,⟨⟨(R u76 Z478 76),Z5198,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1578 u63 63),(R Z5805 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2459,Z6799,Z2459,Z2459⟩,Z3778⟩,⟨⟨(R u7 Z714 7),Z5341,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1831 36),Z6030,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2828,Z7298,Z2828,Z2828⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z914 u114 114),(R Z5488 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u71 Z2016 71),(R Z6232 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4970 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5532 u93 93),Z1023,Z1023⟩,⟨(R Z2078 u100 100),Z6322,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z5108 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1313,(R (R Z5652 u63 63) u127 127),Z1313,Z1313⟩,⟨(R u76 Z2275 76),Z6628,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3589⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),Z5237,(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R u1 Z1663 1),(R Z5858 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z6879 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3862⟩,⟨⟨(R Z783 u12 12),(R (R Z5396 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1905,Z6086,Z1905,Z1905⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7564 u52 52),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4990 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5562 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z5146,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u28 Z1405 28),Z5753,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2346,(R Z6668 u52 52),Z2346,Z2346⟩,Z3666⟩,⟨⟨Z647,Z5296,Z647,Z647⟩,⟨(R u36 Z1723 36),(R Z5962 u75 75),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 (R u83 Z2658 83) 115),Z6923,(R u115 (R u83 Z2658 83) 115),(R u115 (R u83 Z2658 83) 115)⟩,Z4128⟩,⟨⟨(R u65 Z843 65),(R Z5424 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z7799,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5055 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5602 u114 114),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2188,Z6480,Z2188,Z2188⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z5174,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),Z5786,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2423,(R Z6710 u52 52),Z2423,Z2423⟩,Z3735⟩,⟨⟨Z683,Z5324,Z683,Z683⟩,⟨Z1802,Z6006,Z1802,Z1802⟩,⟨Z2767,Z7142,Z2767,Z2767⟩,Z4224⟩,⟨⟨Z884,Z5464,Z884,Z884⟩,⟨(R u7 Z1986 7),(R Z6200 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2972 57) 62),Z4919⟩⟩,⟨⟨⟨Z288,(R Z5082 u114 114),Z288,Z288⟩,⟨(R u24 Z1206 24),(R (R Z5624 u63 63) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2241 u75 75),Z6592,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3517⟩,⟨⟨(R u76 Z482 76),(R (R Z5207 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5815 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6849,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),Z5345,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6040,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2854,(R Z7390 u52 52),Z2854,Z2854⟩,(R Z4369 u93 93)⟩,⟨⟨(R u83 Z948 83),(R Z5497 u114 114),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u71 Z2022 71),Z6260,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3119 u92 92) u128 128),Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4950,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u115 (R u83 Z961 83) 115),(R (R Z5507 u63 63) u127 127),(R u115 (R u83 Z961 83) 115),(R u115 (R u83 Z961 83) 115)⟩,⟨(R u36 Z2042 36),Z6276,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z295,Z5089,Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z5632 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2247 36),Z6604,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3546⟩,⟨⟨Z509,Z5218,Z509,Z509⟩,⟨(R u28 Z1612 28),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2489,Z6858,Z2489,Z2489⟩,Z3824⟩,⟨⟨(R u71 Z739 71),Z5371,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u115 Z2864 115),Z7457,(R u115 Z2864 115),(R u115 Z2864 115)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4976 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R Z5539 u93 93),Z1038,Z1038⟩,⟨Z2083,Z6334,Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5724 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2289 u100 100),Z6640,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3642⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5245,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1694 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3874⟩,⟨⟨(R u76 Z796 76),(R Z5406 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1920,(R Z6096 u52 52),Z1920,Z1920⟩,⟨(R u57 Z2940 57),Z7771,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5022,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u54 54),(R Z5570 u93 93),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2157 u46 46),Z6390,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3375⟩,⟨⟨(R u71 Z364 71),Z5153,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5766,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 Z2384 126),(R Z6684 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3677⟩,⟨⟨Z653,Z5310,Z653,Z653⟩,⟨Z1743,Z5974,Z1743,Z1743⟩,⟨(R u115 Z2701 115),Z6951,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z4160⟩,⟨⟨(R u83 (R u65 Z853 65) 83),Z5433,(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨Z1968,Z6152,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z7810 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5611 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,Z6569,Z2206,Z2206⟩,Z3445⟩,⟨⟨Z450,(R (R (R Z5182 u63 63) u114 114) u127 127),Z450,Z450⟩,⟨(R u62 Z1519 62),Z5793,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2448 u127 127),(R Z6757 u75 75),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3759⟩,⟨⟨(R Z702 u94 94),(R Z5330 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1819 36),Z6016,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2806 126),(R Z7179 u75 75),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4261⟩,⟨⟨Z901,(R (R Z5472 u63 63) u127 127),Z901,Z901⟩,⟨(R u7 Z1995 7),(R Z6212 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4956,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z982 24),(R Z5512 u93 93),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2058,(R Z6288 u52 52),Z2058,Z2058⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z303 7),(R Z5096 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1271 121),(R Z5641 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z6614,Z2254,Z2254⟩,Z3566⟩,⟨⟨(R Z517 u12 12),(R Z5225 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 (R u24 Z1623 24) 28),(R (R Z5837 u63 63) u127 127),(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,⟨(R Z2503 u128 128),Z6864,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R Z5376 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,Z6070,Z1895,Z1895⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7463,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4981,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5549 u93 93),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6348,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3328⟩,⟨⟨Z334,Z5120,Z334,Z334⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5737 u63 63) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2318 u46 46),(R Z6648 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3653⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R u65 Z1701 65),Z5899,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6895,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3878⟩,⟨⟨(R u76 Z801 76),Z5415,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z7777,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5040,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5581 u93 93),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2173,Z6400,Z2173,Z2173⟩,Z3386⟩,⟨⟨(R Z386 u88 88),Z5158,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1469,Z5772,Z1469,Z1469⟩,⟨(R u126 Z2391 126),(R Z6694 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨Z658,Z5314,Z658,Z658⟩,⟨(R (R Z1761 u100 100) u114 114),Z5993,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2735,Z7011,Z2735,Z2735⟩,Z4183⟩,⟨⟨Z871,(R Z5437 u114 114),Z871,Z871⟩,⟨Z1973,Z6166,Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z7825 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5072 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,Z6580,Z2220,Z2220⟩,Z3467⟩,⟨⟨(R u76 Z470 76),Z5190,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1565,Z5798,Z1565,Z1565⟩,⟨(R Z2452 u127 127),Z6786,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),(R Z5337 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),(R Z6024 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2818 126),(R Z7273 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4308⟩,⟨⟨Z911,(R (R Z5480 u63 63) u127 127),Z911,Z911⟩,⟨(R u71 Z2010 71),(R Z6224 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121),(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4966 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1006 83),(R Z5517 u93 93),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2071,Z6304,Z2071,Z2071⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z5101 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R (R Z5649 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2271,(R Z6622 u52 52),Z2271,Z2271⟩,Z3583⟩,⟨⟨(R u76 Z585 76),(R Z5231 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5850,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,Z3859⟩,⟨⟨Z774,Z5388,Z774,Z774⟩,⟨Z1900,Z6080,Z1900,Z1900⟩,⟨Z2916,Z7541,Z2916,Z2916⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4985 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u93 93),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2121 121),Z6370,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨(R u7 Z339 7),(R (R Z5126 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1399 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2342,Z6656,Z2342,Z2342⟩,Z3661⟩,⟨⟨Z623,Z5282,Z623,Z623⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u115 (R u83 Z2646 83) 115),(R Z6899 u52 52),(R u115 (R u83 Z2646 83) 115),(R u115 (R u83 Z2646 83) 115)⟩,Z4108⟩,⟨⟨Z811,(R Z5420 u93 93),Z811,Z811⟩,⟨Z1951,Z6116,Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z7791,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1129,Z1129⟩,⟨Z2185,Z6472,Z2185,Z2185⟩,Z3415⟩,⟨⟨(R u1 Z398 1),(R (R Z5164 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1504 62),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,(R Z6704 u52 52),Z2401,Z2401⟩,Z3715⟩,⟨⟨(R Z675 u46 46),Z5319,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R Z2744 u54 54),Z7059,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4192⟩,⟨⟨Z879,Z5455,Z879,Z879⟩,⟨Z1977,(R Z6178 u75 75),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7846 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4912⟩⟩,⟨⟨⟨Z268,Z5078,Z268,Z268⟩,⟨(R u24 Z1200 24),Z5621,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2238 u75 75),Z6586,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3472⟩,⟨⟨(R u76 Z479 76),Z5199,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1584,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1584,Z1584⟩,⟨Z2461,Z6801,Z2461,Z2461⟩,Z3780⟩,⟨⟨(R u7 Z716 7),Z5342,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1833 36),Z6032,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2829,Z7299,Z2829,Z2829⟩,Z4332⟩,⟨⟨(R Z915 u114 114),Z5492,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071,(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4971 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5533 u93 93),Z1025,Z1025⟩,⟨(R Z2079 u100 100),Z6324,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318⟩,⟨⟨(R u71 Z322 71),(R (R Z5109 u93 93) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1322,Z5710,Z1322,Z1322⟩,⟨(R u76 Z2278 76),Z6632,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3596⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5238,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u1 Z1666 1),(R Z5860 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z6884 u75 75),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3863⟩,⟨⟨(R u76 Z785 76),Z5400,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1908,Z6087,Z1908,Z1908⟩,⟨(R (R Z2930 u88 88) u128 128),Z7655,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5011 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1077 24),(R Z5563 u93 93),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨(R u7 Z343 7),(R (R Z5147 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1407 28),Z5754,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,Z3670⟩,⟨⟨(R Z649 u93 93),(R (R Z5297 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1724 36),(R Z5964 u75 75),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 (R u83 Z2659 83) 115),Z6924,(R u115 (R u83 Z2659 83) 115),(R u115 (R u83 Z2659 83) 115)⟩,Z4139⟩,⟨⟨(R u65 Z845 65),(R (R Z5425 u93 93) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6142,Z1959,Z1959⟩,⟨(R u121 Z2954 121),Z7800,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5056 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1143 7),Z5606,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z5176,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1513 62),(R (R Z5787 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2428,(R Z6712 u52 52),Z2428,Z2428⟩,Z3738⟩,⟨⟨Z689,Z5325,Z689,Z689⟩,⟨(R u115 Z1803 115),Z6008,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2769,Z7147,Z2769,Z2769⟩,Z4240⟩,⟨⟨Z885,Z5465,Z885,Z885⟩,⟨(R u7 Z1987 7),(R Z6202 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,Z5085,Z289,Z289⟩,⟨(R u24 Z1207 24),Z5625,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2242,(R Z6594 u52 52),Z2242,Z2242⟩,Z3519⟩,⟨⟨Z483,(R Z5208 u93 93),Z483,Z483⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5816 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6851,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R u7 Z723 7),(R Z5346 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨Z2855,(R Z7393 u52 52),Z2855,Z2855⟩,(R Z4384 u93 93)⟩,⟨⟨(R u115 (R u83 Z950 83) 115),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u115 (R u83 Z950 83) 115),(R u115 (R u83 Z950 83) 115)⟩,⟨(R u71 Z2023 71),Z6262,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3120 u92 92) u128 128),Z4945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26229 ok26229)
