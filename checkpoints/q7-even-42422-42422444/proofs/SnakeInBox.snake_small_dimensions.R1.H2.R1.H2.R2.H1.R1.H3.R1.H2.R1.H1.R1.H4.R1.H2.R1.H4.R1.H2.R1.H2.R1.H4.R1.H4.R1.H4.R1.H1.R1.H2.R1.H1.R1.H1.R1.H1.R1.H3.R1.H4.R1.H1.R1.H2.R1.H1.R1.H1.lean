import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32808 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 1130525562327777302) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192058031) (lf 8191102056431446442020) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 8633850931400998748188) (lf 1155211) (lf 1155211)) (node (lf 128104447385737) (lf 9150539929242110165056) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 1130534359763107882) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437720) (lf 7674755370644922777670) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 9150395800859894513704) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 8486511196778003169364) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 8191093033839028895752) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178789)) (node (node (lf 102814874558611) (lf 864785692495446060) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 137999716098084) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012121219142) (lf 7231862348601457147924) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375461))) (node (node (node (lf 1335431) (lf 12885426183) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1116991671688265780) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1130534358689366042) (lf 50032947060803) (lf 50032947060803)) (node (lf 1085498367919587536) (lf 8191291208715307974694) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7526974222789667537028) (lf 864776896402423836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218878664867) (lf 9150593972437638709312) (lf 96218878664867) (lf 96218878664867)) (node (lf 6510223437) (lf 1130517868430622782) (lf 6510223437) (lf 6510223437)) (node (lf 210014640652382) (lf 1044957173300052048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182836931262867980292) (lf 7822338313941447966760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 15033204832) (lf 12148170915) (lf 12148170915)) (node (lf 6376087631) (lf 7969849198544423469064) (lf 6376087631) (lf 6376087631)) (lf 3260721)) (node (node (lf 88521223348365) (lf 1035922479141044268) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325103) (lf 137997836484616) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803303) (lf 1044953870738587668) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202319010) (lf 12483067962) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1053955576127045770) (lf 1130534359092019232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056439) (lf 936853181466918960) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 1116978477548650524) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 13691027532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 1130522267014070342) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227913)) (node (node (lf 1252017190627065862) (lf 128654135607336) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259559) (lf 1080987063388209242) (lf 12819259559) (lf 12819259559)) (node (lf 12986944728738332016672) (lf 8781623031379431981064) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440961)) (node (node (lf 10805829787) (lf 8633913994989921583156) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1130496974353940492) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 7969885235038023893014) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 581639) (lf 1080992560946429959) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 9150620990736868098106) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 1130514568285077542) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 7969876249829001691198) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 7822194198753371848744) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8634112166567665778764) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1130534363252768862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391)) (node (node (lf 87970997764232) (lf 9150666016837537234984) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120705065) (lf 8634112177562782056544) (lf 8120705065) (lf 8120705065)) (node (lf 15772475619) (lf 7305793435686459179020) (lf 15772475619) (lf 15772475619)) (lf 3391829)) (node (node (lf 87046201075363972919820304) (lf 8633995059783214399540) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6778691653) (lf 1130514567077117972) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 891800691847594016) (lf 1957999) (lf 1957999)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 1035926877187555380) (lf 3422904355) (lf 3422904355)) (node (lf 4765294601) (lf 1130493676758532122) (lf 4765294601) (lf 4765294601)) (node (lf 1080995317913796782) (lf 8191237164420267802660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155085) (lf 810733700873879580) (lf 1155085) (lf 1155085)) (node (lf 127554691580040) (lf 126456722931776) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027448523) (lf 138002265882672) (lf 14027448523) (lf 14027448523)) (node (lf 2056379) (lf 8781587036667273412678) (lf 2056379) (lf 2056379))) (node (node (lf 5570256915) (lf 8486340035802906968104) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446929) (lf 1117009263874310228) (lf 62126769446929) (lf 62126769446929)) (node (lf 12765570287405265141786) (lf 7969741112153366380552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 837755303000948874) (lf 112161729380396) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126002723126591642) (lf 138001460928574) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407277777095) (lf 855765297221992468) (lf 131407277777095) (lf 131407277777095)) (lf 3506533))) (node (node (node (lf 1335443) (lf 1117004866834595916) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 9150639001836842729524) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 137999447097376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506990739664) (lf 1044957170481479718) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 139275) (lf 918820091930968092) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 8634112159970596012096) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 1130534361105285182) (lf 62128917192721) (lf 62128917192721)) (lf 3187075)) (node (node (lf 117108525670547) (lf 8633995053186144632872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 136354475212896) (lf 1466515) (lf 1466515)) (node (lf 123160269275294) (lf 8191237149027105013768) (lf 123160269275294) (lf 123160269275294)) (lf 3522869)) (node (node (lf 990879889489035404) (lf 8486511174787770613804) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592305) (lf 1103496267042521096) (lf 4362592305) (lf 4362592305)) (node (lf 136355549880550) (lf 7969714098252183502870) (lf 136355549880550) (lf 136355549880550)) (lf 3441009))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 11074084997) (lf 11074084997)) (node (lf 810742502202318980) (lf 1035930175722438714) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388872717) (lf 1130507971080994852) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 936856480001851440) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 1035913683048103964) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1008918473160212556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 1130517869235929162) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 1237139) (lf 1035920280117788712) (lf 1237139) (lf 1237139)) (node (lf 16577454247) (lf 131948912345178) (lf 16577454247) (lf 16577454247)) (node (lf 123709890961617) (lf 7969669056758351577100) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 10671579287) (lf 864790090541957172) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1130512367516958732) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498250) (lf 1044953870872805398) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3219847))) (node (node (node (lf 1630343) (lf 6346436651858344083484) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 7822338327135587500096) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 1130525563401519142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991351) (lf 7674737355146901635140) (lf 991351) (lf 991351))) (node (node (lf 5435957257) (lf 774711501595705384) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 14227816532) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 6051198663690790535176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293463)) (node (node (lf 118757994430600) (lf 810742496966901804) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405189058732654632) (lf 9150666047623862812768) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15772442787) (lf 8781541968785162420236) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 12953329823) (lf 954862083089530932) (lf 12953329823) (lf 12953329823)) (node (lf 116561924366530) (lf 1130488178931875862) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129856929839) (lf 7674728328156437577760) (lf 62129856929839) (lf 62129856929839)) (lf 774711504212951080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926879402246196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1008905279289163828) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 1130507970409906202) (lf 5973352517) (lf 5973352517)) (node (lf 1974385) (lf 936839987327270950) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 8633886960198017777692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 1008911876090445888) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 138003205521456) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 1044957172628963398) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 7527136365566029725736) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491159056) (lf 8855491114249139077204) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832804045) (lf 882780298319101960) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 18143888236557) (lf 8486457131592242069548) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 8191237155624174780436) (lf 131407143526567) (lf 131407143526567)) (lf 3424615))) (node (node (node (lf 1089541) (lf 1053958868151468039) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 8265006138411358617658) (lf 95119098552483) (lf 95119098552483)) (node (lf 113813212455107) (lf 1130514567882424352) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 7969876238833885413418) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 123155772080156) (lf 253963) (lf 253963)) (node (lf 8633913991695816810658) (lf 9150639008433912496192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 132506252353743) (lf 1103500669115629636) (lf 132506252353743) (lf 132506252353743)) (lf 3252619)) (node (node (lf 14295474325) (lf 954855486690852904) (lf 14295474325) (lf 14295474325)) (node (lf 3557187621) (lf 16643981412) (lf 3557187621) (lf 3557187621)) (node (lf 14966964382) (lf 8191246156226359771144) (lf 14966964382) (lf 14966964382)) (lf 3277113)) (node (node (lf 4228128799) (lf 8634112148975479734316) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 138004279656456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136355549880488) (lf 936831191234248726) (lf 136355549880488) (lf 136355549880488)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 128649974726663) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 8634085135074296856634) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 1130517866685792292) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 1071965570347876400) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 8634112140179386712092) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 1080976068271882316) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 138004280197194) (lf 46734814781461) (lf 46734814781461)) (lf 3211535)) (node (node (lf 14563860629) (lf 8634085125178692206632) (lf 14563860629) (lf 14563860629)) (node (lf 135252682358950) (lf 1117019159478976602) (lf 135252682358950) (lf 135252682358950)) (node (lf 1013431976714764448) (lf 7231889365801174908940) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)) (node (node (lf 14966579351) (lf 8633941016587685855284) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 9224444022773874507946) (lf 7969759136447480545306) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 756690506016423964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 8486421113790339317824) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898083468) (lf 1130507971483648042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040055) (lf 7969930296323065118788) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 9150359772062875484200) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 6272568599774962565128) (lf 8120901717) (lf 8120901717)) (lf 3244315)) (node (node (lf 50031738740763) (lf 9150395803058917769260) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 1117021358502264932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 1044949472155140108) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139)) (node (node (lf 106113677893777) (lf 8634031088580233429044) (lf 106113677893777) (lf 106113677893777)) (node (lf 954875284410613892) (lf 1130496975025029142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960551) (lf 7969885240535582031904) (lf 7449960551) (lf 7449960551)) (lf 92368037167144)))) (node (node (node (node (lf 1335429) (lf 102263641817146) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 9150593965840568942644) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658427460) (lf 1130517866014703642) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1657386792661942320) (lf 7305793449980110340134) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 112710479093893) (lf 837755299309240348) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 1080969471202115648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 138004682096688) (lf 16040714439) (lf 16040714439)) (node (lf 7986864223) (lf 1044953874362466378) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161240211) (lf 864783494143279144) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 15435874394) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 127552476020744) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 1279038238836817932) (lf 11543543852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405487) (lf 1130491476527284232) (lf 106115691405487) (lf 106115691405487)) (node (lf 8781695141208057757862) (lf 8781541973183208931348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 918836584605384762) (lf 95119098552453) (lf 95119098552453)) (node (lf 927853687049044106) (lf 1103503965234642976) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 8191327239711350259754) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 136349911810076) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 8634031101774372962380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 138004280148036) (lf 132506252353681) (lf 132506252353681)) (lf 3482023)) (node (node (lf 117108525670533) (lf 11275026472) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566751396) (lf 136355146301546) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287299617) (lf 8191291192222633558024) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 6375596059) (lf 9150638997438796218412) (lf 6375596059) (lf 6375596059)) (node (lf 12953567392) (lf 1130488178260787212) (lf 12953567392) (lf 12953567392)) (node (lf 58830516477995) (lf 7305793441184017317910) (lf 58830516477995) (lf 58830516477995)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 1053965467167572064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774371) (lf 1080966172667314234) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713566560397) (lf 137999849750566) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 127557845057584) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 9150638988642703196188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 8634085144969901506636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 1130534362313244752) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326223)) (node (node (lf 10805747849) (lf 8634112146776456478760) (lf 10805747849) (lf 10805747849)) (node (lf 1107989973884518550) (lf 1035951066443448416) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859683) (lf 891789696731316236) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 53328528793629) (lf 918833286070501428) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 1130488178797658132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 8781541976481743814682) (lf 16175177933) (lf 16175177933)) (lf 3359103))) (node (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 3288670217) (lf 8265096213702441074752) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 1130517867088445482) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583256) (lf 1044953873959813188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940553) (lf 810740297943646248) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 116554944168020) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 7674566185375712411656) (lf 16711950553) (lf 16711950553)) (lf 3178785)) (node (node (lf 85232590957989897477251082) (lf 8486340038001930223660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 9150666050922397696102) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365607) (lf 1071984264059142156) (lf 61029808365607) (lf 61029808365607)) (lf 3408225)) (node (node (lf 15100813457) (lf 123157382692916) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 1130514567211335702) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192090855) (lf 1044957170078826528) (lf 132507192090855) (lf 132507192090855)) (lf 1035920280117379083))))) (node (node (node (node (node (lf 286725) (lf 94567328858156) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 138004279771158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 1044926384021225508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269899) (lf 9150359765465805717532) (lf 1269899) (lf 1269899)) (node (lf 92919873962120) (lf 12885639232) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989319) (lf 138001460478000) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521933528) (lf 7969930297422576746566) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 7084387486198430908456) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 8634085149367948017748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 1044925282630533128) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 8265006130714777223212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078634) (lf 137999850315814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13208400242012121219110) (lf 7305649324896429572116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391845))) (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 8634112153373526245428) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 1130493677161185312) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124990184) (lf 1044949473899970598) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7527046280383705464964) (lf 864776897073512476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 1053947873035321408) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965261) (lf 1103500668712976446) (lf 7583965261) (lf 7583965261)) (node (lf 210014640652350) (lf 8781650092559614853200) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10182981046450943836164) (lf 112161460944936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 126458870415456) (lf 12148170899) (lf 12148170899)) (node (lf 6376087583) (lf 7305793433487435923464) (lf 6376087583) (lf 6376087583)) (lf 3309873)) (node (node (lf 990879889489084564) (lf 1053936877918961708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325087) (lf 1130507969201946632) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404841) (lf 1044957169273520148) (lf 132506789404841) (lf 132506789404841)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 15704342535) (lf 4630683653) (lf 4630683653)) (node (lf 774711505958748292) (lf 136351925076026) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 972881979022753840) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1008892085149630492) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 128656551526476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 1130525565549002822) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260681)) (node (node (lf 1252017190627065862) (lf 131952670539816) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259543) (lf 1117015860944044122) (lf 12819259543) (lf 12819259543)) (node (lf 1585320401054597152) (lf 1044957168468213768) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522881)) (node (node (lf 10805829783) (lf 7527136372163099492404) (lf 10805829783) (lf 10805829783)) (node (lf 5570650179) (lf 137998104920076) (lf 5570650179) (lf 5570650179)) (node (lf 131407546245347) (lf 8781541974282720559126) (lf 131407546245347) (lf 131407546245347)) (lf 3473785))) (node (node (node (lf 1122439) (lf 1117021359509012586) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 8855491099955487916090) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 1103496269055787046) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 7969885257028256448574) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 94569274638376) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8855473095452583051340) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 130857453920366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211543)) (node (node (lf 118757994446996) (lf 6862999537914772619308) (lf 118757994446996) (lf 118757994446996)) (node (lf 171528109326376) (lf 9150621011627589025888) (lf 171528109326376) (lf 171528109326376)) (node (lf 15504007363) (lf 7969876222341210996748) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 10625756967207516225552) (lf 8855355988668131672116) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1130517865612050452) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 972865486348222496) (lf 62129856929895) (lf 62129856929895)) (lf 774704907143184412)))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 1053941275965472820) (lf 6644129827) (lf 6644129827)) (node (lf 5973352519) (lf 1130494776270176282) (lf 5973352519) (lf 5973352519)) (node (lf 1080995317913600174) (lf 8191291207615796346916) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 42334217805837) (lf 8264952078723155656732) (lf 42334217805837) (lf 42334217805837)) (node (lf 127554691563656) (lf 128655746220096) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027448519) (lf 134704133701680) (lf 14027448519) (lf 14027448519)) (node (lf 3113076) (lf 8191327255104513048646) (lf 3113076) (lf 3113076))) (node (node (lf 10134659219) (lf 8633913988392851816488) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 8634112170965712289876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305045) (lf 8191102041038283653128) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 8633995055385167888428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 138001997799494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 891794094777827348) (lf 131407277777063) (lf 131407277777063)) (lf 3539301))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 9150666023434607001652) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1130507970812559392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1071984265803972646) (lf 974947) (lf 974947))) (node (node (lf 139271) (lf 8265096193911231774748) (lf 139271) (lf 139271)) (node (lf 129205167055019) (lf 8855473088855513284672) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298487312) (lf 1130512371275055172) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195139)) (node (node (lf 117110136283283) (lf 9150503887250951602216) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 15435874404) (lf 12550824099) (lf 12550824099)) (node (lf 15034212510) (lf 1044942874816839688) (lf 15034212510) (lf 15034212510)) (lf 3178809)) (node (node (lf 1302559) (lf 8634085127377715462188) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 1130517864806744072) (lf 4362592289) (lf 4362592289)) (node (lf 1117024664621465768) (lf 8781370837496880168982) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 16644104312) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1053944574500356154) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 1130511269615927332) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 972885277557686320) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1053928081826021404) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 112156897656908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 1130522267282505802) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 1302679) (lf 1053934678895706152) (lf 1302679) (lf 1302679)) (node (lf 16577454231) (lf 136347495727194) (lf 16577454231) (lf 16577454231)) (node (lf 123709890896033) (lf 8781325796003048243212) (lf 123709890896033) (lf 123709890896033)) (lf 3408201)) (node (node (lf 12819095707) (lf 8265006135112823734324) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1130514566540247052) (lf 14161584323) (lf 14161584323)) (node (lf 9224444023324234498218) (lf 8781623039076013375510) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3375485))) (node (node (node (lf 1122313) (lf 6641584557038233780252) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 112163071557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 138004279902246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 7969885260326791331908) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 8486276985408123666472) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 7231790284410349322248) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 1269787) (lf 8264952087519248678956) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1053968763756265572) (lf 1531963) (lf 1531963)) (node (lf 55531981545509) (lf 8191264172823892541452) (lf 55531981545509) (lf 55531981545509)) (lf 3391835)) (node (node (lf 15100813471) (lf 8265096207105371308084) (lf 15100813471) (lf 15100813471)) (node (lf 954875284410613892) (lf 1130491477466808342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211047) (lf 7969876233336327274528) (lf 7584211047) (lf 7584211047)) (lf 954855489039663144)))) (node (node (node (node (lf 1106053) (lf 864793387331960839) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 8486511179185817124916) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 1130511268944838682) (lf 5436383241) (lf 5436383241)) (node (lf 62129856716849) (lf 972868784883105830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479126669) (lf 7084387479601361141788) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 105559827890240) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 138003608223792) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 8781650087062056714310) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 7822284270745919422504) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645356941328) (lf 9150639019429028773972) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14832803997) (lf 891787497708060680) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 15944730714125) (lf 9150539918246993887276) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1130484879457419272) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 7674737328758622568468) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 872488965) (lf 1053958870097805396) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 8633941019886220738618) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206509478091) (lf 1103496268653133856) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 7969885246033140170794) (lf 811059) (lf 811059))) (node (node (lf 253959) (lf 10469802012) (lf 253959) (lf 253959)) (node (lf 8633859947400709554314) (lf 9150666030031676768320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 1130522266879852612) (lf 132506252353741) (lf 132506252353741)) (lf 3285391)) (node (node (lf 12147925125) (lf 8634031081983163662376) (lf 12147925125) (lf 12147925125)) (node (lf 3557072917) (lf 128658296356966) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 1044943974328483848) (lf 1843297) (lf 1843297)) (lf 3309881)) (node (node (lf 6375612447) (lf 8855473077860397006892) (lf 6375612447) (lf 6375612447)) (node (lf 12953567392) (lf 1130534357481406472) (lf 12953567392) (lf 12953567392)) (node (lf 1925227) (lf 972859988790083606) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 128651921014874) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 9150593969139103825978) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301387) (lf 1130525563267301412) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 999913472794427440) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 8855473069064303984668) (lf 1433759) (lf 1433759)) (node (lf 95119165653132) (lf 1117004865827717196) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308436063486623812) (lf 1130534361910591562) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244303)) (node (node (lf 10805764233) (lf 9150593959243499175976) (lf 10805764233) (lf 10805764233)) (node (lf 135252682358934) (lf 1080992560946430042) (lf 135252682358934) (lf 135252682358934)) (node (lf 1013431976714698912) (lf 7674611223571009454092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244363)) (node (node (lf 14966841503) (lf 9150449850652492824628) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 138004279689228) (lf 15235342531) (lf 15235342531)) (node (lf 16175177963) (lf 8191120065332397817882) (lf 16175177963) (lf 16175177963)) (lf 3473789))) (node (node (node (lf 11342520453) (lf 8633832917002489233436) (lf 11342520453) (lf 11342520453)) (node (lf 3288670245) (lf 9150503900445091135552) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1130511270018580522) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 8191291225207982391364) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 7527082322370501181480) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 6272586614173472079880) (lf 8120967257) (lf 8120967257)) (lf 3277083)) (node (node (lf 50031738707987) (lf 7084387488397454164012) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629418) (lf 1117024657037197412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13134604253569890156580) (lf 1044953870201716748) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277151)) (node (node (lf 123705863938193) (lf 8855392017465150701620) (lf 123705863938193) (lf 123705863938193)) (node (lf 116561924366468) (lf 137998776008726) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960527) (lf 8781541979780278698016) (lf 7449960527) (lf 7449960527)) (lf 92368305602600)))) (node (node (node (node (lf 1597573) (lf 102263910252602) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1035926877187637300) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658411016) (lf 1130522264061280282) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 202317723467824) (lf 7969876236634862157862) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552835717) (lf 8633913981795782049820) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 1008911876358930496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1130511271360757822) (lf 16040845519) (lf 16040845519)) (node (lf 7986864191) (lf 1044957172897398858) (lf 7986864191) (lf 7986864191))) (node (node (lf 7748434236364146507923) (lf 8633941009990616088616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 15704342618) (lf 3959840787) (lf 3959840787)) (node (lf 6510338139) (lf 1071931485487235080) (lf 6510338139) (lf 6510338139)) (lf 3178801)) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405471) (lf 1130493675550572552) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076843046387410583718) (lf 8191264177221939052564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 8265096210403906191418) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634004080183119200394) (lf 1130525562998865952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056437) (lf 1044953872214982698) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 85768618590236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 1130534361507938372) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3383707)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751380) (lf 136355548954736) (lf 134152566751380) (lf 134152566751380)) (node (lf 1585320401457315920) (lf 1044949471886704648) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 4228112407) (lf 9150666019036560490540) (lf 4228112407) (lf 4228112407)) (node (lf 1581216) (lf 1130491476795719692) (lf 1581216) (lf 1581216)) (node (lf 1630363545429098570) (lf 7674728322658879438870) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 73735) (lf 126452897726564) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 1116994970223149114) (lf 11745435815) (lf 11745435815)) (node (lf 121509793849485) (lf 1130507971215212582) (lf 121509793849485) (lf 121509793849485)) (node (lf 958565) (lf 127558247759920) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 9150666010240467468316) (lf 1187857) (lf 1187857)) (node (lf 129753983254668) (lf 9150593979034708475980) (lf 129753983254668) (lf 129753983254668)) (node (lf 117112149942421) (lf 1103503968992739416) (lf 117112149942421) (lf 117112149942421)) (lf 3178773)) (node (node (lf 14563942549) (lf 8855473075661373751336) (lf 14563942549) (lf 14563942549)) (node (lf 4362510377) (lf 1053965465221365856) (lf 4362510377) (lf 4362510377)) (node (lf 6913040483) (lf 936825693676109836) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 53330676293661) (lf 8265060178308352278580) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 8191264180520473935898) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 221195) (lf 774704903854850076) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 954868680830386240) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 1130522265135022122) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456473) (lf 8781623064364780814404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027071633) (lf 8264952085320225423400) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 1053958868151517268) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 6125057697579801018376) (lf 136354476007636) (lf 136354476007636)) (lf 3211553)) (node (node (lf 85232590957988797898440714) (lf 8633913990591875072044) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911276715) (lf 9150666053121420951658) (lf 105015911276715) (lf 105015911276715)) (node (lf 65428391780423) (lf 7305586274501646270484) (lf 65428391780423) (lf 65428391780423)) (lf 3440993)) (node (node (lf 15101075617) (lf 12080414772) (lf 15101075617) (lf 15101075617)) (node (lf 113263053914246) (lf 1103496267982045206) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090831) (lf 8781650066171335786528) (lf 132507192090831) (lf 132507192090831)) (lf 1116985075625295912))))) (node (node (node (node (node (lf 286727) (lf 1035922481624170540) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 1008905279020679220) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 1130534358420930582) (lf 5436399685) (lf 5436399685)) (node (lf 131407411994799) (lf 999889283538354212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1400971) (lf 7527082315773431414812) (lf 1400971) (lf 1400971)) (node (lf 127554691580068) (lf 123158187999296) (lf 127554691580068) (lf 127554691580068)) (node (lf 7449731143) (lf 138001863180336) (lf 7449731143) (lf 7449731143)) (node (lf 136905574121688) (lf 8191291226307494019142) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1812127763) (lf 837761895707918376) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1035944469373681748) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224209946) (lf 747672308155727880) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 8633941012189639344172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1126004372998078618) (lf 138000118751274) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608643239) (lf 8191102047635353419796) (lf 128108608643239) (lf 128108608643239)) (lf 3424613))) (node (node (node (lf 1335435) (lf 12885426187) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 9150620987438333214772) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 1130494776672829472) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990160) (lf 8191327237512327004198) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7527046286980976582794) (lf 8486367050803601473564) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 1080969471202197568) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 1130525565012131902) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014640521278) (lf 1071984268622544976) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12147925139) (lf 918826689000734760) (lf 12147925139) (lf 12147925139)) (node (lf 1532083) (lf 128657893703776) (lf 1532083) (lf 1532083)) (node (lf 12913153249393756454942) (lf 7674728314962298044424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375413)) (node (node (lf 990879889489084556) (lf 1116987273641672748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299262110) (lf 1130512367248523272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136904835915945) (lf 1071984264596013076) (lf 136904835915945) (lf 136904835915945)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 15704580202) (lf 9463472261) (lf 9463472261)) (node (lf 810740302977712260) (lf 1008908577555562554) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388921869) (lf 1130496975964553252) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 127556100014128) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 8486511165991677591580) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 131955086458956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 138004280164422) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 152834129715206) (lf 136350717116456) (lf 152834129715206) (lf 152834129715206)) (node (lf 12013854871) (lf 126450683117658) (lf 12013854871) (lf 12013854871)) (node (lf 123710025179345) (lf 1071984263790706696) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 12819112095) (lf 7822284277342989189172) (lf 12819112095) (lf 12819112095)) (node (lf 6644392003) (lf 1130507969470382092) (lf 6644392003) (lf 6644392003)) (node (lf 131407411962027) (lf 7969930271034297679894) (lf 131407411962027) (lf 131407411962027)) (lf 3506553))) (node (node (node (lf 1237127) (lf 1117021359777448042) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 9150639005135377612858) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1130517866820010022) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007221) (lf 8191291221909447508030) (lf 2007221) (lf 2007221))) (node (node (lf 2214731785) (lf 774711500924616744) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150621000632472748108) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 138004683096174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227927)) (node (node (lf 118757323341960) (lf 7822230229749414133804) (lf 118757323341960) (lf 118757323341960)) (node (lf 171531867422760) (lf 8855491120846208843872) (lf 171531867422760) (lf 171531867422760)) (node (lf 15504007331) (lf 7674737324360576057356) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 10805829789) (lf 9150503893848021368884) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289283) (lf 1103500665894404116) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211051) (lf 7969849211738563002400) (lf 7584211051) (lf 7584211051)) (lf 774711497837576199)))) (node (node (node (node (lf 548883) (lf 12080701492) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1080962874132348980) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 1130496975293464602) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317645164718) (lf 1044949473765752868) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 810733701544968220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 138002668585008) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 1044953874094030918) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 8855274917277769089064) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 8855473099850629562452) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305037) (lf 1044926382142177288) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 138003608412254) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 127553281327124) (lf 135805324288199) (lf 135805324288199)) (lf 3359079))) (node (node (node (lf 1597603) (lf 14228217940) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 105565599039546) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 1130511269347491872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 891806189405732906) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 954848889621086236) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 9150620994035402981440) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085573325) (lf 1130514570298343492) (lf 123709085573325) (lf 123709085573325)) (lf 3219847)) (node (node (lf 10537312389) (lf 116559507521576) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 15704342628) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 7674737322161552801800) (lf 123160269275294) (lf 123160269275294)) (lf 3211577)) (node (node (lf 2214846491) (lf 9150593961442522431532) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1130522262853320712) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957033582760) (lf 7969759134248457289750) (lf 131957033582760) (lf 131957033582760)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 10846892702916925472774) (lf 1080966172667232314) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495237412451287052) (lf 1130512369127571492) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 936857579513495600) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 1080949679992897564) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1035940071327088716) (lf 95119232770189) (lf 95119232770189)) (node (lf 116562394103954) (lf 999910175803162698) (lf 116562394103954) (lf 116562394103954)) (lf 3293453)) (node (node (lf 10805764245) (lf 1080956277062582312) (lf 10805764245) (lf 10805764245)) (node (lf 16577257623) (lf 1053968763756265562) (lf 16577257623) (lf 16577257623)) (node (lf 123709622460577) (lf 8191075021639542636556) (lf 123709622460577) (lf 123709622460577)) (lf 3457353)) (node (node (lf 14966579355) (lf 864790091213045812) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1130517865075179532) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234301610) (lf 1044957169407737878) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869))) (node (node (node (lf 2751537157) (lf 7822176177757792567324) (lf 2751537157) (lf 2751537157)) (node (lf 3288670247) (lf 918839883140268096) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1130534359494672422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974951) (lf 1044943978355015748) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 8633850937998068514856) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 14227898452) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 7305577260705321746440) (lf 6510288981) (lf 6510288981)) (lf 3162395)) (node (node (lf 32437673631771) (lf 8486313016404165951532) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 1117019159478976612) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603345245797105732) (lf 7969930265536739541004) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3440987)) (node (node (lf 12953329821) (lf 954862083760619572) (lf 12953329821) (lf 12953329821)) (node (lf 112163408068740) (lf 1130493676490096662) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211023) (lf 8191237162221244547104) (lf 7584211023) (lf 7584211023)) (lf 11275395112)))) (node (node (node (node (lf 1138821) (lf 918836583665713159) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 8634085131775761973300) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 1130512368456482842) (lf 5973254153) (lf 5973254153)) (node (lf 202317723713616) (lf 999890383049981990) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112711552868493) (lf 7527109337371195686940) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747488291) (lf 1035933474257322048) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040714443) (lf 16443572272) (lf 16040714443) (lf 16040714443)) (node (lf 1941725) (lf 8191291228506517274698) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 15033172058) (lf 1466419) (lf 1466419)) (node (lf 14832738461) (lf 936823494652854280) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 18143888187405) (lf 11543461932) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 1130485978969063432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266394310) (lf 7969885233938512265236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391851))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 8855301948771138011194) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206375243971) (lf 1130517866417356832) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 8781541985277836836906) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 128653330300956) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 8265096220299510841420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 1130525565414785092) (lf 123709085556881) (lf 123709085556881)) (lf 3318163)) (node (node (lf 14295408773) (lf 8855392010868080934952) (lf 14295408773) (lf 14295408773)) (node (lf 11363716796102272647188) (lf 136354877866086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 7969903241739952013320) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 2080595991) (lf 9150620983040286703660) (lf 2080595991) (lf 2080595991)) (node (lf 1581246) (lf 1130484879725854732) (lf 1581246) (lf 1581246)) (node (lf 61030076801099) (lf 1071939182068629526) (lf 61030076801099) (lf 61030076801099)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 128652189450330) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1035930175722520634) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1130534359360454692) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 127557308121136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 9150620974244193681436) (lf 1695903) (lf 1695903)) (node (lf 129753983303844) (lf 1008918473428697164) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308436063486623764) (lf 1130525566220091472) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260687)) (node (node (lf 14563942551) (lf 1053934678895788072) (lf 14563942551) (lf 14563942551)) (node (lf 135251876954262) (lf 1117021358502264922) (lf 135251876954262) (lf 135251876954262)) (node (lf 1013431976446263456) (lf 8191120057635816423436) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260747)) (node (node (lf 8191210140627843104918) (lf 7822338320538517733428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 15906726093) (lf 127553683980314) (lf 15906726093) (lf 15906726093)) (lf 3506557))) (node (node (node (lf 11342585993) (lf 6641602571436743295004) (lf 11342585993) (lf 11342585993)) (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1130512369530224682) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 1044949475913236548) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 7822230227550390878248) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 7231844327605877866504) (lf 15101272277) (lf 15101272277)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 837764094731173932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 8855491124144743727206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603345245796859940) (lf 8781623033578455236620) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3318163)) (node (node (lf 123708011454621) (lf 9150539922645040398388) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1130507970141470742) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 7969930276531855818784) (lf 7449960495) (lf 7449960495)) (lf 92368037249064)))) (node (node (node (node (lf 1138823) (lf 1053944574500093959) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 1053941275965554740) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (node (lf 132507192074449) (lf 7969885243834116915238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 9150422815860589019164) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 8486511185782886891584) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 1130512370872401982) (lf 1712209) (lf 1712209)) (node (lf 7986733119) (lf 1044953874765119568) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 8855301938875533361192) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 16107044954) (lf 1482931) (lf 1482931)) (node (lf 6510338127) (lf 7231979435594699227144) (lf 6510338127) (lf 6510338127)) (lf 3211569)) (node (node (lf 88521223397517) (lf 128654404042796) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1130494775062216712) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 8191291198819703324692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631))) (node (node (node (lf 2483134469) (lf 15033524320) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 954865382295502906) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576194228362) (lf 134705744969760) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2007267) (lf 1044957170749915178) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 1035913683048022044) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 13690945612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1130514570432561222) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 11275108392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 123152013983834) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585320401457315872) (lf 8191327221019652587528) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277119)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 7969876227838769135638) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 188423) (lf 136348502524004) (lf 188423) (lf 188423)) (node (lf 15503532199) (lf 8634112156672061128762) (lf 15503532199) (lf 15503532199)) (node (lf 121510062301381) (lf 1130511269750145062) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 130857453862960) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 6641602578033813061672) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1035940071327170636) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1130534362850115672) (lf 119311307415701) (lf 119311307415701)) (lf 3195157)) (node (node (lf 14563844233) (lf 8855491090059883266088) (lf 14563844233) (lf 14563844233)) (node (lf 8120705077) (lf 1080987063388242016) (lf 8120705077) (lf 8120705077)) (node (lf 7181475939) (lf 972854491231944716) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 10625612834976808796176) (lf 918833286741590068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5704884293) (lf 137998641790996) (lf 5704884293) (lf 5704884293)) (node (lf 15906480301) (lf 8191291202118238208026) (lf 15906480301) (lf 15906480301)) (lf 3408255))) (node (node (node (lf 352267) (lf 774704904525938716) (lf 352267) (lf 352267)) (node (lf 128104447402149) (lf 8486457142587358347328) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214727) (lf 1130525563669954602) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933528) (lf 1044957172494745668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 936836693155217544) (lf 810740298614734888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16040583343) (lf 1080980466318393428) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 738665108900970504) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 7822284272944942678060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 137998105485324) (lf 105015911276699) (lf 105015911276699)) (node (lf 65428391780391) (lf 8781325800401094754324) (lf 65428391780391) (lf 65428391780391)) (lf 3490145)) (node (node (lf 123708011454609) (lf 126455917625396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1130517865746268182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090799) (lf 1071984265401319456) (lf 132507192090799) (lf 132507192090799)) (lf 837764098019508268))))) (node (node (node (node (node (lf 548871) (lf 1053936880133685292) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 98962758123572) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 1130491477735243802) (lf 5973270597) (lf 5973270597)) (node (lf 1080995317913796814) (lf 127554355068964) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1663115) (lf 98966515908636) (lf 1663115) (lf 1663115)) (node (lf 1044928033423917192) (lf 12885721152) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 138001997414448) (lf 7449862223) (lf 7449862223)) (node (lf 2056427) (lf 1044949476047454278) (lf 2056427) (lf 2056427))) (node (node (lf 3422773267) (lf 8264979106917989695528) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446953) (lf 1080980466318475348) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558295504352788506) (lf 7674593206973476683784) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 837756402579759242) (lf 9150449846254446313516) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1126004372998013082) (lf 16845283376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805726957799) (lf 8191120062033862934548) (lf 135805726957799) (lf 135805726957799)) (lf 3457381))) (node (node (node (lf 1597579) (lf 12886040640) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 8855491096656953032756) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 1130496975696117792) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124957392) (lf 1044953871946547238) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7527046286980775231620) (lf 8633941003393546321948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 1116998268758032448) (lf 129204227498147) (lf 129204227498147)) (node (lf 7584096337) (lf 138004280098878) (lf 7584096337) (lf 7584096337)) (node (lf 210014103650366) (lf 1071984269562069086) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14295408787) (lf 918826689671823400) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 15034212558) (lf 7969876220142187741192) (lf 15034212558) (lf 15034212558)) (lf 3424565)) (node (node (lf 990878240020267148) (lf 1008900881242652716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1130514566271811592) (lf 1581121) (lf 1581121)) (node (lf 136905372803241) (lf 7305631311597431685142) (lf 136905372803241) (lf 136905372803241)) (lf 3408241))) (node (node (node (lf 10000343173) (lf 15704342539) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 102261293006906) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 137999715532836) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 891820483057057840) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 8634085118581622439964) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 136353133035596) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107603027) (lf 1130534361642156102) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 1252017190627065862) (lf 92365688356904) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819161239) (lf 128649974808666) (lf 12819161239) (lf 12819161239)) (node (lf 123710025113761) (lf 7305586270103599759372) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1130511268005314572) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 8781587010278994346006) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1117024658043895920) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 9150666026733141884986) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 1130522264866586662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 8781623061066245931070) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 8264916056523206393896) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150639015030982262860) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 7969624018563054534664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079)) (node (node (lf 118757994446984) (lf 98967589650476) (lf 118757994446984) (lf 118757994446984)) (node (lf 171531867521064) (lf 9150639026026098540640) (lf 171531867521064) (lf 171531867521064)) (node (lf 15772442819) (lf 7969885229540465754124) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 123705863954589) (lf 116560312827956) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 1130534358286712852) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 7305793446681575456800) (lf 62129856929871) (lf 62129856929871)) (lf 774711497837576203)))) (node (node (node (node (lf 548899) (lf 12080734260) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1116991671688183860) (lf 11476967587) (lf 11476967587)) (node (lf 5973270537) (lf 137999044444186) (lf 5973270537) (lf 5973270537)) (node (lf 1076488969238724782) (lf 1044957170347261988) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000833945388945089052676) (lf 8486313007608072929308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 136352327729216) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040730831) (lf 134704670638128) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 8781623065464292442182) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 9150422822457658785832) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 9150621005030519259220) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101304989) (lf 7969759126551875895304) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 138004682154094) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 7305793440084505690132) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 1035944471588290644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 864793389076840506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 1130512368859136032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 127554757722154) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 8634031075386093895708) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 8855491103254022799424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178595533) (lf 1130517868833275972) (lf 132505178595533) (lf 132505178595533)) (lf 3227907)) (node (node (lf 12147990677) (lf 8265096200508301541416) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 16107044964) (lf 1482805) (lf 1482805)) (node (lf 123160269275294) (lf 7969885227341442498568) (lf 123160269275294) (lf 123160269275294)) (lf 3227961)) (node (node (lf 2214846487) (lf 1116987273641754668) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 1130525561388253192) (lf 4362477601) (lf 4362477601)) (node (lf 136355080093864) (lf 891795194289455126) (lf 136355080093864) (lf 136355080093864)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 9060515930) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1008908577824047162) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920055308) (lf 1130514568150859812) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 972886377069330480) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1116978477548732444) (lf 1433735) (lf 1433735)) (node (lf 130303739125925) (lf 1053954470105006156) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 1130525565817438282) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 10134659209) (lf 1008898682219397160) (lf 10134659209) (lf 10134659209)) (node (lf 104465551376534) (lf 1080990361923141722) (lf 104465551376534) (lf 104465551376534)) (node (lf 1013431976714764496) (lf 7231862344203410636812) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490121)) (node (node (lf 12819095703) (lf 8486367063997741006900) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1103500665357533196) (lf 13624729795) (lf 13624729795)) (node (lf 9224435015574619766954) (lf 1071984264730230806) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3416479))) (node (node (node (lf 2751602697) (lf 8264898035527627112476) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663433) (lf 918839883811356736) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 138000118186026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 8781541999571487998020) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 8855211866882985787432) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1044916486537379848) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 50031738724379) (lf 8633886968994110799916) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1080992560946430052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603345245797105700) (lf 8191291194421656813580) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3473755)) (node (node (lf 15100813469) (lf 8486457135990288580660) (lf 15100813469) (lf 15100813469)) (node (lf 116561454579844) (lf 1130494776001740822) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584210991) (lf 7674737335355692335136) (lf 7584210991) (lf 7584210991)) (lf 11275427880)))) (node (node (node (node (lf 1204357) (lf 102260621656071) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8855446060660679245876) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 1130514567479771162) (lf 5973352457) (lf 5973352457)) (node (lf 202317723713584) (lf 127554489286694) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 95118293049477) (lf 837755298638151708) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831861283) (lf 1053947873035239488) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 16846225456) (lf 14966972615) (lf 14966972615)) (node (lf 137455329968348) (lf 8191327257303536304202) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013756563) (lf 8265006128515753967656) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 819290) (lf 3959857203) (lf 3959857203)) (node (lf 1008927826794610844) (lf 972852292208689160) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457325)) (node (node (lf 1279039888305635348) (lf 123156845821996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575611) (lf 1130488177992351752) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 1044943975133790228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441003))) (node (node (node (lf 2483101701) (lf 1106010) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 7822338323837052616762) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509461699) (lf 1103500666699710496) (lf 129206509461699) (lf 129206509461699)) (node (lf 13651122103079349665842) (lf 8191291210914331230250) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 8486457149184428113996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 134705745264708) (lf 132505178579089) (lf 132505178579089)) (lf 3416479)) (node (node (lf 14295670933) (lf 9150539916047970631720) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 131957099724906) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332689952801) (lf 7969930263337716285448) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 4228112411) (lf 8855491092258906521644) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 1130485979237498892) (lf 12953567392) (lf 12953567392)) (node (lf 61030076604459) (lf 7969849206241004863510) (lf 61030076604459) (lf 61030076604459)) (lf 3506547))) (node (node (node (lf 13221798021) (lf 136348502523994) (lf 13221798021) (lf 13221798021)) (node (lf 11342766243) (lf 1053944574500438074) (lf 11342766243) (lf 11342766243)) (node (lf 121509793849541) (lf 1130496976098770982) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 999917870841004080) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 8855491083462813499420) (lf 1695919) (lf 1695919)) (node (lf 129753983303820) (lf 8486511192379956658252) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544308434414017740820) (lf 138004280246352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293455)) (node (node (lf 14563860617) (lf 1116985074618499112) (lf 14563860617) (lf 14563860617)) (node (lf 135252682260630) (lf 1117024657037197402) (lf 135252682260630) (lf 135252682260630)) (node (lf 1013430876934635680) (lf 855760899175481356) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293515)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1130485979774369812) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7969876230037792391194) (lf 15906726061) (lf 15906726061)) (lf 3539325))) (node (node (node (lf 756683911430455428) (lf 7084324429206577840156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 954868680159297600) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 1130514568553513002) (lf 5436465223) (lf 5436465223)) (node (lf 8121147481) (lf 8781587035567761784900) (lf 8121147481) (lf 8121147481))) (node (node (lf 10805715081) (lf 98967321215016) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1008922871206723668) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 7305631303900850290696) (lf 16711885013) (lf 16711885013)) (lf 3522845)) (node (node (lf 85232590831888008332066826) (lf 837764095402262572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 9150639029324633423974) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 1044957168736649228) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 12953329809) (lf 12080332852) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 1130512368188047382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 8191291205416773091360) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035920282332479528)))) (node (node (node (node (lf 1204359) (lf 1053944576715079738) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1080962874132430900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 138004279803930) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057856721) (lf 7969930279830390702118) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 8634085138372831739968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 1130514569895690302) (lf 6510223439) (lf 6510223439)) (node (lf 7449862207) (lf 8781623070961850581072) (lf 7449862207) (lf 7449862207))) (node (node (lf 46732801187861) (lf 9150449844055423057960) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 16643981402) (lf 12550840499) (lf 12550840499)) (node (lf 6510338079) (lf 7305766411889671651336) (lf 6510338079) (lf 6510338079)) (lf 3244337)) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1130496974085505032) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 1044949472692011028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 1138788) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 8634031091878768312378) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053954476615417994) (lf 138004279853088) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007219) (lf 1071984266072408106) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 1053928081825939484) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 1130517868967493702) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211529)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 1053965465221333082) (lf 134152566636692) (lf 134152566636692)) (node (lf 1585320401457250336) (lf 1044953869933281288) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3350935)) (node (node (lf 6375858207) (lf 837768493448773684) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 7674737329858134196246) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424633))) (node (node (node (lf 319495) (lf 1053968763756265479) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 8855473085556978401338) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 7305793463174249873470) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 6862963506918730334248) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1117004865827799116) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 138004280361054) (lf 121510330671253) (lf 121510330671253)) (lf 3227925)) (node (node (lf 14563942537) (lf 9150638995239772962856) (lf 14563942537) (lf 14563942537)) (node (lf 8120606761) (lf 1117015860944076896) (lf 8120606761) (lf 8120606761)) (node (lf 7181492323) (lf 127552744456204) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 10625756950164884652048) (lf 8486421107193269551156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778626117) (lf 1130507970007253012) (lf 6778626117) (lf 6778626117)) (node (lf 1080994218401956012) (lf 855771894291759136) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473791))) (node (node (node (lf 614411) (lf 8486276978811053899804) (lf 614411) (lf 614411)) (node (lf 128104447402121) (lf 8634031095177303195712) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 138004279935018) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437736) (lf 1071984267817238596) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1204243) (lf 8633886966795087544360) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 1008922871475208276) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 7231862342004387381256) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 102815008792731) (lf 105564659515436) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 137999045009434) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 738671705970737172) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 8265006124671624773776) (lf 128654940913716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457193447558) (lf 1130522263792844822) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192058063) (lf 747687701318516772) (lf 132507192058063) (lf 132507192058063)) (lf 864785690750451719))))))
set_option maxRecDepth 524288 in
private def p32808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f2058c1e110f202c43448687074a0d1c06480d705ba0bd46368f7f1932320402f8207049a308403e87090d621b4c2988ce11ee613f405d8cd301de038421e8cd908aa2f52380c66d1e2d078643c86890e0233840f083a50843035c298422381fe04147b341e18e023384602805d10f202c41d382230186032406b82dd05ea3264640807d03c21bfc62082b18a8e3362111c3a70e023384602887911c602c44cc86890d0e1934320835500ce095c1588c8112d23084082898b04460ef42108cd3171f021c77944218d0e109c403842084471b8c35686ab0dc21aa4363810500fa017411180310022081462a8053009e09ec5f38bd5176603740c9808c931701740a04223874e017437086e30d521ab439586ab171e091c1b1898b18aa088c0084b8f874e0cbc1b1498b848e0d8c1168c54884330843448687084e0f04210897b198e262c0b7849711023c7406c496980ba1a24326863b0106062c00b80ff021a2f9c19d82470282315437083330d521cac1b14701980a017443c80b10d12193431d8b8f09fa3084041818b12d2005c01480ff021a32045f3814706761b8412386a918aa1c04102822f866601041174f95849a1ad43864b8f93322e3c343899d1f2715742dd8f918d761e4a43cc68f0d0e030406380d503a6072c0e28ce11842310428d84fd1eee334c21e8879132e069422a85529f170e9417c83549f0f1f743cac7cf0f293e0e38680bb0d6a1b5a7bfc6891efd25a6344868712c70bd415a424983de14b2059c54719c102c634480b3016a02c461081b5180a09247c3871b068e1aa46368c990e0a09347c58f83040232043f48f1a84933e3c62080b1184206d46028999029a0994326863b12c60cec120c241003209224b1c6890c9a18ec62a833d045225a40b8896281633e3c62081ab016202b44cc86890106061c0c5819b031a067400b802901fe2f9c5ea803b011a1b2436586ad0d621c7436f8f8704ca090c62a822902413e1e0d580b5015a1a247c383a5074e0c2c64c4f8f83561a240d681af184230147c6c0831efd3e0e34481ab04ca3e1c1d283a7016a02c4056868706160eec38d871d0d521ab438286c91f06032c15a8f8119023384246849319b2334c7c58c6d068e30140da8c21030e066c0ce8be717aa111401d80909f1702d40598f89840e09327c1c1ab1f0630840dc8f849f0706ac0418f831f0214b46704f878356032406b8f811f0b14c46704f838d12061c0c581f5022631040d78c049f031a240de81b9180a30847bfc11303153df61858f7b81763de638d87218f8e1b3a37fc68701de0c2c38d86a90d9e02ec23a84771ee1078634480eb06161c6c39086a90d661b3c37f80bb1ee63384296853303c206347bb818718413dde0c6818f03222f9c5ea8f75809a027a7b9c687090611fc7b8ccc71e16334a7b7c06705f2083413147ab8c2e1ae635c87aa9edb030c7b5c3bb07493da633486a31d6b3ad433c4f6798423d963448f638106062a7b0c4970a613d7e326864106a93d760fd83ba9eb71a2434382fd0c1e03541d24f158d1a1a1c1ce86230c52123c307421989e6129c78a4217842e086432a4f1d8a2a3c727acc4f71e593d5e33186969eab01d40b34f5387b611c27a8c66b0cf13b360b781968f9b19a435246b78d6e1f347664f4f8cf219647a6cf3d0f793d2e0978f458cca3d1235dc6bb1e931f2c3454f479e7e14ea7a2c31d06753cc6345853f1e621f327a1c6711e593d0629e8f3f8ef23cf635b87cd0d1519f6330867c9e7719a433c4f399dee00ba79bc12f0cc20c7c19d4f358a763cce3b08f318f9e1de2797c663063e04dc19d4f2d8cc21a023dac7b50c6d1d8e3e087629e57123406c80fb07753ca619d805304853c9e33085a10cde19fa792c7710efe1ce2791c75f0ed31f6c3b44f218ed21f6c3dd467d8b4219f278fc689070a0e1c19582b28e4f1f043934f1d83e2024c0d2463d8c9218f47654f1b85ea0aba78cc2f305653c5e35086150fb21f6c3d24f158cf23c4e29d84c38f7e1f043bd44bb897603142614f11802e00ac1f542118422083c1c44f0f870a0e24786c085041e0bd41594ed9879e3b62785c08709220f3c2204f098cca0ce2783c30d1e0b1c143e3871a87131a241c44529892e07442944f03881634ca780c06907f53bfe18f83389dfb032c068802e9df7196c2ba8ef98d161e143e087d09def084410986549deb01a424883fa9de7124c2204ef189360362777c11109993bb6286846c9dd719bc3414ee980560f2c1e6813d066e1952773c51b0a7d3b962a38ed69dc714342384ee18bba1a5a342c6610d093b7e2d885ad0cde1a0276ec063050201da76dc125046a00ba76cc087092210e22a5c54b0d2d3b5e5d384fd175d3b4604383c91da114ae2458069078e0ff2293c52b01aa149a76ac0631da703e403b4547838e151c246852c9da3114424484389d9f122c1fd4ecd8cb21a2a765c5150d2d3b2621185011d8f1a2c3b48ec58fb61f2a761c2f705693b0610a82ae9d7f1ef43c1c7cf0f053af634587170f5a1f4a75dc50d0d2d3ae6329864504ba0d5275bc6530c8a07240e583528a13148428484810d413ad63dd8eb38fb61f62758c11903093abe59384ef15e517a626484cb005d179e2f385e901753ab6181861a9d5713cc5424ea986060b1233cc6590cf12b6e25184a715b5) (ReplayFast.packedGroup 6 0x5da7e7c2eb00fa1a1c24085b713460a6c38886ad0da202ec0758c0709fa30ea003cc471812308c6298c4f020a03ac0034fcd8d1a0be404080b305aa1a241d28fcb82f60eec0f6809e9f933f1c623827917353f1e13982771741312e1a38bf304e62fb247fc25711fd1d563aa8bf091ff006434682f9010202cc16a806701621a24326863b068e097c19c8fb911fe24245f8817b0146027c2218c4b01aa3f161d28fbd83da0eea0bdc689018205ea625c081005a1a1c22080291f3a0be40598c0d036a0064033809f01b206340e981c50ea923fe7dc802d00320204346868712b223fc2f5895d0c4a03d405184af08c201dc1fe8c4b04562552625cc4b1736102462649098d120a4c2f889089f731a1c47685f111d51d566138c6f181a31f463b80eb05ca01ec0828007890e13f400340b38d121a1c7dc40b18d1a1a2434380b10eaa0204059822305f20b547dcc2150571088e0598c5518da09a40598c5518da080c02f80b105761a343448223015a02d40d58c9905aa0bd41d28fb7874e3eba111c22319313e6605d8f958da60a4635887091f11088e0598c5518da080c3aa808101621a34344868705c20b5417a82b900523e74610807b05223e3c07580e718822ecc0e2822285231a2417a86870eaa020415c8021052211cc7b980d903a633827c7c2e100be3e2e7ca80ba9ed71c2412640b3816606ac3aa80b1059a320403e8c9905be074c6708f73039e301402e81c5188203ac05d86d30d621b940e58c211e2f04140a040b38eaa02c464c82cd19020b7c03e82bb0d123dac0c68fab18423e2c78b82f9074a0d1c1d383bb180a3e3c02e81b51766039c0594f179f322ecc6368f171f6e310278bc755016232647cc8bb301ce0b346408c6d040e3e2c16f8c6d00be19343208355049a3ef478b870481671bfc7be8cd91ee602ca7ccc75501620b346408c6d040e3e2c7b5818d1f56308464c82df1f72088e02f8153180a088c0da8f989f733dac0c68fab184219343208c41031e0d540a78be69f1732647c5826d18d93e2e64c82791f1e2eca7b5cc991f722ecc13c87551ed631047e08c211f722ecc02d80b119320b3464082df1f161aa437087051f1231b41a38c0504463f0e0da81409f171d540588c991f722ecc0738f6b18820b3464082df05761a2432686410d7a1c6c7de830b074e3e2a7e0c19d1f553efe01a80709f7b016c0a68071006a2f9a7dccf6b18823e3c326864102a60d527c7c755009e018c148827b00ed3dae3aa80b119320b3464082df1f1e03ac7b582f918da081c7dc4fb78eaa02c464c826f059a3204103805f01d60b7c15d8fb69f770ebc1854fb7875e3ebe1858f0504993e063e387049ed7075c4b4c6891ed51d5605886f38d1a1a2434382d70d670b6c04282f505610a46058868d0d121a1c05e80c305220b5c294c2db0563083c15c42918d120304061817b874a03cc1dd40b192c63204058829119320afc5ea80f312c632041488c9901620afc5ea8081057a3154027809f033a30840c680b112c632041488c99057e2f5404082bd18aa013c04f81a117ce028c16f807d020625a40bd8c0500ba06d40a086e50d621b4c05d82491ee6334c6708475056105ee4b480b112c632041488c99057e2f5404082bd18aa013c04f80a3038a05ec1248cd309fa33840e286890a62149c06b81f5074909263438f0b08b211546638cbb080a33620bdcc99057e2f540d08be702060b7c03e868702f6334c7858455198e33640308477049233840dc817701761bbc3e486d08493124c124417b99320afc5ea81a117ce040c22182df010201f434686871f5e33643128475000e3e0467085290eaa1acc379817b05262d4c0f68303152d14a603e84290782331c0f78528800f05dc37786f30d5a1acc36887550176001c2144faf8886151c2308ce119763dcc0dc8fb692d30a4464c80ef19b2151c6708faf180a25a464c4faf815a02ac14881c50162258c640807d0d0e088c0a086e30d5a1bbc0ba8177052622d40f7851b16490a460588963190201f46208f8f1f5e030406381d3039e072c6708c0518423dcc7bb81050522037c07280ed17aa2ecc66c80450146110c22a846119a632ec27e8fb7877e05dc21486ed8de61e843aa4291820a017403e86890d0e3edc05d828f052205d452586ed0a361aa437c81de9f6f041402e8f9e9f6701f416f83af01d63eda7d7cc410d123ebc0c68fab077630841d280c31eed3e567ca86d69edb1a247b64faf8d123db44b18c811f5e0d1c63682e7040e31047c78fb319323ee602f826d075e09340ee87050f8e1be27dbc1dd01763ed639086f89f673ebc620868f01be03945ea8bb3010201147bf809f1f63053c0d14faf8d121934320835505f23daa7d6c04500ed3eae3448fa98106061a7bbcf77032202045ea4fa78c9a1904032806706a93e9635486bd00e13e8e0828fa181763e7e36986b10dca050a7cec1cb1ec93e6e02f826f1f3305041268f978dce1e843854f6781ce3c760a080710dc23c5e3e386bc816302c41328f17048231541398c989e2f02c4132864d0c8218ec19c833b00a6090c1068c6d06aa09c40a78bb2816326544b180b119013bce3ed87b092c71a2434381e1810a258a058c0b103c20e9c1a38c6d00be081c173824d0e0a1aa438d8c99061632641dd896981ce054c5d9487988aa)) (q (ReplayFast.packedGroup 6 0x3f6c5c880491da93f6e02e80e704f202ec36786d30d521ac435e86e5000301c400081409e5701741d382eb00fa1ff46118bcd01f63f6c13c8f2b17213f6e34387e911da03642db848917953cae1398bd3177a3b760248edc984703bc23d8fdc8d6b1ad405d47fd836a3ecc5dc47e3874e0bac03e80670d1a1a1c15f80e10fc62fb43f488ed11ca1ff42f2852311de3004795862497db019c7ea827301ee2fb4401c04900ed1ff634388ed0fca17cc7be47e381c20afc1d3807d00ce0174611816b036a3fc413c87e301f603dc7ef847b17551f8e07082bf05d601f43448fdb01b2200c3fe816f03da1f8a7edc105036a01742398fa0984703840338fb31fe209e46118b97181203dc0248fda9fe30e9c34686870fd223b42f285f311de00143128f2b1f593f1e070803d1f8e3fa6046830b0d921f2438e46e38162001c17c80670d122f0c01881c5074a0d1c3718bf300ba0bac03e8547191a038c23d8fb3181e3f4c7d146e397e60bac03e8c93090e1b8c6078fb383da3eaa371c1bd00ba04147d986e50dc61ac40c986d317ba02ec06e815917413ece0de898a8dc71b8c37286ad0d621bbc3698177017613f406d80e3191232345d2c0871727122406c403185d601f417c8689077630a41d280df068e06ac0e981cb17e6324c47f8c0e800f001c02782f9010202cc058817b006206ac0e981cf039607145d28b9304f609f46018cdf090e25b402e8fb31852303c6378ba1020a0bac0728fa09f6701744b6808105ca3fa47f882bb013e31fc0c68fb29fd301746038b99020a039c7d04fe58f721b92555c687155e17c45554b93974a0204059896d041a013c110806704c62e4c1728fe51fd2163c12182bb1fde01747f98c3b198612147f84ff3890e0174172896d1fe22e64617893d08123bea7f8c0eb075e3df27f7cbeb180203ac1d7848700093fb61d78c2e9fd70ebc61d4fe987761a34311891d1fcf0ebc61f491d8d0e246c2f2891c9fcb013c7f1c06700ed3f8637287b90da52e961dd808101660834027806704ca098c5c98fe10b1e01dc3448fd500ba09e45cc8b97174a2e7c1d78485145a2a0c0b78fb29fc3099403b8fd984f22ec25c9c96d1852303c6378bf319260bac02e8105090e050437286b10da602ec0728fe280630be40bd8007009e0204059806701621a241d280d9074e0eec1a384731f8200c415d896d172609947ec8fdb1fc231bc5f982eb00ba041403b8ba102821b9435886d300de02ea7f1c07717413f86132806700ee3f5413c805d08e61a1c5cf8fdf09123b945d385b716353f7e17280ab17563f7605d86130d6b1b5c187c30f0d6a1c8a7edc265181e09e403b8b969fb309947e980771faa06d47ebc279172d3f5613c8b9497271a34344868717263f447e98fad0a8e124c3128fd5036a2ff45fc86130b6e298c0b88b529fab1a1c60c8c170c2616dc4ae8fcf84fa307a7d6cfad183a06f45f44fad836a06e46004b939726303c5f981051f5a09f464b4fad80ba08340a086e10d521cac1b1832f04892e4e4b68473041a019c3248641000a03bc0738b93173e31e413d8edd091616541314b9381ce2e4c13d827d17612e4e07380670d0e01dc5cb80ab09123b945d385b712950016172868706163df438d800500ba01843548bf117ee1c3c785829b0b6e2fe24b6c07b00fa3032055c0ef01ce2eaa018c20d009e193431d8f750676091a003c2f9010202cc03380b10d1a1a24326863b05aa001c05583a5074e0d1c19c817b077603647e087551eea00c47d6896d06661934325811b17ba2f5c5ec82e5036a2e4a4b6c68711ba25bc12e85f112d92e4e03d847300ba04147be80ef01ce3d9c040864b0c922e4c5f180450912122c0518efd08c20f627d6cc091f9e3eb2018c0311f9e3f4415e8fd3981e06d45f94fd1981a06d45f84fcf97da06d460440318d1a0b541dd8f75074e3f340188c091f5b01ec7d64fcd981e311c5f98bdd020a3d9a7bac08103423dd27b3c05d06660d8c0a087ff0e5500c604082bd181a2fc402e810503da027c01880451ece2e7a7d6c4730d1a0b54040864d0c96311c5f68c09188a01740828fad0146027c22181a102363bf41de84310282313c37185b70d5a3f263a8842a9f5b017401880451ece2e6a3ffc7c70dc11d567e680451f9102ae17c80810166019c05880c10356074c0e781cb038a1d5403e82eb0ffe02ac1328fad1f8d308e1398c0e8fff311c5f68c0918461bb462940ab81620be404080b30eaa0bac03e81c50396073c0e981ab01821a3416a8687015630a46078bf31926121c3ff8ba1008a028c62580ed191a115464485b709fa252c7ddc27f192d312e02e8fa28fff017401b80e50e4301c405d87210d7902ae05882f9010202cc3aa8205038a072c0e781d30356035434682d5057a02ac1dd87fe8157020434380ab01d603bc7e78c3510f230c23ffc2eb00fa1ffc6038beb187623fe082805d090e3e823ffc2eb00fa23fc38d86a90d9e1c3c14d83af0ffe17cc05d48ff85d63eea3aac1c50396073c0e981ab18de30345f88c7d184e0b9403d86ed820a017424380eb1f41001e34682f9010202cc16a80b10d0e0064014802d1f3a23fc7e680c101aa06ac0e981c50146027c2208443031a001c0e78754800f00a47ce807d05d6312c0038273181e324c6448105090e13f42db842d0dda) (ReplayFast.packedGroup 6 0xb54040804f081a103c2048c7918f631cc07a84611fea0fcc05080d709ba12f42a681a29f9b1a24343808505ea0ad47e686f282db073c344816d1ff30bd41d2820382a60eea0b6c00518461904324859f039e00c4058800705ca0994346896d18ae303463a84851ff203e47d8816d11a6188c14082d5188a080c12787050d521c6c7ff8bc101c20b0c1864fff8102011404f416d85ca0994346868718fe0a0416a8c450406093c38486b10da63ff40b685e511a105b60b6816f01760c144d04ffd8d121a1c2f28a5c91a71a245a78a5f02de234a7d8c68f02a63ec27fdc68f008a011c0d34ff998ea31e4205815718f521e624488789fef12042428cbc9fd71ac40b88fea9feb073c0188c0d12da019406c848d1fe7094c63e8ff18e1206e47f7c6b11fd71b4c05d4fcd81021a2434382f5056a0b3414147e3839e00c434483a5074e0c4438d86a90d9e1c1405d82530fc53f1e344868716ea297c149830c9847017c0308c5e8fc705c4605471d892614c2054c207049d001e13280050162316400387e30152036c4db81cf1f9a31bc7e3871d191a03b40a98c288e3b011410381cf0062303c04082ef18461c1c356871d19263f4e246853098470bbc6114fc798b2073c7e68c6f040e00c460780db015202041778265174203940748c29191a151c1418c93009e1c74356870718451c7604088050e221d4438e8879191216dc27e829b085a0aec7d9c443014521e6040868710f13dfe1498a5e936f00147af49b387820fda3f1c007010202c4402800518b20bbc02f82650fc606ac0e58c0f00f63dfa3f1c0070102001462c80b11f8e3f346378fd3019e035c3f189b71f651f8e103880505de017c13286870062303c3f1824f0aee15fc6438f0b1366322405d85b70da21ab43a88531192613f421783bd07f91f8e0188c0f100a0bbc02f87090d621b4c3f180ba9fa7001462c80b1000e3f34637820701023f1c40282ef00be099434486870c9a19243208fa702f60d5412680d900621c2460786b10da602ec0dc8c93092e124c2cf8c87191215fc2db8a5d02e22d327e6c0810d121a1c326864105ea0ad416683a506aa0eec0a982829f8f1a24343807b00fa303c6378f6505ea3eee01482b89f672014177805f04ca3dfe05d86d30d621c24611c05f0d121a1c1268f89040231bc17a82b8936f02044db8fd3176f3f0461449b7835a06bc6078f7f17e526ce0188c0f0fc706e42988c928dc700cc0384007800a3164379896318de081c5e180b1100a0bbc02f8265049a1c2435886d3000e01e40d581c50176037c6144007800e323462c86f312c631bc10382ef04ca017c12687090d621b4c5e18079100a193432086e30176037c61487e306a920163438481090a1ff66448f0b190d1f8e5e180790a8e324c24380bb01ba054c5d0471d890e12242458c89190e16dc1e084fd085d1b8e7af8031181e06e40d68c930a8e30a2003cc590de6258c637820705de099402f824d0e121ac43698bc300f2038c23d80bb03563d7c0188c0f0372001c649403181063dfa003c05f00f211ec17787090d621b4c07180bb03561c1c35687510a62124c24b8c89190e16dc22283c108550016058868905f2001c37986e30fc600140d583a5068e09741dd80311f663f4a018c3bb074e06ac05682eb00fa09940338031057e1c84185871b0e3a1aa4356870f0d921ff42a380fb1f5a03647d5819b09120634046800300760a6c2db8be08ffb06ac34686250dda184c5fe8cd7036a09f413f8c1918a23eac0c68fc68ddb1a1c4d985f1136d00c61dd81ab0ffa2eda002c0b10fc60bac03e86e304ca001c379896305f2019c3448031038a0e941d3834704ba1bb40028bb7100a0af45de827b17223f6c23d8487179a151c5e84805976e0174175807d0d0e1c846118bcd01f603642448bcb0b6e2672002c3a7057e0014239847b090e1c8406c80fb03fa14b466a47218d0e201c2f888048ddb0bac03e826517862fcc3768547191a11ec3908fbb17411bb65f982eb00fa099464984870e422e8413d86ed188e3d947d5819b01fe3d9c5ee472180ba00cc06e87208ddb099413d81591f9900c6379896305f21a241dd83a5068e074c0e586ed00622f0a376c68f034a0bac03e82650dda0afc0708feb1fde121c02e8f2a800b01f415f80e100093f767858cc28fc71b8c00386f312c602c46378bc11fe21f8c070807905ca099417c8689038a3f741d283a7068e2fc40028fdb05862e7c13d8c449fe3001c379896317820be4058868903560e941a38ff10fc51b8e00386f312c60be405886890dc631bc5e082e500f203843f181c5074a0d1c5f888ff1fba3f7c7f8cfb31fa13f7e02e8fa09fbb11ec2438c790a8e31f247fc0ff020a3e7460647e398de038403c82e505f21a241dd83a5068e06ac0e981cb17e231f447f8c0c8dc702c400386f305f21a3c344807d05d61b8c3f183bb074a0d1c0d581d30396069437682bf1fd6121c07082bf1fba2fac5f483af1fbd3fae61d8c1d1fd63f7e0c888769fbb0174175807d1e5702ec36986b10dca243602e8144900730547858c168ddb2eec5db8bd10dda2ee23f1c6e301620bac03e80070de6258c17c80670d1a1a2434381c5074a0d1c3f18bb71e560af45de8fdd0c4a2f343098803172209e44ae82931219200e07b88029fbb151c5e88487037a))) (q (q (ReplayFast.packedGroup 6 0x1c3c14d829d040a05c462180bb0502039c5ce45798162073c0b6838d0afa15fc2bc88bd17163d845c647b18c6e1a2c76287b0917b1bb435247218cb21c8243fceb30f01218665f8f6119a9217e7728b988f3b18dc77987808af305b405885790366081c02f85b7039e00c44b6800705ca0994346868709fa17ac5a986230b4e2d545a386590f3a1f4614d87110d5a1c1c126479d857a1ac677c856e860b1f4434541b3839e00c44b6816d0162001c1728265000a1a1c62b8c0d00be15fc63a8f0b1ec21e7463b8c7d090206e427e80bb0da21b4c35686b10ea21c2412686870afe31d47858c770902003c2f8842e82db073c01880b1000e0b9413280050d0e05b47858f6103660c1462b8c7d181a31dc243879f80fe1e7402f81cf1ec23fca184c30901751e7607580e7184e054c5cf43098da61ac43848252860b1a243438297810a0bd415a82b91f9a08c414281cf0d1a1a241408ff905a906ce0e7816d1ec200c4058800705ca099400281b303b216dc1828c0b052e31a2182c07d00be081c054829b0e0e1f24388429781620014132800702da073c0d981d90b6e1204146807d05ca1a3434386490c8206e427e8851169a268c2cb85a50b460b5411b8b5516a60a04505829706ba3df214bc68710aa073c03280db061202ac54b848b073a03620ecc07d039e3d843438f0b0062305c6308ccf0372081c2438f8f01d6039c6188153174d06ce03e8f610d0e3c2c01882e504ca0aec15e82bf03b218443098303060a06cc60b8c61199e06e402f80a9090e3e0a0d9c2650d0e12042db879d0366017c14b88508367099424085b70f3a01f434388bd010206cc3588709015231946058c4301ea122c27e804f09822a5c04f851f83ea0eea0d9c0810d0e1b4c05d81b90a3e06cc2918c0918322cfc6038a97009e03d40fa809e8f3b01f45e88c5318d23354040804f00be03d405180a9088611843838cb50d5a0efc7e441d99ec200c4172826503b212042db85f70f3e1ac4384879d18d2017c054479d84ca1a3434388610c46168c42f879d16992186343886116a61e76054829789fa302a0ecc2bf057a0aec03e8f610d0e3c2c01882e51796305c6308c4f199e017c054804f090e06e438387090d5a1ac437786d30f3e02ec2fb80ef0526332404086871e1600c460b82e501ea122c04f8531031a333c24381b9017605d4075810318623dd45f0416d839e00c4058800705ca0994002868d0c9219042cf816d03b2020414b82bb057a25e443f86230c4a03d443c879d0b6e32f4627804f0502028c5d38461081232b23cecff700fa308c34385f716d61e743cf86ad0d621d4438480a918be31841e0842b07be3bea4bcc2bd057601f461182e504ca1a1c3098ffd06060c141498aa9169a25e42f680f510f22b8405d81710a4630745bac54707752b86040807d18461b4436986ad0d621d4438480a918be318462183c10856013c7d9497980fa308c6328cbf183202a42428feb0e1121fe34486871efe2dd214bc1d902da01f40028c230c8219242cf81cf006202c400382e504ca1a3414b8c0b040e02a438287070d521ab438d8711053616dc60b88790c4a306407786131f8d0a5e346816d051a0a5c16a822103b201f40028c230c8219242cf80b1000e0b94132887f0c4a25e45708ff10c26319410380a90e0e1ab438885e505353fc604081cf00620b94344868711a62dd45a78a5f1f6202742f980ab087a035c3f14ae180fa1a246648ff718c203bc30982071f1e2d3c0b88a5e90ff1a340b6828d052e0b5411081d900fa001461186410c92167c0e780310162001c1728265071a21e443f897918c2081c05487070d5a1c4414d85e511a63ec42a649798d121a1c2db8a5d169a2dac0b78efb11a20f7c04e8ae090ff1a3414682d505ca099434386110c46169c140854d0b6e2d345b58b7709fa196c390c7cd0ddb1aec3ec454d98c22e9c05480e71e0d0a5e0ec816d00fa001432086490b3e073c018800704ca02c434686890d0e26844bc89b10dda0a5c2db85f30c4a21e46308c1702e205bc7c7887f01d6039c7d88ee5186107660b6807d000a308c32086490b3e073c01880b1000e0b94132868f0d1a1a2434386f31fe206948019005057e03844d0897913621534376887f052e035c312816f0e42302c60389a903b23e3a802c07d177e2ee45dd80a901d606b47c147218d121a1c39089a112f226c4376887f0b6e12cc0b7843d182d400e343847308f6121c2428ff7179232fc6618087087a0afc29684b30dd93fc600380b120063fc423d8487090a32fc2a38cc2a007039c070815317213fc6379816d000a1904324859f039e00c4003826501621a347f886250dda0afc5e48bb9179a184c20688d31f622e42376c687136217943764ff19846073c01882e50a8e22f415f899a917b01f45df8bb917a23fc4054454d85ca1a2434389a112f226c42f287e282db001461186410c92167c0e780310162001c172816d1f9a31d45cf848501ce15345e08033081a103c2048c7918f631cc7688c7702aa2f04606896d0d1e1a1c0d28c27032240044688423117940060d681910176023c7fac6cf0f8e1b1a2a6c54d02da00147e68b9f18ea0204206840918f231cc07a846100a2028a2a6c00702da00147e68b9f01ce02c463a848518ae308c0e7803105ca0994347868d0de6) (ReplayFast.packedGroup 6 0x1b6e15e8c08833f301c0cf81ab039e2fa402e81410dc21f1c3958363075e303a0cfc80912d1048634481c503da0e92020c2bb18222e8c4748bc500622fd40788fff033a30ac0d7819f17be01740a086e10dce1f1c3d086db0e1604847c4804118b609ec62446dd8dc630444778c2b03823f045e280dd0db923be07286dc8063072401846dd91be016c15d80710d7e1f2436e8121178a23a615f8c828243020c344819f17be04840c681870312030400b809e833f020c344819e91bf020c3448033006a2f145ef819f821a067c0c446e380b60a3403e86891012237446f83a501aa06ac0e781d3038a2fa460e8c0701ca050437086e70f8e1e8435e86d50176120c23f84790dc6305a46fc8090576303c15f82bd1772302402780811f952376404868f0d12020c0e58bdb030e1f9c1d287d90112217e0f681a890130bf400347d983961f645e147e7839600c432686410d0e1a2400382fd074a0d5412e83bb0c123f0478a827d03651f960798f748fb33f041dd46bb8d761cd23aac68705fa123c30e860a86731f6c3ec87cc815f258c32686490c821a343438689015602bc058800505ca1d5446f88e511da1f9c3f28fb917c217942f985970b3e23c44778f0b0cb219a431288e90aba0ce440487e3039600c41aa480982e215f407380eb10bd1f8e60685b7182d0ce6472868911be3e9c347863b0c9a192c3878edd00ee0ce4023804b11ba139c18b88e1098e1ec23aac0af000a02ac7d3826d04e609e46218b9d009201dc387c0c101ee3db2057c64d0c821a2417e80af074a0eec3aa83550fc609b413c870e8fd33b5c5cb47e392c602bc320864d05fa1a243aa8355006225b47fc83a507760e9c0558fa70d0e237c47287e90fca2024307860b01b215dc30880db03e207f43f188690a5a14840b78c1c901311cc24a848f0936148c7be80ef19aa332427e8c188a4705c42918c1c8eab1a2417e80af074a02ac7d38963071a1a1c1a388090c12183c131861108e6123c24d8029041a3e744b68fad11c61a241a383a507760e9c5f6875500ba09cc6228bbd18a20b7c07186b490130eec2c588e310123f64320863b0cfe1784611848f133e337c3478cd71ed213ac29a854f132d308e07b868d0d0e182c06c8629002a3b52404c68d0d0e151c24d86290c1502be17e868701aa073c0e2860f07763d7c2c58fe712fd02ae4b18313000e0bf47d3864d0c821a1c3448355039e0e941d383bb01561264307858902a60a22055c03112da3fe41328c231012036c05780e101de400c80280cb092a123c24d80ab18ca2f3460c8cd5199232fc7c4804501460f0427e870d08861dd43ab8428a00b192432086870c1e182c2d1859aa0072f0463c8081091e03627fcc2df05c2315a404c03102a60994185871f0f721c24611896d0d0e0a2440482531f1215dc5cf8c750c1218745cac40d18f1202661186871816317c5ce88090c22182c239849b1efa06e46344809881a319407d861d091e202406c48ff893614b2189c00705fa09943438ff1074e09741a386090c1e184478a861d0932126c13e827f01562e54189871f0f721abc37288ff05be3fe247fc05d18fa23fc0de81469ff3017417e86870c1e126c24c849500fa2fac7d681bd1f3a330c5d78c53199e03fc10280371fe70f040084b9597fa2fdc2068b949fe309747ad4feb890611fc4db4fcd81e23ffa5edc10d1f392ed65ed8fcd176a063c5dc4fcd832a06445ec4bdb97b6301c0c98bba97d71a1c304860f0c2211cc35a4b8385fa0b8402f8687040e3e3c239860f0c1615dc3088f07015107660ec8be9035a2faa0d9cb8303662f02371c6e30fa13f263438c771e1631d27e3c05f05ca3e627d9c08505ea1a2434382b904023e3a7bfc687087a1f442218033011d3dee103857f04a93bce02f8f8904a615fc63a4ec58f721c22656c14117e12f8634386490c823ee447685970b4217944774b8385860afc6224b6b8f721b02570c05f04de3efa555c687090212144dbcc611e16317a4bcc5e5062121463ed87348fa31a1c0438f0b087a2f2422a8cbe8e0f03ac0738b988af31a1c55485eb15550a5e103805f0fa107660d781b5180d06ce15e8bbc800f26dc00286890d0e0a5c003416d98c215fc65e400782da073c01880b1000a25b40d985790af6076463085f1000d1aa63e486c88afb3dec1864007800a001c35480b118d617ac2be46a981de03846328879177d15f605880050d0e3c2c62f84851846001c17282650d1a1c1c186871b0d5215f44d18b530de621e431247078d0e3c2c62f82bd057e310c5df828110f22e742068c6483b302c400281cf006205b42bc857b036625b4003826503b202c42bf820700be001c1728265197a21444bc87d08d5b1c4435687071f1125e62f880b090a302c42bf8cc5000e0b94132868d057a0afc6268bc9050221e43128cbf015611ec30985f100be1a243438b5314c605c47cc457b8d0e302c60b857f1e1630522bcc1b3039e00c40b68577000a02c434686870b6e15e4605857f182a17ac2bd8625166d15ee03289788af302c40d981cf02da001c002838d0af200c44b685b710a231a47b08c5f0af62e0c45e4851890215dc03282e50d1a1a1c0dc84fd0bd62d4c312885118be25e6245840090a31a1c42883c1085e1d4435686d1017603ac0738c250e1f054c5ce457d8d9e)) (q (ReplayFast.packedGroup 6 0x1c2436887c90ea21b3c3e386c71ebe070c0e780d5018e1a1c1b88f0b087a110422183c30792127443c8c2d177e01b45e481911efd2efe03d8c5d177e00e40c8808e80db01ec02d857f015201b42049001178d30b66178b89881230b21e1cf5f0d0e073c24381ab00b601ec05d86d10f921d441b88f0b0d3e32842068c9c86e301ec24386870d121a7c5c48c9f09fa16dc525842f06e21a641e150158b6e292a809cf5f03861ba27c1c0e718510f167c1824e87870f0c1e287b0a023193432081d303a20d62807c687090212146115007a00e094a806c5b718e1402e177805b01ce02ec36786d30f8e1ee438d87090622093c30885e30aee15e2804c2e101aa034c343860f0c1615dc308824f200f3c1418850058572309a801c1c703a630aa7fac7cf0f671ecc31b4ff18dca3c5a7f5cc1d038e301a7f3c69f18b53f9602d826b1faf00dc0384fcf86de0e527e5cb6b0e3d0a5e06980c70d0e1a241008207052d0fee1e383fa9eeb039413782e10d89237609f8f5e828b1934320803103960d640e081cd01aa034c3438b9d1eea20ec601814490771a3c03e807900fe309c5e08c7710f2154c63c8537107505165ce81c1039606ac02d814518e2309c0728fcb11ba02ea7e5cb9d17b70b8c63748dd91ba07045ce8c2701ca072c63886cf0da61f1c3dc86f90dca2f6c1d68c6e8dd301ac3744145838201ac37481cb1f8a06ac02d814501753f1617482df1905051646e81ab00b61b4c3dc86e502893dd65ce88dd038207340e581ab00b6329461d8c7d01ca01f41748f7501761b3c36987c70f721be437283ab17b53dd60e680d5018e1a1c7ba8fb9999e3c2c7dac44119860f242048cb49eeb0354069868708fa12046618ce11edb164c3074f6b8b1231aa78ec40918b93c563438fea9807121c2418f731806183a783c707194d3b5e1788c8099af0eb41884c038b261c1c66248dd8062073460081cb17ea335c5f788dd18061c1e06a80d30d0e162c30746e981ca1c1c61446c580b600043ba870d049a002c0018f1c8003016c36286e900013b562438f7299af00c40e5864d0c82092c1ac4c2398623c2c6174bed8d3e32025edc1ab018e016c344814103ba03fc5ed4be181763ed40f14bdb831a0622158c6870d12311c637808505612f66610836f19011d2639f874897af3fd405d4bbd98de0dbc6414b9d810a23ba1dfc07d053101063408041173a00c4326864103823f04379835280830efc5de804104f2311a1dfc68101060104132863b0c9a1a245eb8bd9047e0efc5ce4bd9806219343208029041a3e741ac4bd781061a3c344801700a6013c0c4818b038206a25dec27700812ee634682da91df1a1c34488ee973b1a0403580310c9a19040b08bdb06a52dfe02d80e5035e07740a086fd9fca1bf2340cc0f0d022f640208b7f02b23f5a5bfcc0f0d0e301c1dd83af1515298e2a28985881a3062389c7130eea1b324b4c6690a360862340c11d00821a3c343896906b60d7c340898503460eec55888a709ee047c53f498582be2e5c13c8c0e8d030474347863b0c821a1c32584e30d022c4c558811f11b207b40d14969823a193431d833b12d125ee0fd855692d31a1c4ff48ef842a0bcc15c48e983ae0eda46ec69f1809201e60c840d18291f662f0859e8f97071431d864d17b63e747e0833b0052005c379823e8f7f1f743b5c7cf0ed51d863e087be8e6b30440188bf480831a1c02089408dcf2fa45ed8bd686eb1f3c3b040ab862e0dd2020c0ab051e0102189c68d0d0e0364305860f01ea168c3144297857231c2020c04101561934320825b06a102ce3098a62808302ac02080b3052e302a059cc1106261a1c34480b30dce25ec1c783b513091b9e3468fcf05a90a5e125829686271a34343808501020b5c403429781560486326864106a102ae02086870d1220240038121181e0c4c605805f05c202ac1d28f5b01aa07142bb860b180e094c30880eb1e0d02ae0208121181e0c4c60582e100be02ac3798081000e20243438689074e3e9c0bd83bb038a036424a848f182e306403f80ef052e0c2c606871f05721ee41008f6a862702ac3798081101202cc189412190121a240418120830f09741a840418082061c1478041030e1a1c3448c11181e0ed41d48a328dc71a34370c4b30c491ab6356829e830f0aec4b18187181a303c15e82bf18122ee402780071012193432086890dc20e947f881cf06a91b863438689103e3f2a0c3c8090d0e1a2440f812183963f140c340418576193432086870d1204844b18809008200c40e587e706aa0e9412e80070fb231bc30482c11e2a09f462346dd800e0eec7f8404180821cd43ed87cb16fe1a2a090c121051e304218dc64d0c820d62161cc9f090232a2090c31b071a1934320812105761a1c3448c0d0586021418cc201056d0106020838d06360de418c828f05850efe19d81c1021a062a161c2bb0d0e1a246068085056e0ad400c802d041e085406180d705ba0bdc2208c091816303c6108c170586017c126807f09022ee438680a30eea110c36b875708560efc6098461183203bc1c980ba86370e3418d86dd0c9a19047e783508dbb302415e8c0e86370e34147c031033f1934320835280830dd41bb831b062e0a3c020412180620d4a020c28d0dba010446e8b970e1e202415d819f181e0afc5dc81211ffd) (ReplayFast.packedGroup 6 0x179c0368b9d000a30b414b81450d0e1a241ca85ed0d82301c61383b906de28cc2db863a8bdb12042f646c1838e0a5c0368005173a30b42f38395028a25b40d5805b01761b543d0873d0d3e3fac7e78c7c872b05140368b9d12da06ac02d8c4117b2071c6708f7301761b543d0873d0729179e0a2806d052e00145ce8c2d0752179a31dc0d5018e1a1c34f863b038e30c47858441185e0f245c4463b81aa031c3438fb88bdb1a1c8078487090a071c5e345e7973a25b42bcd0031856304465281c317ea04140d58f771fbd0a5e1d7829700da035434380d30c1600140eb83b90c7615e45ce8c2d028a25b40d5805b0d1a1a242f685e7184232045ec88dd145e28cc16b82791efa1bfc2128cd910f2334a2f3c14500da2e744b681ab00b6179a2f6c14500da2e744b681ab00b632a42f3c5ed04f23df22bcc0d50d0e034c305806d173a0c0c1808579195231c448e82bd194e09f4624457986020c0c06a868701a6182c0368b9d028a1a242f38a3312362f6412e85788bcf0c0418180d50d0e034c305806d173a1a242f389030bca320415e8c5504fa33922f3c3010606035434380d30c1605140368b9d12da06ac02d8bd90526179c48e86cf18fe09f43e38c450d7a3f5a31dc1d700da035434380d3052e182c00283b9173a0514344863b075e2a6451a8aaf052632046068c710d3e05cc0b78c7d03a22dfc5f8463b80da2e7406a868701a60a5c3058005185a075c1dc81450356016c1d7896d0d0e1a2435a8a35155e17cc5ec8ca8852f05140368b9d12da06ac06980cd00b61a3430886dd052e00143128623185a18ec15d82d505ae083413e887904c6163c51880bb0d6a1b4c1d687b918223fc43604a319fee331c23e8cd28d8332940e88bf48c7718440368b9d0c760c3602d803704ea01c436087b90e3e0c3466b82bd18e118ee036863b03a2067a31dcc5304fa18ea4b9c6cf01750a5e036870700d63f6414b8973057e1a3403687070c52035406986870c1e164c3088145173a25b40d5805b198a28c45e9847d10f23342601c879193d25ce0368707173a31fa14bc06d0e0e2e7463f868d00da1c1c3148b9d18060b5c43c80d501a61a1c30785930dba18440a2896d0356016c16f829703a625cc78383ad182a305c23e86b4852f01b406a80d30d0e183c2c98707028a2e744b681ab00b60a5c6618ccf08fa15f2783c2df0d1a01b43838629173a300c16b88790d0e18440eb814512da06ac02d8689077225cc1d6836f0d6a28bc519842519a1300e036870703ae2e740a28689015e0ee44b98c1f11ba31fa4b9cf0700d923761d6836f12e51b7603680d501a61a1c6018611028a01b45ce896d0356016c36e8005185a09e446e463b8c7619341068f2904811b760a2806d173a25b40d5805b0e0e0a5c36e88dd185b3f141718c70984b02ec2be86cf0f8e1c6c66b8c71057a312236ec06d03ae1c1c14b86dd07760ebc48a4a31973a31fc16f88dd81761b3c3e3871b075e0c4214bc06b1fb101b60a281ab01aa034c063805b0d1e1a1c34490111ebe073c0e1806d0c16184461682971816309462d8c691e2a01ec07283b918b20eb435a82bb18d60ad430e8c570aa631941b7853714610a5e069868700da3d7c0e19011018e016c344829711ba30ec0728f7f19260eb48048201040e0ae463e48dd985a0354069868700da183c2bb8f5f038605140d580c700b61a247bf88dd180e03944018c23057200b41008441078a01fc60b4c2392da303410383c490071a1c23f8483100523767bf8c2d01aa034c343806d0c1e15dc7af81c30356016c03d88dd1f4a3e0c1e2847f0906308a7d2c0d3018e1a1c3448201040e40127bccfa50d9d2376072807b1efe0a5c61680d50d0e034c036860b0c2206ac02d8fe511ba02ec1d68f7906213f9606a80d30d0e183c063868908fe120c7ee83ad2012080410382b91f913f7664b8589190d3dfe13788dd81aa1a1c069806d0c16183c64b85890c3a321c2068c8c852f30b406a80d30d0e01b430785771ebe070c0e7901111ba06ac02d873518560a5c652807b01ca3ddc1e2826f19053dde343847f0906327c7858c9c985b3d7c0e78c2d05da0b846414c2d9ebe073c62d82e318b101b67af81cf00da2efe5df82ef05e2316a5dfcc6d05da32a2036d0131ebe070c0e79011028a06ac06980c700b61a1c344806d18da30846208ca919c23dcc03d80bb0d9e1f1c35e8bbf19020ae41078fe518a92efe0a28c2100f606ac02d8f7301761b443e487110dde035406080c70d0e0dbc103829905763ddc0bc84fd19a63c2c2208cc707920f0e2048cba80db404c7af81cf20220514343806d18d2329460e83c318fa0dbc5df8481090a2f1e7ee8cce977f0f0c63e8207028a307403d81ab01aa031c02d868701761b443e48711053e16dc7dc43c3828a307403d81ab01aa034c06680c700b61a1c34482b9005a0804107844118a6333c1358481078a15dc2bf83fd198501b68098f5f039e01b41e18fe701a62f1c5df826f04d60ac25e3c1cf0d3e0a5a5dfc4870356016c03d80bb0d9e1f1c38d81cf078a1a7c06980c70d0e1a246388c83056a0aec2f5830c87873d7c0e781450d3e3042036cf5f039e070c1dc8487028a06ac03e806d181630446038c0f040e09bc1d6900a86e30f242048c1280db121c80981ab00b601ec05d86d30f72)))) (q (q (q (ReplayFast.packedGroup 6 0x3f7c16f8c888d5713f40dc807b0d562f6c36546ab993e332463b80e908f202144778c61191209bc7d9401d89fa01b4343801d061b123c3058255052b021c22080230e45095624786870c1605ce30e8cd082e31a1c344808505720084355401d871a01b4347868d0d0e007414682e902e2021c7858495087a1104305860f005a008c00d83c90c22036423880db01e6025418986290b16090c14a8c4d185e0c346434171803a0ba427e81b900f6016c3438cc901d211e405d86d30f721c240b9860f0aee103465e81d118c2081c12a401d89fa06e403d8687003a05c40438495004611024d9c2bf11b91c8e3438087188a10f2355c68d0d0e1a2404282b5057203641078bf4852b06e403d805b090610346288c65186a32341358c2482e7332424c840d197905c627e81b900f600745ed81459f922e244d9401d8d0e1a2463b808511de0ae40cf8201041e2f2a008c17102e600440a2801d019e0bf414a8ca4803b300403d806d0d0e1a2400e8ca5074a0e9c7af8b9d192631f4073827905be00047ed877508e61c8c305861106210076343868906de0a5463e8021003a0ae20a2c16f02e201ec02d81450d56127460182dd05fa0bdc48d8c711eee320c06e8033057e2f5c0464c038d56123c03686870c16300c043843d088212dc01180d898071aac24786870c16187427e8cd08d570514347868d0d0e1aac0438495087a11041e484710112300c17e891b081a1c1a601c68d0d0e1aac0438495087a1a3c22083c908e2006c011802d17b63c2c0a284fd00da036404a831304861b2c5c6840d18a2328437f8c8c971b1c1c6268c870dff0af405746cb972a3f22355c4fd002205c403d8903199211e47af8b9d191231dc0bdc2df1fb5051627e86870d120dbc5c68021003a008c06780d105720512008c17302e201b402d86870d1201940088295194a0bf41d28347074e31a4138817b091e182c30786110aee1b2c649417b84e201b417e805b0d1e1a343438cd501d21aac0bd8cce8d57335403d84750d5631f41738f988d57335423a807b1f66324a14ac07b00da1a34343868906de31f404288ef05ee0ad45ed82b918d2333c100820f05da314c1358037052a33542478c02852b016c34380e908ea0f1405d85770da2183c3e484990d563fcc661401180ca1a1c27e8b8d00221c1c14a8f070eaa3c2c66846cb81ce0b84803429580ca2e34008870705fa01b427e817100f61a3c3468687052a1abc0bdc087092a10f422080d9079205ec23846af999211e466b4295802201945c684fd02e230fc37f847917b63322008c065171a13f40b9816f02e201ec02d868707ea120c64d8ed7093a123c783891b193e03740198087087a110422183bd011e1b2c36487b90f921abc3688011052a02ea783c48f0c92190434382fd0eaa183c1a3859a9daf05c427e8065171a0fd42418c9b00f61a3c346868719ae021c24a843d08820f2423880891dae0bf4206891a9daf1a34343807b02e213f42418cd7010e125421e868f08820f24238806500da0364206817b1941335e02d8c9f199203a41a38c6105ce081c1388f8a993701940368687187e123c5bf8c7718e2021c21e82fd0c16311625b80d8987f0194036868f0d1a1a1c61f8087092a10f45ed844118e20f2417e847102f6036261fc07b0d0e1a2463b8c9f1992021417a88ef01d20ae4630820104e23e3c6444b8d89fa05c403d806d0d1a1a1c344836f171a1bfc04288ef05ee0ad415c8201041e2f6c65e8bcb0916300e06c8bf581ea0b6a5edc689010a1a1c17b82b9005a12542204bcb80b61a1c65e8cc918c2313c24c80e908f20bb4135860f0aee0f125c6c36f09fa05bc0b8807b00da016c34383f5090626cc5c4849d01f6123c5bf8c770dd2021c21e80dd00660364221808f05ba2f5a5c4c4fd00da1a3c3468687033e021c24a843d08820f2423880f3081a036417b8c789367120c1fa84fd00f6016c34389b3093a123c5bf8c77184e1ba4043843d01ca00cc2218bdb20012dfe24786490c821a1c04288ef05ee182c307861d0b3526ce27e868f0d1a1a1c344819f010e125421e8441005a0f242388089081a1ba417b82b8833f1034664406d80da07140cf491d97aa21e466c491b994a32845e284fd18051ba663e8bc118f213f443c8c7680db1ba403646d98db202ea31dc36f0b6e13f427f829f171a1a6c31d4903980213f45fc47e39f92120464046dd884e1b7239ec6871ee11c1e3438c9d194a3c2c27e8c9e8dff3f2427e8c7c8dbb31c41758ca8838710241e48c9a833f070c0cf46c1888610f231dc20b04121ec22f6c0410bcf1f8c610459397962f5427e842f8b6e10ba2bcc69f19a5109e1748ed6852f10246394145888231da036c06d052e05146418427000905160368297028a201464c84278e0e325a0e8c6871ed906ae174836f001a003c0be8427053d05160a2806d173a25b414b8c6f05d206ac02d80bb192e1b4c3dc86e5028a0a5c607806d0356016c3838c990d3e324c0e88f1717e50e5634f8c92852f05140368b9d12da06ac06a80d3018e016c34383950c1e1c1c2bb85930af20b8c14b81c70bce02ec36987b90e8e33144d98cd107ee0ef422045e7998a120c66f4297872a01b43838297187d15e61ca806d0e0e0a5c61f839500da1c1c0e28ca6872b0a5c0a2806d173a25b40028c2d0af2) (ReplayFast.packedGroup 6 0xf0e17182ed18b10bbe346868705ee182c307858902e218a216ec05b0d0e1a2462f8c75190e021417b82b904de0804127401d80da0072124cc790a8a31ea00ec49b0a61004600e8011028b1a1c7858cc30812103465a8ed119a9004600e801101ce324a008c011003a3384667848100f605ac02d8145194a070c63e82eb0b6e092463483471f5a3e8c48142498022007467081c318fa01ec0b586870d12324c003826f1f8e148c48541c380da016c3438689010a23bc17a896318d20ae41d282bb05de080410783a718a609ac12687050f8e1c6c1858c92828b004400e8ce1090201ec02d81b705e202ec36887c90e2205145ce863b18f90516008801d19c2120403d81b700b60bc405d86d10f921c44634814518fa16dc1b78207053d051600e8c6900223384240807b036e016c1788c9304de0514308861319aa070c06180d7097e110c12442978b6a1ec2124c48101761b443e487510bca17ac215800f0789070e649826f010a01b402d86870d120ae40b8820109160f142bf8cc2828b021417880bb0da61ee438486870d1215f415d82b70402093200ec011003a05140e18249052e0374074800512350a5e0a28011003a070c1248bcb05d6021c76a81b900f6016c34380bb0d9e1f1c363800519061c1c2068ca1052e246a14ac2bf052909260dc807b04921a7c76a82e900b602ec36787c70d8e1a1c7858cc7193210340438687123a336414bc2bf09120a563608520838700745e48011003a05140e182951796021c34380d708820f2416e8f0b1daa06e403d8297171215fc78e4295810e1a1c06b844107923c2c356424981ba03a434f891c838700745e481450022070c5e582eb0d0e00747858ed5037201ec02d80bb0da61ee414b870905d6021c03686870a36103414a8ed10912092421e84410046036435584b50be217ac5b242979796317c3918c86852b0bac02d8f7b18c9070e008801d028a06e403d836f0d3e070a124c4890529070e0e180dd01d224720e1cc6d040e0ba43438f0b010e3b5402d80bb0da21f24388829919320f0c15f83c917aa116421f4145802205140e18b9d000a31c20e1c145003a021c34382970492035c17a844103861c1a124c297002205145e5801d0af20924255c2e505de3162124c687010e1a2415c802d087e110c2208489056a0aec3208f0b0c92167c76a81b900f6016c34680bb0d9e1f1c363875d0a42092404e86250a362fb446984ab18ca15fc65f4bed8d0e17942f58ffd02de23425e5c0b119510a5e343801d1e16004476a81b900f6016c6408c5705de0a5c2bc8fef0dd10a5e00e80870d0e035c22083c9052d1ba638482ef04e23bca0a2c14501ae1ba25e4c0e701d21b2c43c8c8c8dd30044343801d1e16021c22083c90d5b1a7c1e1c3c3198d051600e80110af205145ce8bec8af3021c03686870d12036c07380dd01d21ba415c802101b21224646414580220e345df801d1daa06e403d805b01761b3c3e386c70d3e0512290c033012109265e6840d17910516043807b0d0e1a2464082b505720aec016820f087e31542218249006e02445ea401d89fa004476a81b900f6334c00e814518ee148464f82f917ea2f2a290c4fd002215e20a2c01d002213f4356401d802213f4669801d18ee0bac76a81b900f6016c0a28bf50175051600884fd19a6007463b82eb0372016c36987b90dca1c242bc8145193d007600884fd19a63b540dc807b17ea00742904bf581ce32225e5cc6119121c8e1378fc68d5b334c17a869f193d148602d86870d12021447782b918c200840168201041e0bbc627826b078a15dc1fe816c828b14840a28c608a43016c1388f88803b032c00884fd19a63b540dc807b00b61a1c34488ef0572318410782ef189e02ec13580371ef10046343801d0022021c78584951f69109604384950d0e110401181738e46182a008c01d002201ec02d8ccf02e62f2c16e82fb05fa0bdc6498c69194a31f4073820704de06dc29084250d591486247805b0d0e0f142bb85210c0d2f2e0b9848f003a1a1c30585218c3a337a0b9c01d199e01ec02d8cd501d211d40b982dd05f60bf417b8c9318d2329463e826f036e3e620b9c01d19aa05cc2904b8d84de0c447828f888a431a1c307801d081a330c2c48cde82e7007466a8499081a330a0a2c3471e2e240a00ec145003a0bdc17d82dd01ae032427e81b900f61a1c0b98f0b087a21e422882970d96148430e8cc5081232e2290c05b0d0e181c2bb8b8918be321c13785209713016c2418fef0d551b2e07380dd17851aae02d870908123174642820704de093a14bc4fd052e3f220b9c2f705f60b7406b805b18ee322463080e704de05cc290c2070d0e181c2bb85210789051600e82fd028a1c1c2068ca0828b007417d82dd01ae032427e81b900f61a1c0a286ab1e1611041e486cb081a104c65546cb971232fa357c26f07891aae02d8cc91912318407484790627081c186c26f1f15051600e82f7019e13f40a2401d89fa01b4343830d00390a563438294803b0074036868f0d1a1a1c35586cb0d5e021c785843d088200b4011801b0792036423880950626090c5c6840d1713102465746af8d0e1b2c307860b003a1aac27e81b900f61abc48181050d1a18a4644858b05be31841038f9a8d97007435584fd037201ec23984950d5e332448180e9020a)) (q (ReplayFast.packedGroup 6 0x2e043438011081a041c24e868d0c4a04240bd8f0b177e035c065807b00b61a241738bcb18b6327c309826f16a615f42db82bb056a31c2173c011081a041c24e868d0c4a05ec24b80d701961a1c34482e7057208044ac807b00b60c32173c07b00b602ec36887c90ea21c44377849d0d1a041c312840d002205ac34482dd972a1a7c0d5c73d19022f640d58a4d094610a20bdc6490c82331c2cf8b4e8213041c2068c83190e3264084829f0729042624b8394820f103424e807b02d6041c08482dd173a10841a3849b09323eb45fb817b18e90b76084806d05ba246c7fc82e105de317a16ec07b00b6126c24c8c5f198609bc17081b91f6602ec7ca8c74821301b4643849905de074448d82e718dd041e206849d002201ec02d86870d12041c0848b9d084230b424d849509322e045c58cbd1986327463a80bb06de1b4452587c90b721a744ae4109881a041c036810917da10340838109002201ec036805b0d0e0b7464e8c5b1e160bbc13782e1193e31c405d82070da20a743e4860f0c0e1bbc3a880c9018618442be82bb057e0af45e28c49009e028c04f8443031a10b4149817885bb127420681070bc2004403d805b0d1a1a1c34482e301761b443e486ef0e221e3c31482dd06de292c0be841300160a6415e87b31492157c33685810f1a1f6c3c08571148d1ece2c4829d18bd0b7624e868d0f1e18a403d805b081a041c17180bb0da61ee4384810905ba31d4034858908260ff41e38c7285bb01b434382f705de183c2bb82dc8f1f01ec02d840d020e0b8c05d86d10f921d44377810900221a1c34486070f1e0dbc0be8a4d001a002c251829d085226da3c7c40d020e042434386070aee182c17b807b00b602ec36987b90e120b742c48c7e821301ec02d86870d12032c06b849b09322e0462f8c9d05da09bc05d86d30f721c2408485770c1218442be82bb056a3e2463a410998be016c05482dc820f1784008807b00da016c34386891906321c5c381b71e1612641778c8903a231bc5de8c590786081c525829d017616e452486d10cda1f242c086ef0f1e05f43e78109020e1eca5a7c613169d30fe6418395193110863468687084130d664f85b716a530be2f28a4c969f1a1c5a985f1169d25363098279129912ae5df84ab0445309606b80cb0d0e1a2415c82b504020aec7d742e785ce31625eecbf3192205445ee46ad8d5a30946178c350d3e2e5261acca109163272617cc2519b2122c6634c25891e126465f4c038936123c66a4bed8a622e025e4c531172b1a1c3448cc318fa3384785836f202a333a0a2c01100f6338463e81451712333a37ec6fd03c52e261e0842e92bb1bbc4ae817c970306dc0dc8ca48387070c63e4b7d85ce3e2242ac687010a403442a4b759ec21516239806d0a5a28c465f8ed10a8a32ac20a8cc096cb335434f8cd894bf292c0be85b90d3a257608481070f6110f6043843c92b71a1c23c8475178d2566634869f18d924765e582fd00da1a245ba83a48ebb127434686250c9219043438c5f190e167c13786130eb9246e036805b0d1a1a1c34482fd074a182c30783a70c2218a42bb85891fba317c137900682eb32842a38c2a8023004403681750a61240e34388d3810e110240fcfa701b11b0630885eb0d5d05d60ba80110c9219043468687091a125c24d8bcb0d8232743568c870c4a0014003861318be167c137875d92b617c44ae46c182ea004424d8bcb092e123432486410d1a1a1c2068ca1191a1894002800718ca167c2bf826f12b217944ad46af8d123ff452f46ad891a125c65f4175802205d407280e901ce18ee61485471919108617d86af0c1508260438687092611041e4806d041214b20bac1750c76004214fc06d0a6108262078409196615146574175802201b40ba84730a61074617d81d0833f0eb4519417588420ba40db801100f601b402d80bb0da21f2437787110ea2067c10481750e4508260cf801100da0824298429d80b615dc1e2826f1fb9082e03d8c4a8413125c24d8cc6833f1084174807b036e016c05d86d10f921d4438886ef002201b43568175033e14b4207840d19961514664419f88420ba403d81b700b602ec36887c90dde1c443a886ad02ea0044246819e82eb0dbc17481b700f61a1c34484ff035616dc215829f103e0a74221800b040a082c10482bb0d3605d40c6808b0f622df45c0804f014d1abe307858b0c511ab6008840d00da14c4355c48d09363362210c011084218ee036871c8493124c20e82491f911086008806d003a1aac008806d08422e743608b9d0c760926036852d081e1034124463b973a12345ca44218c76004435686af08411c8e7b08cbc884300440db807b08421c1e0368f6118bd1086178805b017601b4210808500da1a1c34482b904023d8436987b90e120bc402d8c8704de0932357c2f1036e01ec02d80bb00da1abc62c803701ae14b4207840d18ce15146324037810a1b3c3e386bd00b61a1c34482b9041e310c01b827500e11abe042805b00da1a1c344857f081a14c406b848d0572323410086ae8d5b01b435686c19ec231d2356c06d081a3f4c63c463b8022007431d46ab9ec228c231dc06d0c763d84663463b80da103c2068cdd19b212342a2852c8b6b183c2c58c7e8af309bc36245238a4232f463a847516fe32fa290c3f508fa11dc63b8b7f1991) (ReplayFast.packedGroup 6 0xde083800b003a0034343847305fa182c30780b7002201ec3468689191a10843148c650b4609bc5c189050526252a006c2fd0bc20e34239806d001e00dc006842518ee11fc48e8c7c803b002c00886870d1200740d58ed502e205ec0e1836f149617cc670854707723104104c3ad145d070e00581ab1daa041c34382c31796329478584850a8906ae00e800b08e601b40d5812100ce074417d84250386327423e8c9e83871a1c239860b00da1094008868906de0954525881b083e036425b8a38837314c465241ab8016041c0368687035632fc7858cc908fe21820d5c00b020e11f42418cc90412335200ec00b020e01b400e8ed5035612142408b75036b1a1c5e341ab8c9a1904640808511de0d420bdc00b1daa041c3438cd919aa121424085451e1633220b8c80519310076005806d006e05c47e4847f003a31f20b8c4830a42092463e403788e62f6c1778522801f323463782f702e1002e008817b0016003c0588005000e12ac01b8279028b016c03586490c821a1c3448905129617c414985b70bca25242a68f0b0b3d00de005800f000a12ac00380b102f6041c008807b02d601b402d86490c821a1c0068037053e315c137894b0be225242cf83f51f921e7c7e88308806f041c0bd800b001a003c00284ab016201ec02d848d006e02ec0dc81c2806f01b4005868901ae0e941d3810702f60034245800f000a12ac05886d30f72051401b817d80b609bc61241458dd2315a006cc7905ea0032007c00b02f6041c008806d00d61a1c34482fd074a003c16f814502fa123c3aa860f0356019c12e83bb1fb21fcc07d80d88357002c083817b001e0b7c0a2817d0eaa31aa0bec07b18ca0d1c5fe8179820a06d47ef414582f6003c16f806d00161a2417e83a5074e041c03d805b0d0e09bc7c4870d0e0a1dd43e386d70e3602ec18881b90c22300c305400f80da002c17e817b020e00342478755053e31fa006c06d0d120e941d3805b0d0e31e404288ef12c60ae463282bb040209bc1708fae801705ec083801100f601b402d8687035604845ce8c2d01761b443e486ef0e221d441898319028a002c6508bcb193a3c2c64f88550b6e10bc216800d001e110c0bb829b031a0aec15f8bc501ea0292005c6ad185a06ac03d86870d120dbc525881b02fa05e41ca800b0206063414c82bb057e0af43e8830d0d3e16dc3918b94828b0c641898107035601ec02d817b02422e7461680bb0da21f243a886cf0f8e1b1c0088687028a32845e58b89193e021c43c8489052a2f120a2c3190626041c0d5807b00b605ec0908b9d185a02ec36887c90ea21c44377801100da1a241b7881b02fa05e4006800b0206063414c82bb057e0af41ca83c5061a1a7c2988144861b2f9c5ea8c5500a60c321e2c68900220dbc40d807b018a123424481450b261a7c04f8be700a631521cac6890d0e292c3468625185e336218cc313020e06ac03d805b02f604845ce8c2d01761b3c3e3871b002232046388c2d0d0e0ed41d4827912f22a5a189c107035601ec02d817b02422e7461680bb0da21f2438886ef0d0e0bec18983191942123c307858b194d0c6617d8067020e004403d806d0d0e1a241b7881b02fa05e40058103031a0a6415d82bf057a0c64247860f01b2162c07a8bd286332f8c5e68c510842014c062809e86270bec5ce868718f2123c2da430d81ea027a173c2b7057615f201bc0d7006d0b7630e8ca68563016c18941ab836e06b40ba8b8082f7041c008806d0d0e32340bd81ab193200140038c590446321c084848b053e31bc2db827112950a7e17a81708447001462c800719321924320868d0d0e1a241fa857f0b3e2d34524894904d6088c14685b7052632244d0887905ad088e63782f5056106ae0bd8107191a1d5464b417b82f6041c6468c3f091a0a7a0bdc107191a1a1c247817b05f6182c30e8c9682f7041c646848f190606dc5c3801100f601b402d86870d120f0c05d86d10f921bbc0bd8c8702120bbc14f8c6f177a297c649417b990606dc0838c8d002201ec1fa8b7f177a05f42078103020a2f72083c10708ee11ec23a895b003a1cf2084c6870ff9041e24e80110d1a041c3128109000a088c003894d081a041c08480050446001c3ae84ab093a1a34312807b00da016c62c817b017606e47b08c9282f7016c34386890da21b4c3e487b90ea21c240bd8c6f010a0bd415c82b1040209ac126417b8d0e3c2c644801100f616dc21684a316a5042624e868d020e1894206801100da042416e817b173a0c340d5869f179106ae083817b173a1b7403d805b0022103424e868d0c4a042418681b701761b443e487510e221bbc0b58689035505ee16e806d17da041c5df8109093a1a34312840d002201ec02d86870d1205ec5e58c5b061a184c5a7826f010a15dc2be83c505760c620bdc107177e01ec02d80bb0d9e1f1c38d8109093a1a34312840d00221a240bd86130d3e29341c7831104de1c1c634417b820e0044206849d0d1a1894084817b00d20b7420983fb19750b76084849d0d1a041c312840d00220b9c5ce86dd061a06dc16e430d8d0e2f2c64e8c710c263c2c61a42dd80f6016c05d86d10f921d4438886ef173a127434681070c4a1034008816b0d120c3424b82dc861b1a246638c750c260dbc52642e78212127434681070c4a1034008817b092e))) (q (q (ReplayFast.packedGroup 6 0x2c607400f8c9a1904007806f016f00c41aa406f8016302c1708c0e801f003c00ec0311ebd003e006838d0016303c60b8c0b001e11fc2408475183a247460c400f84de002c60b807f001a016c05d8fb30da60a44606400d801601b402d86870d1200346088735010600c40c58295005200ac07f801d193e3c2c2208c9d01ae11cc24a84890926003c15c86dd194a01f40de810901750076005800d0e6a3044344808300da062c07f8295008201fc00e8c5b173a31c411185b71796007c03781bd035e329461580a98936151c210406f80b602a405d401f88e611f40e88c9c803b01fc005800d0e6a3044344808300da062c0868bdf1f56063414a88df19062b8435f87c90d9200740de81af194a30ac0ba8fc1178a1114047401d801a320c0058c110d12020c036818b021a2f7c14a8ae10d7a1f1c36782e100fe016c05d847308fe06e2006c00b00da007c05b8b9d0446041c00686871e16021c20e800b00da1a2400e873d182a062c0158441092605c200ec687010e01b402d8689003a01bc0c58295005603fc22084730912124c08480bb00fa01e463e8bc11f8220ea084c05b0da61ee4372840d028e2ff200ec00b00620072083c0670d0e125417d8173084102de00f800b00da02dc006c71d001902de1e18687003e3c2c20e800b016e042460a8c5f01ce00c417740b7803e00dc343808700da1a2405b818b00561104206848909262d9205bc03700df002c00ec01d06e2240a00ec493003900de3438f0b001601b424a890300560f247b28c130812305200fc00b0082007c0378b9d036a00c4083801f00de2e740da8689010601b40c580ff052a00c4213805b006e2fe463b807d015202ec2398ed50a62333a054c05b1f3d00de00f806f173a06d4344808300da062c07f802b052a00c4213803700b601fc05480bb08e611fc2408f848153002c0208b9d00b61b4c3dc86e5015216dc65640a980ce331c672858f07fd01be00f8bbf006e0a6c005806d184206d46078c17182a302c03f848100de3d84006406f84de039c042800b0082016c343868901761b4c3dc8709061209342f1820105cd00de00f800b008200dc5ce81b500620a540838427036a1a24041806d031603fc01883f51462002c020805b015201fc05d86d30f721b94037805b028d01be0378c048153016c63b8bf900fa3e8201bc00b006e003414c840d02f500de00f8bbf01521a24041806d031603fc0148031052a02dc298801f177e02a40418031052a1a24036818b01fe0fd4518805b02da02ec36987b90dca050c00f8bbf015200c40b68689010601b40c580ff052a0fd45188037028905b632083f50c92167c03f8cd302da210201bc26f00b600dc2bf8308828b32245f9807f1fbd02de343868901ae0ae40a240a987ea1904324859f1462002c3468c21182e302c2bf80a90362003460385470c4a0e4c35740a98afe01fc0058c0f04de039c02d8308803f002c03686890386092400f806708420bec0e88c1501063eac0c580d9021a0b0a00fc1c30532070c03685310386092414f808300da1a240c5801f005602a462f8f6b07f902a60e18249053e020c018806d1f560a54344818b003e043418682f700560f0c05b826f0562081c1fe80a90d8a2fe2103c6c517ed02a6103807d00b615dc14e80a908fe1c346008775000102de6448c8700fe02dc201430d878601b434686870c1e182c06c82c30c5216247ee8c5f05320bbe2bc8bf685871a3c16142b18d8a2fc205bcc6f016e081c14e429f8786002c0368c17181614c4005806d182a0bbc606807f181e039c0068c1d10060ac2124c1c300da1a3c344824901063eac0c5801f021a0a7c21082fb01b20b0e07d80f503510a7e124829b80620c6a14cc00b00da14c4006429580da03940738bb70d95050e0a18bee8493070c0058687182e092417d860f04ab162c60f42498016303c03682490a5a103c5318c1a8493002c605826f04920bdc606820708fa01fc17180e700b600347c5424987ea002c32486410d0e183c305859b0c3a26120e1c28f0385088e7e28c2d18dd070e00581bb891e126440340378d12020c036818b01fe00c4005800d180a3f7c07280dd006d06d600585ec82f7035c065800b008201b43438689091a1aac2498c191992062c2db8029057231e20b8c69f03690516239800b0082016c0a2807d01761b4c3dc86e502e216dc0a08bf882e3016c0a08c04828b11cc06b80cb00b6004403f80bb1fc232b2083c1bb180a2fe4037c5b717e100de6208fc117a900760058c210d3e3072007c00b00da1a1c3448c1118e2020c0074011801601b43438689182e31dc007cfbb031500360dd81bf180200c460e400b80da1a1c008800b01b6039c074800d0d963234040887917ea003c05880070446321c245829f18de16dc037894a801f0bf4247881e801b002c07480e701ca003431d8c3e801b01b4006848f001603a4073800f19060dbc344801101b61b2c040881901b20bec090400d801603a40738c8c80170044036800b08e602e400e800d01620014003817102f61214555829f0fc609bc0a2400d803a002c2398107002201b403586870d12178417e83a50c1e182c1d38611001a00dc3aa84250386019c12e83bb01f6151c06c80b71fb21fca0e1c38d0172247405b81ab1e2a31a20d5c05b171902de644847f1925) (ReplayFast.packedGroup 6 0xba01ec7ad0e2d00de0348402803f071c298401182020502005c28f0015003e0808f66801b018c03b400b82422e740058c17001e051460a847d07820034003801f172d00366078145182a01846088b9d181a0ba40038b9712da301c0d880eb075a0034132827b0db63df2006cb9d12da304460381b1028a30540308c0d05d2303c07580bb0da61ee43a383ad05f6019c006820d04c615dc1fb400d981e051460a806105f62e74606896d18120af412a8bea8017002c0068007003e2e8a005c00d0c9a1904008803d06de00340908b9d000e1a245d08037076a002c1d48a2e8017001c3f48ee5001500de0038ba1174e1a345d980370a8e1894059403d801a04845ce80070c9a19040088b9e803f1934320801182a60d4a006c121173a25b403380070d1a1a1c0068ba3193e320c6388011179616dc00f80f9007a01dc0238049008a3fec16a81b3176a220201ec007174609fc653401f801a327c0908b9d18e225b40088bcb0b6e30ac64183b90d1a1a1c3128ca10c260ebc55740118d0e0bec008848f05ba182a008c01f185606b464180eb173a088c0a28c9d00c202ec36a87a10ee63284210849b194a13f429b8524801b0ee40908b9d001a32246188c77075a0dbc03e400d877204845ce80670c9a1904346806d00de003407c801106de012c01e848b00ee09fc13d862305aa12fc05b81071ffd02de347868d08de0974295403d82422e7411183b900da01bc006801106de012c518803d01f21a3405b827b05aa3ffc320864d020f3ec41a940b780da0dbc0258106815b052408d403d86de06dc5ce896d0c921904083826504fe09ec2ca80ad007a02da083c0f91fc502de34682d70d12326462081b311b901061068242802303e41dc8b9d00ce31bc6408c27075a0044022807704fe31fa008cc27170a1a3c3438689034a02dc5e0400d80de04841dc806d036e2e74111868d001a00441b7804b020e09fc13d82d5008205cc0b680f102e105ce23a848119b105c6347868d0102028c7ff846703460f1c09883ee82db04845ce83b900de00441b7868f0d1a1a1c344846d02da205c40e8423102905b60908b9d077201b4083827b04fe0994037801106de06dc111896d04ba05b2020c68d05aa1904132896d0c9228c42ca80ad02da03c47ff868f03460574020416d99ca00f6360803c820f04841dc806d173a01bc008836f00960034033807700d70304062853080231a3431286870d1231bc6408b85184e31e41d68613155e2a640088a34801b01ac006836f192630ec1d6810680df04841dc806d173a019c34382fb00de123c305860f0c3a31fc1b7804b04ba3b4a01ec03d02da30a40708bba82db03ac06f8bc2815b1a2403088131fda321a01ec0bb0d9e1f1c36380ad1852311c5e18191007a0b0404640ad836615f2025c68f0d1a1a1c3448047008a3fec0258bb508de225c44d8423112901be09082fb077201b45ce80670d1a1a1c21080c5093601bc02280ad0c1218a413f8076815b019c12e807680db2e740038687174201b405682fb09361084305861d1761051e0038bb0828b12640e84143810a3b0a084c2f70c1d02ce00386870d122e7c5d5836f0b6e02ca01bc007006d041e3438689145e28cc27e85b719c103fe042868d0d0e1a2429482b4816f064445088930022229a056c0070d0e1a245d98b9f173216dc1b7819e8153168c03b407d8d1228b2037c68f0d1a1a2416b81a500de0dbc03e80a909fa30ec4d98bd081531a245178975075a0afc5dd407d8d1230a45e18c93032213f444b406f98de2f046138c7d03220eb427e88a080db001c3448b9f17422e643f4836f041101ae347855318de309c63e8c79075a13f429b8a90801b13f434f800c8083155c29340378d3e2eba00ecbd7012100461b684ff0d360a5a006cce10d1e154c0068cd8801f179c340400d8d120dbc34f8a450a6e3102003c00f000e0034036806a801f0034003806d0d120be41d28b9d00220eec7e086f3001e02bc3f387cb0365003e003800d000a01b4008808305f2019c7d58689074a0eec0f880d909360d1c0078bf3037a324a008c00d000e0d1c5ce800f03b23eb405481b48017126c2104007803a0044043800f015a02d4006800b00da1a1c3448c0b181e001c60682f5074a0ae41d3802d02fa1102003c00b181e302c137868700223c2c60a841d001a01043248641006e02c4003859f0af6242447586f310f2261201bc00f015a02d4006806d0d0e1a2417e8495074a182c1d386110355004600e800f015a02d4006800b00da016c34386891816303c1378011010a258c17a82b905760e941008fb68023002c00780ad016a003403686870d1206d460682fd074a0e9c0d586110376182a007c00d00da003c008803700d7041c0024037803a003c3438f0b001a002c02d86490c82302c60a8c0f04de0b8401b80b1000e167c242857f18461fe47d9400f801e004614a806e801f0034007806d0d120be41d28b9d002201ac7de8faa80d7002c60682df181d0046006800f00da1a2417c83a500ce016c05b80831f56062c07f83bb03e20364239806b017601f403f801080d7016c36786d30f8e1ee435e86e5028200341a3800b00b601ac3738bf31faa3efa05bc00d001e0d1c5ce800b182e06d44b68be9181e3f6c239847d03a23052007c64d0c82003c05b806f81ce)) (q (ReplayFast.packedGroup 6 0x1ca62ac872890f3128c30a48618cde062a42ac61d09812106250853a907713e4796481f9d661a8a40ec0870102009c00a85d5100d206e1108efa856f0adc40cc3830851205e0f681a4902b07640d985d30c19204e1f08428900f0fbc23747f3810202143f94805823a069a401c4c708591ff6019805a8ff30ae435c86148fe7176c16b47e98f560ae23f3c2b9063610923f1c33f0b791f6e37686a28c330ae435c86188faf157420f47d58a363b223e9c4c108d91f4628d85028f9f07b41db47cb83de06923e4c4c70f8f1b9c18247c18e5e10a23dcc3db1df51ede179821504c51ed602880a28f6724c41ef89208f5b0a4c2b6421b8436087432a47a3826606423d0c66d0d451e7e0e280d88f3312640a24793841e09523c8c7911a3209c470b479184da09e4686433986721eea3c7c55d07ed1e363c380d901060e223c3c08505ea03623c2c5d505211dfe08b8f62877f015c0174205840a0b041df477d8ac619cc32a4775818a030c30547738c260c4239dc4910e751dc60d78f2a8ecf0e143f0876f067e17942dd875d8c561a823adc397064a05f23acc515013a06a23aac38d11d11d462ad841e8627156c2f5841f0b060c4c3c0474f8fba156c3c1841e8e9b14f41c387e0825f04bc0cf46cb8a261b2a3a3c50b03751d1608681728e87179435143fd87fa1de239fc33f0e091cf62e986968e770f3c01b4735884a0ffc3cb43f38cba1cbc21c43e987d2006c1f94733894e1cc615c86b90c351cbe1c182c28e530f8421246b78d6e1c8e3de8f3a8e3b0c7c1c4471b86ea1e0c212863108510dde1c783768e331a1c34b46d1813a1b4238bc31f033d16fe7a483190b7d1c4e15c8711867e1702386c6650d2d1c2e15483888e1313ac2a7470787061f1433c47058bca16fa381c7790a751bde28d85048deb0774377c4c70dd31db4373c76308591b962778f3a8dbf0bd41d246dd87160b7236dc7bd0cf11b5e11b85ce8dab04e40dc46d389de10b4214811d07b61b460d4847103ae12742a146cf8c721a5a0f9c1f303ce0362365c13103e11b267a4831710a20de2362cf4d0cf11b06154817c8d7f0c5c1bc46af841e09322b9c7610f2d141e2ae85c083bb131c283408d83ba15cc04646ad80a20282355c43d11a60f24771469d81d203740738d5a8d370b941788d568d1700ec02e80df0d020044341c7ff0d8d1a060ca808c8cff15840d6444781c2111c01f801c8cfb143c0d4463b8c76393c20a8e468c7710242078e4a8c6f0114050461f8392044c0b941df811a15cc0ef409181c600fc2248090809715a402545f38a223d5a1e9c3d307a2195222fc45f0d2d0fae25583ea8bdb144c0d245e7838a0e922e8c499006d173e18e8f0888f311e41e145cd80ca073c06c45cb8baa07622e4c5110d2d16e619283888b6b0e6c06c454d83a615322c9c60d0c1615f62b081d88af717ec06c4579891605122bac03500b515ce35486fa8ae30124006456f89560fba2b6c6bb06e50d2e1a583430ca9153617e8ef08a8f174c0ec44e589ca0ad22a2c31706e514b628881f08a57122c25e45298c3e1a5a292c02d07d9148e77b82428a43198434b44ff85fa183227ec1d90ad2091a274c7130119139e77b824687830f0416e44e58e16138e177836285670ad47cb82b289c31ffc15944d981e2003226bc3c707d9135607a84610145134e2eb82d689570f341e5865485a30b4434b447f8dda1a821abc37105850d3e1a7864706ad11d603c8fe8803b01e400e444580aa3ba20d5c2e1035511060998eda887f1a24787443b9d562a3a008c1af002102a603180a8885706bc7ba4071882e3c0a02dc05b00e10fde32d8572812301e4048417780f605da046c079011901fe03f842a84a301841fb405f80be0942127c05f049d094e02f8252811f01e404743358cbe0cd221cc65d09b110be32e84d6885b197426a44298cba134a213c65b0ae9109632d856c883f196c2b744038f821ed2200c7c10f210ffe3e0878487fb1f3c37a43fb8f721cba1e2c7b90dbd0f0e3e3897287831d143a143ad8e8a1cea1cac7450e510e4e3a2871887171d1437b43878efe1df21c2c77f0ee10e0e3bf876686e31dfc3ad436d8efe1d3a19fc7ad0f310cf63d6875886771eb43a6431b8f5a1e1a18cc7db0f250c4e3ed878c861b1cfc3d143098eea1cca177c7a10e610b9e3e4870285bb1f5c34542c38faa1a2a15cc7d30d150ade3db8636856b017c5be42b3820a01747e142b1810a3c62157c0851e350a7e3308eea853b01a4767429b810e10e2053c081014d028e04080a28533199419e4297810e10ea14ac087087d0a4634385ca84c7019c131428f810a0ae212ac085055d093604282b28493021415a4223810a3b02104c085056d081e344838483e3198c27141d98d0e173a050c0810141027e040809e814b020405241d18cc613a20e1c66309c906ee33184e08373198c27341b58d0e17320d9c6870ba106b634385c8833f199419d41918cca0cfa0c5c6610cfd06263308682830b1a241c541838d120e1a0bec689070505ee0418eb082eb020c0c241738106060a0b8c083031105b603483fe828b01a420041418cde19f2090c6651dfd041e1e78ef481d703e476e4007800e2eca05dc007175d02de0038bac8167001c5d0407d800e2e7a03bc007173501be0038b9080db001c5d1404b8ace) (q (ReplayFast.packedGroup 6 0x18a434b81090cc202a42c5842b09f614d459247118aba1c443b74537851a189431485530d2e195c330810909f602a42c5842b0a6a14da1dcc2a30d12021c60288d3004600ac1ea83d707920ee46048c0b0d26114c3128629076a0dec2c3c6550b0e0422605c6890d2e11c431f84b70b6a081a604cc050d12021c04a845b01b21a5c1cd8c078c7e081a1dcc37f02ea07041dc4c05895e300e24a862483e70bd40f9878692ab197c36446bb86b625521bbc9f113a2197435d837698030084067828e87830f041d84be397c62ed25fecbef16112f9e1c78a5a8b7f2ef45f385be97f73c042cf4bf989d63cb22b6c3170ad92fde32e82c316fa0e0c24e8f5308512fd65de898516e52fce5de8985160d2fc65de8985165d2fbe1ae8a7a97db197c08f87c697d70d745434be986ba2a2a5f3c5e5143d2f365e68a7e97c7100c3cb4bdf8cb219744fa4bdd8bd61e8239fcbbd05721cfc5ae4bdb96ce2f661ae8a9e97af2f4c5af8bd586ba2a6a5e9c65f17791dc602e877097a30d745844bcd86ba2c4a570c2dd05720eb419f8ae08ae715cc7a8493192620d7c5844bbb87fa2eea5e4c3e10f1d2f1e1ba8795085218c42e0419783b6065a1fec11f03b6150c1fe8196842b0854179828e978b28445df8a148a6f28445de8a148a6b14dc29a853918712f0e32f86c9147d2f064f689f1177f196c5dec55d0e252eee1ae88ce97530d7446c442b97f6318c6198c8b08562ea2570c5c10c6615741bc89be86ef0ddc4e047239e7a1c8a29bcc370a6e336a4c2cf910e0925d679d855d0ae61702482c50f12e91dce344898483bf037c0ef447581c211d22cec3df120903be07787728357039c0d54123893a1672081c10302452aae5558ae08ecf17943b3468180761a020e6c1cd02e91bc601d86f090931454424481d8a1a2072008c05d002104660e6811889b3011426c417b839a05ea111c2f304452ede0278246976b157c2e04bb38abe1c4a5d8c4a50a752ebe27a854e975b07ec2a84bab84560b225d3c3e306af0d5c2264ba383ea2522163cebd058d2e861928350973f075c1dd4b9b8ab62482430c5a510c12e662ae8920972f194c1aa4b95863e081a5c8c05302792d961f1878e9533142c0f8459d881a2d92038c59d1a7601c469f459d953216725c6cb0f07c62b9231bc0f10c6d2e2e1078242971319542558a4d8aca00ba43ec6691d6a1a82158c2150561046608c8f6281cb039402d486b8baa159c21a81ac90d321a44358875045221f2435c225044e2232434c86910e208ac43546098a1e293201ac03501ce016a1a2c08700ca0d341a282170caa0f5c01746078c0e035c3044b8780a2027a5c2c51503512e0e28881b89703131c2144b7f8ef2150a5becf3f0a852dd62a48696811b037c0464b659cda104c74346f1832a037c04741238076064c09143c5878a1bc25a7c5dd013d2d3667a8cf9080a33da1b6c36d08312b8673684151d192aae204840f1cf12a66207840d1d392a4669984071a5529362ed869683c706bc0f146ff8dfe01f2524cde7081a37a22cece87082e3a32133c2671a190db61b687c48b3316743218598801300241284a338cd21a82424c5dd013a11c23fbc38f0f991fb6115842681d320e43fb8a3301d2169c253884881d303a43f6882306b6292440640e99e8613dc0744a338fee28cc52640e981d23d0c531c15b077514be2ad842481d303a43fb802300260fbc53140e9874e1fdc29780e90fee01a4033840d0826297c70c40e9806a03a433a827100b61b0c17783668a5f2a4406880cd00c6008c009852f07de34a2548c7f701a203340348063080a14bc6984a6380d2298c20684131b1d298e034806319da10146754a5f8046004c1f74a4d80d2018c748840d1a8529263388a388fef1fdc7a14a3381a20334297485581a202fc26085d909792046748857f1d4d1fde3fb8a4501a2033403380630a5e20442d388551a16385413c87ec90ab29143fb80cd01a214bc40885a70aee292442a84f7146529260318d3904e21fb2408c57701a2033c05f806900ce13043068e211d0a15fc75147f7948a19ec06880cd017e01a40318023002613dc29787f7098234e474283ef081239ca3fbc023002600842d385a10fee20bc42d83ef14720f84122881104523822522c6710315099e1338d189473019c032831d06a928d60338a3504f209dc6ff4a3580ce018c682827319f528ce011801307de018c519882f10b61fdc1f0826d04e23442519c063146615fc3f6826d04e2346a519c7ed00d2018c13682711a251c0e48d870290ab034405f88549463193c329821e945f0a3c1928206936f180c2b0859493670314061860e82ef040c0c98176930b027c76580a2833b03cc0ce809e8bef0f5c32a430d861a17da4bcc6651dc107f60fe84b50aa525d60d2867d021a3d8a0f9c4b503e625224b9c35d140125b619f876e92bb1a2434b495b89920fb24acc3e1129b157421249498a1e154a490c3df084924760e287868ecf146c3b386310c5a16ec7c386a08ecf146c3b388ee923713b4484c3e10e35134631884d107ed24162ad842508960dc43c447358bca157439a85ba91df146c28048eb8bba027416b457d810e02142be47a987fe1ea246fcef90ea123762ae86b0912f08841f08426912b0644449c1590775220606580c9010e0214321866f1029) (ReplayFast.packedGroup 6 0x1074146865f177a100442282151e16131c2c08899062e1e7446485990b461684438835f119d1e762af866d17c5160620e828d0cbe2ef408f89c1098e211420e858114b6161c3708a4e8b030a3420e89750b4229542af866d0be216045da440198022be445d811f08022d2c2c1c35d11222a4a200ca47062e0a3420e89750b4e16844a38b450abe19b42f88bb50f2e1c9c200833504d2160a392caf10e4a2114146841d0f3a226c46c8625096610ec463489b883a047c4e08a570c4a3014259845111a62944015801b0a360f8409e8d908f3b131c32f828d083a25d42d385a1121621cc465889b11a208a41f083170ab619b43ce83f69217131c08f890b138305bc0ee8f250d7d242e4858a5692eb2114311490b8b4e16844858a5d0452156c1f083f7085e0e0c3c44725980208541468a4b117e2bec5a3811f0e4a23065aa88af86ba2a5c448c3b5077607dc602891c8e4b0c5c4488725112f21442a2838d071e0ed454b4891866a0884114894b0b4e0a12422c49505ee1c4239fc01d051a107439f8bc0906319cc1a8473f8cba3d243b4873f177a2b844df8a0702de223239fc9c1141622440b781dc8e230a3c01688d28dcf27a45e989f08caf0d7454b44a986a611ce0e4811302e90e461ae8a7c808703ec260401d803a010c20e828d0722143434486970cae18fc23984a9051a2fc2254c50d051a12a4589872309d60d742a881fb085512a645a850d023e2c6c26383051e921d8c3b4842d03ba13ac0b5854f0aa2211410384b5095a2472239c5bf13fd0e46254865f0e222fcc32f873f072211cc37384ef0ece25d445d46e78ece2302239c65f023e2fd4389830509de18c4373439188e6197c08f8bf5177a13bc1c88b488e232bc4592865f0bde1ba627787228bdf303c5aa45878eee131c27786e8895312a460689f90b0e17bc27789750ece281a377c5c10f2e1d8479d45ef8ece283a2c3ca0d143e14d63888776895328a45058a15087627c2239c65f177a233222bc55b0fcd00765e78495091211cc06a80c50cc2010c344841d08861a5c286845b08ae225c00e43c189da0e463778776803b0a3400e8ba90cbe2fcc2c38ba8803b07fc14682bb178a197c29a8b1116062bec4578a7f1062146c0ed8df71bf637b46a684a90bde184c01f801d07220f0229ac28d178a197c0ff853516b6231c59f872f87c2047c263872f085d14d632f8535180e303c54b81db09da235e2538b7c8a6b235c5578b6f0a6a2d4a5e2cbc51782282c608c65d181f3b1c3bb48978086225a2c0c7970ec61004217842d080e16024b6c96d0eed228625386148f7f285451389f11416288c28d87770f7e19b42f586a0912f1a2433086970a1a0a3420e88a1112d30364f48bd393e61d9c4f548a19142197c5f985878cbe1cfc32f898517a62d244668777098e13b42c348a1914228441fe89ea91432284606876707fa281a606c3fd143d301e45f88cb0a36129c1f08e72912f107434486610d2e143422d88970cbe301c58188c7167e047c26383050ec610b4604c4eb1e85301e20e86890cc21a5c286845b112e0eec0eb8af10cbe13b458d8be58a363d0244bca1d142a27c450584c711de1db41ff889705b52f5e1d1835297a319bc2ca4bcf91a62eee1eb83d514f70c9453d4ba9978219742df4a7b8cc21a24338865493a307a41db48a78a362ba2450c9e90ece27ca021cc0500851dde26388ee8877131c47784ef087514de263853703b91bd65058a151452131c27788ef0a6f3c8c21445358a36076c1f08dec887719a421d447180ae0fba084c8a116cd010e15288d30036010c37a82cd048a14dc08488d30792008c3448471096e14d229bc2cd11a6006c15282450eee14da450c51b16a9042622981088a6f021c15188d3004614da084c6250c52168c0844777896e03f414086288deb234c011804305b6021c15180950a6f03641d185368c73076c7a04537854a0a8c51745358d2e2474603447586ba29fa21dcf210cf110ae23a8a7e87fb15742e0879701530ffc4ac404391a600ac0ba81c103920dfc1c0816b07720a9434482bb01520b6c21583fd0cbe1154469802b003604f4146841d048a14dc0218bbd0a6a12745e8843b167a2d7c46181dd098e13c42c3c11f0dd110ee2768bba808714dc132865f08aa234c015801b027a0f241eb83d5051a107429a8453008618e42948bd7087611d65de8a7a887713b421d88a11146146c1f08e7c8877197c08f8bbd0dea2a4a021c65509f610ec61b8bcf19622f946518c8f0086065417184748a6f169c29084530c510ff621582db11a600ac0ba81c1039205ac1dc82a50d121154469802b003604f41e4841d048a14d424e84530a4214dc1fe8afb115e2c0c58981db0a361bdc27985410ed21dda1fec53717b613b41fe8ba88a6f229c54f8aa314fe2a5c08f851b07c2364229ac5350c5110ae469838102d60ee4344828d083a10ac29b84530a422f7c5de89fa8a6f0b6c1528629005605d40e081c9003604f4122853585020582215c45511a60f241eb83d5083a27c4505889113a228540ee876b0ef210aa22ac4b30d5510ae0ed842b0d26114c31285870c5110ae238849d1dcd02a6469802b02ea07040e480c100360ee4344841d08aa116c29b85531812154c14686250c521a5c08486610152162c21584fb0a6a2f5a604c01b0c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c1d24007834e06940ac86f30176001c34f806c8adb0e3c2b6457f813a14542bf81f5034a24140e589d08aff211410a8f0b051a107432e809d0afe19742c085830b7f17bc5b345838cde18f42cf4581898e19742c185810bdd160e5288b5b16c20c5c2ad866d0f61160628a85210c82131c04e8bf90e72075c5fb457f8a2a292c1bbc6c902d6205a150c28d083a0a841bb8899113602742bf4377813a145450585810f960dda2c0c51503ea154427587388aff1e6c069842b83de2412150c65d108a0854785828d083a16fc50586d1142a28743df87770cde1db42cf83ff0e5103fe35f801d051a107435980ff0afe10ac32f828d083a0a844568b128aff0a3420e8bc08a8b0d8447a40ff803a1afc2bf86b30a8a03fc2c0865d013a0a3420e85830e6e2ef445a4581883a0a342bf85450cba03fc28a86b30b022ef4150884f16bd0a8604e851505411606146841d0b022ef4422828d083a20cc5238521071e25d45e585a10be22d122c0c28d177a2a4a07fc09d0afe1514146841d01fe160439b83fd1421160632e828d083a160207fc57f0a8a1974359828d083a1bd438283fd0afe14544df8a2114220e3c290851b194a0bd407f4705851a272c3bb876f139a0cfc28346f5851a16022bfc5150de915164ff86b3013a10742a2857f0ddf0d7439b8a9e8aff008c45745458d661454377857f013a1acc3778515051a10742a282a18a4225d42d380ff01ae0a844698bb90036091207fc09d01fd15165328b67071e1ddc79285448aff211410a8f0b15622a7c290851b12ea33842bf85a115511bbe5aa8a9712ea169c1ad894a8da700a47b1457f998615fc63446b3813a1acc3e746bf803a0a3420e872f0e7e1b4c35f86e58cbe2fca35fc6e50e4a1b4c39782a3051a107435f879b0e0a10741ae88528dcb1c9436982a3013a008c146841d11221b9414686ef15e61d9c382887115fd1bbe57e889715f11b9604e80231122027420e86e50f36141c38286ee8e6b13bc0f687388ddf1cdc5ae46e58dde1c143cb87950ec21e9c39a86e516791bbe5a486ef16811c96369872f0cbe0a3420e872517e5214e2838aa48d7f197c35f48338cbe20ca392c6d305460a343924739898e027428a8759034a04740b5842d1e460772392c6890a2a148420e87250f3617042ae870516e51c9634485150a4210745a5889716ad1b4e39788590da611d439788590da60a8c04e85150046021c20e87390e6e2f640f781a50e4a252239cc8590e5e195c369c2a3013a008c44886d316222bec4b48b028da7214c369402380461ce2429c09d0a2a10740f681a502d607743b6876109e23cea369c09d10a62d1c4488669167e13bc33c87bd0da61e0c318841f04420b6a42cc72f0d12145442c88cb0a422c4a465c65f013a145420e884f164a3d243b481dd0f9705ac3e548598a2a14845aa475f887210a419984d08e7f007439782a3051a10743af84510e7e21644658bef0cbe0a345de48cb88a2027420e879b0e6e141c45ac35d0a2a1bd454d48598a2a1a24290865f083a2164456cbbd16112166344841d0f36141c28a8521083a213c37a8b5e909f131c28d87770eda1dac3b1877909da22d239fc28d10b2160e32f828d083a2ef4427858288a31cfc2288c050046234a42cc5150d12148432f841d10672ef45a5475f803a0a8c39f85150d121484397828d083a22b43af8b1310661144215c65f06ba10aa3afc73f013a145420e84c710b2115425984311092153c1ed84eb08520fbc3af80550ed2069c460c16b03b9216628a86890a42027420e88c10e6e21642288bda918314543448521167122d629e842d03ae04743ac48ad8a2a1a24290872f10a62302392c489096a1c92397c2a3051a107439789ff1132226c3ca879b0f4e27b439a89f2913717042ae8705143d22665038a0d112f1c14438c73506321e923cdc4c7013a1454043841d0f2e1e6c3b1838503ba05ac0d3811d085e0f6c424848911a6008c43847358bca1cd430a83db093a2122448c515010e07d40fe81a5129205fc5c94871834a03ec0f280d88e5f0a9415186890a2a0a3420e85210e5e21c44f689e913ea15742e087970f360cfc1ff83850fbe22444f584b310920f6c4a648918a361bdc3e6816b071a28ba438c5150d12148420e8871096621242a783db09d62f1c3de8f3b07fa2882438c5150d12148404e841d10e214d439b89f88a6b288429a8a1890e314543448521083a281c5078a050ddf157427786ee8f3b09742cc473f8d12027428a8087092a234c01183c9109212dc06c869702fe18fc0d281c5040d1cbe505872f13e11ce606888d28da3282c36889f08da714543de87c506ea0e1c3694737898e14543bb876d0ed61d8c3bc86d28e5f1a2428a841d0a421b4437ac4b303de154a368ca290a2a285437a84ef0eee161c1ed876b023a1de43684451813a14540438625180a114425b8c0b0e4b05fc06c458194162ef450344018a1a148200ec01d051a107439f84010b021c9432f8bbd130a2c1c46689c114b11c9632f828d083a1afe5de89851691160600e873f0b0222d4146841d0d7e197c51f872f14ad1afe0b786bf0e720e140ee8bc28b03007439f828d1496197c44b8f488803197c42282151e160a3420e8725177a10042c08a3d115a05bc35f8737067e2ed458285990b46168449845818e4a) (ReplayFast.packedGroup 6 0x25742bf843d052a035424a802b07ae1acc054850f0b720a341fe8bb3119115fe28a857e81533c2c20e843d052a122424a83d707921acc37487cb0cba1cbc05487770e4a2b5a054c0a90ed91cbe3928acc8dd3197422684710dd222445ac46e9898e19743ea4471967a1ba45a2444d95962b5456e851b0cda141c3ee873e887710ec226878112b111363b48319089910ee50889dd140e286c28d84a10be23a8a0fec5ef174607f20f3c43b0bde0504238872f03cd17be24485ee8e5f246428685530cba1cbc0f78883109e233a397c65d06ba07bc0fe8877109e228a0f9c87b109e22ea0f3c47108761cbc28684b30aa61b540cec023010e234c355801b01e61dcc0ce809f0c7e0e2410381e703e51cbe238843b0282107421e84890e5e1dae0f789488e5f221443a4471887624642598007800e15fc424809d079211c416c45bf883a19742df872f182222445b1472f91222d422dfc41d0e5e19742df82b9067e205c1ae8a9c8a0f157c263865d0ed61e547fa81dd0a0e2ed22dfc65d18220ae41ae833f0b7d1cbe32e879b0f621ddc28d872f070a28943f0873e8f632244509472f89de1ddc28d83850ed61f843bc8a330f9a14f41d5872e8f372244504473f8be219b435046e98be20f742508e768b7f205c54a4451898e1f0221dc65d083a11442df843b0e6a254c374865d109e2692384c3e30e351ba67a4876903ba1a660b5876e8beb0e5c29ac25d0e7d10ee20e843b141e14d4146875a88771efc20e8a0708762842214c8b50eca10a22dfc451083a16fc37485f50d32304442989828d3319746078a9a8beb131c32e835d12a615747c98bbf1e920a343b4850103ba1a642fa46e98dd226044298a928dd3107432e835d134a213c4a945bf8b7e19743748c0f14311ba6263865d0cd23044508855d0e263d243d8828d0ed20c5446045bf8cba28143748a0e88a31b54116843c878323ac151845086af0e3418a817c845b15fc00388ea82831f240a083c1079e0d5c08f818d083a08b40fe843d052a035c0168587849a1d6a116c65d0e1216fc32e822d0b0d1c263cd8b7086af063432e841d14160d5c0fe8f49142a1aee3b487768bdf12cc21e43c1831a05043e4868913fe17bc36a88d3005a00ac00d8247027a1b5446983c90cea047c785841d08021aec1e0865d04560c146c18d810e4e1d8c19a8635080e10b21e0c11f13460f044d546bb8d762a8a200c6d5080210f22f7c11f0cba107439a89b916e22d5444b84c7060a17bc573876316ce10b428687088b0f268c2c389aa8f9306342bf89188f372d1c2c38b5a8a0f0a3428344e982d6060a0fecc0503f9050639a891909d2047c32e868902821434259854f09d610043cd865d0f922d2a0a0c11f0cba1e6c32e8f0b083a254c36a88d307ae0c147a487630632205c4b485e10b7618c421684eb02822caa4b4c6b3168a0f045ac49538cba2d7c6078b4a929703cc04f44c3864a130a48cc6d5087911561ae891883fb234c00d850d08aa07f404f48d18a1a2342460c8c1071117d63d8850782d60c541c444e98cba1e6c4fd444d902e28243bb8a12867b0a34283422d8456081615c830506361c9c19a8633083d038e1f1865d1f260ae45de85f506360cf45b2844d089608b410280e309d10f3e192875b072e19c41588350852f19cc2ec83cf0b2a0f5c14b84890c4d251e279872292630c9448bc67306a9223e40b85bb111e17842d086208f8319743e048c58aba168420f88c50f020c6440b49118cba0ae418d8bc892170e3445e490586b623b235dcb7110e21aea479c22b17911c26259870890e319c443848d18966153a39ac65d0e6923361588ba0919713ac39148978116225a45ac31b129922be32f884e915b1574115841e91370d743ad8a7e9133013c05346d18da20c12446c35d11452216442888d05830f8c32e82c3060a2ef41b883ff089a0b045b248978cba2e9a2fbc3d50bed224615c833f102d21c62d3818a90b313bc59048538cba213e11588dc908b0d744c148178abe17c42dd47e78aba1f9a3e5c3e30aba19743f347bf8cba1e6e05483048edf0c941cb82068e7f19cc5d043578cba25bc50e89e107c6022c1ab4739809e028239bc35f122d1cd627887228cdf0d74337472f8be2273a394c4251d7e3cea392c5f11f251c465e689f08e0b0a2c31b82da8deb0d6c49546ef86ba29c2373c35f12211b961b088f28dab122460146d187fe24822cec4a10b391b261cb83b48d7f3c9c4ef46b38b422f4234fc689064a1df21e7c3cf09220a5a337c35b12a516e60ba85b88caf1c8c540450582d6141231ec4c7162d160e2f08f928b030e8c0be457f800e0b422b6c51b11790b4634482d505ae301422d82d111a618fc01584c3871205f40e581748857026c16b43778a7a130c33c41a5879206921acc51107ce1b52150c79707fe25320d2c4f7037503fe32c865b144100762798b24800f0a3420e801d0a2a027435f80ff06b20ddc7b181a503de001c57886e5083a1b9a003c2a1000e0a3420e865d17e10dde014802b051e035c469400786b20274003837708561074377865686ef0d6404e837703ea24121bbc28d083a00c432e809d0a2a1cd41bb8a5086b3034c06a8710806319743748b3e800f21142bf865d051a001c532856d1561001e10a809d0a2a1484320864d000e00c41ac82f500db)) (q (ReplayFast.packedGroup 6 0x18c03382888807144c09884f7080607c2397c31f027704ec0cf472988461a62392c51b13ed1c564f18a0d144e10ee211843a8e2707140d14711840e060c042832c8def020c04281828dd30cb4017818107710cb6195832d005d1aee0418081034d1ace2538eac8d47108c3b342958a260a52274c62d071a16f4281828d09d11a662508e948d2704c442f41878ce6061a348c48f0981195e1cb87ce8c6b166c2cb849989323c02310c0d303a63c7a2e0c38d08e910ee7a4876905720cfc28d86f711de05ac318862d0b8222f4146843a852b13dc14a43b186061c543a08ea905960a34044817d03520e340eb83b08b7f197c18282b90e4e00f419a82c9011220122d2c5a5053d11d619286710b7d10f61cb83b6880719147ac419b833605d2200c04d013d0a5609881d0845b176429041a58bb62572003c007078210f40d286950da90696003822d07820a541ea81a487af146c58b436b845608a4473422d800e08b428585ef175d08b61eb829507aa08b40038663083a10045078a190a360dac34f8a248803001c20084030bb6198c289895c88070f5c21e865f052a00ac06a822d083a16e41468bbf10662b7c5af84750a36100a200c3d7080116fe466817c8b3b19cc2b286548b0f146c594422d87ae0a541e483d5000e08b42b9855d052a00ac21e80d50cb2107423a422d845a27ea200c29507920f54015802d087a035c003824d0ae61002282c64f0c8a14122c1c36111ed15fe19284c3898604341c443b98712081c17a824c845b001c11683c1052a0f241ea8573078210f414a802b01aa05d43b7422d87ae0a541e483d5045a001c20e857f0ae6198c1ae83b90d3e22922bfc3d7052a0f241ea822d000e22342b9c513026206e22afcebf0cf1141e11588e483fb18d40fe450584be167a116c659083a0634116855d07ae10f414a80d5005611d62dc828d0e2511c62758f4e88770e340c1422d800e0f5c21e82950876142c116443b831a035401585b9051a196420e8bd506ba2a4c537851b0e26100e3188ec8880303542dc43d7800e0f0633185d90a2225720fec72707fe0cd40fe83f687731964392439b87be1e3a168c659128d0a5e32c88ca845b12245d741fd87b604740dc4031864a0e840be40238ce62e22003c0230bb2001c36a8bce800f00c400380230bb227c432f8afb083a08b414b81fd16060b0c1c286990ded0a5e01880070e2108b60188007162600c400389f1004608b423a40238062001c14a83d707aa008c0038031052e27c414a802d087a035c126889a852f10f424a84890309008e53d8b12800f0b44011800700623c9c14b40238046176400386610afe2572168c0310046176400389ed0cb63c2c20e86d511a60f5c16885830d650b4601889ed13de196c20e8724852f107432f88910cbe2c144278990833b17c440b8f870f41008e0038bbb0529001e003819d0bb208b4011849511a600b4015858701a60e6417b817d030618fc1fe8174804717641168023010e0a5c24484b708a6234c4ae802d0c7e0b441cc83b485a30364126839b02f90a5e2ec8624845b176411683b905a108b62ec83c0833b001c21e829501ae122424a802d0b0e06162ed8624800f10042f78031030a08b4003819d0a1a153c275865f0cad0676534855d0cbe1b42003c22d080217bc01881850806067432f80310572001c18d88ad1325067632f841d087a12547c985f1161e067414b862088070d740c240078bb2001a200c031030a1074116855d080229dc5408a790a360dac53e843b0bc2100a226cf131e7510ee2dd8f871465100e0188f0b06be244c2d1879c88030d7457a422d80622ff40c2419d8cbe0ae418d85a311ba253411487b2830b00c44f6803113ea06142f7841d0802176428685530a9e13ac20189ef087608b40ce443b8bb200c44e284950c42168c2a244038ae6205a200c55d006206142f789f517be107414a89d507aa1c944f7869f0d26153c27583df0e51061601889eb13d2146c4fa866917be10744f688bd177a0b0c1c6828d064a0e142828184845b176c116436b902e3e1c39f42c187c210a20a0c8190f1102a628780a881c7131c58f40a982ea0e22018c0a90bb6176421e829501ae00b412684890d2a00c42a980d5005607bc2dc40318152176c2ec843d052a0f5c24a8f0b083a00c435980e30a0e050416083e306ae26ac2ce89b086af08ac77d42c18cba2b646078ace828319745a38c0f16b5038e05485d9052a0f5c21e84951e1600c435985db01ae00b412683c90056122406a841d087605041b585b9031a0b0407183570cba303c56b42c18cba1cbc071c2c101c505062268471098e0d5c5ac83dd09da1f02018c41d006202a42ed85d9087a0a5401680d7049a1a443ad83d50d3e16fa054c0a908061a2420040a98152100c3308141083a157c1fe89188abf19744638c0f117d141e50e8a1513c216745114403828202a420185ef0e6a1dac46c440381521074018c0310e6a30445b3403180622d520f9c3e30f81079e27688128153079c0a0868901521004330868912320ff40f984530a4107ce20e84030aba141c314855d0cba169c43488c5083e1e0435d81f28a0f222c444896d111d100e32e88c3181e22ea1fec6891d950d5e263865d0abe17c433688170a0e1e5c3ee840306ae1a8a054c1e70cc2050432e8f0b083a) (ReplayFast.packedGroup 6 0x5b2310c4b109721e322ddc55d0b75178e39781f28a3f108c56344b58bca1f5c43f86a683e716fc0f9433d879e3c220f9c32503e50b06515839b12e10a8614682a0845b17fc31241f3845a0b0457a8b1f06322b1c19e81f2858310ec16044518a6212c42ab443b8a3e001a160c2c116362bc440b8ac28583001c28786890a42177c79b82c108a229d44f3887106b624b2160cae9132a2af44fb822b0fa908b611682c0885305fc31042c196722c7c18c82c115e90f063e68f48857b14c42568556845b0f04116845115e108b61e084290d12001c287822d15e6179415e898e87831a24003850f045a2c6c4ca839b163907ce58981f315cd0c662638af4858b178c15e413b896a12b406c400782762c8409d8b2d0cae001c09d8f4b03fb2fac4fd417d90b22bb2003c3250276001c0fe8a210cbe0c645a5851b08763cf415c8f4915be1f7419f8769078205f45b9828d0bca0b120fec31f0d4904ee1928657027607f40038bdb0e6a04ec0fe88450e6a04ec115835d0f491f9e32787d3899218d23d2ceab0cd20e123a6c56314991cd600381fd165104ee0fe813b13f116762ce802e827704ec09781fd13d61cd43a6475d87ca06e23a6c1fd000e1a9450c473180ae0fb438ac02d04851a9609d831883fb07f427986a48ddb0474376470386ba25fa352c5bf03f9170611383848b7f196c39141fd8b820c642898007025e196c50183051e921da428d817d051a16fc0b5899f0a0608ac262863103f916fe32d8f3d0fba081c1c686a5133e18bc2df46ed87b607422e0c007163d0f3e119823b005d0c6618c800716610c6600383cf135a1f4c50c822b16ce244418c43cf800e267c19280071672196c00383190fa61bb41e7800706321f4c32d8f4905720c6c3b485c102d61e6c4798a0e8b83001c3e985c08ddb196c21d87d50456283a2e0c65b07120a34103838d0a2a2c7c28d88bd0c5e16fc50143cf909e27921cdc5e505790c6600389930fa627d44578b12857b196c79e8f4911ba1e9c18c8617057a212214cc23b05310a861508848870b19e475f87d683bb17641fe4089903e1e92003c089000e2c82044c007164a0f3c0038f370112196c15c831b132e27e455f822b073502260038f370112196c15c831b13f2265c11585c10f1d02260ee83250111077600389968113001c79b86890a2a08b454286610ce220140b5865b05860e1458a8aeb03ba27e4593822b01111a8e1ef8ac88b7b02645c24007879e001a283c2290a0d13a6276870285971d3435242c790fe1f5a162c75d0b79001e16382c50a4e2c5c79b83d715820b2c32f8a1d08461a8c6668007143d0b2e21d8b2c858b0b1c1658f37058a13a235fc3db0fd914de1ef87ec858b196c29b86bf08760b747a483930ed227fc59b832502fa21c41468941133a08ac17f82c48d7f146c4c4865b1e7a1f74561873f109e1afc38a453794d6196c21d8a8a89d33cdc16582c709d2265429b8b1b0cb60ae418d86ed15d20a541ed87e68ddb2d9411589f68b830f6c14a453793b22b44438835b124913a632d89c914da2a5c15c831b0a6d11d613e818a85970b1c23a82cb09d105f628d817d07120e340b588bd0c5a140a165c5c1059626722e0c65b06060b2c3768ac289d30b1c23a865b0b8213a44d145c18cb60c0c2e08acf0ddb129439845c18cb613a679e87a70bca228223aca8315160b2e32d8f3d1e921f743b483190a3615742f286a709d21a82044c41d0606196c16e83930596022475482b906361e3c2db83db10321862163c6890a2a08b41638b2f058e3cdc1eb8b2d13f6179432f8474858f0b1c0b586890a2a08b432d85c10dda0b2458e8ec70f36140c57984c510bd1bb632d887b10ea26742f284758dda11d243dc65b0a2a21ec28d8f3d1e921f743b4879b0a061314316885f0d421794578487b9e6e196c28a8f3d0fba21ec58d85e508e9220e1c686a690f7196c15c803d06360c0c3928b1b04561794165878f1f26186404483db083a20622e0c65b10a62a0c7a487690a061e6c262885f14e911d62e086a68593146c58e42c7859226641648f3713f61a2428a822d0cbe2a1c33083250ce20e24402828d0262069c04482c7165d0b2628a866108ea0c943388389087e201414682b102620a541aa81a703460f6c0a9808905060b244bf890510ef196c3f348758a362652434c65b1e7911d679b86890a2a08b43308725064a19c423a8805071a0a544ff83db129a1e047598a010bca1a9a2dfc22b0b7d217e09884f703e1214e28d8a82909315742de42c984561fb416483930f150b1e18182c690671ea430d4703894e1c0a40cc49d08d110a61f084c708511f8e15c855d0fc5133601684cc8a6f0f7c3c7822b130111461f08450867b108c1f18b810a6e1d940b5833f067a0e2240bc3e308a1201634483b9071200a4402481387a600da402c02d099a086a3f0c65b11b91f5632e8ef916c9112e251844a8f5f1ebc29d47d3863e04ba30cc3030c311f4620e83db08cd1f363b485028f970f7425084ed1e6a2e023d7c3870f5d1f263ce8051034d1ec618186168f3b068c0d380f301451e6e26387d08f2f129c18087308f1313cc53c477789e613c44f54621818e18823b9c35d06be244a3b6c081010e02f406587d28ed71dac27684f315e91dae57584f11651166678085988ecf020c01283b88e83))) (q (q (ReplayFast.packedGroup 6 0x5e6241817893e3086c14749e981aa030426049e183a614c21dfc4ab077d2776106827b04c5276613d804093ab2754693840d1ce1275620284091a6d27465f38aa6939f1994106824493972e345b648fd835e243222ac45511f927261e483ee8b2f17e42cb417383d6154208bc11702e527162e985fd0c45270e20684051a55270627c8526937f056414449b1810e02142a349ab905a13bc41e45ed8102020c2f649a78a9618a24d2c6dd1d9915f62eb857c934717747654995871e1f6a4c9c25d051126465ba862887130c941c4481581960324043808510291c7604280830e3914862ed85208abf157c4a6498f83da04c43ac47e98cb21fa24a4c1210e2e014c4a4498b89f605a24c2c49509fd260e2cf85a89303129c500471982aa0d4a374c71906ba1ba247dc4f3125d0dae47d8a11044e25aa112c36b134e08944a748df8666237a4bac2a90eb5118623086ac92df01140b4445188a215424b6c35d101d25a612d828892a713640b44379862e0a4c1bc42c7858e1d0a4a4c2a9055a090a419c59f0682195238dc10f005d149638d86da84eb006429240a7809a029a135c27704f220cc21340238cde008a133c26b04ce340a135c27504de09ac70342759c0609d470b40f18d2a0b5a022c04501e1251e02a81ba8d03158434049418a2606e2380c5eb0e0124962fc867e85db0bb412945df8c8a177a36cc1b101da1b6248cc2f7051d245628881d0920b153c07d85509207197479e48f3804e0fb2477c21b04a923ae15f82df061500ae00b802a91cb0d1c1d9402b80560fb237ec1af0dfa262a46ec2410082234e18e8053033d233e2ed82d483eb07d41da48cd80ae091a464c321005e04940cf48c78cb63d3c31586b08847199421148c58d0e175429047a98c2a1ea421248c3826e0642460c5a3117f097414248bb873a0ed245ac3e109e222b62af84268b2f15842cb48a78ac219fc083859e914b0d3c0a983b2909307dc1dd47e38daa17ec0d6474f83d20e7c1d9436d86da19e22aec74f17b90cfe2ae831b067e212420f40af80ae02ba388c65b0fc5044e0328711022600ba378c1c1010603ec5c942f3810a0bcc06c421d8492095410e81ac8d071bc434180108b9317642e44837883a06b2074c8a7106e229407448a7907213cc07448a580ce01944528338906f20dc41c40e9909620e407488378a3620da452c38d069d228e2f08f689143019c032889b8ca2190c1aa489782b63d12424c84904420a3416a485f8bb6188a41dc0a105b51e967a28244862719b418940ef85ca03ba340c5d30f4911ae289885e88d3037c34040ff8cbe03fa058c6711075002e3438cc701623c2c005424f88d61a54234400380b6000c12743eb80aa0faa448c2371e11223e27a8a98911b13d45d6488b83b614f219cc3391e75222614882230b3d22165558d3e80db01b41a9487f82920d5243dc67304ba18d2078c0f1014521d60af81a887570eac72183af1bc9219e03a86a490c71944321835290b3095c10f484f86a221160a583a48f9b19a43e6481f807606c4046481982ba0a2240bc5e702c112f624484bc82370cb408d480b89963d8a35dc51302621aea08dc5130bd2046c0174601842a165c2fc8601051d161e2c38b1e900b02fc06884bc8deb1bd44f246e78dce270a211c31d0ef906762788a7480fb108c0ce406f816601f403747a58bf20a421c4c083010a0e22369c6d304a9189e4d9862681d714a407580b6815f021c3d2407d92c602bc15f807c8fdb083c10447d583963d8a28fcb1f0a3e2ce23d2c3c9005d1e2627984f114751dce17a828e8dff1a1c0f086fe8ecf240c00547378ca6067a2f1c2f904c50c6617e860e835734f471c8e57035638920c0cd151c921024726412986322c7a08dc5e30252060408d815503451a9631486a50c451cbe339866f0ca91c664a2835b151d1c0e2c189c70dd30d7c48a45458ee615144e2411586aa045432a46ab818603041d2432383b217f412a432186420c8c017466f864e19ba160c067019e0b0226ac05109a91a9624784bc8cdf0ca401742fb85f6098a0bfc17f0c463d6c005458386ba160a282c8a715d510ee282843a8bc7144c2f4802f025207c20f2c1a9034e07947b145df8ca60d422dac4f10f110eae1d483ab1bc50dce1c78372821f043c08886548a0b19bc39b8aa08877286447d8361139510a61c78bdc8583019406683a5069d0af62eb871883eb0e642da409381260b04003850f09d607d42a8842905790b0604984eb000e143c16084b30e5d0b067a582c108762ce41cdcbe913fd0b067a582c107361c0c4b3439b915e0e6c50042c181260b04604899e858310ec7a588af058110ee604809288633bb43558431171d0ec62788af0812710ec2df800701261a940f780070a1e15442ab842903e712c42984093812607cc2ef8663076112d632281ba87631a24003817f8a1e1a5a049c3250faa178c35281f3000e143c04989b914522dec558822b026207441d883db07fe1fb2049c1f3064a1d9c3ea86a5000e143c09881ef153207440d181a90f4a191426483e708c205fc04986e90aaa14642988f61093614142d48071001a095c1a88285071a088425a47d58d4a3d0a3e6c66d16691e9643388630736202a3c6c22b045223c225ac4b516751cd62d885948e5f07bc2ab46a5800e13d40f94657878e) (ReplayFast.packedGroup 6 0x2360ab815d1b56352c6be803b032a0ebc04648599b960d1c733484784f6012410682eb829e1e9216fc2df1ca20bac71642df85be0b9471a48339f3a1f8c41948438ffa102c73d84491ae91ff673784491ad11f8e75b80a0888f111c73447b587f60d8a37ec0c70e3a0e92240c3af0df9111e02e8e4d1aca3a046f782e5090206bc223477f9d06184c72742ff85fe0c1c4dd47298cb6197458441798bd206e2005c00b0816336203dc07b02f11c6e33981cd863a0d4a0c6c18d03991bd604386e514ed1b9e02482448dcb0f5421146dd8d1a2e7416b46a38d16362a34cc6f514e518fe277893a8b2b19cc1068595048a158c53b45c988163942181c96111e20c0c48f41c78aae071c2a745c18ce23d62269c4b90c490df615484d283c3088c0f08350822f072c1be81168ae32adc1f08adc8abf0ed41dd81f708f1147e2ad822907ed133e2b385691249011e03180470e35125e4d789bb0aba26d2088c655033e04441df4495863a3d1432a84db0add015e02b820d048a019c042831d1e8a0efc095856e832f1b740cb446d88da2e1c23342a7854e15a442c444d94ae167a056c329015910661538569043d0fd6252861a81ef03dc2b84381802a23ca14dc49505350de604082d286ef0bf41d2436d846208e401740e181c20c2a06ec0dd0ff90c3675987a08433255c553835b144106de373835d0dc9063e25986288207191c31f864d0ca627c2052c327020e3c0406b84990ca2191c32686530cc6275405284f509ee01a478080cb124a063c27581b70ca6040c3348b210abe0f6c1ef8b83157d040e3348f01092e035c0b68499053a041c275851b0ca60864394830d030a0db456089890b8221f408185a312450db6326833b8cc61722186cac517060de459741b782da15dc5928843108e19a428d82190619063e0838f01092e032c14e80690ca62ca4475851f158e161c34c40a589ea029458a41039d3616dc1fa8e3c814b13dc083829d093205b478080cb092e01a4492833b09d60db4230838110fa041c780849700d213ac27b829d0932032c492833b02da0db4230838101aa031406b8653014a288c49340a58cd2118449284eb0ca6133c192828f08321dfc351866f014a1f8c08181b7067102960528097089a0ddc250818f115102963da8573014910666ce8d870832366a3f1cd6b1ade10646aa46a39ba6376c6ee84198b6e1284567438181ae194c5aa8381124e288c56984a11d2a16dc71b83f5864a0a3a1c0c0cb0ca63a8c25088eb15a50db60838f01092e031406b816d09320a741c0836d16aa2d5c25385e51d450db632983f50cd210645c183db163a129c1b64419949a11321c0c6510c8e19343298663099e06b42eb8a0503661a5452688ef037236741bd83810f6a39946ee8d6f036e040a19dc0691e02032c08380c5053a13dc27a83f50fc6161c19d8b1509422af219dc4eb1e761f0c19d86a3083127560d685d703660c9447746a38d460f5c1ef8abc8d471a8c59e4927819619ba492c127026a00ba3f1c6530fc623ae511866e8047052401147e38a22137409a8131049e2d3c23340fb81f62a521fec92707f91e6e07088ea8ebb174c3f146ff80922762379c5110eb901be379806e85e7019c17941a18bb60b6a026c1a1009911862e98924839307247c640f581ea118215bc65d056d045619481148647174c19143c58d121bfa0bbc5d9180903ce07986ac820705dc1e281028db3014c79c44598a1a155a1e4c051079211641f646af85ee171c357453d8c8a2e5a292c52513aa103c20584071a491496292853d082a1044696453d9cd2105c6914525941a39aa215c3e309de14921fec0070bba0ff2196c5dd070210ac196449f82de1e6a186c4f31e761f141c3833910fa0bc4226849f0a7a0c3436c4aa184be087a380c4a70e011f1e32e87c6953f15642124a9d826205a254dc4f50d950f060b783c08f570ea43d54a998bba257254bc1cb1f512a5624784788da3196c2ad86d0911b142c4464a0d941a3a0a549c905097e153a545ca8b16f217c45bd4a8b8bca17ac5bb41bd81ba00cc02d86bd0ffe06f44864a7791a62322537c5610aca0a3a536c1d9035a0bdc3064089811218523d4c5eb0f51297628881ba94b30ab410f4317862e0cd252ac35306aa0be410b49278baa0ff22a3cf450b9e04cc020451d8096151a24fc4f3093e147422647b394aa1ecc4934a5787a63c023d9c3dd0f65015602a856e94ab0f843d94a5181e602920d3c053009e069a0ffc0bd018e07fa527ce9d1cf2104c69f459d83ee3d520bac31d08461672050c10d02e90136079804d0141293625384a115a126064c089f8949700b412a820905ee21aa523c4630a5128fe0148017048528f62ec8eba945f132443d473d8d0e1cf2514c14b064a2f5a513c5db0c5115ee2fe857a94470f9c5c148d391a6173a50fc5dd05b528762858556943712742aa4a15937626b4252898c94270c943bf4a0f8c8a194c1a94a0d93aa104c69747a98ab61ea24f9c06713e50de61ed855e85270c5c115837905262eac0c9833490131a2440483a4941700bc2f483e512811b4e07a809e833707043698717021a066a350c5870d411e7e328864306a111e617e879e81db03b423c4a098c0e183424a81d8940f10cc502c5d50cfd27d622c87b493e708341df4217842e098a241c5890b51)) (q (ReplayFast.packedGroup 6 0x198c39e40698caa012e009804a80cf0494032c0130679018e799888a80430f9452e40138026078c0744013819a3d7401080131f4e21542f98804802720e400980cd00421274031885d106a13b41dd890903ae2dfa031c7411072033424e80d1017e13041dd85a303ae13cc2a1877b0ec21de41ba8f510cf2216c417862d03cd004e0668021093a004c7d387fb036220e442a880509e617cc1dd87eb0fe2075c26385430ef20dd40f387f480430084034806302220334531806300ca019c27d81648223297c2924067819a019403181fb02c1004e0348063022206c441c8013027e019c25088290a22297c27d8524827f044400980cd0776075c0d88839093a20142888857106a131c27685430ef20dd40f3885c80cf063403380631c2209c468a401384ca019c0318791027e004c2d841b183620332088c0cd022206c60fd82668223008403384fb0362094413c82711c25008610580e880273e9c0098021047e0444121426787760332128c06300ce34241368d16847f004c0108244827f04fc1388a34831b019c0318279031908962048dee83c713e40f1420b89ea078e066806500c607ec0b341df8bd618620ecc5ab04cd065604e8a1e819f16e41d240cd819e03341608f2f109606540d8c4f11055065651c86671e9d033e0668823101a0d7442540cd819e03340338065069e14f44508a7b074906361368d06827f018c51a8269024709b467e41118bb61c32087c50b0a9d041632d845682031e043c5885107260e5414940f984fa260a076c1ad03b20bdc47740b985ea040a048c1371e89023e1ef88ac80f301e409189c31a6501e669d8e7508123a1a030c3db1035017611088c6808f144c0e8403b844a0daa005c72513f10026024820d04f6273c00680c313ba002433980bd00c61b9c7a2831d029e1c6c53b870f07a50026106804904f6003406189dd0ce603e406280bd139e018c004858b0b221084005803b063a211c02e80470e2e04440ae803e80bb09ec02bc0f70775011e024800d0d561c6a01fce791d1a101474e403b8092083413d8244801709ec024800d01f203140048421018627742c8858b041a03dc4e7824509d619cc07c80bd00c60c7432a829f01710026024827b001a030c4ee867301f202f407b84d900c616542c2803b00c2011c423800b081600242038de8801315dc06d803f11fa1bac3a48057090a00243b84057880e39da01fc4071b75002e13d8049001a03e40058e89018a030401f84870a623a1201fc04904f6003442380f9001636fc07b8def09b2359403c803b01b61dc2005c063009209ec00680c313ba02f42ca804709b219cc2c28061001610446b0400b80c6012413d800d0186277405e8595008e211c26c86730b0a018400584111b71002e023804904f6136400680c313ba19cc03180bd0b2a161403080f7001610446f3400b80ba01e402384eb009209ec26c800d018627743398063017a16542c28061007603e406d89cf035e14e4080805710861724737800b1b3200fc08783af0902078c08286fb0df2376435480ed011e0634749405784f6012400680db0076011c29c81af00ba01e423d83c30d8e1be40f1804904f6136400680c313ba19cc03180bd0b2a161403086ff057602441d78e46808f00ec13d8049001a03e406d80f709b2011c02e8057027e06c40ae8d671c9e37c47478079035e0ebc3bf847b032a1ad20d8c04904f608343d24101835e01e408086831fbe11ec3fe413f80ae011c13d8049001a03e407b84d91aca3a0c6f7815d1b260654345405784f6012400680c313ba018c05e820d0b2a136407b80db01f219cc2c2803b00c2011c02b87a502ba3a7c6fa8d6d090a01e43b84061939e083402082450dba125202bc40508ee011c09f803b04f6012400680c313ba018c05e820d0b2a161433980db01ee273c12287a51e961c6c092815d106637ac6eb81af0415011e024827b041a211c1758063009209ec00680c313ba02f410685950076015c0ef884700c209ec024800d018627742c2820d0ce603e406d80bd01ee13644e78bff1a92372c6e28da900f212143098163008e0ebc0d88341095610146de41b18e3636dc11f81b105761ad202bc0571b5e055c727405780ae065615d86fe80af00ec13d8049001a03e406d80f709b2015c6e08dc31b4e351c6df815d0c2635ec23483af061e1b3202bc27b01ee13641a3814f02ae0eac6ca8d671cc637c40ca881e807709ec07b84d900761bfc15d805705be09441a381571cc60b8c72742df85be0b946b48e8f1be61a2c0ae8d9885bf393c6f08d5902ba1a8a02bc03b04f6012400680c313ba018c37f80f901ee1364178820d139e0b7c15d8b9d0ce6091402b86f5088e3a242088e6e888f0b9422384111c8d0bc601d804904f608343d2814f04a3370c1728dae817317a43b5808d80d6155201dc6ff00c6012413d800d0186277405e820d0aee00ec05c80b5121a1bac3a48251077a29dc122403b811a0bc4172803b0d360d1c0ab8e428d3709ec024820d05d736cc0efc15d0f4900ee04682e5009209ec00682bb01f200ec2058db080770b9417880b504f6012400680f901ee13641a3814f0d3639046ef8d890a7200ec0ca81de811b012413d820d011a0bac6da408d809209ec10682bb016a03dc26c82e3011a0bac42c827b0092003407c840b1b8d) (q (ReplayFast.packedGroup 6 0x10c05a80f70b9e19d40048f5d0ed613ec7138e5904da015c11b8009074e0cbc7a286f1029e3c341a7430b8502015a05ac0b50b9d03de07b804281df0d8c272872b19e2138467940b5808619d41d3832f01ee03bc0fb81fb0ed613ec0008265047608dc04f83cb09c61b0a000c1fb09f61dac69f8e5904f200041d3832f11a623745c586f08003396415d80008007039c170830b0e3e2dac76280028003039c13c83a7065e3d141b1814d07f60c246e4871f000202d41854369878e01c2077c04301ee03bc1b4848881df3d741b4816900a6010c07b8675074e0cbc3b58d3f0eea2e2c0208e3b01de389a3bac04301ee19d43b58d3f02ce0e9c19782350766396413c88e5072e0e7414786f086d3010c33a8f5d09f503de33a85a907a216c2021c5cf1eba0e9c19780f704ca0da417786c307f61c7c3ba82370476010c3b584fb077607dc04f879b02b21c5c3f6868a8f3713ec3b5826507951a2e6b98e3b0f363962244c16708bf239414443cb9a7e03746b940f780861dd41dd80f703f61dac27d8d3f1cb209e44a240ef84e21392021c5cf0eea1e542d48237050208ec13283a7065e3d741b4876b09f60fec17780b70e3e1b0c02183bb03ee027c07783ef004e0f2c0ba40ef81de162429240438eea1e547ae84fb05021dac05b85a90476199425d868b0776010c065848b09120a7c2b180f90c8a0f6422e845e8f2b1dd42d8458d8b1a0f4c77e8a56831b0c74332818d07a63bf23c5c58d07a51e1e13c827704e237fa232c3e912f21194078477f9e860c74338857a8b6f343c6a085b71a69101668884051a251dd63ba8f4281df03bc34e80dd00b61dee01c8d628eeb225c1dd40ef9a6e345c0778d408c37129c30d477195562a423b3c5e501111d861648b268e9b19441ec461b8f5e186a3a4c65d05720c6c1f08741884a18c43e045bb8f061e544a687d10b75143e098850e8e731df419e82e28e6f19ac54446178752185a252c4a51d591cbe2128631085d0b66042808105b11ca627889e68e2713cc591470f8cf221a43de450f83de143c0d480970eb22a6c27a895b008d1c265858b9b157113be0d882a51461019e18f806682e313d40b8414189de05021bdc6590e5102e61bd80b88de7132437946f78cbe237a0fac71d03e9044e37b81128dff191422343d18dae0f422b7c5dd012a0b6a14cc3e107be28da04cc09900b101563328055053215ba317c7e107610f46339831d04ba0d441c683d10b9e17d404882210c5e19d47ae876a87a30c74339825d06aa0f440c886fd829e0a0a1e8c67304ba0c741a883d10df7032437e43d19e8a08cc18e867304ba0d441aa81cf101212542488f4b02ea099c19e87e307a20ee41bb859e8c5f19644638f4f0c5e29044cc87ad16591bd609b8737111d1bc671d84e51c4d0a7e14f86f484b3096437846f98262144c0d146f5858200a4032406780ce1c5a378c2a5043d1b660d882a50db11bae247860a8dcf0f5c59046dd803208c441d45ef8bb617bc46746db90e623b404589288a372c6428d8b22822f045c0e58745033d1b6612c8a308d9b17bc16a46c78bba17ca35ac4f115d91aa602281a88d47194452a469b83621a0a2a9c55302b6153a348c14f0a7918fe31f88fa8d171dd434846838786223a33fc50b09362eba337c4b909621732316c14b07460d3a310c39f0a99182608f89f88bdf1ce416b40fb90be289c07d83b4896f12dc25780d882ff18242ed86870c5217bc0bf41198a16198c09881ef09ea04640238557034a13540d441118d12044230cc35d13f91816016801b048517a633487da8b9305341a745b994220d7c4a74595927a0d7c4fd421d843a06d22c8c4f503f628722c2c1b10ca9141e28388f88af705541aa455f85ea29ba2a6c14b069d14e62828a328a3b0e841d180d88a2b144427c81f103760f941e144f98a2213240d883c307ce0742267c5650c9e158c1e181f083d707ac0b344cd928e07c21acc13106b105c60f78a9c821b04340b844a9864a0e5c254876e898320243b344ab92e62a32250c1f905d505d6339825d092a19942488174892b0ca443f43178442047418b449184761e8a243c31d1e8a078c78444698bf2188a0c7c5d9031d0276259845880a3014404e8468867f179419f41c98a1e07bc0d181c902c512161f483d8890314344bc447b8c06181406c421b8c0626dc248867e8413086c1044479953e195223bca2304f511a628981f109960792028c51303e2074426584c900a10d661ac82e480a30fb402881e4889b193c51744478c9e194c226417983961c4a08cc513153604c427a81ef0aa204640d14013802605e2220c0130de910ae009855e8843004c26743cf80261b621b6c01306d90f0e00989248047004c01140fb802603ea1dfc01314ed0cb6009832c86d7004c28e433d80261d320bac01302e90c86009857a861f004c5d242f180260efa057c013015d0bae009847885cb004c50542e380261cba16fc0130de107d600981f48583004c464411b8026046a14fc013064104ee009813a8527004c310427b802619ba133c013079d0946009891c847f004c3c3420b802615320f1c0130881036600980d8805f004c01741b1802617a20c6c665063a295a0a0c3e3085618ac3168141084904fe38486da8223199451e40e98ac22222068c5151189033601484cc817f) (ReplayFast.packedGroup 6 0x29c41f18a7c8367071c2a7853101ae126c21b8793036509560be822109d619d4147825501a6035c12d85310a5612742aa85a9137d14ae32c830507fe14ac5438751151114ae32c8f3d0fba1e9c2a08b2f085214aa2a0c659060a0ffc3a8852b05d62c32295c6591e7a1e9c756899a82fb19a432c878902fa16d47578869071e1f745ee851b1179148633a876a89cb1bf41aa4429885217ac3d8897689c718ac18844e19146167a26bc7511619119e3698466882712742dd430b8baa0c2a03ecb7115be2db403e8b4a877326cc2694197956223640cb8b66849b0ee412680a0844b2d345248413044913362858747099a135a126c0d3049a1602162cab1058a261a268caad14e612f61f18456895f159412c44158cca1a245ba41f183e219143f3440789663b8c4e4846c843b1cec10e802d08190a3e2b4828e85f3105420382f8882b397c68e840f1cc1101e20a84071a3d0da61b481b8851f012c147808500a91266039828281830f4c77e88128147079405180c11ec5122e322864307b11226329874c890b0ae41f987c106361342232c56708c7292c138445f81860314306428f8c0e012c2e285c301920a3a22ecf3d1df61f7422d4411808a21d2206c567061100fe2928281007d102e1c6837b0fb500fe01f840d1cea102c736440d8822101c74343dd9df62dca076c40d07ba2c2205ac6f5092203ec40e80ed053e08cc2b380b488b7296c5b98aa708522db2229c65b060a1f8477d83ff07c21c22215c40d1df503b634381911e1204cc32986470ca203b220bc7510f1e2dda05ac5d50b9602d40d643dd87ba0f8456f440d87be0f8455d40ed8cca03ec2ea80ec88130a0443343998a6215521b4c64f102a06c21b1c9b10642015219bc1170c4d0c8e2ad83118cb61ac210ec0370ba21cec06b821c86171a1c2f943098ba60c8c0d642f99a42102473140e381c61f1a175c4270ea20f8c57142df85620a220cdc19b08e6059a16bc9ab10990a46148828884ab095405b42c187e62bd2159c68b0f6a1c7a148c27d0b920eca147c56700aa3bf43064271886a172a0d9c567036509be2c38ea684a30b4c16d85d713e106f62ea80b6831b06f40c64237894e15020fac3df07c22ad20f1c2fd0b9906f61b483ee83571dc4442419f88261034723418d949e063420a84111a75063669584171ce9045e34385d3132100067de800081d317e407440f79cf2221407b8d3e80030244000407b80f60eea021c51108dd0006021800081f7021c21a829e80b7175c16d4033820e12640d940018b9e0004019866501f6174c39e83bb1eba212402d818d1e8a188c3528629148a056c3cc845d022d06361dd83b5046e08cc248827d1e8a049419b814d0ba60e5c1aa82af0c8601544d8875d085503ee00080fb1eba291427d876b08bd045e3b5888481f7000413e80fb0b520eec7a28337029a245a07dc00104fa138a02bc3090ead000602b85cf000203ec7a28125026600cc2e983bb03ee07a403d80e70642009412140fb8066000407d86650e7a0eec0fb81fb0b5e016e2e985f900b6118207dc0b10cca1cf42e983bb03ee07a47a2815b1e5a190c440832101df06b402dc05b0c49039e5c58054800300042e740b794120a4205ac2f704a900061dd8795148a000202ac291036a021c02540338066010e4498f448067173c0198f45024a014c19b804311223d741da83bb04661f940ad828900de1a143b58349031a01544424043876a010c01983bb02b61a140fd8053065e01ec786876b074e01043c886f080f71fcc07d405b88a612f2019c03306162252019cf450b9e0ed40198397022d00ce02180330776053419b8491109208dc04f83b51e1a09f42d38f5d09f61dac0f485a304ca18441d3832f00b602d43cc826f11fe06ac077869d037a13941708dad1c6601ec6e840b584ca0e9c31285d907d20bac13880ee80b702dc1d386650a52016c22e83e88067173c7a280e71eba13ec3b580b700860ed41dd81f7074e19941978053051e0b040cf87e51e1a13840f1811703ea0e640198525020e093c3d98d2704e2386a019c6110c3a0b7c24584af016a00cc2db86db19cd078e029804301ce3d7427d876b016e19941da83bb03ee0a3c0cf84e11e1a1f940a6833705820e9c02d8525020e093c3d98dd71c6236f41598e1a80b70b0405b86110cca0cbc02d85790f160a7202dc0b501de00ce31d82e100b600cc3bd419f866e049402983bb03ee07a41da8f5d0cca1fcc11a85db033e078c2d780d70bfe1b542b1858d030a09442cf428f841a0be42f18397051e162c12181850bb60b5c52385ee85d7342470d84131c3d09c613884e506c60bbc36180dd1aa2104c6a940df81be2f82073c5cf01ce3d0a160c2c104da09c468b42c19a1209e470940b5816a34220decd171b66395c6ae8271037909be6848e1d081a387a128c6430c8a12dc2958484833f176c3f9825105d60b5c3668a470309039e02185a10cf6067c244405b81ce09bc1888fcb00b5067e02187f3077608d411e85db076a07dc0ad82c1033e194c3268651017214842f7846505ae118c22d81850e2b1e641ec405780ae225222fc237092209941d3832f1e8a0d8c17786c30796027c3f2845f0b39138e3bf83ba87630ec459c44e18e2a0fba244cf45063a23740a8835481ef104c14e8e9c816b386c2048e1c8087))))) (q (q (q (ReplayFast.packedGroup 6 0xeca07ec4f313f103ee0ce835d0e5103a60a586de81cf12cc2a940e38ba603a2034c68700d1028e03581e5009e028a033c0670605029e1aa81511e8902860428378813f00f4332852280cf0bfc55982ff00cd022601e894880ff0494099802e80d7069c3ce40678602261a032c1b1111d015e51f80e6807b1994044803d00ae1a2438e831f0dae19cc12e89171e8a173c29a810b039e0884119823b071a0e84032833d029a3cbc7a5844102a20f4c12684610b4a167c1bd85e10c0601ac7a482b91d661ae403385870d4d019e2aa849d0276185407683dc80af00f40008665063a19cc12e89171062052c37d8809074a05d406b82fd088d015602a83af044900f601e8f45148a0634086803c80ab06040cf8404807b015401e8665013e077402a86d70b9e08cc7a2831f049a027c01e80550e3a019c43585fb077a173c11d80fb02220c2c3b585b308860224132832f0a4e161c27d81451d2e3a2c23e807f00ae0d9204fc055063e04bc02a85cf04663d1436b831f049a015404486d70b9e08ec110871d007a175403380fb0ace21ac536845f091e027c12783db014d01e615484c280ab3d2c04880550dae022401e80791e8a04742e7823b01c61dac05040e38bb205f2050c0e315e901e604880550dae00f407e85ce80ab173c110808900f22a2c30380010dae16a46718a8b035a0c141ff80550f9a265203cc03d0baa1b5c7a2812502660a3c40a8463053d0156530875114b500f67a58055063e1c5c01e8671024208cc448824d0e3a019c438823b014202c4344866507a60fac7a184bb02ba05441aa827d00f1028638e812b0362012c53d403d80aa0484119831f11221c5c12684c305560a3408e82210e3a0224000866501421a5408b83e90a2e00f403381b303360e8c14986250bf612841cc419b863e1c5c2618121172a11cc0cd8009069d06ce2b386950a92054431285fb0f321abc1ec848b0a7a28a4179827d066d028602a831f0e2e130c146812104662244126811d044202240008665022e1cf401ec37b01da02840ff82b907ba26bc01e8ea8822f3cbc02a40a79df62cc203ec66d165501be0a7834e80ab01547a185cf046601544388f45012202c425d812509220fa436b831d0ce2029c332815d02a20d541a9827d00de030403c40558002022402a85cf0442045c03e83df158d045e03e865b036501f64e8807c80ab3d142e780550ce211d4086c671063a0d540a88f4280ab3d142e7823b0466088404886d70d0e00040448665040e21342e98125077e10341ea869700aa145c004827d068a269c08b816680ab199418e86870002022436b80910b9e08841038233109a3d142e9821d077e10341ea823b024a012c32a8667086e0fa408686970a2e0a6413380550bc217f4035803f0a9612e4187814b08160752133c221040e174c10e83e90f260abc4e2828104cd0a66044811d09d603b4160426781da0be477d89d0840f0dec79e82b908ba1f7418d89cb0ea2116a0ffc2c305720e0c18d83f70c62156c2178b0e81430dec05041b39df2105a0d6cab3154e0b1455641ab937221dc4d740a1954e134454040898dae022405085a307a219cc12e8596832319a433a876b1e9d063613e85ce82fb14340be83b9080d05f61dc809e8143024405085cf044205f435b411586aa053c14340af952e0d3a050c091015e3d2c2e7823b011216cc18e867501fa1c7438b8067022203ec43585e1022a18b4050876b040e0e347b44115877a110c132827d00121e643b584fb1d323a3423e807f0ea62dac1e586d3031903f611d8233000203f47a2812501f602d418486fb0f3d03f67a5823b04660004132832f04fa088c0c78f45024a03ec05a830901021bec16b81ff10c605441d582b2815f02442e78f4b113208ec11980890cea19947a28125022a064438e80670c5a02bc19080750512187407e873d03f2145a057c04b0c5a174c3438055035a0aac0578ed9086e036403a84d3051213ec28b85290a49064604481150b9e08cc11d81b303220a642f08f450cd21964238803f0c3a06ac0a7834f071a1f6a0c8c0011e8a04942e786690476088404485d30cb201541468f4f0d6a06440ce41159e8a173c044825b04fa002413381150bf61c747a585d3063a199439e86290afe145c20a84b90336147410341158112174c08a42678b9e002413e8f45024a08ec11980890ba606cc1118055053206ae2e98f4b0cca1cf431482670a9206aa14cc5d10e761032133c5170e7906ce78883f1015e10320c8cf4906223bec428863306e60a6208ac27d0c4502d60258463005d01ae035853104161532044c0910d6e02d400083d10d0e097433986650ac2045418e8351071a245c0e784eb0cea1bec0c8826707a61dac12a859f0cd21784301847b00d6128450d808883230c742728190816b02d418e81b3024208cc7a5824d0e2d06ce00086b7016a06cc2e782210c5d09562788af2836719645438b2f1e7a1e9c3ee8429165505f631786b4816b1adc05a871d02421c5c11d82210cea00047a580670ace15fc146817d0baa03ec4358a6d08be123c04f8eed0ed505f60be8a871df60c442ad854082fb196418282dd07fe0e4c0be8b2f05d6135a0becea913361d444cc40b59e8a04942e782330442124435b84eb000205f405a82550d2a14ac24e81c70a9e06cc77e85308a83) (ReplayFast.packedGroup 6 0x7e00f8fbd003e080c159c03d0a1e059214ec3e107be29a2101c03d037f07542df41a187be06820bcc25d0172040c35d86630ce612540398179064a1b6439c4179817204c4028815702be245c50986f88207193440481868173144c098814b02f20d3a043c0d30296040c1aa40858bae15f423d88a6803f007c33a8f5d0566177417981bf010a021c14e825d0bba0a0c16a812f0172080c48b429d8cea1dac02e408789f6097433984950e9e00f4453808708f60a0c0fb8b91131506fe00f82b305e609743398495037e17743a78f5d0a221db40ff86b71eba1774288876d0cb613ac33b801d00420db4097838d053a1d8445e41ff8bba229c23d856f03fe0db2179c5dd0e9e3d7433a85a90d920ed43f983bb10920e341ce84b70c4a178419082d705d20bae3b58f6885d3177428886c705260b1216bc27d042a233a162c64d0c963d7c2bd814d0a590ace00f8f5d0cea016c11082b30ed6231a159c05b04fa19d41188239009616a433984950e9e3d7433182b30d1a1a542eb83b510920eec1c6839d058a009c06583811e02182c07c86ff0ca215ec0dd42c580b608e419e836d01b20fe416284e085673d74159805b0442231c162c05b04420b063f0801c8567198c339805b047208c43a786870afa229c1b681b10bc211ec3be81f707660d0c1c6859d09d63da2025c74f0d92176c1da87f310921b341ce80d90ee61d7432184950095007e01e801f02c703ec2df413d807a016c11082b0810f09743398495007a01d4039847b027a052c0b181c5069d02160428015004e020404380f1100d0ac607d88c6803f00f400f86730b46097408785dd033213d401081d9010a021c06380c901960e242c983a51e021e7c2cf41d989ea0084288825d0ce6125433184cf06da058411982b10d120c940ec84f90ca90ac61d285e70296059a119c0d705fa2fea0b3c25d122e059c039827a82c309740c385df064e1a0a087c25d007a0a8428584f502c2031c064838907020e94087416180b608e41188221013706c43dc81ba803f19d42d485db04660ac425986e109ea234422c867f003d016604d813507ce0162034c1b100d2190c1a6806d005e0f0c056816103823ea2036c3e510d610d438a4069836201a41948149024e01b405640698362198c017806907ca21ac21a879909110ac601e824d83aa06b47a741ff8a2207fc1f28435059a11ba119c6750b5200f402d822105420aac119835d04990aae28580be846708cc53542a183aa048602e805a81e700f402d822102420c4477d855b01e60f8c1c8421f8c8a190c0dd821f07b60a8214fc47b140d03de123820f09f901c603880f709aa0f2a14ec5e50e861d9c20987dc85330f1405942938c821b3a096c12d0b79060e31f835f0eed020e15481ff0d82020c0c1428f8d0e0cea0dac321036909c62fb83d881131c5c044831f0985099e3a8830d0f01040608087d684b309d4466424d8fc227fa0dfc5a300f502ae33483df09e622b202dc05b037e00f40558361127906fe055805b06ba27ea02dc05b150e02ae2e780aa824329ac1ae89df13c617ac09083a90fd102ae05581bf06ba275a0dfc05b015629aa0d0c9d706ba29aa055c5cf0156016c0ccc1d50d6d05be26785a30b361134266410f8bbe1d1a06fc631078102ae2e78659060a0ffc055805b17320e6a055c05b0e060684055805b021e037c119410f8d6e13ac33183250d0e19cc2b0825d0a6a19541c684c902421c842f08519021e167a055c0ab0b06196479e87dd0d6e13ac055835d034205bc339856104ba26f41c787f7024214642f0859f099a1324087c29d021d05be05580df86ba1b444fe40ab8cb23d243b482dd075a0e2c18283ff1e7a1f74334853300b60f7c4908efb138e28b444f882510422a0c318833302de0f044d289550156066428481bf05d2037a119c6d11511068602d816581f61ada045c56105c5016e02d835f0b9e3d7407e86b680b70b447ae893b1eba016c35b84f31641016e35b84f3011606847ae866902ca1adc32c8f491d662c9c12e8283025e18dc1c6805b0e8600720d0c08b0cea05942d4810d84660a2c14283b50c6e0b4c1cb821481171adc2798f5d157e196418283ff1eba022c29b89968117059435b84f3007a3d7432c82c306e2276c458896b142e022c4ed83df0219059635b84eb049a01360d0863707760ed4141804d068e0592126c6b709e609347ae8abe849b1adc2798f5d049a230436889a8849b196415c831b0a6e1adc7ae803d01f908ee2e9823a849308ac463423b8b4611a2119c5d70e0907762eb81dc844b0f7c2b8421d8d6a1ada104c231095d081e2b48a5883b315940ec417d8aca05f20ffc56704e10086264802081f303e42d8409f813e139a0ecc32b04b106de0db86988107020c19640f58f6e0762079c9df07c627ba046c0f30d5a03d404641e5872227ba0eec8790896178441b419b83360ea43a141d59d560d7407e41b384ae29620d6c66b0c321cda0d3c5b506c218fa0cfc64f0c921a8a0cdc5e50fd1063609881ed12de060209cc4f312a1005e2898017027207920c0c5130d2505f61938aa0828719cc15882490286082406b844682eb05742084145872e1dca097c8a5050504ae14188e502c1048632c85e882270e5c1568113069d045e3ad876f0f6e11cc1a7410d8946113a085c55113c2)) (q (ReplayFast.packedGroup 6 0xf6c01b8070818f13d428a8257064e00842888673018e058426789170466052c239813b020e083c140813902d207e4087843f074904e627a814d08b1041e12b8327122e0a0c0a9845881e7075400f80f312fe09244e340f3803e196c15c86b901e500ae12e8b830056245202ec05d0e05038e230810701c50176013805d01f2046412640f982621bcc339825d0b46113443d84950aca0d6202ec703004e007c09081d5118e007c02e89c7045625fa02ec05d035a19e43e186b9003e009c09080f880bb007c013805d0181048609884f503de2a6c0b88515008e193c03a81c90cfa27d404982ad0b95043e23d878481f3007c079c4ab06ba26047568966818304c437986630ce600cc12e83e7092a0b9419e827b02fa061c1aa8963029603040498142818305f417a81b30749009e01380f31e9600f402d822101820482079c165004f007c01384f50a1603cc01e88c3026e1cc40e840f3804e007c33a806b00b603ae120806b0a1613d412c874703a2194c26483c3041a083c2ef853d0986052c0a6814f08a21d1c264864f0c8a028c2d48288814708cc1d2406b8a1607bc09886a902e1009e048802700d6023e0d681d50e1d01ae0ea805d003e016c38180458a2604c42d1825d050e05d40f8403384ba04c42b9804700573ae40ab8282804f007c12682a1004e1c0c12e82830a2604c4022817503521b2c0a98eb8804f007c15085130262075433986630cea090412e8495017201ac0518103000e14d44988561071a0dfc1a5844d099200cc45180f8803f00ac013801f01e6063c00080270b9e19a4332802b01e600f407d808f044203ac33a85dd0cee067412a83b1067e1f7c0cd40eb870a22d407540fb8a1a0af2079c0270002009c2e7808f044200f446380c1833a0d843d98efa811f00ac37a802681171a1c045402b804e0004013803d1e8a04dc2e781a700b9009e0138f5d004e3ef4015865b011e060c391408f818200ac013801f011e016c2ee82d900de19cc3a782db05aa025426c814701f60ecc079815b0de503ee3318673072e0e7411f855f043627c410a87d280df008403740f38766056c0aa8a0f08ee0d4a037c5110ce601ba047c0271092009c3a7802b01820ed435b82450442007c013807b01e619cc00f838d073a023c06c85d7043503d61f08934818300ac17c80271f7a0302079c0fd06be250a060c01f004e0304015805b0bba0b6c26c82d50cea01ec07a82d90d6e1edc146805b09d61c4c28a8327083204e42f88710818303ec2df402b804e007c015899304ba22941c68075117e0884339807b0e9e0214060866905820e1459b40c1918e023e33b82c7003900ae00f80270cea19a4015876b0e1d00ae03d802b0bba14443b68669007e145427586790f7a1e0c01f85150a221774331808f00b20a1414582d503622e740ae815f03720ecc1ed8349068211e2047c03f0a2a198c1108239083e109c0d8855907b62e0c0ad815d1032049c1e183b3028e0d241a080c104e100ae3a7803f011e07b40c087cf0262144c2f681a3012e0e5c009802b1ec5023e334807b00b60884079810f0cf21ef43c18751011e2b8a087c05b01f70884191871281e7016c11086690cb61b1438983130aba092c1c688a50511009e0138702818f143433984f5004201be267863504be1452013c19905660664013816300de097400f84f50042076443d80c701920e241d2879e80df043c09e40278e0606fc013801f031e01bc0f7811902fe0fa461e8cb7192a0ebc14e406f837e007c013818f00b6088415881bf003e009c0c7805b047208c42ed86290962188c155860f063203244b4825b00de0192013c1bf004e143c07d813f1e761ef43c180f30442065209fc1bf004e143c07d81ad03423cec3de87830a5e08b409f81e4804f1c0c013809b92da209a013c027035a026c07d8f4e81e706b445a875103c9026e04d80cb8472016204dc01f037e13d4010869b007f095c1188284806f297434881d0804f06fc02d8231047203cc27a809b004e02f40658381006e12fc01f409b80b608840df84f50a16026a02cc07300b108b637789de82830bec31240539176036200fc0530002014c2e782211e8a04dc08e801f061208b42be8140845b0bfc18480530b9e08847a28137023a007c24381b7028318bc33483850e0e05020dbc6870dca11820a0c14101d729fc1b0893280a7014c7ae801f0e0502ae7b7835480a70bfc3f980ab1e8a04dc18e8f090442047417f801f090e0c2400080530cd206da029cf4b1e8a04dc33a84fb0ed6145c332831d1e1203ac7a2812500a60cf400081850b12162c0d282f2836f069c33c83850f7a1eec1ba8eb3028214e42f0886b15e10506401893906c22a0a055c01f05fe1fcc2ed80ab02820c2438183bb076a1d3c1ce81f7096e08b406c4141803e0bfc3f9867502821b241dd83b50e9e0e740fb8fbd01b2016c18181b70b5d02ae00f82ff061202ac38183bb076a0ba4363858b000902ae055805b1f7a1c0a055c7f30bb6088405586c907760ed43a7839d03ee03640db8fbd0d9906de107877314de1d72055c675036e02ac21d43098cea007c2d74303877607dc2f742ff803e19d42d842f983061ada122c025002a0912179c673122e0d442cf814b06ed050633a81b7087605042a2420390923ef42ed805b0dba08e4025c27d0095) (ReplayFast.packedGroup 6 0x109c110828300e618dc1f6833d03621a7c1e3859f12320b4a057c00700b6004c339825d092a005c32d80af017202fc067c4c902260db427740bf8b0e070c27588b9165218e454740b984721262057c25d0ce6005c2eb88a70bc2001c02d865b05720c6c2c383db084a18ac23f40a595ce04244ff884117b5010e11087e1020e27fa011c1350cc60f9426d827b004603f200dc221003500ae28884670085005e003802b10e200f400b8b39133e22bc501401780560a3c00b4061829202bc056402b802e001c015803d00c204742e0809b8036088404d899e80c3001c0098017005600f405284f7122a14b428a83db10ee3bec12b8653007a0884074820700c10296293865b0b0e16a402282b91b460f6c18d891509d602643a888d516c618e4556409984420ccc04d897080c327fc115899c8057016c01e802b023a267c0878a028057016c2c380610a6a007c288802b0103088401940618de600f432d82b90636044c4cf8a030d7e2e0a02dc4f70b49009e43b80270355005e2e080168037196c15c831b0ea2041c5124017800e00f400b801b00a2049c09a803d0b460cf443d802d048e22fa00dc017000e004c01e801b00a32cd432d82b9063601143a8806107be263200dc03d0cc619cc12e85a3092a11342cb8587117e088412c80330d2a1a3c204809f12d20b7c00d887b11361e7c0a580ce802f001c01e8081023a005c2d480450cb60b0c1c382b90d720c6c25d85270b0e016c750806115b6041c5154017826a00f432d858700a208841238327030e0e3400b8310810312ec0098007007a196c040822104b22264293858705720c6c04c85a9084e3a846bb875108922b9204cc65b1e923acc15c831b0b0e0884339825d01320c9429a8931071a11cc0198695087e229c2f086a68067196c0dc84e30065026612e86730442198c04981b903861a3c04f801b083e198c2ac862b0caa1a8405287d88127132408940458cb6011422b89b48103001c0284061845615ac49089e480b7016c4c34051807a161c29384bb133e280c1158e0b008f2b6c59d401f8cb60ae418d838d07b6109400bc62b1179004e7de8017003e08c411c81310442144c3dc8012803f100c00b85130cc6001c2938587003e0144023400f9c1e396c6d18df91b9a0ebc0d7800e80a3176c16a85130cc602fc0d2813100a2085405c82830dbe0202023c5a9057a2a2c3038ea6803f09740bc8282802f3ef400f8007002e011c110899f0f720a52023c0070216267a00bc01f0cc60ff4003801f0126026426586530c8a00f4098851300c2011c00b82570bbe15ec3ea81a28227194c327864504ba3ae40c380f98466211200bcbb7002e06c2060c5d50996194c327864b0c8a198c1f388cd13e603dc10785df0a7a10cc3c286ab03c5026611081310f722e0a049c1310de6026413d80c10126046c12b82068183026406080e903610266098807307ce0262074c2571462177c074853c8183030407c810b007a04c45c183db00890306085803d0182026a085c4f708d61454327865304ae28c405c85df0dbe06cc049409b8a4e161c2d48e0f045628ac50c8701144902060ab834e80b726b44c68a15137614fc1d783f4808b196c1ab84571449007e0988513000e011400f899f09ee0a5423585a507b613143e4816b0cb63d2422b87691342146c28140458cb60884022858706223bec315855b07b615cc0198080808b00f412c82948067194c4858186803f04c4289803d000e196c01984eb03a20f6c00f887100b5007e00384030a4e00f42c38869003e1e9c5158a1913a612944f24033807a001c01988711406196c43882b906360d5c1158751008a02061ef8ae480b7115c1ab8045144900ce201803d0a4e161c4348779003e28ac50c8bb113c9007e1ab822b07b6383c01985a8800f016c00f8007002a009412185cf0fde0d7c407405b80b63d7404d405b800e016c4d586b680b7001c00f803d0136005401282470102060402d85110d6e13ac407810b1001026e003803d0135042e11583570dda041a07ec25d122d009e1ab89fe800f009c00080271eba001a00ec1fb0aa200744bd405d8b22223427a850b003b12340fd810a800f007417c801f000e0074120805b0d6e19dc07e835f11c608ac02e811d020d043e1158106803b1adc290801f004e16fc087801d01f9043e2798996803b13ac1158efb020e22bc1ed811d0dee070c0e886450d2a2124389801d04ba229c310847a8053056c0aa86f3069e283c12d8257144602b477e80d8800f009c7ae8007004e1adc27580290305041e32d8204805307b409889530301001e0138f5d0322007c0138f5d052e063428a802902621bcc0f6812d0a26068c17282570c423d8c3ad8113000d023e01e854680e31e0c1ba875e804f009c0388669020e067401e801f0cf21ef404789031225041e013803d00e21adc1b084f11259023e0478227118d023e484897c80e30244013405d9e9e3bec27583db1229009e0b2870300e20174013801f011e03ce2ec85110cc613d42598021013a23440e381f908da124c2608a3c811f023c03880270cb6168c465806e80e31c0c132801f00ba009c288867501e613d428a802104ae031c2d4816d050a088410780711df60f6c01b877080e300840b686750b5206b400f85110cf2389c71d87bd056a1e0c7c084270d7a))) (q (q (ReplayFast.packedGroup 6 0x1d40a78eb9099a167c301820b1525005e058803d04ba03ac141401384ba19cc1a785df029e027c141401189ea142c0e8888f001e02c401e80110a2a031c2d48257050a177c110820f071a125c1448fcd0026181c5458d791c7e0afc72e40138c9e03041d081bc802302c427a850b03a20f6c01e8045111e132427a850b03a2097401e83ed04b21262007c12100d5000e0038013001e170400881350006005c2ed83bb00f621240ad81590b0e149c05d86c70dba012c02640178e9e005c01785110052016c1ce825b025e229414840298bb2005c3a781350d92049c2e08421016a1d7412b802900ea229411f836280531b2405a82570047047401440038022003c2e0800704ca0e9c1b382ef0d861cac7c08023000600ac0308607151616a401f851502ba13740ad8d451cfe37f401c80e480571d3c093811d0ce609740ff804302ba05640a7802102cd000e2e08003005601ba019c2a50eb500ae2e082650aee097425d80470065000e3a785c1074e161c29380030976011c2d48ea080070aec13285770ce6097404284bb008e01d469c8e210006394a011c011000e008c02c8035023a170401540358b820974288811d006a010c0ae80368087097401e8043050500d601e802787b6009a011c011001e004c00380590b82047432d8023005700f404d40238baa1a1c09a85c10cc617d401184650056161c7a4808b083a1da42628501163d00a601e801b0505007e01e80508023001c0078013003e004436480350a22176401483bb00f61b1c14982d7058900a6288874f0d92005c7d4805b073a096c014405b8bb212dc02d89b30c4900a63a785df076614b40fb802880b7176425b80d902ee11b201ac02f0bb60ed418188490dba0512017c069002f00f4339825d1182168c24a828900e6091c19e802d10f5004600f800f0b82001c13283a706ce0bbc361872b1f021ffc39682e7002e016c37980cb00be16a43038a8b007e369472e8515005e00d40a48d451b9e057c0088dfc80bf032c37982bb04ca15dc339825d092a0db401785270b0e080402f8d85045e380202dc5c104ca12ec023806f0aee0974019c5270b0e388472982e104a5005e003800f0b82007c00b80330b52181c54580ce80671704288865b0bea161c15c831b00b6088421383db0065016e339825d092a1bcc02d807304f600bc0f0817c80b709741414017803e003c00385c1008e12ec00b806e803f001c00f823b051e01a200fc00f0026016c379801f12ea032c3a7827b017e00bc0d88fa90159007e00785c1000e016c2ea86f304ca0e9c1b382ef0d861cac7c0803d003e16a40b685270b0e368c04c8e0f00da350c0398009114a03dc72d8e29130a0b84408825280db00d472d401f8a2217542e0867304ba1884453858708f607dc03a83b30256007c040405b801e004c02c82bb0b82001c13283a706ce0bbc36183fb0e3e12ec023805b0b52367c0868e55006a34ec00486371c4635c417080e080b71d3c2e08265074e0d9c17786c30ce609742c380850a4e367406d80750aea34e202cc00f0b8212ec0038047002e16a42c385271d41005e13283a706ce1cac7c0857704ba17d42c385271c420bb415a805f1cca38dc10082ae801f005c0368871001e016c03c8061000e0162043c135078609ec12b811480db005c007805b00f201840938135000e03f427b8671004214541b6827b04ae1392030c42100c213240364079800e016c034406f8c0e12ec2d48a8b008e3a92034c5c102050186093813507860db413d82a680b7003c12e806100b6168c40c806e80b7016c003800f00c2005c32d830b1e923acc12e80871672008403485e51675018600b800f026a049c19e808304ba19cc00980610b46165c01f809310f618042cd881905120f1c31b80f1037501860098007002e003c0308078810719cc3318689064a08242c2407980b6001c32d82b906362ce45cc8ac680c3196c0308083064a01e2041c05b007a175c12e83050e4e19cc4538687024e04d408e86630126280c0458739062a0cd411082d50b8e1224241828480d3161c0a88883069d018633184df0579003e00380a510e2003c00b80b900b3196c2c38b3516723d24759873e801f04243798017014a02e4438801304ca001c02c83e704f6020c2938587017e00bc0d88095029202b40308fa904b601a40e08009001d0256379802f0362018412d827f00d1020e2ed808305521c2c1be81cb012a0f240da4109802e029405c8871000e040e59a86d1158d02e62ed867304ba168c24a828513260db403a86f30d49029600b8007014a1bcc04380b901fa13dc48a852d0a2a0f9c074c23104ae13bc07440fd8c0e16a45458ce50d8d033e293826e8173005c05286f3010e01641f380b904f613dc28a80bf84620a9a02cc6f30a222e0c32984cb06da016415383688173001c00b80a50de6021c2d4803d07b6149c2c38da3015f196c77d845706662892043c5110cc619cc12e849506da2a6402c8093067a00bc04582e302fa021c08140a5814a00f400385c1097616a42938587166a3a846d1855b15b60c441998a2a814b005c009803d0cb619cc12e805b092a0ae418d80af017e02e406780070b0e070c0dc8695014902e612e80b8814b196c1618387057213ac052833f11b62acc31c8b68817f004c339825d092a005c33183db04ea) (ReplayFast.packedGroup 6 0x7dc0aa80d9033e1d7449d8aeb07c200ec3b2831b12b22d8428f89fe802700fc0148013005a19c479684eb00163c9c330802f138e00ac34483250046221c4d1872513ee1f2c4eb402383b61efc4ff86c1071a008a015c9fd137a0e3c3df802b13fe275c34389a3110e076c011402f87c219c479684eb1e4e0d6c544855b0cda00bc541403f8052004c2e080428053004c338802d1e5a13ac0058f270b82198400183b507761d3c1ce81f702aa03640cf875d005200fc3df89fe807f0f841dd81d7076a0e3403887790a8612740c285e107c201c43ee87a10f7e2cca014c9e715e208a43f040138b8219c479684eb0052000c00988f6805b1704001801b008a00fc025802d151a0d6c500402d89da00b2025c03f0087279c1ad8a74807f0074014c0031259006e2e0867100063d0c275801b007e010c02580291e85012e32d89eb147608a43f08efb06222c0c0fa863101a2141457b83c11155010e3a4892e807f3d0c27587491e8613ac579865b002d00b61f0891b094e1d2c135841a80471c94165866d13f9005e5cf88d68017002c3388f2d063a19c404780a68017002c01185c100323c9c3388f2d09d6000c016803f002e0d6c32d8042802f012c1f08017138d012e1918a7c805b196c016892c8033000c3388f2d0032011649d803f950a0d6c4fc401989d6006432d803f06b6010e18283110ec618c40f389e6807f2a344bf83010cb61cca00cc01910d21e9c77d80f50d660f8448940238ce217040088f2c8033196c01688e080173ef4005401189d6000c008400b8006002c00c8f430ce23d64275802280770f8421c86091161008e01180398e922baa016c3e10909008e32d83110c560edc1c6856d0e922ba200ccf43000219c47ac84eb0023004411382290e922592008c0450e920132005c0031e86000412086711eb219840f481f702aa057c0058f27033e008c01d83b5073a004406c803704c6006401683ef1296114c25b8177049d008e00186711e86002c793815f03d200041208f59074e001c1b382ef0d8600e401185d9076a0e341ce84b70c4a1784133893e807319c47ac8f43000205543308f27033e07dc0f480390022012a01cc7bf1259004639e83210ba603ba005cf4302be056c0fb81e903ae000c00082410ce23d642758a45074e001c2d683b5072e0e7406c8011007600fc293800b008500460eb824106ce0bbc361803900460a7c008402387d229443d98d4f01ba33fa005c00b0ec2008c458811f0a09004601c80451df603d4011890710de239c0088950809b08ac470404b93fe08ac47640458e9223d2021ce0504f2340201fcd7f04f233a201dc2270452259a01cc65b00762f942834037806e1e1c0918cfa806f09cc13482771a0900d62ea80c5086612b4236402f898e0adc5c083310eca0c6c1fb402b8cb612f2001c02b0006001c058884c8057000c015883d003a20b2015c5c10006001c426402989d61d2200fc0ed1035004611581008007001c00880b1007a280c00380030022007c1f080278cb63bec182833307fe1d8c397401f81622bd200dc325072e1c6421e4011800e000c0088871003d00460038003003e3d0c27587490021004e1f080128023000c00880070036007c1dd81d7076a0e347a184eb0cb62bcc7a480231d662f7458040238cb6235a00fc76b0e922bd200ec3e10039006e0018007007a21843b58af507c2007a008c01107c2006a008c0030022006c438803d000e1dac00fc0131405006e001801110e2001c57a401180360044001802307c22bac32d8aef094e007a011c01107c2000c57940218cda17ac15c87ab0fb5007e2f587f8803721840088003000e0f8457a401180360044430801d020a2c8a00ec65b060a1d8c15c831b084a18c40f340118006007400f802114f22c0429787810f063acc3d385eb0021008625387a915dd007e0828b0c803b218400dc003000e2bd4001865b05720c6c3b58740802f13b4009c65b07e60ccc24240118c2e2f72007cefb06460892001c0030a1613d400e800309ea003c08c80110a2a027400c825701e608c4074828302b2223a008c003001e02c400384f50a16004c2ed80170022096c12e801f02e6008428c827f0c46178432d87cd08fd0046008803f051201cc00d8064802f12c433f86248023005c00d888f0996004200bc5a301620a0c118823900460192009c0070006003c009825d002d00860a581ea803f14c448280d88027004c00b401b89ea142c0ac814f0aa2155c1a781d303e5004e27a850b0ce605ba007c003000e003c00980cb09ea008413d8515017e095c11880b10a16076454585a901d2223c043821f1671004e0038003001e004c05884f50a16196c2d4801b026a007c1e181b10e8e0f6c1e682c31e7a115c43b83710f4e2b945bc81dd16ed007e016823104ea12d4043401b89ea142c01e888f03a213241ed865707da02bc6cb80731b42103c677401389ea142c331867304ba133c24a850f002204d404180930e8e13341ed808d0b3e0bcc3268efb04420b4c17b8250802313d4285888f03a213241b6849907d9003e00180070026003c06380b109ea145412b8011023a00f42d4801b0509004e00380030026005e058801e80270044058811d007a13d40098043029e3ae40138746802713d412e8011026a049c19e86730a16198c3438013002e)) (q (ReplayFast.packedGroup 6 0xeec0e2801110e212dc0c285e105d61b2418582d705d1004600788710035003e001800f1eba02c4009400f8006003c008801383fa2cc2008c003001e21845978003150e27ec0098b2a801f004400f80030dce2cc40078b208023000c3388f591e862184008400b800600640fe80030032002c02e821c8033002c058801a8017002c00c402188aa0d841af89cc80170b44005401f80062cba005c00b0037000c598401980062c82007c4f31e761f141c383390eaa08da005c0030016003c00ac9fb150e0d6c49e40138cbe0082007c0030016170459088710006218459780031332001c2538a8703be2caa005c6710006002c7938f59000e218449e8b21165e1e5c4cc400b8016003c4388240801f002c12086711eb22914001827d000e0eec7a184eb0006075c0aa834f071a003a005c3bb0ce23d6400988711e861984001815f076a0e7449e8015001600da00ac29900ed004e0018f430ce23d64008c00709d60ed41dd838d03ae003e7a48eb3001e235c597400f96ba2f745ac400d80fa0b2a005c263019a085a003c65d0cbe27b2001c0070006002c006800f004a00542e78221048600442be87e110c9003e005800d0032003c00380131e8a04dc00f85ce80273d1409b85cf0cca03ec11087e116260ec43a4400f801e19cc00c800d063a002c0018007000200ac3028a3f00263d1404783bf122e0d44109820f029a052c0a8801b0cde0e940548556803719cc1194013947e18141108f4b000219cc18e866500ce1bd47a2808f077e245c0a780b3079e10ac48b815102960534109867306a2028c1078211006205ec09d8554801f003400c8003002600ac11080271e8a04dc00d800f0bb608d418e850d09020444259829302820d4401182fd0dc5006e0058007001a000c00c802b004e00b47a281370c0e2a2c2d58221005e00cc0048d4504f2006a019c607151638ac136801a805b3d1409b82210cca03ec007402780560884009800d1e96006418e800b0cca000c0038605006604cc09b807f0426009c01680350186100401c800f0966039c2ec8430806b00d4307849b091e154c01cc50d001d00d6016800f0dc628f2013cb8b147e18141108687004e174c51e836b0536015a013c5ab00ce00e428685d5006a1e1426184ff0622009c2ad8a6080733bec188855b1719008e18e884f004500be4af8911126d00b62d5806700350066006802f0b9e0884016800b000e004424381b7003100be001802b0c0a08840058013000e00347a5802d0cb61f84008802f0e2e0efc08e820f04221a040b58196805f19cc005800701c62ce2016c00d1e96002c006831d0cca000c003802f1e8a173c11e8235002219cc0928487026e0cf401686890112130c22082f107a60b3c16682a30e1a145c12786eb0e6900b609485870cb6290c7a4876911722bd458f849f0059004600685cf0442002c00380108037181c00d402f80160034009831d0cca000c00380670056181451f802f0ce600e409b808f122e053c0598eef079d00e6009800b000600ac0178605001a0c7438b80390076012401f8917039e0e9406b82fd0b62166201fc261068e205a01dc673147e1814020833d01f2245a01cc00d063a1c5c009800b000e000c033802b005e19cc38d83510c3e0104111804f0b62357c6c68e2f1c8a37541b78193113900ce7a2800c805f00ac1108013000e002c32d82b906221ae42ad8aad16c62de435989b48057173c00640279c8a38bc1b78dd50e8a187c06980d510c602dc306801b95163972009c00100190046188855b166900360058007109a002c0038a0300363d74003800b1406006c005800714063ef4008800b0006001c00983bb03ee1d3c029807b001a251411480198fc22ce2009c0190f1a09043f085870a4e383c2d7867301c6299446c8b550cb6037c1884011800e00440058a028023006c00981ed087a0044009802b000e000c00581ed004e08a477d8107023a1d6407640278cb624dc48782dd004e0e541f1892b032a0c5c3ac402b83da060437c898f012e00bc0d88033005500be098800b0006001c4a085b104ea011c25d87a51b3e0ccc706402b9d6e202a009c0130037002c00186e88027002c00180070036196c43483110fba18ac31888b90032161c0098587005a00ac399402d94a60f045a1402b8d4222f4309838d11d23cc200dc00b0006001c11489448023002c003800304820044515890112e20c0411385b11c0d00661cb81170ce612a2008c0070016000c12080108027299c46d83c116ad00463c685b10a4e161c707400d8bb61b5423085ae801719c4796800d001600043388f4502a21bec0e6400d8016032405e8015004a000c122802b00223c9c006801a802319c479680030026002c12280a10b8202c400880188057002c00187ee8027000c0058245019202f400a8025001a1fbc0098f270037098c01b40138162006a005c0b10ce2000c0098f450b9e00740058f2d012213ac01c401d8ce23c9c79681510045002e3388f2d0016004c2e784871e8a0474338800302a2057401184eb000202447a58003138200ac00e82c90176108c2628af3085a018c45b401d803a196c282863910da0c1c30d402b90a62a342748a748053008c0a885ad0311008e18e80ab0399004e00185c1005a004c02286711e5a13ac7938661076a0eec3a78fbd073a) (q (ReplayFast.packedGroup 4 0x3c0058673063a00f43328005122e054476f8188800b002c003800f024a04cc0088487067a0004339818b0b9e000c0588f4b026e04743398665000a1a2453d857f088a1b9426282cf059a3cb4275895d0a2e093c24e8aed085a0dd43bc86e70a762c82002c5cf0ce63cb42c7858b0012098400180b1026e3d2c339866502a2056c38d83a513d200142228055150d00460018007007a003c008893d00160c742d8808f0026245a008c007001e002c339831d002a004448b4015811e001a009c14f0f2100460a88f2c8017001c01e800b00020036001893d001a2cc2007cf45000d00361b08a868017001c005803d1e8a00742e7400b800e19c401e8f450052173a000c001000f000c00380b1001e002c010821880173d74003c00f000600547de800f00060054001800b076a0e3400780070dce00440c18b30800f000c00383b5071a0eec0eb8f271e8613ac59086e70019002e003800b076a0e7c001839d0776075c03d800f0b8203fc0fb86e7002616e45af401381b216bc2ff8185093a3cc2008c3391661001e00780030b2a006c001800f002a19c47a18f5909d6000c5908007002218f41eb88b31e8e2fb44c04011802e2c1a007c00f10e2000c0098f5d0006003c43880130022003c0058019040601ea00cc00f00160ed41ce838d00f6) (ReplayFast.packedGroup 1 0x8003107d0006003803d0002002c0028f27001900160038001000a00f40064005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32808 : (runProg 6 (evenMask 217) (s32808,get4 s32808 0) p32808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h46 h52 h54 h63 h64 h76 h88 h91 h94 h100 h107 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32808 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4220 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5387 u43 43) u107 107),Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),Z6224,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2858,Z7498,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4933,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1012,Z5615,Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z6492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7818,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z5086,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,Z5769,Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),Z6803,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3488⟩,⟨⟨Z631,(R Z5239 u109 109),Z631,Z631⟩,⟨Z1490,Z5898,Z1490,Z1490⟩,⟨(R Z2634 u52 52),Z7087,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4433 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5406 u114 114),Z864,Z864⟩,⟨Z1876,Z6292,Z1876,Z1876⟩,⟨(R Z2925 u128 128),Z7624,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z295,(R Z4983 u109 109),Z295,Z295⟩,⟨Z1050,Z5636,Z1050,Z1050⟩,⟨(R u36 Z2041 36),Z6584,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7846 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z5138,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R (R (R Z5796 u43 43) u107 107) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2415 63),Z6852,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3548⟩,⟨⟨Z689,(R Z5287 u109 109),Z689,Z689⟩,⟨(R u91 Z1590 91),(R Z5988 u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2697,(R Z7168 u52 52),Z2697,Z2697⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4603 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z912 u114 114),(R (R (R Z5553 u43 43) u107 107) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1923 u109 109),Z6348,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2954 121),(R Z7700 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5034 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R (R (R Z5719 u43 43) u107 107) u114 114),Z1082,Z1082⟩,⟨(R Z2081 u100 100),Z6640,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3353⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5161 u43 43) u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1378 91),(R Z5820 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2479 u64 64),Z6880,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3616⟩,⟨⟨(R u71 Z733 71),Z5336,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7274,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4709,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z961 91),Z5579,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7772,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5063,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5743,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6708,Z2183,Z2183⟩,Z3422⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5190,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1412 28),Z5843,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2544 121),Z7009,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩,⟨⟨Z782,Z5369,Z782,Z782⟩,⟨(R u36 Z1726 36),Z6148,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,(R Z7437 u88 88),Z2825,Z2825⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R Z5392 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1822 36),Z6240,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2873 u127 127),Z7543,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z247,(R Z4944 u109 109),Z247,Z247⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5620 u43 43) u107 107),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u71 Z2007 71),(R Z6512 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7826,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5110,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1202,(R Z5777 u114 114),Z1202,Z1202⟩,⟨(R Z2321 u61 61),Z6814,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R Z650 u109 109),(R (R Z5259 u43 43) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1498 u94 94),Z5918,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2645,(R Z7119 u88 88),Z2645,Z2645⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,Z5413,Z879,Z879⟩,⟨Z1893,(R Z6308 u88 88),Z1893,Z1893⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7630 u52 52),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5004 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,Z5643,Z1058,Z1058⟩,⟨Z2050,Z6600,Z2050,Z2050⟩,Z3318⟩,⟨⟨Z473,Z5144,Z473,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5800 u43 43) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6860,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3570⟩,⟨⟨(R Z704 u94 94),Z5293,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1611 28),Z6010,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7198,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4610 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z916 u114 114),(R Z5561 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨(R u121 Z2958 121),(R Z7707 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5042 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5725 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6656,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5167 u109 109),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1385 91),(R (R Z5825 u109 109) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2491,Z6913,Z2491,Z2491⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R Z5344 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6076,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2766,(R Z7288 u52 52),Z2766,Z2766⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),Z5598,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7798,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5067 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5753 u43 43) u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6734,Z2188,Z2188⟩,Z3428⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5200 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5850,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2551 121),Z7021,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨(R u76 Z790 76),(R Z5374 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6172,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2829,Z7463,Z2829,Z2829⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4294,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5397 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),Z6260,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2878,(R Z7583 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z270,Z4948,Z270,Z270⟩,⟨Z1027,(R Z5625 u109 109),Z1027,Z1027⟩,⟨(R u71 Z2016 71),(R Z6520 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),(R Z7830 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5116,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1207,Z5783,Z1207,Z1207⟩,⟨(R u126 Z2391 126),(R Z6831 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R u63 Z1563 63),Z5956,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2652,Z7149,Z2652,Z2652⟩,Z3787⟩⟩,⟨⟨⟨Z35,Z4573,Z35,Z35⟩,⟨Z891,Z5514,Z891,Z891⟩,⟨Z1898,Z6328,Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z7663,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5022 u43 43) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1071,Z5648,Z1071,Z1071⟩,⟨Z2064,Z6614,Z2064,Z2064⟩,Z3322⟩,⟨⟨(R u76 Z479 76),(R Z5151 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1290 28),(R (R (R Z5805 u43 43) u107 107) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6866,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3585⟩,⟨⟨(R u7 Z713 7),Z5303,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6024 u52 52),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7243 u88 88),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4633 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u27 27),Z5568,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,Z6384,Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z7717 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z5047,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5729 u109 109),Z1121,Z1121⟩,⟨Z2145,(R Z6668 u52 52),Z2145,Z2145⟩,Z3384⟩,⟨⟨(R u76 Z576 76),Z5174,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5830 u109 109),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R Z2503 u128 128),Z6974,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),Z5348,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2771,Z7339,Z2771,Z2771⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4915 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z978 28),Z5603,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1976,Z6460,Z1976,Z1976⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7808,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5071,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5757 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2256 36),Z6752,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3445⟩,⟨⟨Z615,Z5206,Z615,Z615⟩,⟨Z1464,(R Z5858 u114 114),Z1464,Z1464⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z7029 u52 52),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,Z3739⟩,⟨⟨Z798,Z5378,Z798,Z798⟩,⟨(R Z1763 u114 114),Z6188,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2836 63),Z7470,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4390 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5401,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6276,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7605,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z291,(R Z4973 u114 114),Z291,Z291⟩,⟨Z1044,(R Z5629 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z6532 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3228 63),(R Z7838 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5121 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5791 u43 43) u107 107) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R (R Z6837 u52 52) u88 88),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5279 u43 43) u107 107) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1581,Z5972,Z1581,Z1581⟩,⟨Z2662,Z7157,Z2662,Z2662⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4594 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,(R Z5534 u109 109),Z902,Z902⟩,⟨(R Z1919 u109 109),Z6338,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2949 121),Z7682,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5027 u43 43) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z5713,Z1075,Z1075⟩,⟨Z2076,(R Z6624 u52 52),Z2076,Z2076⟩,Z3335⟩,⟨⟨Z484,(R (R (R Z5157 u43 43) u107 107) u109 109),Z484,Z484⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5812 u43 43) u107 107),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2472,Z6875,Z2472,Z2472⟩,Z3595⟩,⟨⟨(R u7 Z720 7),Z5308,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6040,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2738,Z7265,Z2738,Z2738⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4658,Z87,Z87⟩,⟨Z947,(R Z5574 u114 114),Z947,Z947⟩,⟨Z1957,(R Z6408 u88 88),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7728 u52 52) u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z5052,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),Z5734,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u46 46),Z6688,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3390⟩,⟨⟨(R u76 Z583 76),Z5183,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1393 91),(R Z5838 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2507,(R Z6985 u88 88),Z2507,Z2507⟩,Z3675⟩,⟨⟨Z762,(R Z5365 u109 109),Z762,Z762⟩,⟨Z1706,Z6108,Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z7382,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4928 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),Z5610,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z6476,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7813 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5080 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R Z5762 u109 109) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2287 76),Z6788,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3469⟩,⟨⟨Z623,Z5230,Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),Z5866,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2626,(R Z7036 u52 52),Z2626,Z2626⟩,Z3759⟩,⟨⟨(R u76 Z802 76),(R (R Z5383 u43 43) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1803,Z6212,Z1803,Z1803⟩,⟨Z2852,(R Z7486 u52 52),Z2852,Z2852⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4224 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5388 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z6228 u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,(R Z7499 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4935,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R (R Z5617 u43 43) u107 107) u109 109),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u7 Z1995 7),(R Z6500 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u92 92),Z7823,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z392 1),Z5102,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,Z5770,Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6804 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z646,Z5240,Z646,Z646⟩,⟨(R Z1495 u94 94),Z5902,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2635 u52 52),Z7088,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4434 u43 43) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z5408,Z873,Z873⟩,⟨Z1879,Z6296,Z1879,Z1879⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7625 u52 52),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨Z296,(R Z4985 u114 114),Z296,Z296⟩,⟨Z1051,(R Z5639 u114 114),Z1051,Z1051⟩,⟨(R u36 Z2042 36),Z6586,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7847,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5139 u43 43) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5797 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2417 63),Z6856,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3550⟩,⟨⟨(R Z701 u94 94),(R Z5288 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1591 91),Z5996,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2699,(R Z7170 u52 52),Z2699,Z2699⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4605 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u114 114),(R (R Z5557 u43 43) u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7701 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5036 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5721 u43 43) u107 107),Z1088,Z1088⟩,⟨(R Z2082 u100 100),Z6644,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3355⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5162 u43 43) u107 107),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u91 Z1379 91),(R Z5821 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6881 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),Z5341,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R Z6060 u88 88),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2746,Z7277,Z2746,Z2746⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4714,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,Z5581,Z966,Z966⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7778,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5064 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5744,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z6709 u52 52),Z2185,Z2185⟩,Z3424⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5194,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5845,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u121 Z2547 121),Z7012,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R Z783 u12 12),Z5370,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z6152,Z1729,Z1729⟩,⟨Z2826,(R Z7440 u88 88),Z2826,Z2826⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),(R Z5393 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1823 36),Z6244,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2875 u127 127),Z7558,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z267,Z4945,Z267,Z267⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5621 u43 43) u107 107),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u71 Z2010 71),(R Z6514 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7827,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5111,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,Z5779,Z1203,Z1203⟩,⟨(R u126 Z2386 126),Z6815,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R Z651 u109 109),Z5264,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1499,Z5926,Z1499,Z1499⟩,⟨Z2646,(R Z7121 u88 88),Z2646,Z2646⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4554 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5415,Z882,Z882⟩,⟨Z1894,Z6316,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7632 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z303 7),Z5014,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1064,Z5644,Z1064,Z1064⟩,⟨Z2054,Z6604,Z2054,Z2054⟩,Z3319⟩,⟨⟨Z476,Z5146,Z476,Z476⟩,⟨(R u121 Z1279 121),(R (R (R Z5802 u43 43) u107 107) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6861 u52 52),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3581⟩,⟨⟨Z705,Z5294,Z705,Z705⟩,⟨(R u28 Z1612 28),Z6012,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2714 u114 114),Z7201,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4614 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z5562 u109 109),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z6372,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z7708 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5043 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5726 u109 109) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6660,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5168 u109 109),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1386 91),(R (R Z5826 u109 109) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2495,Z6916,Z2495,Z2495⟩,Z3653⟩,⟨⟨(R u71 Z745 71),Z5345,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6080,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2767,Z7289,Z2767,Z2767⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4905,Z141,Z141⟩,⟨Z973,(R (R Z5599 u43 43) u107 107),Z973,Z973⟩,⟨Z1973,(R Z6444 u52 52),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z7799,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z5068,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5754 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,Z3430⟩,⟨⟨Z599,Z5201,Z599,Z599⟩,⟨Z1447,(R Z5853 u114 114),Z1447,Z1447⟩,⟨Z2570,Z7024,Z2570,Z2570⟩,Z3735⟩,⟨⟨(R u76 Z791 76),Z5375,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1760 u100 100),Z6176,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2830 63),Z7464,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4369,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5398,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z6264,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2888,(R Z7584 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z288,Z4966,Z288,Z288⟩,⟨Z1032,(R (R Z5626 u109 109) u114 114),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z6524 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),Z7831,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5117,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1208,Z5784,Z1208,Z1208⟩,⟨(R u126 Z2393 126),(R Z6832 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨Z657,Z5275,Z657,Z657⟩,⟨(R u63 Z1569 63),Z5960,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2658,Z7153,Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z892,Z5517,Z892,Z892⟩,⟨Z1900,Z6330,Z1900,Z1900⟩,⟨(R u57 Z2946 57),Z7669,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z5023 u43 43) u107 107) u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1072,Z5650,Z1072,Z1072⟩,⟨Z2070,Z6616,Z2070,Z2070⟩,Z3324⟩,⟨⟨(R u76 Z480 76),Z5153,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1302 28),(R (R Z5807 u43 43) u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2454,(R Z6867 u52 52),Z2454,Z2454⟩,Z3586⟩,⟨⟨(R u7 Z714 7),Z5304,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6028,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2719,(R Z7244 u88 88),Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4634 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u27 27),Z5570,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1952,Z6392,Z1952,Z1952⟩,⟨(R u121 Z2963 121),(R Z7724 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z5048,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5730 u109 109),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2157 u46 46),Z6672,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3385⟩,⟨⟨(R u76 Z577 76),Z5176,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5832 u109 109),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R Z2504 u128 128),Z6977,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3665⟩,⟨⟨(R u71 Z751 71),Z5350,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z6096 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2800 126),Z7340,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4917,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z981 28),Z5606,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7809,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z5077,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5758 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2259 36),Z6767,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3446⟩,⟨⟨Z618,Z5222,Z618,Z618⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5860 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2585 u54 54),(R Z7032 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3754⟩,⟨⟨Z799,Z5379,Z799,Z799⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6192 u88 88),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),Z7473,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4160 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5403 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6280,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7608,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z292,Z4975,Z292,Z292⟩,⟨Z1046,(R Z5632 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6572,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3229 63),(R Z7840 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z436,Z5123,Z436,Z436⟩,⟨(R u57 Z1254 57),(R (R (R Z5792 u43 43) u107 107) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2404 63),(R Z6838 u88 88),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3545⟩,⟨⟨Z679,(R (R Z5280 u43 43) u107 107),Z679,Z679⟩,⟨Z1582,Z5976,Z1582,Z1582⟩,⟨Z2663,Z7160,Z2663,Z2663⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4595 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,Z5544,Z904,Z904⟩,⟨Z1920,Z6340,Z1920,Z1920⟩,⟨(R u121 Z2950 121),(R Z7683 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5030 u109 109) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5715,Z1076,Z1076⟩,⟨(R Z2077 u100 100),Z6628,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3341⟩,⟨⟨Z485,(R (R Z5158 u43 43) u107 107),Z485,Z485⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5814 u43 43) u107 107),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6876 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R u7 Z722 7),Z5310,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z6044,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7267,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4674 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z948 91),(R Z5575 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1959,Z6416,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7730 u52 52) u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,Z5054,Z334,Z334⟩,⟨(R (R Z1128 u88 88) u94 94),Z5736,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2171,Z6690,Z2171,Z2171⟩,Z3412⟩,⟨⟨(R u76 Z585 76),Z5184,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1405 28),(R Z5839 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2509 57),(R Z6987 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨Z774,Z5366,Z774,Z774⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z7385,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z999,(R Z5611 u114 114),Z999,Z999⟩,⟨(R u7 Z1987 7),Z6480,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3105,Z7814,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z369 71),Z5081,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5764 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6793,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3470⟩,⟨⟨Z624,Z5231,Z624,Z624⟩,⟨Z1484,Z5869,Z1484,Z1484⟩,⟨Z2630,Z7046,Z2630,Z2630⟩,Z3760⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6214,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2854,Z7487,Z2854,Z2854⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4236,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R Z5390 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z6232,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2864,(R Z7519 u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4941,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5618 u43 43) u107 107),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u7 Z1996 7),(R Z6504 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7824,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5107 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5774 u114 114),Z1198,Z1198⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6807 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R Z647 u109 109),Z5243,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1496 u94 94),Z5906,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2643,Z7104,Z2643,Z2643⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4435 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,Z5410,Z875,Z875⟩,⟨Z1885,Z6300,Z1885,Z1885⟩,⟨(R (R Z2928 u88 88) u128 128),Z7627,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨Z297,Z4986,Z297,Z297⟩,⟨Z1054,(R Z5640 u114 114),Z1054,Z1054⟩,⟨Z2044,Z6592,Z2044,Z2044⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7848 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5140 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5798 u43 43) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2423 u43 43),Z6858,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3563⟩,⟨⟨(R Z702 u94 94),(R Z5290 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1603 u127 127),Z6004,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2701,(R Z7172 u52 52),Z2701,Z2701⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4606 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z914 u114 114),(R Z5559 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1928,Z6356,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z7703 u52 52) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5037,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5722 u43 43) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z6648 u52 52),Z2083,Z2083⟩,Z3357⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R (R Z5163 u43 43) u107 107),(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u91 Z1381 91),(R (R Z5823 u109 109) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2485,(R Z6883 u52 52),Z2485,Z2485⟩,Z3620⟩,⟨⟨(R u71 Z739 71),Z5342,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),Z6068,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2758,Z7283,Z2758,Z2758⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z5582,Z970,Z970⟩,⟨Z1968,Z6432,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7788,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5065 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6712 u52 52),Z2186,Z2186⟩,Z3425⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5198,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z5847,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R u121 Z2548 121),Z7017,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u76 Z785 76),Z5371,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1743,Z6154,Z1743,Z1743⟩,⟨(R u63 Z2827 63),Z7457,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4278 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5394 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z6248,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2876 u127 127),(R Z7559 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z268,(R Z4946 u114 114),Z268,Z268⟩,⟨Z1023,(R (R Z5622 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z6516 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),(R Z7828 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5112,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5780,Z1205,Z1205⟩,⟨(R u126 Z2388 126),(R Z6816 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨Z1553,Z5942,Z1553,Z1553⟩,⟨Z2647,(R (R Z7126 u52 52) u88 88),Z2647,Z2647⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4556 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R (R Z5512 u43 43) u107 107),Z884,Z884⟩,⟨Z1895,Z6320,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7636 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5015 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,Z5645,Z1067,Z1067⟩,⟨Z2058,Z6608,Z2058,Z2058⟩,Z3320⟩,⟨⟨(R u76 Z477 76),(R (R Z5148 u43 43) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5803 u43 43) u107 107) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6864,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3582⟩,⟨⟨(R u7 Z707 7),Z5296,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6016,Z1614,Z1614⟩,⟨(R (R Z2715 u100 100) u114 114),Z7234,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4616 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u27 27),(R Z5563 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6376,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z7713 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5044 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5727 u109 109),Z1108,Z1108⟩,⟨(R (R Z2131 u107 107) u109 109),Z6661,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3378⟩,⟨⟨(R u76 Z573 76),(R Z5169 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1387 91),(R Z5828 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2498,Z6943,Z2498,Z2498⟩,Z3656⟩,⟨⟨(R u71 Z746 71),(R Z5346 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6084,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2769,(R Z7290 u52 52),Z2769,Z2769⟩,Z3874⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4911,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u28 Z975 28),(R Z5600 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1974,Z6448,Z1974,Z1974⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7801 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z5069,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2253 36),Z6741,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3441⟩,⟨⟨Z602,Z5203,Z602,Z602⟩,⟨Z1459,(R Z5855 u114 114),Z1459,Z1459⟩,⟨(R (R Z2581 u52 52) u54 54),Z7027,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3737⟩,⟨⟨(R u76 Z796 76),(R Z5376 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6180,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2833 63),Z7465,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4154 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4377,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5399,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),Z6268,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7585 u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,Z4968,Z289,Z289⟩,⟨Z1034,(R Z5627 u109 109),Z1034,Z1034⟩,⟨(R u71 Z2019 71),(R (R Z6526 u52 52) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3207 126),Z7834,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5118 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R (R Z5789 u43 43) u107 107) u109 109),Z1235,Z1235⟩,⟨(R u126 Z2394 126),(R Z6834 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩,⟨⟨Z663,(R (R (R Z5277 u43 43) u107 107) u109 109),Z663,Z663⟩,⟨(R Z1574 u27 27),Z5964,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2660,Z7154,Z2660,Z2660⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z5518,Z895,Z895⟩,⟨Z1903,Z6332,Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z7672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5025 u43 43) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,Z5710,Z1073,Z1073⟩,⟨Z2071,Z6620,Z2071,Z2071⟩,Z3326⟩,⟨⟨(R u76 Z481 76),Z5154,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1313 u30 30),(R (R Z5809 u43 43) u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2459,Z6870,Z2459,Z2459⟩,Z3589⟩,⟨⟨(R u7 Z716 7),Z5305,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6032,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2731,(R Z7247 u88 88),Z2731,Z2731⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4636 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z943 u27 27),(R Z5572 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z6400,Z1954,Z1954⟩,⟨(R u121 Z2964 121),(R (R Z7725 u52 52) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),Z5049,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5732 u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2159 u46 46),Z6680,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3386⟩,⟨⟨(R u76 Z579 76),(R Z5179 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5833 u109 109),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R Z2505 u128 128),Z6979,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3666⟩,⟨⟨Z754,Z5363,Z754,Z754⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2806 126),(R (R Z7351 u52 52) u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4921,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z982,(R (R Z5608 u43 43) u107 107),Z982,Z982⟩,⟨(R u7 Z1981 7),Z6468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z7810 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z5078,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5759 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2281 76),Z6785,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3452⟩,⟨⟨Z620,(R Z5227 u109 109),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),Z5863,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7033,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3756⟩,⟨⟨Z800,Z5380,Z800,Z800⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,⟨(R u63 Z2840 63),Z7479,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4405,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5404 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨Z2910,Z7614,Z2910,Z2910⟩⟩,⟨⟨Z293,Z4977,Z293,Z293⟩,⟨Z1047,Z5633,Z1047,Z1047⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨(R u63 Z3230 63),(R Z7844 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,Z5124,Z440,Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5793 u43 43) u107 107) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u63 Z2409 63),Z6848,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3546⟩,⟨⟨Z680,(R (R Z5281 u43 43) u107 107),Z680,Z680⟩,⟨(R u91 Z1584 91),Z5980,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2664,Z7164,Z2664,Z2664⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4596 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z5545 u114 114),Z907,Z907⟩,⟨(R Z1921 u109 109),(R Z6342 u52 52),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2951 121),(R Z7685 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5031 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R (R (R Z5717 u43 43) u107 107) u109 109),Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z6632,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3351⟩,⟨⟨Z491,(R (R (R Z5159 u43 43) u107 107) u114 114),Z491,Z491⟩,⟨(R Z1339 u94 94),(R (R Z5817 u109 109) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6878,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u7 Z723 7),(R (R Z5331 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),Z7268,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z952 91),Z5577,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1961,Z6420,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7732 u52 52) u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z5057,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5738 u114 114),Z1129,Z1129⟩,⟨Z2177,Z6700,Z2177,Z2177⟩,Z3413⟩,⟨⟨(R u76 Z587 76),Z5187,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1407 28),(R Z5840 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2512 57),(R Z6988 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R Z779 u12 12),(R Z5367 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1723 36),(R Z6128 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2818 126),Z7389,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1000,Z5612,Z1000,Z1000⟩,⟨(R u7 Z1990 7),Z6484,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u128 128),(R Z7815 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z386 u88 88),(R Z5082 u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1175 71),(R Z5765 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z6795 u88 88),Z2310,Z2310⟩,Z3471⟩,⟨⟨Z625,Z5237,Z625,Z625⟩,⟨Z1485,Z5878,Z1485,Z1485⟩,⟨Z2631,Z7052,Z2631,Z2631⟩,Z3762⟩,⟨⟨Z804,(R (R Z5385 u43 43) u107 107),Z804,Z804⟩,⟨(R Z1814 u100 100),Z6216,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,(R Z7488 u52 52),Z2855,Z2855⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4240,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R Z5391 u109 109) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),Z6236,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2872 u127 127),(R (R Z7520 u52 52) u88 88),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4943 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1020 u92 92),(R (R (R Z5619 u43 43) u107 107) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1997 7),(R Z6508 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7825 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z5108,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1200,(R Z5776 u114 114),Z1200,Z1200⟩,⟨(R (R Z2320 u46 46) u61 61),Z6813,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R Z649 u109 109),Z5245,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1497 u94 94),(R Z5910 u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2644,Z7115,Z2644,Z2644⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4436 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,Z5412,Z877,Z877⟩,⟨Z1888,Z6304,Z1888,Z1888⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7628 u52 52),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z298,Z4987,Z298,Z298⟩,⟨Z1056,(R Z5641 u114 114),Z1056,Z1056⟩,⟨(R u36 Z2047 36),(R Z6596 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7852 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5142 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5799 u43 43) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6859,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3566⟩,⟨⟨(R Z703 u94 94),(R Z5292 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨Z2710,Z7195,Z2710,Z2710⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4607 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),(R (R Z5560 u109 109) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,(R Z6360 u88 88),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7705 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),Z5038,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5723 u43 43) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5166 u109 109) u114 114),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1384 91),(R (R Z5824 u109 109) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2489,Z6910,Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R (R Z5343 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6072,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,Z7286,Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,Z5584,Z971,Z971⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨Z3018,Z7793,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z5066,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5748,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6727,Z2187,Z2187⟩,Z3427⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5199 u43 43) u107 107),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5848,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u121 Z2550 121),Z7018,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨Z788,(R (R Z5373 u43 43) u107 107),Z788,Z788⟩,⟨Z1756,Z6168,Z1756,Z1756⟩,⟨Z2828,Z7461,Z2828,Z2828⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4280 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5395 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1827 36),(R Z6252 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2877 u127 127),(R Z7564 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z269,Z4947,Z269,Z269⟩,⟨Z1025,(R (R Z5623 u43 43) u107 107),Z1025,Z1025⟩,⟨(R u71 Z2013 71),(R Z6518 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),Z7829,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5113,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,Z5781,Z1206,Z1206⟩,⟨(R u126 Z2390 126),Z6825,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨Z653,(R (R Z5268 u43 43) u107 107),Z653,Z653⟩,⟨(R u63 Z1557 63),Z5950,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2649,Z7145,Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5513 u109 109),Z885,Z885⟩,⟨Z1897,Z6324,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R (R Z7641 u52 52) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z5017,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,Z5647,Z1070,Z1070⟩,⟨Z2059,Z6612,Z2059,Z2059⟩,Z3321⟩,⟨⟨(R u76 Z478 76),Z5150,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,(R (R (R Z5804 u43 43) u107 107) u114 114),Z1288,Z1288⟩,⟨(R (R Z2452 u107 107) u127 127),Z6865,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3583⟩,⟨⟨(R u7 Z710 7),(R Z5301 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1623 28),Z6020,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7241 u88 88),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4626 u109 109) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R Z5566 u114 114),Z940,Z940⟩,⟨(R (R Z1950 u46 46) u54 54),Z6380,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7714 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5045 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1109,(R Z5728 u109 109),Z1109,Z1109⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,Z3382⟩,⟨⟨(R u76 Z574 76),(R Z5172 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5829 u109 109),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R Z2501 u128 128),Z6951,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3658⟩,⟨⟨(R u71 Z748 71),Z5347,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2770,(R Z7292 u52 52),Z2770,Z2770⟩,Z3875⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4914,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z976,(R Z5602 u114 114),Z976,Z976⟩,⟨Z1975,(R Z6452 u88 88),Z1975,Z1975⟩,⟨(R u121 Z3046 121),Z7802,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5070,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5756 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z6746 u52 52),Z2254,Z2254⟩,Z3443⟩,⟨⟨Z609,Z5204,Z609,Z609⟩,⟨Z1461,(R Z5857 u114 114),Z1461,Z1461⟩,⟨(R (R Z2582 u52 52) u54 54),Z7028,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3738⟩,⟨⟨(R u76 Z797 76),Z5377,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6184,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2834 63),Z7469,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4156 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4389 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5400,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z6272,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7586 u52 52) u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z290,(R Z4971 u109 109),Z290,Z290⟩,⟨Z1041,(R Z5628 u109 109),Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R (R Z6528 u52 52) u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7837,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z5120,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5790 u43 43) u107 107) u109 109) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2396 u109 109),(R Z6835 u88 88),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3531⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5278 u43 43) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),Z5968,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2661,(R Z7156 u52 52),Z2661,Z2661⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4590 u43 43) u107 107) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z5532,Z901,Z901⟩,⟨Z1909,Z6334,Z1909,Z1909⟩,⟨(R (R u57 Z2948 57) u61 61),Z7679,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5026 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,Z5712,Z1074,Z1074⟩,⟨Z2072,(R Z6622 u52 52),Z2072,Z2072⟩,Z3331⟩,⟨⟨(R u76 Z482 76),Z5155,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1322,(R (R Z5811 u43 43) u107 107),Z1322,Z1322⟩,⟨Z2463,Z6874,Z2463,Z2463⟩,Z3594⟩,⟨⟨(R u7 Z719 7),Z5307,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6036,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2735,Z7261,Z2735,Z2735⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4642 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z945 91),(R Z5573 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨Z2965,(R Z7727 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),Z5051,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5733,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2161 u46 46),(R Z6684 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3388⟩,⟨⟨(R u76 Z581 76),(R Z5181 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5835 u109 109),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R Z2506 u128 128),(R Z6983 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3668⟩,⟨⟨Z758,(R (R Z5364 u43 43) u107 107),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6104,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z7373,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4924,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z984 28),(R Z5609 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z6472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u28 Z3081 28),Z7811,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5079 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5761 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),Z6786,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3458⟩,⟨⟨Z621,(R Z5229 u114 114),Z621,Z621⟩,⟨(R (R Z1471 u30 30) u61 61),Z5864,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,(R Z7034 u52 52),Z2613,Z2613⟩,Z3758⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5382 u43 43) u107 107) u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1791 u43 43),Z6208,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2848,Z7480,Z2848,Z2848⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5405 u114 114),Z859,Z859⟩,⟨Z1874,(R Z6288 u52 52),Z1874,Z1874⟩,⟨Z2916,Z7623,Z2916,Z2916⟩⟩,⟨⟨Z294,(R (R Z4982 u43 43) u107 107),Z294,Z294⟩,⟨Z1049,Z5634,Z1049,Z1049⟩,⟨(R u36 Z2035 36),Z6580,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3231 63),Z7845,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z459,Z5125,Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R (R Z5794 u43 43) u107 107) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2411 63),Z6849,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3547⟩,⟨⟨Z683,(R (R Z5283 u43 43) u107 107),Z683,Z683⟩,⟨(R u91 Z1585 91),Z5984,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2665,(R Z7165 u52 52),Z2665,Z2665⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4600 u43 43) u107 107) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z911,Z5547,Z911,Z911⟩,⟨(R Z1922 u109 109),(R Z6344 u52 52),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2953 121),(R Z7687 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5032 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R (R Z5718 u43 43) u107 107),Z1079,Z1079⟩,⟨(R Z2079 u100 100),Z6636,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3352⟩,⟨⟨Z493,(R (R Z5160 u43 43) u107 107),Z493,Z493⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5819 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6879 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5334 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7273,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4693,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z958 91),Z5578,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1962,Z6424,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7769,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z5059,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5741 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z6704 u52 52),Z2180,Z2180⟩,Z3415⟩,⟨⟨(R u76 Z590 76),Z5188,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1409 28),(R Z5841 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2518 57),(R (R Z6990 u52 52) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R Z780 u12 12),Z5368,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1724 36),Z6136,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2821 u114 114),(R Z7435 u88 88),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4932,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1006,Z5613,Z1006,Z1006⟩,⟨(R u7 Z1992 7),(R Z6488 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7817 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z387,Z5084,Z387,Z387⟩,⟨Z1193,(R Z5768 u114 114),Z1193,Z1193⟩,⟨Z2313,Z6798,Z2313,Z2313⟩,Z3472⟩,⟨⟨Z628,(R (R Z5238 u43 43) u107 107),Z628,Z628⟩,⟨Z1487,Z5890,Z1487,Z1487⟩,⟨Z2632,(R Z7084 u88 88),Z2632,Z2632⟩,Z3763⟩,⟨⟨Z808,(R (R Z5386 u43 43) u107 107),Z808,Z808⟩,⟨(R (R Z1815 u100 100) u107 107),Z6220,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2857,(R Z7490 u88 88),Z2857,Z2857⟩,Z4201⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32808 ok32808)
