import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s26784 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1117021359509012586) (lf 548871) (lf 548871)) (node (lf 860209) (lf 1130494775330652172) (lf 860209) (lf 860209)) (node (lf 981901281160872082) (lf 7969759126551875895304) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 111063426596938) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 15302230074) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 1130531060154433562) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 8191048000041778364428) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 1044953867785797712) (lf 3522871) (lf 3522871))) (node (node (lf 10256777044238822162438) (lf 1116998268757737530) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161633475) (lf 1130534360165761072) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 6494001593950499291158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424627)) (node (node (lf 88521223348365) (lf 9150621005030519259220) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125705) (lf 855760904141242376) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056437) (lf 972865486348484640) (lf 2056437) (lf 2056437)) (lf 109955995090955))) (node (node (node (lf 1335443) (lf 1026920781068025884) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 134702523645972) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 1071965575314260038) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 125358554054740) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 1103500666699710496) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 972878683977744396) (lf 122610177917086) (lf 122610177917086)) (lf 3162439)) (node (node (lf 14564139159) (lf 1117012562409111610) (lf 14564139159) (lf 14564139159)) (node (lf 117111478853765) (lf 138001864179780) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 909809593470238742) (lf 15638241481) (lf 15638241481)) (lf 3506557)) (node (node (lf 6375596055) (lf 9150621008329054142554) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 8191020976244990836744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 999900283486847014) (lf 2007269) (lf 2007269)) (lf 105562445103168))) (node (node (node (lf 1237127) (lf 8486367050803601473564) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 138001058545686) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 7453376393276635529224) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 972886383914582086) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 954863182198292534) (lf 11879587985) (lf 11879587985)) (node (lf 105565935485086) (lf 1130514568285077542) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181459523) (lf 7453178241490100633620) (lf 7181459523) (lf 7181459523)) (lf 3375445)) (node (node (lf 972878685320413320) (lf 1035933474257289280) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 127007083520195) (lf 138001997496390) (lf 127007083520195) (lf 127007083520195)) (node (lf 1126030764498763946) (lf 101165405175834) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 85771235803164)) (node (node (lf 4362346525) (lf 1130494775062216712) (lf 4362346525) (lf 4362346525)) (node (lf 14765555852) (lf 6272586614173472079880) (lf 14765555852) (lf 14765555852)) (node (lf 136356019617974) (lf 8560199068592405823526) (lf 136356019617974) (lf 136356019617974)) (lf 1117002668079775816))) (node (node (node (lf 1663115) (lf 1116978477548617756) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 1103473178505953306) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 8781650052977196253192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 909835981749305414) (lf 3326247) (lf 3326247))) (node (node (lf 5704425491) (lf 8486457137089800208438) (lf 5704425491) (lf 5704425491)) (node (lf 869299194305118368) (lf 134701583564842) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 972881983049498644) (lf 61029942616135) (lf 61029942616135)) (lf 3408225)) (node (node (lf 18143888236565) (lf 125357748043848) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259986953) (lf 134706147213392) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 891813892027105312) (lf 16040911055) (lf 16040911055)) (lf 11543863382)) (node (node (lf 3691372583) (lf 137997836746760) (lf 3691372583) (lf 3691372583)) (node (lf 16040714439) (lf 7969714090555602108424) (lf 16040714439) (lf 16040714439)) (node (lf 25502253148) (lf 7969903260431649685546) (lf 25502253148) (lf 25502253148)) (lf 126453166162006)))) (node (node (node (node (lf 1106053) (lf 954857689472204828) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 1103490769752735756) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544200349672429731860) (lf 7305703361494888349704) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3416479) (lf 127556101013608) (lf 3416479) (lf 3416479))) (node (node (lf 1433745) (lf 105564659695680) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 1103475377931894816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 12282159251) (lf 125357747929146) (lf 12282159251) (lf 12282159251)) (node (lf 46734143692867) (lf 134703463465030) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266164902) (lf 747680006884605974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 6936696433977169445004) (lf 1053962166686400598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 630578719991365640) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056439) (lf 828759099599880230) (lf 2056439) (lf 2056439)) (lf 5771837451))) (node (node (node (lf 9463472261) (lf 954848888547131420) (lf 9463472261) (lf 9463472261)) (node (lf 103365704237196) (lf 1103500665894404116) (lf 103365704237196) (lf 103365704237196)) (node (lf 103367511432038939215151126) (lf 909831587460890632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 118759604551760) (lf 3162383) (lf 3162383))) (node (node (lf 5435957261) (lf 119858310889558) (lf 5435957261) (lf 5435957261)) (node (lf 172627285393434) (lf 1130531060557086752) (lf 172627285393434) (lf 172627285393434)) (node (lf 6376103969) (lf 1071961174314958860) (lf 6376103969) (lf 6376103969)) (lf 3293511)) (node (node (lf 12416360585) (lf 7822320312737077985344) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182341) (lf 16845881424) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 828750302701420570) (lf 1925227) (lf 1925227)) (lf 3441023)) (node (node (lf 14966595743) (lf 9150639029324633423974) (lf 14966595743) (lf 14966595743)) (node (lf 15772246211) (lf 6272568599774962565128) (lf 15772246211) (lf 15772246211)) (node (lf 8121147495) (lf 972881984257458214) (lf 8121147495) (lf 8121147495)) (lf 1035933476740448320))) (node (node (node (lf 1188989885118226438) (lf 1026930676672823324) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12819226791) (lf 1130511268676403222) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 8560181037701221892104) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 1044946176975896650) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 1026926280371077174) (lf 1812127763) (lf 1812127763)) (node (lf 21475369008) (lf 1103503965637296166) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 7453205263087864905748) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 50031738724379) (lf 8634058116775067467840) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177416278150) (lf 1103509465343000646) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24428519530) (lf 909811792493494298) (lf 24428519530) (lf 24428519530)) (lf 125354795687964)) (node (node (lf 106113677910173) (lf 1130500272620437512) (lf 106113677910173) (lf 106113677910173)) (node (lf 6376005711) (lf 7305604282303086018568) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 8191327237512327004198) (lf 206716307161176) (lf 206716307161176)) (lf 125358553751636))) (node (node (node (lf 1206980094371930122) (lf 9150566931048665137180) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 450611) (lf 134702523695130) (lf 450611) (lf 450611)) (node (lf 9224371956933029675162) (lf 7453151215494289850380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260715) (lf 1044943972181082182) (lf 3260715) (lf 3260715))) (node (node (lf 14295408787) (lf 1053942375477067830) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1130525563669954602) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7969885233938512265236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 10478164982626875818004) (lf 8486484168583169130568) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57730333745221) (lf 1130531064315183192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1949928) (lf 104464342712352) (lf 1949928) (lf 1949928)) (lf 136350985674872)) (node (node (lf 819750800901554310) (lf 1130525561388253192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416017) (lf 828753600028393480) (lf 5436416017) (lf 5436416017)) (node (lf 2007229) (lf 101166881570864) (lf 2007229) (lf 2007229)) (lf 1035947767908483083)))) (node (node (node (node (lf 1597573) (lf 1035922482765021212) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 1130522263121756172) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307415701) (lf 8191147077034557440008) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 107764488208452) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 1053947877464555584) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 138001058627616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 747674509326467084) (lf 778327) (lf 778327)) (lf 3408193)) (node (node (lf 10134659209) (lf 125358553333818) (lf 10134659209) (lf 10134659209)) (node (lf 13490495683) (lf 16443179088) (lf 13490495683) (lf 13490495683)) (node (lf 7047274569) (lf 101165136740374) (lf 7047274569) (lf 7047274569)) (lf 3506553)) (node (node (lf 8117414155484147122316) (lf 136354743648342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044945627757707400) (lf 5682263782215928414216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056419) (lf 7969786164642314584102) (lf 2056419) (lf 2056419)) (lf 126450682773515))) (node (node (node (lf 13221601413) (lf 1035913683047759900) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1103469879702585366) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 1044939576282251272) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 999917876880851032) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 125358956707930) (lf 3288604689) (lf 3288604689)) (node (lf 12953559197) (lf 1103478676869480486) (lf 12953559197) (lf 12953559197)) (node (lf 5973352481) (lf 8191264172823892541452) (lf 5973352481) (lf 5973352481)) (lf 3195211)) (node (node (lf 14563942537) (lf 9150485886046581620800) (lf 14563942537) (lf 14563942537)) (node (lf 47834058006599) (lf 138004682752110) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930564976683) (lf 828753601236353050) (lf 59930564976683) (lf 59930564976683)) (lf 9060401163)) (node (node (lf 12819095703) (lf 1130484879457419272) (lf 12819095703) (lf 12819095703)) (node (lf 13624713357) (lf 7231799291609604079624) (lf 13624713357) (lf 13624713357)) (node (lf 974935) (lf 7969876236634862157862) (lf 974935) (lf 974935)) (lf 109960223178824))) (node (node (node (lf 1138699) (lf 8043735265026314502172) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 134700241387542) (lf 4362477615) (lf 4362477615)) (node (lf 51133398212635) (lf 972852292208951304) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 1044953873557291096) (lf 3391773) (lf 3391773))) (node (node (lf 12013707411) (lf 8043681236124437119030) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421857) (lf 1130500274902138922) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442819) (lf 747678907372978196) (lf 15772442819) (lf 15772442819)) (lf 3490135)) (node (node (lf 120407060603027) (lf 1117018064799334464) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964805) (lf 1130522267282505802) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 855775199403229216) (lf 7449960527) (lf 7449960527)) (lf 1116978477548142603)) (node (node (lf 864779649745649808) (lf 138001461084168) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 8191047997842755108872) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 7453277332776530870314) (lf 136904835801273) (lf 136904835801273)) (lf 1117009263874179083))) (node (node (node (lf 10537246853) (lf 9150620974244193681436) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 1130511268944838682) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 5903651734897633214476) (lf 1810525) (lf 1810525)) (node (lf 3375413) (lf 8560289158177139441734) (lf 3375413) (lf 3375413))) (node (node (lf 14295408773) (lf 1035953270835429430) (lf 14295408773) (lf 14295408773)) (node (lf 6644359235) (lf 138001461411888) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 972858889278717972) (lf 128108608643271) (lf 128108608643271)) (lf 3309933)) (node (node (lf 88521223397525) (lf 125358553350228) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852041) (lf 1130531064717836382) (lf 48933703852041) (lf 48933703852041)) (node (lf 1900720) (lf 891800692518862880) (lf 1900720) (lf 1900720)) (lf 900819990360948790)) (node (node (lf 8486322024707295297670) (lf 1130534357481406472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 7453232278088559411208) (lf 6107603027) (lf 6107603027)) (node (lf 25636552814) (lf 882802289357127728) (lf 25636552814) (lf 25636552814)) (lf 126459139121254)))) (node (node (node (node (lf 1597575) (lf 7379517370382741323804) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 1130488178797658132) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002017000365523092) (lf 891813890416492552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 108863999836230) (lf 3260681) (lf 3260681))) (node (node (lf 1433759) (lf 125357748748360) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 1130512368859136032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 104465953816588) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 12416458903) (lf 136347495612474) (lf 12416458903) (lf 12416458903)) (node (lf 125908377182403) (lf 138003608961118) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 7305793441184017317910) (lf 128108608659657) (lf 128108608659657)) (lf 3375485)) (node (node (lf 2214846487) (lf 1035953273251348570) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763)) (lf 136348770959418))) (node (node (node (lf 188423) (lf 7822284264148849655836) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1103475377260806166) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 7969876220142187741192) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 107764890861636) (lf 3227925) (lf 3227925))) (node (node (lf 10805715085) (lf 136354744074360) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372703) (lf 138001461329958) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585317652275527712) (lf 675621313334919188) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3178833)) (node (node (lf 972865490509791368) (lf 8486457142587358347328) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 98531217785703672605851654) (lf 1130522266879852612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164155175485482) (lf 8191120065332397817882) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85765799510027)) (node (node (lf 1318945) (lf 1130488177992351752) (lf 1318945) (lf 1318945)) (node (lf 120959836651660) (lf 7969669054559328321544) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986667575) (lf 8560181054193896308774) (lf 7986667575) (lf 7986667575)) (lf 1035937874518523976))) (node (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 1103509462121775126) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955625000986) (lf 8191327221019652587528) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277089) (lf 8191246189211708604484) (lf 3277089) (lf 3277089))) (node (node (lf 14161240211) (lf 9150485880549023481910) (lf 14161240211) (lf 14161240211)) (node (lf 106115557171377) (lf 1130511270018580522) (lf 106115557171377) (lf 106115557171377)) (node (lf 134155989721314) (lf 792714903646765076) (lf 134155989721314) (lf 134155989721314)) (lf 3490139)) (node (node (lf 981871590655615114) (lf 1026937276695478344) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 57729796874311) (lf 134705073340496) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 8560036935707285307424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543863354)) (node (node (lf 12013887651) (lf 1130512367248523272) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 7231844327605877866504) (lf 13893198023) (lf 13893198023)) (node (lf 1121530463204868280) (lf 972881984525893674) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 119856096297046))) (node (node (node (lf 139275) (lf 125356540788790) (lf 139275) (lf 139275)) (node (lf 30239992635415) (lf 1103500666297057306) (lf 30239992635415) (lf 30239992635415)) (node (lf 761885) (lf 855768600991186956) (lf 761885) (lf 761885)) (node (lf 3522869) (lf 1044946171204337738) (lf 3522869) (lf 3522869))) (node (node (lf 47832446984211) (lf 954868679756480570) (lf 47832446984211) (lf 47832446984211)) (node (lf 13624713411) (lf 134701986218032) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7453178242589612261398) (lf 135805324288199) (lf 135805324288199)) (lf 3342703)) (node (node (lf 86322065875085) (lf 9150566961834990714964) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 5534653800828964536328) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 909815091028377632) (lf 811091) (lf 811091)) (lf 1035927979182309430)) (node (node (lf 3288653833) (lf 1130488178260787212) (lf 3288653833) (lf 3288653833)) (node (lf 14295916739) (lf 8560036922513145774088) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7969903263730184568880) (lf 3195139) (lf 3195139)) (lf 1053968765970890854))))) (node (node (node (node (node (lf 548875) (lf 1117021359777448042) (lf 548875) (lf 548875)) (node (lf 860169) (lf 1130496974353940492) (lf 860169) (lf 860169)) (node (lf 1744981) (lf 8191120055436793167880) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 12752191568) (lf 3285391) (lf 3285391))) (node (node (lf 1187979) (lf 128654404042810) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1130534358689366042) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810645) (lf 6125039685380314759180) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 1071975465952673872) (lf 3359035) (lf 3359035))) (node (node (lf 10256777044239291965446) (lf 954873077803057210) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235375299) (lf 16443228344) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 828753600967917590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506547)) (node (node (lf 103914654638221) (lf 9150639019429028773972) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147913) (lf 7231754255613330292744) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 8191327234213792120864) (lf 2007267) (lf 2007267)) (lf 116557292929082))) (node (node (node (lf 1597587) (lf 8486322014807327686684) (lf 1597587) (lf 1597587)) (node (lf 103365905588394) (lf 134702926299156) (lf 103365905588394) (lf 103365905588394)) (node (lf 52232641372183) (lf 1044936277747367944) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 111063023091786) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 1035944474071318612) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1103503965234642976) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966964382) (lf 891817189219811340) (lf 14966964382) (lf 14966964382)) (lf 3211591)) (node (node (lf 10805747849) (lf 136354743648314) (lf 10805747849) (lf 10805747849)) (node (lf 15369674949) (lf 138001998397510) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899593) (lf 972859988790345750) (lf 136904835899593) (lf 136904835899593)) (lf 3359103)) (node (node (lf 10805829787) (lf 9150639022727563657306) (lf 10805829787) (lf 10805829787)) (node (lf 14698537163) (lf 5682272789415183171592) (lf 14698537163) (lf 14698537163)) (node (lf 2007253) (lf 1044936279760633894) (lf 2007253) (lf 2007253)) (lf 125357210992647))) (node (node (node (lf 1368199) (lf 8633941003393546321948) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 134702926315542) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 891787498379329544) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 111063425744970) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 125356539854902) (lf 1204243) (lf 1204243)) (node (lf 864796144030826654) (lf 134701315129382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 6125039689778361270292) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 1269787) (lf 1053947873035206720) (lf 1269787) (lf 1269787)) (node (lf 927851487757353094) (lf 1103500669249847366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1126030764498567338) (lf 999900282681540634) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 981870486713761799)) (node (node (lf 4362346513) (lf 1103475376321282056) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 828747002958528520) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8781559997477323096102) (lf 2039929) (lf 2039929)) (lf 116557292945492))) (node (node (node (lf 1155085) (lf 1026940572277620764) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 1130494776270176282) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 8191264204709729747014) (lf 3162411) (lf 3162411))) (node (node (lf 5704491029) (lf 8634031089679745056822) (lf 5704491029) (lf 5704491029)) (node (lf 869299194305052832) (lf 138000118448170) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 7305793440084505690132) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 18143888236557) (lf 1035937872303800392) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852101) (lf 138004682096720) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 909828290536620064) (lf 16040911023) (lf 16040911023)) (lf 119858311290970)) (node (node (lf 6912663591) (lf 1103500665089097736) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 8191075019440519381000) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 8781650071668893925418) (lf 2056413) (lf 2056413)) (lf 136348502523990)))) (node (node (node (node (lf 1138821) (lf 94568469676060) (lf 1138821) (lf 1138821)) (node (lf 1342104577880973322) (lf 134699570298892) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12544200349672429617172) (lf 7453277314084833198088) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3449251) (lf 130854635896942) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 981890283426496576) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 1130496975696117792) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 828753600296828940) (lf 6376087639) (lf 6376087639)) (lf 3522875)) (node (node (lf 12282224791) (lf 1117002666804314170) (lf 12282224791) (lf 12282224791)) (node (lf 1459212463588810818) (lf 138001998348358) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9076870067985174806694) (lf 8191102048734865047574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 8117288054694580748428) (lf 1117012562409111638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668906121) (lf 7969624018563054534664) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023651) (lf 7305703377987562766374) (lf 2023651) (lf 2023651)) (lf 119852807700491))) (node (node (node (lf 10000343173) (lf 85767678803996) (lf 10000343173) (lf 10000343173)) (node (lf 103365905588364) (lf 1103509461987557396) (lf 103365905588364) (lf 103365905588364)) (node (lf 103367511405016791359471638) (lf 104462732099592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 122058139484240) (lf 3211535) (lf 3211535))) (node (node (lf 2214731785) (lf 15302230102) (lf 2214731785) (lf 2214731785)) (node (lf 172627285327898) (lf 1130534359092019232) (lf 172627285327898) (lf 172627285327898)) (node (lf 6376071249) (lf 7969885229540465754124) (lf 6376071249) (lf 6376071249)) (lf 3342663)) (node (node (lf 14563844233) (lf 900825484362317888) (lf 14563844233) (lf 14563844233)) (node (lf 8412670170696942895236) (lf 134704671473752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 7305631313796454940698) (lf 61030211084331) (lf 61030211084331)) (lf 3506559)) (node (node (lf 10671579287) (lf 1103458883646619656) (lf 10671579287) (lf 10671579287)) (node (lf 15772377291) (lf 6493929528659879837704) (lf 15772377291) (lf 15772377291)) (node (lf 8121147479) (lf 999903582021730342) (lf 8121147479) (lf 8121147479)) (lf 1116998269764829248))) (node (node (node (lf 13490004101) (lf 8486403079600620503068) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 1103490770423824406) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 909801896888844296) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 118760007204944) (lf 3195163) (lf 3195163))) (node (node (lf 5570224147) (lf 8633941017687197483062) (lf 5570224147) (lf 5570224147)) (node (lf 21475368992) (lf 1130525563401519142) (lf 21475368992) (lf 21475368992)) (node (lf 15772475619) (lf 828753600833699860) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 50031738707987) (lf 9150566950839874437184) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035941177349128326) (lf 1130534361642156102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 8191264180520473935898) (lf 1957999) (lf 1957999)) (lf 1035913683047514123)) (node (node (lf 10805813393) (lf 134702523547656) (lf 10805813393) (lf 10805813393)) (node (lf 7449747535) (lf 7453178234893030866952) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 8560262118987189125158) (lf 206716307046488) (lf 206716307046488)) (lf 1035944471588290644))) (node (node (node (lf 147336437276682) (lf 1035953269090598940) (lf 147336437276682) (lf 147336437276682)) (node (lf 483379) (lf 138001058578458) (lf 483379) (lf 483379)) (node (lf 9224371956933029609626) (lf 666609716033650700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 8191327255104513048646) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670547) (lf 1116992771199778870) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 1103509463463952426) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 909808493958610964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 10478164982626875817996) (lf 9150566955237920948296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166948361) (lf 1103512765085892696) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973810352) (lf 972881983854805024) (lf 15973810352) (lf 15973810352)) (lf 136350985551883)) (node (node (lf 1035923583015338118) (lf 1103509461182251016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513254010252492816) (lf 855775197792616456) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1810621) (lf 972878686393663536) (lf 1810621) (lf 1810621)) (lf 1117012563415990362)))) (node (node (node (node (lf 1138823) (lf 1053936881274535964) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 1130525561656688652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 8560081958509419560968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 972885284000301124) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 1116998272247857216) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 134702926397472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 7453250294686092181516) (lf 778319) (lf 778319)) (lf 3440961)) (node (node (lf 12416376981) (lf 119852807929914) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853827) (lf 16845832272) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032777) (lf 972878684648833046) (lf 8121032777) (lf 8121032777)) (lf 3539321)) (node (node (lf 8117414157133615890572) (lf 1053968763756265558) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8560262138234951729288) (lf 5903624711100845686792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2056403) (lf 8560081975002093977638) (lf 2056403) (lf 2056403)) (lf 128649974464523))) (node (node (node (lf 13221666949) (lf 1053928081825677340) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1130491477466808342) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 1071961174046523400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 1044957171689521246) (lf 3326223) (lf 3326223))) (node (node (lf 5436088337) (lf 1117012565899018330) (lf 5436088337) (lf 5436088337)) (node (lf 12684992669) (lf 1130500274633703462) (lf 12684992669) (lf 12684992669)) (node (lf 1585318752055656528) (lf 972854491232206860) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3244363)) (node (node (lf 14564139169) (lf 954868679890862144) (lf 14564139169) (lf 14564139169)) (node (lf 56630687899719) (lf 1103490773510832196) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801099) (lf 7453232287984164061210) (lf 61030076801099) (lf 61030076801099)) (lf 136348502523915)) (node (node (lf 14966579351) (lf 1103464381204840456) (lf 14966579351) (lf 14966579351)) (node (lf 14832722061) (lf 7305586267904576503816) (lf 14832722061) (lf 14832722061)) (node (lf 974903) (lf 891803991053746214) (lf 974903) (lf 974903)) (lf 981894675969933323))) (node (node (node (lf 106507) (lf 1026937273742688284) (lf 106507) (lf 106507)) (node (lf 4362477585) (lf 137998776270870) (lf 4362477585) (lf 4362477585)) (node (lf 52232909905947) (lf 999873890375827464) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 1071978769856446558) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 1026930678417653814) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 134702523826218) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 8191102047635353419796) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 120407194820755) (lf 9150620994035402981440) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729259987013) (lf 1130525565817438282) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960495) (lf 7305658338692754096160) (lf 7449960495) (lf 7449960495)) (lf 1116978478823964700)) (node (node (lf 11476983971) (lf 1103489669972656136) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 6125039683181291503624) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521933528) (lf 909828291207708714) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1117009265149542484))) (node (node (node (lf 11610988677) (lf 9150638988642703196188) (lf 11610988677) (lf 11610988677)) (node (lf 100067571941522) (lf 1130512368456482842) (lf 100067571941522) (lf 100067571941522)) (node (lf 761947) (lf 6125012663782550487052) (lf 761947) (lf 761947)) (node (lf 3391797) (lf 8781650087062056714310) (lf 3391797) (lf 3391797))) (node (node (lf 117108525670533) (lf 1053967669344944182) (lf 117108525670533) (lf 117108525670533)) (node (lf 5570650179) (lf 1103490772168654896) (lf 5570650179) (lf 5570650179)) (node (lf 135805726957799) (lf 1044916484390387732) (lf 135805726957799) (lf 135805726957799)) (lf 3342701)) (node (node (lf 88521223397517) (lf 1035944469373567060) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874249) (lf 1130534363252768862) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 7969885240535582031904) (lf 974947) (lf 974947)) (lf 954863185621057590)) (node (node (lf 401447) (lf 1103463281961631756) (lf 401447) (lf 401447)) (node (lf 6107619411) (lf 747672310303211528) (lf 6107619411) (lf 6107619411)) (node (lf 25636552798) (lf 891809488611885104) (lf 25636552798) (lf 25636552798)) (lf 126459138850827)))) (node (node (node (node (lf 1204363) (lf 7822239228152575868956) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 1130491477332590612) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834291348) (lf 909828288926007304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 972886383511928902) (lf 3326217) (lf 3326217))) (node (node (lf 1695903) (lf 1117002670294368328) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 1130514567882424352) (lf 12953526455) (lf 12953526455)) (node (lf 14967062734) (lf 891813890684928012) (lf 14967062734) (lf 14967062734)) (lf 3195205)) (node (node (lf 14563942551) (lf 125358956036154) (lf 14563942551) (lf 14563942551)) (node (lf 14295834821) (lf 134705745166440) (lf 14295834821) (lf 14295834821)) (node (lf 16712016103) (lf 882787995705966614) (lf 16712016103) (lf 16712016103)) (lf 3391869)) (node (node (lf 6375612447) (lf 1053967671760863322) (lf 6375612447) (lf 6375612447)) (node (lf 12175256455500754599946) (lf 7453151213295266594824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691)) (lf 900825487650652224))) (node (node (node (lf 319495) (lf 864776896133988380) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 1130496975025029142) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 8191237149027105013768) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326229) (lf 972885284402954308) (lf 3326229) (lf 3326229))) (node (node (lf 11879456909) (lf 1117019162968784998) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 1103490771497566246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 972878685320429716) (lf 8634031095177303195712) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 98531217821735768226848774) (lf 1130525565414785092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 7453277323980437848090) (lf 131407411765419) (lf 131407411765419)) (lf 900805696441352220)) (node (node (lf 2214846493) (lf 1103469878763061256) (lf 2214846493) (lf 2214846493)) (node (lf 13557596300) (lf 8191029983444245594120) (lf 13557596300) (lf 13557596300)) (node (lf 16712130791) (lf 909818389563260966) (lf 16712130791) (lf 16712130791)) (lf 1035937872303685643))) (node (node (node (lf 1155211) (lf 125354795253788) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 1130531059885998102) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287955624935450) (lf 8560262102494514708488) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227943) (lf 972885277557784644) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 954863182332723254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557171361) (lf 1103490771766001706) (lf 106115557171361) (lf 106115557171361)) (node (lf 134155788370116) (lf 891813891221798932) (lf 134155788370116) (lf 134155788370116)) (lf 3539291)) (node (node (lf 981870491076804746) (lf 8486457146985404858440) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535120453641) (lf 138003608223824) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943847) (lf 7453250305681208459296) (lf 16040943847) (lf 16040943847)) (lf 109962706608200)) (node (node (lf 15235113123) (lf 1103492968507588616) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 7305631303900850290696) (lf 14966972619) (lf 14966972619)) (node (lf 2056427) (lf 999903582290165802) (lf 2056427) (lf 2056427)) (lf 15301926998))) (node (node (node (lf 253969) (lf 1053942379906416694) (lf 253969) (lf 253969)) (node (lf 1396180759362289702) (lf 1130522264061280282) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6241820701) (lf 7305604284502109274124) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 1071967769371213898) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 981890277923356730) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624729795) (lf 138000521101360) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 6125039690877872898070) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 121506572230805) (lf 1035953272848695380) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147973) (lf 5682227753418909384712) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 7969903254934091546656) (lf 679987) (lf 679987)) (lf 1116992772206690358)) (node (node (lf 7046832167) (lf 1103469879031496716) (lf 7046832167) (lf 7046832167)) (node (lf 14295916691) (lf 855777396815904776) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 972874282441506864) (lf 3219847) (lf 3219847)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 548883) (lf 819749700650844188) (lf 548883) (lf 548883)) (node (lf 7046832137) (lf 1130500272888872972) (lf 7046832137) (lf 7046832137)) (node (lf 48933972254741) (lf 828759097586614280) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 118760007991384) (lf 3293443) (lf 3293443))) (node (node (lf 1187975) (lf 136350985551930) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1103473178908606496) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 828750301761896460) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 8781695136252470034526) (lf 3391803) (lf 3391803))) (node (node (lf 84023517546408279781031942) (lf 109956934729786) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 16845881528) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 855775198732140566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 121506840682637) (lf 125358956036182) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107668906181) (lf 7305541231908302716936) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007251) (lf 828755801064947750) (lf 2007251) (lf 2007251)) (lf 116553870163979))) (node (node (node (lf 1597603) (lf 8633895967397272535068) (lf 1597603) (lf 1597603)) (node (lf 96768634470540) (lf 1103490770289606676) (lf 96768634470540) (lf 96768634470540)) (node (lf 65426780905495) (lf 1071957875511640072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 972888582535184458) (lf 3293453) (lf 3293453))) (node (node (lf 2214731789) (lf 1053958872580833364) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 1130525562998865952) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 909831587729326092) (lf 122610177917086) (lf 122610177917086)) (lf 3227975)) (node (node (lf 12416458901) (lf 1117019159478976570) (lf 12416458901) (lf 12416458901)) (node (lf 14295801989) (lf 138002266832970) (lf 14295801989) (lf 14295801989)) (node (lf 16712016073) (lf 6125039693076896153626) (lf 16712016073) (lf 16712016073)) (lf 3383707)) (node (node (lf 10805829783) (lf 1117019166726881382) (lf 10805829783) (lf 10805829783)) (node (lf 15772278987) (lf 5903633718300100444168) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543)) (lf 125357210992651))) (node (node (node (lf 1630343) (lf 7822320292945868685340) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 138001461198870) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 7969885227341442498568) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 972888582937837642) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 1053942375476838454) (lf 1543675923) (lf 1543675923)) (node (lf 105015575691422) (lf 137999850012710) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772459235) (lf 828750302298767380) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 32437539397651) (lf 1116998268757917760) (lf 32437539397651) (lf 32437539397651)) (node (lf 8486430125394151096454) (lf 1103503967784779846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126029114627145898) (lf 909831588668850202) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 125354794778631)) (node (node (lf 10625612834976808796176) (lf 1130496974085505032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436465227) (lf 855768600722751496) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 972868784883367974) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 116554004594699))) (node (node (node (lf 1206980094371930122) (lf 8486484144393913319452) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 864788446912544912) (lf 1130496975293464602) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 828743704692031500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 972886377069412422) (lf 3195179) (lf 3195179))) (node (node (lf 1243039678521843730) (lf 125356540084278) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 869299194036617376) (lf 1103500667370799146) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 882786896194338836) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 15944730714125) (lf 1053952271081717832) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 1103503968992739416) (lf 57729796874309) (lf 57729796874309)) (node (lf 1076488969238724782) (lf 101165807829024) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15302230155)) (node (node (lf 10847144912193109417990) (lf 1130522262853320712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1071978770998051014) (lf 8560009900915381501960) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056381) (lf 104465954111536) (lf 2056381) (lf 2056381)) (lf 136348770959446)))) (node (node (node (node (lf 1204357) (lf 981879287236476956) (lf 1204357) (lf 1204357)) (node (lf 1342130966160039946) (lf 137998105182220) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311307530437) (lf 792708306576998408) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 891820490707484740) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 125357211877440) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 1130500274231050272) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 855775198061051916) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 116554004594746) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 178125716103234) (lf 134703731900490) (lf 178125716103234) (lf 178125716103234)) (node (lf 1908841) (lf 7453277321781414592534) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 126459138850902) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1044953874296258756) (lf 8190984947447971807240) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023635) (lf 7453277330577507614758) (lf 2023635) (lf 2023635)) (lf 15301296139))) (node (node (node (lf 13221568645) (lf 981870486714007580) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130531059751780372) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 972881982244192264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244303) (lf 127555697705040) (lf 3244303) (lf 3244303))) (node (node (lf 3288473609) (lf 126455380754518) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 1103475378334548006) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376071201) (lf 909804095912099852) (lf 6376071201) (lf 6376071201)) (lf 3490121)) (node (node (lf 14564139157) (lf 1026930679088742464) (lf 14564139157) (lf 14564139157)) (node (lf 1630279) (lf 138003609010270) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 7453205266386399789082) (lf 59930565173323) (lf 59930565173323)) (lf 3539327)) (node (node (lf 12819095707) (lf 1130480481410842632) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478159274122) (lf 828744803935240200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 7305793449980110340134) (lf 8121147447) (lf 8121147447)) (lf 1116998268757737483))) (node (node (node (lf 13490069641) (lf 9150485866255372320796) (lf 13490069641) (lf 13490069641)) (node (lf 16040583343) (lf 1130512368188047382) (lf 16040583343) (lf 16040583343)) (node (lf 136354006204616) (lf 8191264170624869285896) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 122058542137424) (lf 3277083) (lf 3277083))) (node (node (lf 10134659219) (lf 7822320307239519846454) (lf 10134659219) (lf 10134659219)) (node (lf 175926222913568) (lf 1103512761730449446) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 7305658332095684329492) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 85232590831888008332066826) (lf 1035953271506518080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 134703731048522) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 8560199061995336056858) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142599)) (node (node (lf 12953329821) (lf 138001058430984) (lf 12953329821) (lf 12953329821)) (node (lf 5302214727) (lf 693629114774667272) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 8560289140584953397286) (lf 136905775456441) (lf 136905775456441)) (lf 1035944469373550603))) (node (node (node (lf 10537279629) (lf 1053967667600113692) (lf 10537279629) (lf 10537279629)) (node (lf 3959873587) (lf 138001461231642) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 855766401967898636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 8560262136579375169606) (lf 3326251) (lf 3326251))) (node (node (lf 10537312389) (lf 1026940574022451254) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 1103512761998884906) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 8191264177221939052564) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003)) (node (node (lf 10478164980977407000588) (lf 1035953272043389000) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 1130534362850115672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949872) (lf 999903581619077152) (lf 1949872) (lf 1949872)) (lf 136350985707640)) (node (node (lf 1035927981061849222) (lf 1130531058946473992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 137455329837244) (lf 909831590145245232) (lf 137455329837244) (lf 137455329837244)) (lf 1117012562409111563)))) (node (node (node (node (lf 1204359) (lf 1116987276057837596) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438154) (lf 1130531059214909452) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9003002018649834406036) (lf 104465953783816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 999906881764573252) (lf 3211529) (lf 3211529))) (node (node (lf 1433735) (lf 954873083708735560) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 138001461280800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 8191120057635816423436) (lf 778271) (lf 778271)) (lf 3522881)) (node (node (lf 14563860629) (lf 15301525562) (lf 14563860629) (lf 14563860629)) (node (lf 14295802051) (lf 134704671424600) (lf 14295802051) (lf 14295802051)) (node (lf 15638257893) (lf 999900282413105174) (lf 15638257893) (lf 15638257893)) (lf 3187075)) (node (node (lf 1302559) (lf 1117019159478976598) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 828743704423596040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056371) (lf 104465954029606) (lf 2056371) (lf 2056371)) (lf 136348502523962))) (node (node (node (lf 1105927) (lf 1116978477548388380) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1103473178237517846) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7305793433487435923464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 1071978769453793374) (lf 3178773) (lf 3178773))) (node (node (lf 5436219409) (lf 126459139424358) (lf 5436219409) (lf 5436219409)) (node (lf 105565801250972) (lf 134702523793446) (lf 105565801250972) (lf 105565801250972)) (node (lf 1585318752055656480) (lf 8191327223218675843084) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3260747)) (node (node (lf 14564139145) (lf 8043735284817523802176) (lf 14564139145) (lf 14564139145)) (node (lf 56630687883331) (lf 134703328395332) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 7453250302382673575962) (lf 61030076604459) (lf 61030076604459)) (lf 94568470077468)) (node (node (lf 14966841503) (lf 1130485978969063432) (lf 14966841503) (lf 14966841503)) (node (lf 14832672909) (lf 7453160220494521352200) (lf 14832672909) (lf 14832672909)) (node (lf 7986798679) (lf 7969885243834116915238) (lf 7986798679) (lf 7986798679)) (lf 981894679258415176))) (node (node (node (lf 221195) (lf 8486457122796149047324) (lf 221195) (lf 221195)) (node (lf 1369129474381430800) (lf 1103500666028621846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232909840411) (lf 1044909887320621064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 891820483728162884) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 8486403093894271664182) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 138001058709546) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425541) (lf 8191120062033862934548) (lf 128108474425541) (lf 128108474425541)) (lf 3391835)) (node (node (lf 711654513434574986) (lf 9150639008433912496192) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 40136939708425) (lf 1130534361910591562) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927759) (lf 7453232291282698944544) (lf 7449927759) (lf 7449927759)) (lf 100067101990966)) (node (node (lf 12013854883) (lf 1130511267736879112) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 6493974564656153624584) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933496) (lf 999900283755282474) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 119855827861590))) (node (node (node (lf 11611119757) (lf 954863188104085558) (lf 11611119757) (lf 11611119757)) (node (lf 20669939732) (lf 1130514567479771162) (lf 20669939732) (lf 20669939732)) (node (lf 6241869909) (lf 6272586616372495335436) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 972888576092667978) (lf 3424565) (lf 3424565))) (node (node (lf 954848892909928580) (lf 1117018064128245814) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644392003) (lf 1130512369932877872) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 1071938082557263892) (lf 131407277777095) (lf 131407277777095)) (lf 3285391)) (node (node (lf 103914654638235) (lf 1117009263874195540) (lf 103914654638235) (lf 103914654638235)) (node (lf 57730333745161) (lf 1130534363923857512) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 8191246169420499304480) (lf 974931) (lf 974931)) (lf 100064618528822)) (node (node (lf 319497) (lf 1130484879725854732) (lf 319497) (lf 319497)) (node (lf 5839151171) (lf 7969741112153366380552) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 7969885249331675054128) (lf 3162371) (lf 3162371)) (lf 136354743648267)))) (node (node (node (node (lf 1335435) (lf 819740899860201500) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1103473178103300116) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 101164197216264) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 116559775973460) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 134700912476192) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 909828289194442764) (lf 122610177917086) (lf 122610177917086)) (lf 3227973)) (node (node (lf 12416376969) (lf 1035947767908483130) (lf 12416376969) (lf 12416376969)) (node (lf 15369576645) (lf 134706147819630) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 891795194960723990) (lf 15638257865) (lf 15638257865)) (lf 3416479)) (node (node (lf 2080595991) (lf 1117018066544164954) (lf 2080595991) (lf 2080595991)) (node (lf 12175328513094792527882) (lf 666607517010395144) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 101166210482214) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105562176667712))) (node (node (node (lf 581639) (lf 8043645193033766928412) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1130500273559961622) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 8560172030501967134728) (lf 5973385289) (lf 5973385289)) (node (lf 3162391) (lf 909835989131280454) (lf 3162391) (lf 3162391))) (node (node (lf 10805715081) (lf 1117021361992040554) (lf 10805715081) (lf 10805715081)) (node (lf 105565935550638) (lf 1130512369261789222) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 828747003763834900) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 972878684649324680) (lf 9150539929242110165056) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217821735768159698950) (lf 1103509465208782916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 882806692369694746) (lf 129207851638955) (lf 129207851638955)) (lf 85770967367708)) (node (node (lf 4362346527) (lf 1130491476527284232) (lf 4362346527) (lf 4362346527)) (node (lf 14765605004) (lf 5903651732698609958920) (lf 14765605004) (lf 14765605004)) (node (lf 16712130743) (lf 7969903258232626429990) (lf 16712130743) (lf 16712130743)) (lf 1035937874786959432))) (node (node (node (lf 1269899) (lf 1035913683047989276) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 1130534358420930582) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765561280206010400794) (lf 8781623031379431981064) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260711) (lf 999906875724660804) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 8043735279319965663286) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 1130512369530224682) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155989721284) (lf 909828289731313684) (lf 134155989721284) (lf 134155989721284)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 9150539933640156676168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333745223) (lf 134705744511056) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 7453277327278972731424) (lf 16040943823) (lf 16040943823)) (lf 116559776407636)) (node (node (lf 1017911383730471075) (lf 1130514566271811592) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 16040714443) (lf 7453205256490795139080) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 1071961176328224810) (lf 2056411) (lf 2056411)) (lf 126452897726550))) (node (node (node (lf 385041) (lf 116559775957050) (lf 385041) (lf 385041)) (node (lf 1396180759362289686) (lf 1130525562596212762) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853205) (lf 7453178237092054122508) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 8191327257303536304202) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856606773254) (lf 125357210992698) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1130525564072607792) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 7453205264187376533526) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 103914386186381) (lf 1053967671358210132) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514274869385) (lf 5903588682303826657288) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 8191264183819008819232) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105562176487482)) (node (node (lf 7046750217) (lf 1130491476795719692) (lf 7046750217) (lf 7046750217)) (node (lf 14698569923) (lf 7453250292487068925960) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 107764891713604) (lf 3227907) (lf 3227907)) (lf 1117019159478976523))))) (node (node (node (node (node (lf 1161964988953346054) (lf 94568469446684) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 12544200349672429731908) (lf 7231916385199915925512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3318163) (lf 122058542874718) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 954868685662224448) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 1130494776672829472) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810589) (lf 7305631306099873546252) (lf 1810589) (lf 1810589)) (lf 3440955)) (node (node (lf 10671546515) (lf 981894675969933370) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 134703329247300) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 7453232285785140805654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 103914386137229) (lf 1035947767908483158) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502109321) (lf 7453115184498247565320) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 7453250308979743342630) (lf 2007219) (lf 2007219)) (lf 9060401210))) (node (node (node (lf 7158066364012550996100) (lf 900805692213379100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123788) (lf 134700107169812) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151174) (lf 891817188951375880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 999910180299456586) (lf 3326221) (lf 3326221))) (node (node (lf 3288473613) (lf 1117009267364134996) (lf 3288473613) (lf 3288473613)) (node (lf 172627285393450) (lf 1103509462792863776) (lf 172627285393450) (lf 172627285393450)) (node (lf 6376104025) (lf 999903580276899852) (lf 6376104025) (lf 6376104025)) (lf 3260743)) (node (node (lf 14563942549) (lf 1117021358502264890) (lf 14563942549) (lf 14563942549)) (node (lf 15369543813) (lf 16443228240) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425608) (lf 6272613645666841002010) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408255)) (node (node (lf 12819112095) (lf 1117021365750136938) (lf 12819112095) (lf 12819112095)) (node (lf 14698504387) (lf 6124994647185017716744) (lf 14698504387) (lf 14698504387)) (node (lf 991351) (lf 909831589474156582) (lf 991351) (lf 991351)) (lf 125357211607104))) (node (node (node (lf 1122313) (lf 900805693153017884) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1103489670912180246) (lf 16040452267) (lf 16040452267)) (node (lf 14564368585) (lf 8191246156226359771144) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 999910180702109770) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 7822284278442500816950) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1103500667102363686) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 7305631310497920057364) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 50029725442067) (lf 1026940574693539904) (lf 50029725442067) (lf 50029725442067)) (node (lf 1035937878814244998) (lf 1130525565549002822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444022773874507946) (lf 7453376403172240179226) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 125354795655196)) (node (node (lf 10805829789) (lf 1103478674856214536) (lf 10805829789) (lf 10805829789)) (node (lf 5436465223) (lf 7231817306008113594376) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 1044926379995037734) (lf 206716307161192) (lf 206716307161192)) (lf 981901273039798283))) (node (node (node (lf 147335631970314) (lf 8634058096983858167836) (lf 147335631970314) (lf 147335631970314)) (node (lf 1466419) (lf 1130500273828397082) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 7305577262904345001996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 999907975236288582) (lf 3244331) (lf 3244331))) (node (node (lf 10537312403) (lf 1035927976699150390) (lf 10537312403) (lf 10537312403)) (node (lf 869298094524989600) (lf 1130522265135022122) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808136231) (lf 891794095449096212) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 18143888187405) (lf 1117002666804428872) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 1103509466550960216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927409) (lf 909831589071503392) (lf 16040927409) (lf 16040927409)) (lf 126455380754443)) (node (node (lf 127005875298467) (lf 1103503963624030216) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465225) (lf 6494001586253917896712) (lf 5436465225) (lf 5436465225)) (node (lf 2007261) (lf 909828291610361904) (lf 2007261) (lf 2007261)) (lf 125358956437594)))) (node (node (node (node (lf 1335429) (lf 125355869569052) (lf 1335429) (lf 1335429)) (node (lf 96218878664867) (lf 1103500665357533196) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510599237829) (lf 7969786148149640167432) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 909834889216999492) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 1035933478955040832) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 134702523744288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 7453232280287582666764) (lf 778331) (lf 778331)) (lf 3375425)) (node (node (lf 10805764245) (lf 981901273039798330) (lf 10805764245) (lf 10805764245)) (node (lf 178126521434181) (lf 138002266783818) (lf 178126521434181) (lf 178126521434181)) (node (lf 8121032807) (lf 909828289865531414) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 8117414157133615939724) (lf 128658162139222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972888033719779464) (lf 5534689829625983565832) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 792724799251415078) (lf 2023603) (lf 2023603)) (lf 15301959738))) (node (node (node (lf 10000375941) (lf 125354795024412) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1130488178931875862) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 999903580008464392) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 130854232637520) (lf 3260687) (lf 3260687))) (node (node (lf 5435957257) (lf 136350985551958) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1130496976098770982) (lf 12953559213) (lf 12953559213)) (node (lf 6376005665) (lf 7969903243938975268876) (lf 6376005665) (lf 6376005665)) (lf 3162443)) (node (node (lf 12416458889) (lf 8486403099391829803072) (lf 12416458889) (lf 12416458889)) (node (lf 47833655337027) (lf 138004280098920) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930565173291) (lf 8191075029336124031002) (lf 59930565173291) (lf 59930565173291)) (lf 105562176487435)) (node (node (lf 14966579355) (lf 1103463281693196296) (lf 14966579355) (lf 14966579355)) (node (lf 14832722117) (lf 855766401699463176) (lf 14832722117) (lf 14832722117)) (node (lf 974951) (lf 882796791798988838) (lf 974951) (lf 974951)) (lf 954873081225707592))) (node (node (node (lf 900799099506311300) (lf 954848888681562140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 1130514567211335702) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 8781559980984648679432) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 999917877283504216) (lf 3375389) (lf 3375389))) (node (node (lf 10403094675) (lf 900819986804178998) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421873) (lf 1130534359494672422) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 7453232284685629177876) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 120407194837147) (lf 1053967670016032832) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535120453701) (lf 138002265931850) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 828753601639006240) (lf 61030076833871) (lf 61030076833871)) (lf 1116978478555529244)) (node (node (lf 106113677893777) (lf 134702926200840) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989323) (lf 7969687068957837836296) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 8781650069469870669862) (lf 136905775325369) (lf 136905775325369)) (lf 1117009264881107028))) (node (node (node (lf 11611021453) (lf 1117018062383415324) (lf 11611021453) (lf 11611021453)) (node (lf 12282388643) (lf 1103489671180615706) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956382669815962) (lf 7453160222693544607756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 8781623065464292442182) (lf 3309873) (lf 3309873))) (node (node (lf 14295474325) (lf 8634058111277509328950) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 138001058758704) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 8781559987581718446100) (lf 131407277777123) (lf 131407277777123)) (lf 3244397)) (node (node (lf 10478164982626875768844) (lf 1117018065336205384) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57730333810761) (lf 1103509466953613406) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973810352) (lf 7453376406470775062560) (lf 15973810352) (lf 15973810352)) (lf 900819990092513334)) (node (node (lf 1035927981531652230) (lf 1103512759717183496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 7305658325498614562824) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652382) (lf 7305793455477668479024) (lf 210014640652382) (lf 210014640652382)) (lf 1117012563684425818)))) (node (node (node (node (lf 1335431) (lf 819740897981153308) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 1130534357749841932) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9002984002601856041108) (lf 882806691161735176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 1071964475802632260) (lf 3227913) (lf 3227913))) (node (node (lf 1695879) (lf 109962706206792) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 1103490771094913056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 7453277316283856453644) (lf 52232909938767) (lf 52232909938767)) (lf 3547567)) (node (node (lf 10805764233) (lf 126450683002938) (lf 10805764233) (lf 10805764233)) (node (lf 15369543875) (lf 134705074077790) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 909831588400414742) (lf 136904835916005) (lf 136904835916005)) (lf 3219847)) (node (node (lf 2214846491) (lf 1117021358502264918) (lf 2214846491) (lf 2214846491)) (node (lf 1044953874296242312) (lf 7231790284410349322248) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795)) (lf 136347495383051))) (node (node (node (lf 73735) (lf 7379562406379015110684) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1130494776001740822) (lf 7449468971) (lf 7449468971)) (node (lf 5973401673) (lf 882780299124572168) (lf 5973401673) (lf 5973401673)) (node (lf 3195157) (lf 891820491110137924) (lf 3195157) (lf 3195157))) (node (node (lf 9731940489) (lf 128658162679914) (lf 9731940489) (lf 9731940489)) (node (lf 106115691372719) (lf 138001058676774) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585318751787155488) (lf 8781623033578455236620) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3293515)) (node (node (lf 828750302433935496) (lf 1026937276158607424) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 98530627489893313900199942) (lf 1103500669115629636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 765696604417376282) (lf 58830516477995) (lf 58830516477995)) (lf 94568470110236)) (node (node (lf 8191210140627843104918) (lf 1103466580228128776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14765605060) (lf 675614716265152520) (lf 14765605060) (lf 14765605060)) (node (lf 7986798647) (lf 8191246172719034187814) (lf 7986798647) (lf 7986798647)) (lf 125357748445256))) (node (node (node (lf 352267) (lf 8634031075386093895708) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 1130525562327777302) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955625001034) (lf 1071931485487497224) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321))) (node (node (lf 12013756563) (lf 8633977046484216512566) (lf 12013756563) (lf 12013756563)) (node (lf 106115691323553) (lf 138001461362730) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004484) (lf 7453277320681902964756) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3440987)) (node (node (lf 8043492070650799079562) (lf 954873077937373256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933703852103) (lf 134704670638160) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927727) (lf 747685504442744864) (lf 7449927727) (lf 7449927727)) (lf 11543199755)) (node (node (lf 15235080355) (lf 1103490769484300296) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 909831589742592042) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 119852807929867))) (node (node (node (lf 6346382602072256233604) (lf 981884785868357686) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 137999044706330) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 828747003226963980) (lf 761941) (lf 761941)) (node (lf 3506485) (lf 999910174259544138) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 9150620988537844842550) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1130514568956166192) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 828747003898052630) (lf 131407277777063) (lf 131407277777063)) (lf 3309935)) (node (node (lf 121506840682651) (lf 1026940576035717204) (lf 121506840682651) (lf 121506840682651)) (node (lf 99135754527523827993837576) (lf 5460866824533992112136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974899) (lf 8560181050895361425440) (lf 974899) (lf 974899)) (lf 1035927978913873974)) (node (node (lf 860199) (lf 1103464381473275916) (lf 860199) (lf 860199)) (node (lf 14698586323) (lf 8191102041038283653128) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 909823887121399856) (lf 3187075) (lf 3187075)) (lf 136354743804024)))) (node (node (node (node (lf 1597579) (lf 8043600157037493141532) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 1103475377126588436) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 1044943977549987910) (lf 3195149) (lf 3195149))) (node (node (lf 7600842271574581133446) (lf 981901278542774356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 137999447359520) (lf 16711622839) (lf 16711622839)) (node (lf 14967062686) (lf 101164465651724) (lf 14967062686) (lf 14967062686)) (lf 3342661)) (node (node (lf 14563860617) (lf 1053962166686400570) (lf 14563860617) (lf 14563860617)) (node (lf 125908377215173) (lf 138004682702958) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016101) (lf 8191246163922941165590) (lf 16712016101) (lf 16712016101)) (lf 3441021)) (node (node (lf 6375596059) (lf 8634112174264247173210) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519692063694858) (lf 7969660047360073564168) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2040053) (lf 972878685722574886) (lf 2040053) (lf 2040053)) (lf 105558888153099))) (node (node (node (lf 1122439) (lf 1026926278626246684) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 134702523662358) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 8781532959386884407304) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 108864402489414) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 900819985864540214) (lf 11879456905) (lf 11879456905)) (node (lf 105565935550622) (lf 1103492970520854566) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913024067) (lf 7305604288900155785236) (lf 6913024067) (lf 6913024067)) (lf 3342673)) (node (node (lf 972878685320429704) (lf 125357211172928) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 113812943986883) (lf 134703462613062) (lf 113812943986883) (lf 113812943986883)) (node (lf 1126030764498763978) (lf 909828290133966874) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 85767678558219)) (node (node (lf 2214830097) (lf 1103473177297993736) (lf 2214830097) (lf 2214830097)) (node (lf 120959836651660) (lf 6125012661583527231496) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577781943) (lf 8191264187117543702566) (lf 16577781943) (lf 16577781943)) (lf 1117002667811340360))) (node (node (node (lf 1400971) (lf 1053928081825906716) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 1130491477735243802) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 8560289124092278980616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 1044942872669454404) (lf 3309863) (lf 3309863))) (node (node (lf 1946329107) (lf 1026937275487518774) (lf 1946329107) (lf 1946329107)) (node (lf 869299194305118384) (lf 1130514568553513002) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 101165002522644) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 1286173) (lf 981894675970048072) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 138004279394384) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 104465953980448) (lf 16040943791) (lf 16040943791)) (lf 11543429131)) (node (node (lf 1368103) (lf 134699301863432) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 720650712538939400) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 909820588586516522) (lf 893021) (lf 893021)) (lf 126450683002891))) (node (node (node (lf 647185) (lf 119858310889530) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 1103509462390210586) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810651) (lf 693631313797922828) (lf 1810651) (lf 1810651)) (node (lf 3424567) (lf 8781623067663315697738) (lf 3424567) (lf 3424567))) (node (node (lf 10256777031044682629126) (lf 1053947873035026490) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 1130531061630828592) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8191075027137100775446) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 121506572230797) (lf 1117018066141511764) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906183) (lf 828739306377019400) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023669) (lf 8560199065293870940192) (lf 2023669) (lf 2023669)) (lf 105557411708939)) (node (node (lf 401417) (lf 1103473177566429196) (lf 401417) (lf 401417)) (node (lf 14698569875) (lf 765686708812726280) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 108864403341382) (lf 3252619) (lf 3252619)) (lf 1117019160754192486))))))
set_option maxRecDepth 524288 in
private def p26784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5430e4f8780b600a403b4f858bca178c014802b03213e0e31680809f03020419c862d1eff1c143524f7d8bca16542c4829505ce0af27bdc2ef08460cf27bcc5dd09493dde01082189eeb091410c4a8d942e2a327b9c53505de11541d04f4580ba3d127b8ced1168d3dbe06180c91ea229927b6c3c304a93dae30380808c07180c0404f698e0a1902337c4231481181e32087050c59180e301862e84ab020431882550c0e19ba7b2cf4314fa06845174f43833a067c52b4b7580aa015c532463d8e2a18f22ffc0390bfd2db67a18612963f108c0824aef8dea19322fbcaef03fe273215fc5e50bb60afc2fb805b1556092458f822303a6086258fcaab163e2b3e169828305792aae2fb8f65159e07d40f981f713e22c045ba803f0052013c7b0838b15562db42588b628c07180c32180fc9e970b1c7a3c27705792d560ce80fc942f05cc7ad45f78bee023415f8f67047e3d2c16045f7857e17dc2f282288c931c5c32545f7942e0afc7b38f61155602947a3823f00a617742ed8219004200947a88a8302c6019430e85f70c923da4160809b036a06c41d68b7314ba2d54064845502993da615f8f4b1ecf17941154f65857e1794043808905820974115806f057d3d8e38a86a08bf71c5c3154001829a192c32685fb0c0618ac35a808100020e6a7b0c1a7047e0b5c1604f5f8582027c7aec2c7078607140408f430ca93d6e2ee815980ba05627acc2c5047e0b9a7abc5950b12010402182951e793d5604382649ea7069c16a82c08bff0324040862b0c5a17ec2ff864b0c82053424580fe9ea306b479b4f4f8c7a1c5430946378e2e18da7a6c28305893d2e1698b1e89af176c02f84d69d7b018475e465f8c0e197a7a4c65f0102181c3184f458bba3d1226bc24504290afe26b82be9e8f06542ee819703322a0c52e860b80ba3d1226bc60b1e7a135a7a2c0d502b93d0e38a86289e8300bc03b4f3f8bba176c1e983cf16972d2c7688b549e7b024c04a82c489af182c79d8f3f049208fc5678b0103f227c479e84d7009d3cfe30582bd058a06d40d38f3f13e22c7c16981ff16013cfe58f8aab16e604d42568b6c9e77021c04482c49e6300fc79f460b8c1616242c08f31053e1752798c60b1e62174458f460b8ad214842b48f410bb622f4798889b1e8627c428a88bb097a16bc79d86e90c161ca42f84f3b8a1a3cec2744f438ed23cf479fc5e51e7d3d062868f31085e3cca79fc04f026a04c40438089017e0b9c1604f3d8b22160401684da9e770d6c5b14f338b4e17c474b85c49e6316242c08b6d1e62135c79985d316ea226c1b78b629e673cc42ed851f1e6622f279cc04505ee0d1a799c50d1e62135c5b6889b0a2a22ec2d784bd0be21ca430586e909d20d5c5b144d78a42135a308c7230c221c6638c85e089af16442c0831d09ad3cc67988f329e6f177479ac05d02b93cce7998b6d0b22162452e8f3516ea140c2ee8f37083e10845b98b4b036a0f7c2524f378a1e22b279ac50d1d37169c74d4f3385062c7a798c285163d10b62868568857f1774458848f16e606d4216809d09410af615f809905793cbe04d82c08d03168c18d8483082510b60da842d0589183e30786808c130aa434186850c221824383867d0b8e07dc13d41d783aa075c2ce4eff8b3e0a842eb460d8c1a1c42216c489085a22e42d38f2b0e4618443838efe9e5b0c1c1e04f2b8b4e17ca779cef30d053ca638486738e3a19ca793c70b0c163c9634982c89e4717dc77cc6b907d510b678f842f115606d42448f1b0946126c2d883db07c617742f987290c161b3c374842d08962262216c5bd0b3e0a742ea850d085a3be445a442d8b620ccc790842d0af203dc27484ed0a9a077c45b82950b3214fa790c5b50666109a78fc5bd1e3b167c14f85d69e3706d478682c09e3316f42cf829d0bad3bc62cf8ef08d1f18443474f17896a0fbc3718f158d8a1022789c5b30be53c46347867b8e4a19ea787c4850bd93c3604e84a29e17112c7764f098a4a15a2783c4810bd93c16361871d0dc13c0e0e082ca9e0303bc0c64eff915610e42e44efd88fe17b277dc1e304f51c06380857c8d8b1c343624ef98b3e146c2dd85d505a615ba77bc6c10da71c943694ef58da63bce39287069de3146c2e94eef81820992776c59f0a4a174a775c60b0cfe09f2774c6c10d971c9436546758e1a19d2773c26304b6027a752c5910b063a92772c2b10bd93b8e2418323076d3b8623f83ab076d3b7e2598edd8e161c343714edb8b42135a76cc5b304f53b5e2198ed587de101a769c3df1d6d3b4603083d905f60eb2767cecf18a20d646224ecf9d9231541ae8c429d9b0f7c0d9849c9d970abc2f64ec986de0d5c6244ec7808a0d0a762c6a71d871bd43214ec1808a0f641a14ebf80c2176c4f48ebd87b60eb275dc5690ae2090475cc3e3013d3ade0d4849c9d6b021404981d08bb3167c2ec4eb381320742758c03f017e013a757c03f0712013a756c6a10e2a1ae224fc9dd08aa27a224dc49f0136126a755c4871d530acc2f64ea78b261614752c2b11d47121c2f64ea1848e085274fc1d304253a7623984589d37171c74cc5f11d2f1c1c74ac7250e453a4e28984430b953a462d685c887f70fe41fd80269d1f09b41534e8d83a6090c0f84e8b88e6122c744c3f308ad3a1e21c84431255233e21c8443119d) (q (ReplayFast.packedGroup 6 0x400e8018feca00b18a404050039e7e15c27fccff315ad2bfe57f84f515e93fb67f681a50362400c7f34a879ff22a1a7facb3104722ae27b8cf7116a50e7e29a839e9fdb3fd48018a57013229147c88feca0073fd40da9001836629127fac1f51fe9135e12f84d69fff06a40da8a949ffb1c7437f857c9ff72cb47c88aa49feb3fd407b8099150e3e4455c4ff59fea06d40fa8ff9959612bc5624ff784be0b8a7facfe9037203dc7e281b69437286c56581b515713fce1178af096e7026c04c85db079a0f445a38b731fe313fc2b24a1b8bba176c50d4fef89be07aa7f6ca33095e294a79fc09b0132176c27b856487af0f5c79f4feb815602bc54f4fe9834606bc0d68fe7952a2cb432ec4af1651153e11a80570bb618bc32e808103ca137c2a785651e7e2dca7f2c23f1ef917ee00380810bf617e27f1c6dd0cd53f8614289969fbf09042b2469d8e0a1a72355c68d0d553f7602d85db043a08527c4cf8901013f6e31580809f4f09042b4415b8bba3e9c07e805d0186056a7ebc05f1f913f4e7e582cc9fa302ec1324f25806e028c032804912ab185c3104927819203f2441c47307e6122c22c470b835a1a1611f82c08d0701d411445f78e161a1450c805d0346285c79b8021124e011c2c08f450bee176c441868305362242385ca191e8a01742c080470bb61c2c0d18f37142e00842fb8927110622f4341829d1121249e2f285db045608a411d821891ff0aa42bb85f28bef16542c482931ec217da385c5811432011c7e7829f0536176c4aa8683124d1a1610181ff0b0228640238fcf0536176c4c986850e1609ac3868f2511fd1a1610185811432011c7e789930e161c3434987090e3a1a140ff829b05923f427e4c5db1f913f462ed82a911fd1a0e13582a903fe1a0a7e7cf450b2a162409b89f905253eee3938f538e3a1a1232bc037015606640e280fd1ed2195a53dc6f50cd128667e88a191ea629ec4dc4f538b023d4c53381f91f9d29ee09581231fa629ea7a9cfd71f363f5c2c085950b123eec7eb8fd11ea628627ecc6bf0d1a189a7ebcfd71fa228640968a6a9faf29b453d8f61047e297c16081b5095a29f27eac66b0dba18927e9ca770962297a7e7cfcf14d53f462c08a6b1fa204bc4dc8a6d05063d847e34fd194d616047e88f93050a29b27e8ca6d1fa2299c2f285e301ba0634535858105363f4c4fa80bb04ee0a0c142823f14c628bc132803b1f4e08743218a6516ea1bd411a866904193f4e2ed884310661a3e135868e9fa316045358a6d03e60a0c5314fcf94c60a0c5364fcd9ec2299a7e5cfb90d253f260e9824304313f1e53181f914cd3f162ee849a9f8708f40f44fc18b8e3efe2f087090e3a1c6a5b6c08116da01227a9c5e50226043c170460d8c1a1b1a4cdcedd096916062c0899b0bba176c48f848f09362cb24cdc581133606b4162898f847e263a4cdc5dd0bb63d4c48f499785a60af22c0c58104d60aa434586970e5a176c7c388e89327169c2e3498f849a15b236ac7270c131c7436a45818b6609b430482a90d0e1a2c38686970cfe1cb413d81e30b02265c2f945819e2616042c8898f1f7e17742ed899f0932264a4c7c5dd0bb6266c24c898e9f7f145c26c46098b6609b43044fbd83e63b624cbc5db0bba268c24c89969f770a6c1494fb98e1a1c2a318c63101013ede5368f4514893d4e24d8f529f6b29047a28a6a9f671b44373872a8d871c743614fb184d609d27d7c3ad16493e6e1698a6a8d1f0aa4341c2c90d1e1a0a7c3c5b1092217ca7b7c05d0bb63dba7bec1ad05893dbe10b82150042026479b4f53891e29f27a2c1ab1e893d4613682a88e471c943918f2a84a7299429a8a74840b3eac102824f0bca16542c4824d04a60b1416082e71ea20a5455b81f9022e273224fc49f13713d461268253058a08147ab84d70bb60a347a9856503d60f0c1f180211ea22dd47b282c5051a0b041638a4100722b54589822f016a09527a9c4f71e83093c2b84253849a081426b824f0bca176c04d8195035a06c40da81a70aca2dd41738f7d09fe0af413b8f4116162c641e9825104a62904535842301923e627a0c5dd1116222424c8b18963f08bc1188aae95bb0f8c2504aa980722ba456e8f6f03422c7a50dc3d3079e3e6a50ac1b1050a0b12500c0b71f0d27e60678f50840b093c0f9856d049a3d4c2f285e30bb63ebc7d6809b035a1594102818d0252093c2b6824d0bb63eb404d8565040207fc4f684f7138108162a58205102a080474d42058136021c04689f90252286c5008a1502c62a1c4de84f7040a2aa250aca63137213dc1028a80940328044d684f7040a285250dc087011a3d024fcc5e30bba176c4fa8077002200c41d683b693eb286c7d889f502c227e27d8c16702c6286250dca1b14be05944fe4faf85420a7c15e4f6d8bb63db42b24fad858a0a6c1604fab849e15b254dca9b0332293a7c9cf93145e065c5194fa9832a2a2c0cb819914ca3d1451d4fa781fa03240628a189f4b083404085fb0cc9198e38a86629f4717742ed8adf1da22b727d0c4e703c93e7e382865a9f3b195c30bc7050c2d3e6e5608ed115793e6601c80810c0e04127cbc7250d053e5604d82c49f2706640ce8a5e9f2316542c481a71ea60a54162461f8e2e187a308c6110be53e3e5a08f8b16b53e3638b86649f170f7c7bc4f898c52) (ReplayFast.packedGroup 6 0x403c2b64b47891e2c8659081f915f92c860a2823f16420b0259dcacf16252cc604086290e2a1ae454cc35b07d529c615f8b3085230a6408c82908cbb08f42b646338bba176c247863300c23b441ee83ad168e0ba417c8b3b06aa2d6c32e83c7015e176c2b284df07d63ab45a54633891e19742478b5b028a18cc5388ae915323d0c0cb8b2d154a0b147b0828d15fa07e45654a998bb6159426f848f16a6051459682c515322b645a38ff109ea2b2c0fe8b7095b30f1401b82ef15b12d2e01b8ad986b60ce2538c48f00be29c2319c48f16b602441f08b47165a29c45748ad90c663d0a56cc14505820d6c2478b53015e015401b8ad9045e2bf4590c2d316312b661e28a4c953309dc5a983c5015e015401b86a50d4e1c1437a862d0c86020411a8acb051a249c4834a719f9207d45654a4d81023c8c3144a05815a028c5024a498ae22bdc27b8a1583f22b0248ecee705a63d5a350c5e3077919761268b2c8c67285458c455380be176c1238219004a17741ee83ac86873fc45a04147815e2ca20a2c145015e051c0d38b28828f3fac0a2cfed1fd2026c04c85dd0bb605140a38a731da23fc479f4147828a3fa47f68fd716ea065404d8099006e051c1a181a703521a8432e80810c561c5c3588b231fe218ca1a1cfc51fda3f5c1a185530132026c0a286a1057e08dc8018acf15a90d0e2a98fed2006051432e81471fd23f5c5ba8195006e020448e8acf057e293452485db0bba3b447f48fed1fae2dd40ca8037010218ac38b86b10c521c54309814706863b1458743438136024c01b82e906860d340244a4d828a2c2a524cfed1fae2b5248ec62b0e2e1ac45ba86338bba176c1cfcad716622c8c768839f1649052e3198080828f05140a381a70352052a483ca5708aa293a350c20b046e2c8c7f88b3084173f5c56b41b7878a2d8a0a3cfc5028a3fa47f68fd716ea065401b81470cba1a840db8907057e08dc04086290c5a1c5438286550c82082c48e8a5716be2a9248ec20b1fda3f5c0a281471fd21a840db8907057e08dc32e8b75032a17742ed8455123a3b442ff8a4e923b05147f48fed1fae2dd40ca85ff1499082e0a48fe91fda3f5c5ba81450cba065401b81470d4206dc48382bf046e020431587170cca082a483d0031fda3fa40db8acf028a026c04c8ff116151a860a281b10295197604d80990bba176c32e83d7168e2dcc804465d9fe22d1c1e48b408c9717742ed8b4a8aa705147f6809b01323fc45a38a99095e2d020a5c5dd0bb62c8c5968ed108aa2c920a3cfa308aa2ba20a2cfe91fda3f5c5ba8195006e197435081451506299453882370101051632e8fed1fae17742ed814b028a051c48f8553036a2b5c5988b210a6a2c922a9c5dd029605142ed8147123e3dcc32e832d1fd216442c481b7057e153448e90150a021474064890706b6294a0a3cfc502963dcc350865d1fd23fb47eb8b75032a00dc0db82bf028e020411b8ad9019228ea0a3c147029629220a3c14b1ee61a8432e81471f5e06d456c901282973dcc32e8fed1fae17742ed81b9034e3ffc56b8b31164229142118b250a6a11544c44145828a3dcc350865d1fd23fb47eb8b75032a00dc0a5864b0102405c2ee85db036e154c15f464b9ee6400c7f48fed1fae2dd40ca862b0e2e192c0a680c9201a29120a5c1451ee61a8432e8fe91fda3f5c5ba8195006e052c7a5808115b2405e0da900195ae08dc5984ad99fda3f5c7f481950136023401b85dd0bb606dc15f823714762ba4211845520222b7c32183ad0dea0ba417c86a7066e0d5456c4f4b8bba126c524c62d0e0a190431487150caa3dcc8018fed1fd2065401b81b7159e2a445248b5f838a3d2c4934a499ee61a847f6809b0132024c04685dd0bb6295c22a8a4f075a2d7c17c8a489ee71a8432e8fe91fda3f5c5ba8195006e03dc0d8900115ae2cc411b80810c561c5c3588b211ee62c92590cfe91fda3f5c5ba86a1032a00dc32e8b3115ae08dc040809b0132024c04685dd0bb60eb45af82f9164105160a48145202b3ebc0da865d1f5e0afc0d88fed1fae17742ed90130aa708dc51d8ae90846154c4c450139f5e06c48018fed159e1a847f48fd716ea065401b80810c5a1c143208a412022108c58c4faf8d4219747f48fed1fae2dd40ca803715ae2cc411b80810c561c5c2fc86651f5d082e7f48fed1fae2dd41054a718d4219747f68fe901360264049808d0bba176c79f83ad16be0be45385011806e03fa7f7c423149d3cfe7f68fd71fd2094e2fb825315053b1629a83a096bf18b438286a505d2009401b83551fde0ce252dc27703d11a8632e83d5078e2d8a32ec65d07a60f1c7e28b5a8cbb400c7f68fe90cba29b45678a6a8cbb026c2ed80990aca137c7f68f3f032a19745978b5f036206d41ad8a5b1d8a2dc232ec09b0bb602642b284df006e0d8432e8fff20222a5459481a5148a108c19d8f230d4140468018fed159e069c5484fff9ffe2cb40d38aa48cbb177424d90031fda1974596900f959e2c6232ec3610136176c04c856509be065432e81b1201e3b160648ec4a01f06e48018fed1fd206dc806cacf1481402e30b86bc9d8b00dc21180ff1d8a0cea7f8c5db1fe140267688b52a00f108c7cc4faf9fda3f5c56b8fe916ea026c04680370bba176c003820d05d214d47d75003a00615b2800d0011659))) (q (q (ReplayFast.packedGroup 6 0x3f3452f4551828e05142ee85950b12176c2a8822d05820b1416382770caa01747a28f5b02ba3e4414a815f0042030c169821915662a4232ac147028a08b4160810514c608c47cd8a668aa319540a381050bee249c2a882be924f19541e181471f46176c126856515fe0f345244655820a17dc7d181470d7218a4122824d151a0afc5678535142918a62ee805d028a057406180211eb6057c7a28147006e176c16082c51f22086416382771522015c04086290c5a1c5438286550c82071407e8a328d733e8c0828fc6828f04140a280370bba176c54a8a6d1f6e01747a2815d140a008401180c3124e2c9476883ad164602741e183dd07b6051c10c9001165a015c0d086b90101249e0828fb714da177402e814502ba030c00a8021152a28142fb8059124e2ae47eb8ad71ff214d4538824b14822a640d08b2d04170f8c1054a99806e296c0404a4187860f345204a5b806e18b4382864114b603f2493ca95124d297652e856c8d7300dc314862d0e2a1c1435c86411532294c8018b5a94bb0f7410541b787a206da522ca4514b92a3657b8ad10a6a2c02502c145015602b45468a04952b04142fb8145006e17742ed8b2f14da3edc538805d02ba008c54a8057046e14d45928ed1075a2c8c1e183db0d4a2ca4596835b03422db254ac14704762b5a358c5e50bc617743584253820a094a548ca3b0cae2a2a527c4fb0ad1291629a8a3a931312444c346b180ba3d6c0ae8015019e192e325809e8d4b04140a280ab014602bc54f8a0d142e29da325c0bb0182064a1cfcf630c25051e08281450bba176c5368ad700ba051a1a1c105028a17742ed8a7515be051e7bb815c820b041405680af15f6051c08280ab1521051e0a381058c960e7c08281450bba176c1a18b411da22d3c1e78f8e86870d0c1cf83c3041604141e683d3169e2d4c5ad439f86860e7c2b646339da2142a1cfc633073e04141a18145049a0b14352822f0d6209dc02a8ac5051a082c5298a45149e03240ce90068d6307e41cf46a5873e0414571805f1f9207e4562464b868615b2319c10516510e7e082834315f5041608283c707960f147b88b4b0c9504161a1856d020a0d0c0a2839f049a0b14319820b05061ac2319c3430c662bfc1f08abc8c672bd41f08b7115fd0e7e0828343152a082c1f08b22820b0d0c2b6810506b60d0c31985dd0bb6152c1cf824d0aca15c428e851b0a1a3a6c4b5439f8686041454a820b8bb62d8a082c3430ada2b5404e814507c604147f88f231e8504161ee83e315aa3f5c04e835b068618cc0a280370bba176c10582c1058a0b1c13b8283051a0e7c082822f155226241048912820b0d6c1a18055006e020431687050d4a19040828aa916322b647f74aa995fa108c51e439f865a2ba456f8a3b05de2aa421186470d560cda105c35b0686015401b839f04162b52578cff51d5a2aaa559cb1f046a2aca56cc055006e020431687050d4a2b6426f8f6c95ab07fc1a181f515652b3e56881f9155d2a561a18ab9124f07e457843d781020bbc493439f9fe629321a1c1451f4608f41cf83c31ef22b3c1a183d715292b3e7bc83c307a62a562ee84a116b529161f08b40873f0e7c7d18b3b1489293e1f18b5a948b0e7c59449279e9618aa1cfc9271f46051411e82c1073e18cc2ee891d04be1d8a520cb711645249e1cf81450bba249c2508b2c924f0e7c7d1823d008605142f184af152a030404f866f80b601841de439f9f4608f47eb8145073e3d841628acf1e7e09dc146866f0d620afc02a803715aa08dc040862d0e0a19044938a408d630f84585466f873e3e8c0a2823d058a0a347b08f3f159e3f5c2ee86b1057e19bc24d8b20820b0cdc00282ef020a293a337c35b0c66015401b8a45046e020431687050d4a19bc2ee85db20111ac61cf8fa3159e0f8c58c839f1f46051411e8f611e7e3f5c3198055006e17742ed8a450d6202047c58209201b12444c44f8b8bba3e2a358c3dd073e3e8c0a2823d058a0a347b08f3f006e18b438286410d62293c0649003884603fa358c62b0e2e1ac43198055201d29162578a8a873f29141cf8ff107be2c8a1cfca451f463f5c59790010c66015401b85dd0bb6020431587170d620e7a522cfa3028a40340ce9003148940367d18fd7165e40043198055006e0204806862b0e2e1ac459683db164a403e177839aa01b0d6c5978fa30c6601540a28037010218b438286a514e24034801d003160940362ee85db148a108c804c9890a9a0cea801c04305123f0c010810c9fe3067c5964b2f8ace080c5974f7987860f1c7bc8f709fdb14d456a4a91828a08fc16082d31ec22a427d1cfa3047e051416082d303ea2ada7f5c6a31fbb1c5c3584faf80be08ec04f4fa383ea2ae27b8c5dd0bb60f241e28f709f1712444894f7384c2027a7a5c7170d620e6a024c0370091181e040860701fd2bfe2ed824d0aca15c428684f515fe2af60fc8abc9e7f050c0cb8f93152a3c8e14682c49dcf17742ed8ec580c20eb2756c23304722aca5bac06307792dce021823d013d2d7e2c885890bb62d7a5b1c24b16c52d4e1ed814516a62b140fc8afa96e3092c7f84b538b2216242ed82410aca3e2c5a94b638aca13dc2b84b5f848215945a9c5670a0d18ce7e28632969717740a28adc96432c845a54b4784763f72319c633091e2cb45a38b4b9596) (ReplayFast.packedGroup 6 0x3b0235bc0431d191a8608289f08cd704144f44665820a279232dc10513c1193608289dc8c8704144ec4641820a2752317c105139118b608289c48c5704144e0454f820a26f226bc1051369125e08289b0874304144d6434b820a26e2105c10513d901960328da71bda082c08e8e0086871344013418b855e088a0c4c18b0bd6062219fc33f02c60584634433f9912059466442a5823a34fa032c2a51b4e37b46a28dd71a2e08c402a83111ace02c419f8ca502c6083433586dd0c4a019219fce01005202dc6a280c9033a0154118803b007e083433387050c8207ec0278e49026a0e0c07f8e45084238f2188c12f1c010c160978dd285eb04a466042f3825e34fa040c6670cca1c1438b86410c56020407f42bf808a0d2a040c49701010a966d38ded041707e4614415d8352128a0adca7b0c9905162f582de80031a942ca858900023d1438540018d4a000415e84d7000205740a2815b0d4a265c11f82c50bba176c47789cd005206d479e8f3b1ec2013c15f820b133e078c543420b8b22162428183ad0a15056e0ae8a190d4a08fc000815a828b057450c86a5047e000416281b50362265c7b085e50bc617742ed818f028a219c80682a4828b1a9416281b5028905763528001132e27340ae80291e7a3cec027820b057f1a9411f82c50136178c5af837d076d082e7f682be82bb1a94000899714d600042f285e30d4a3d840c7815d047e0b140d881b5057a177412f880d04160a967fd81631425082e2ee8209892222a20aec6a5047e056e16281b5132e0512000c6a5047e16542c48001052a06c416084d702b600042f183bd0d4a16242ca82951eae1a940d8823f017e016c04f80290b2a16442c9804f03ba0424013833f06220c120adc9cd00030d0c352823f05a60b040438093011a3f842f185950b22164c00086a10052013c09481dd01b6009c18883b6800309dc00086a5047e0b4c16081b51ec23f847c989d100b204144e089e9138a0f3c11a820d13fa1992000c3430d4a08fc16982c1036a3d847f08f9305e600040ad82350412298c0ae8aca82b71a9411f82d30582026c2f18aaf04722aac5af820b07790006352823f05a60b047b08fe11f260bcc15281b50136016417a853515562d7c105892702b6297c7ff812901920f3c22a89f50001082e352823f05a6082c160415b81363e4c4e885e50bc6063c48e812902b6190c37a862f0a9e286c04042f595162ba409a84ad15cd0bce08289c1138a08d429a862d13e10a96352823f05a60b040da809b1ec23f847c989d1049e01642ee85db146e28bc5198a57120e0f3c1a18a3b142a08d44a4820d123e199c33582a505921c1436e86910cb61adc38e81e507421bfc2d782f305ea15f250ac0590bb628ec52282350aca294c26f80b31e920792506c0c501f9273608289cc93a300e401d8a368c5b016401d810513c2051c1e280810c5a1c1432d81e5048204142ed84df0aca159c1f089ed09ca2762352cb050d4a2742502c10901b527f638b862b028e02024e8cfc51fcd249e48e8a9f015227f248ec0b3014a283235cc3591f011ac602f8ea08d4b041409789d08caf091c2b24655805218a628e804e8bef18bc040455183ba009a105c029010e024c2f1820a875b0e0c0274343968e1a82129cf8900cd082e1db837d009d073e08289d082bb11547c54147820a26f405989e0828b115458c4105828a051c1a1810504920b0416282c704ee0a340ae81cf1ec23e4c2a883db0d61073e0ae8a5d020905760a38105028a09241628283058217940ae820b05ce285c7b38205020a051c105856d028a057402e824900863d6c16085e5058a0a0c17381cf013e0f8c1468343147a068457e420b82ba051c082814504920b14146827705820b1c7eb8f610d6219542a883e3057d05760a38105028a0924162828d1fae0d0c7c98f6504a63d841054105828e05142ee85db020a018435c8f4502ba008c1d6809d07b60b041628f91058e09dc2a84105828e05142ee85db0d7201740ae80211eea1ae40a28f451f46051c08285f70c520afc5468655142e3d9c1024655868604142fb8fa90a6a2a6a314c147028a3d142ee824d05820b147c882c704ee2b742a8c5dd00ba05140ae80c31eb6057c7a283430aa2195c0d08aa48aa328cc0cd8a5686870d0c352855114ba051c1a186a50aa2051412482c5051a09dc16082c71fae01842ee8f610c523d6c0ae8a050d62057c06183dd152208dc15f4629828a051c35286550aa30d0c03081450bba176c7d186b902ba008c1d6809d07860f74578862886871a940a38551028a0924162828305823f5c2f28343123a3d6c49381cd05cd249e48e8145028e0b140238f611f9d24760a38145058204142fb825314ca08bc1048a671ec2249c48e825f0eb1249e53b8a5f07c612bc53e4343828e15440a28249058a0a0c1608043006e17942ee892700ba3d6c0ae80c3140a0b9c0e7809f07862854040805700b20d0a50ac147028a09241628277006e18b4382864101fa051c0a28249058a0a0c0828fb4940b177402e814502ba030c0108f5b02be051c12482c5051a09dc16082c71fae010c01b8f610d622a4404583c300ae3d7c0408a5b1465249e0a38551028a195612482c5050604145354551828e16542c485510caa3d14502870b8e163f9416982948cab02b40558147020a)) (q (ReplayFast.packedGroup 6 0x3fc6b18e27083e0584712812b19b919a6014823f046a00ec094804f026a279410640818cd22bbc0648081029929ee0cb819d19f9279633686bf069a016c01f805713ca33f46bc819d07d629b41e481b51af929de08b8a5f025e343a52fc1a705ae08fc11a82bb04ee297c4834a6d807e015c02d809f07863e92535c23500761bf452fc63f1f1a0832152c2a519f126b60948d3e8de711cc37947258482099238ec311185238046b381351c8a12c472147158792388a311c0651a66361c3118bf10e4a323c38a89ad046e370c051871d14bd299e38e8048935b361c699862317e21c9464787151359297e02485671b820dcc6dd471582c605946aa8715199d1c963118bf11a6601546c380650e4a35540cb80ab006e080c52f8dc08e4b2b0455f87170e49297e2b38dc31b7608dc1e58fa48e4b01946cd80bb05ba1c946d34a53836a0aea38fc2210bd9188e699806514a61c7c6aa8d9b191e02940b18da7047e04d408e8dbd1a0e12b40348dbf036a188a529c0651a66361c38f8d551b36294c6d34a5d836a290252dc2eb066d295e2ae809e94a7016c0948135023a294c0598dba94a7341c01c8dbd017e00fc02a84ad1b7e06d45208dc3046e279410642f5856608a2032c2f500ca379a524c0cd021929161ef82be9483093475c4a3d87be0d2251dc4c50a89283631c862093e318dc07249e185ee249e1ef8ec680cb07cc03242f593e20bd46c68d3b1ba2325c11a89271aba058c0528948924f34ec64b812f1816249c0928cd6924f059406380a3023204cc6868df9033a249a4d6c0a312910bd64f8806513c226b450682311a6a31f417a80b102ce25224d6c1f9135928de13582a6935b26b45fe81351bc212c46ef49ad846226b2519c483082926b64d68a33170d26b605889ac946732b409a84b1195d278603289e11a5a04bc506c1f9179527c64f88a0d1b1a07d46054a2f8d220b2250dc0ff14333b0c3004a178112021c1604a1585ee3b1a509c2770545283603289f103f227845e549fd8b3e17b231ac0ff0c7a18d2032c0651a6527c64f88df7025e04d46ae84b11bf127c64f889f59bbe04bc09a8d5b096237824f8c029016e015c11789e11a66352401d80b5009e04bc08e8d2d19f206641068f8d03f63f6c6a683c70706351a4f2c19713c927b620280e4814f0f0c1e483c7079631346208c4f036a011405349bd937a06d473b448d832e19a47c68aef1fb605341e1844f091a31344f4c1b5093927963348f8d15de3f6c0cb89e502c2031c0a6844f091a27a40da8e77096239f24f4c3c3013e09344f483cb096239fa4f4c49d1ced27961e18ceb07920f2c6768cef036a029a4f0c1f300c9277617b82be93b309dc15d49d5890617b24e8c3e113930bdc1a249bd9cf213942718e61137a39ea4e2c2eb067127060b28068937b09341f0809e93730bdc1bd832a936b060c03b49b1863a3a9476d40a7849a027a032c0651aaa029c0ff8bf08cb31b442be46238192065c31086231ed2196407e81c504ee0b1c15d49ad82c625224cfc2f7065525260348fd50419029e6cd81351b7a12c46dd406580ca323c053871f17e2366c08c81250266341c6678dbd033a03240b2892780d21c0c31086391ed2039421980fe923f1a54165491d9e9e241a032c06515822afc6cd871705aa02e4392c1a703a11c8613d867b0ce11c7e0978d9a8e3b185438dc61f00d10c461888c288e2f121c14bc1830bd90a3e147858f052d1c560928d9a8103068404045ff833e17fa129c05304a51c3601e8fa08e0b0f3c7bd470380a63c92380c50d1d9d1bf60cc8a0c8cab00fc32a4629807e18a21d6c04507591bee0cc9010893f041424f46f986e23b2237bc5dd1d7d019e029806680d7014c035420d80ae08320a6c05502990ce601e8338873b01641ce4337807a0cda19ec03d06790cee01e833a83cb00ec0f240ff807203fa080c0390201040e01c810281fb00e407e439b80b20e6a034c05300d11bc638687008dd31c3437446cf8e1a1b3a33fc70d0cfd1b9e38e86fc8ca31c7432845fd8e0a17f231cc7050c711abe38a90048beb1c542fa46978e2a1aba34ac6970d291a2e34b868a8cf31a5c33c46e58dce1b9236cc6e70db11b4637386d08d8f1b9c36346ad8dce1ab2329c6e70ca51bae37d86ea8d1b1c9437845498d1a1522377c68d0df11afe34686be8d3f1a3434f46dd8dba1bba37ac6dd0ded196637a86588bf31c5c2fc469b8e2e1a6a2f0c7210bc11bf638d85e08de71c7c2f0457d8e0615f2378c6fd0af9152637985488ddf1bc42a446058dde1522003c605000d180630080068bfb17f400345f98bf2001a2fac5f5000d241e064803916a922a60218fc289b3168426c41e9808607a22a0c5db0a8107c602181f083db010c0f641eb808607aa0f7c04303dd086602f82188427017c109421580be0852433c05f1d3d085e02f82168ba7167c2e944158b461052234c5dd08d115162ed854488d71774235446d8bba11b2233c5dd08cd0d160228344821b0104086407780b601da26ec5a109b9136e2d084da8837168c20d44178b46105a209c5a3082510662d184188a87176c2a145478bb6151a29fc5db0a7d013e01f804e8bab167c2ea45d78b3e175a0abc05d02ad055602e815488df17742374347808a0d1a1a4c045069100061cc80008e1716ec77846ff85f6) (ReplayFast.packedGroup 6 0x6a404f4b3987c20d22597c0c9033a00e47ed8f831f3217e47cf833503c91c8e3918706860b0c1419b46d58daa1162596c23f04c92ca680583ea964b017c122809e9647035c79a46078072181a578c09d011607ac007804e94230f645084ad783323dac0814ad18cea1a4a54dce911d2e17ca3fec48700ea064a3f9c23f05891fa674a85ee8fbf0fbc21884088d8b0fbc36247cd9f0e1eee25a87918dca1caa362c4311f0e102436287288ecf16f428f85d48e97033c0aa416d8fbe05b43c887f282db194c02a80530ece1d2c3c8816d01ba1b6402c87bb08b61f3457f87e88fe7194c02987670e9601540b68a9b0ffa112407187cc8fbf1cac7c387de8f771e443b38af10e951e4656b87678f761d9c3f4805500b211cc22d86d70d8a2b443e683f10fe62a6c3fe87910a46174c3ef858b08622c7e76d8307080d2b463dd84850fe61e4454d87fd063e148c20985971db51eee3b387e9085e2a6c3fe805500b211cc247845b0dae182436286cf0dc212cc224844b0f9a1eec3ef83f11dae16c41a78426950f0fdc3404a5f87ee104a3b3c7670902177452f476785661d9a52fca9b13fa1ff2508c2fb06891e4650880dd14be1a1c568879094f7167c7544a1194221eec58f87cd08ee1d9c543843d14f62a6c3fe859f00a62c943dd8b1f0f9a11dc3b38a87087a29ec5914a118f762c7c3e68a7b087a11dc3b38a8716521fcc5978a9b0ffa167c0298a1100ea2cb43a54b2f95361ff42cf83650a3e2da42f64b2d81c633c2594c7bb163e1f3423b8767150e10f453d8a9b0ffa167c59c85ec964b0ec4508ca110bd92c8e54d87fd0b3e01645a885ec9643147c5354a8780aa014c52f82b3150d29ee02a8059164226f453d4b2194f61b5c362843d08e22a6c3fe83f1080e0c1c3f9851f1db6162c2e94b1f89062bfc3f4805900a6106c3ef8499086e126c73e83b119692c2e2478b0188e612d257fc47d07ee105257ec3f708312bee2ed85ec95ef148476d4af580ea0f02578c05500a629f254dca9b0e123d4c52f4ae78646106254dc5a715361722571c491087212d256fc709155d2b6619184da95af11e43a54ad58d0e2b4633a8fb0959f12242344ab9886a2ae42044acb898a14fa562c47f0756119a560c4c9004d2afe2f78abd8a9615a222dc48f08b52ae636387110b912ace1f88f150dad2abe2d385c8955709141604aa9861a1a6c35d4aa58e12172254fc4c9098e009a0b5c47902d52a6e21c87de953310fc7968406952b0fdc2334a5f80aa015c52f4a9184b23dca4dec47513792a367e582ca951703bc20a4a878d121d2c3298a7d81c605b253dc47f0fd129de7cb864e94db04b40c64a6b898a1362533c25f0ad9297e3c882ad84d60ab2529c4451dd929167df85c882d7015402981c102d527d67dc85c8937b0fc422e49ad848a3df24a4c05b0172027a377c47f08d9189617b83791d8d188e30f86a2868700e405283430dfa18f430e434382ce01a219fc4cb0a7d0c461aa8339060b0e7c02440d5835603540aa42ff817e0bce0168eae854b033c0d1817102a906060548066810305540ac80d908cd01fe269834280fb113c24e407980f20f241e98e6080f339dc1e38e6280d70bfc17e859c80cb0204032806b17fa02bc6ef406b80ca02040358d5b0166377a035c30500cb0a94040806517960bcc69680b31a910196040862300ca0c44035807900fa2e1c0528bdd1836044c03f407d8252048c19f407980d601e460d8125129101ee1108187140101e609480a100f606044d6406b80f201ac5c380a50dde2f72035c06b00fa0cfe64e80a51ac501f6035811714be343a035c07d025e0cfc1068fe300d602940598cac80d718940358c8880f301e45cd8c1b0dde2f741698fe1176a3d1c53546ef9836046403fca5f176901e653b807900f7358c0598e2280f300a402d807900fe01ec03e80a1023a013c09a820d0cce19b47b486ef13ea02cc01f8d211cea26f406480ff083e156473b8a5d1cf527d601d89f503ee14746bf49bd807e348473a80c901fe107c21089bd075a39824facf69199233f406380ff1af6107c21085fd1afa35bc1748a44935b069c16b81d092932f740598c4a862302041888d670166390a040c62303ea020238ec23f01820b5c132408181022ff44fa8dd28e2b0dec1a2466987921aba2ffc2d90bd912361b38a6681030204152c1f50c45029e78882c88103188c032871d01022f2c152848d047e08d402b803b014e08343338f8d1ed23f6c17985ff1a9606d44d68d2d19820aec13b86fc8bff0f246a4448d83320bcc69640a785a634fa040c081010e02fc11f82c105a6306a040c081014e2ed47f08c1a814f032411a80570076029c5c38a5f17ba058c246820c814f067411a805700763e9402d80a71895020604085ff046a19a438a894893cb131476d471582c6358a334c06302520cfc4a445ff825e08d4091820d1fc618944e08cdc810329dc04085ff1fc232722ffc1b1047e08d401d811d1ac6065c5364081846a00ec53d85ff18de327411f805705a608343338f69120e09dc094833f0102294c65845ff94f619a44f28d0f00b600fc11f823500ae29f40da8e270e2a17fa53ec23500ae00ec04f83c31f063da4483827714fa358a4f2c66914f608fc11a803b14da06d410686671ed227946874a7d813e3d7415d49e58192)))) (q (q (ReplayFast.packedGroup 6 0x100c09b8eb502be0a5c5bf8069141a03923b9c03f00a601645bf83b118351b7e11c8231184a159c60245cf8dbe1dcc2e785d10f6e11241a68045007e00640048ceb1afa3062675c34d007e0064004835b069e35ea3f8cd6f18311ede2e785250a3e1eda3dcc045007e30641ac8c228f5f1b0c370876f88ee12d239dc045007e2f941ac8bda8b9f1b7c2e786c18fd235522e7c73b012e025404985cf1a5a0b0c69945cf8ee6173c2258449053e1dbc3d88cf90f5e0fbc2dc826908ee10bc00c8009060e0cac2038ceb0d821ee433d8efa8e770a843b984490ee61b7c39d85d50b761fa46aa87b91a6a010c6b38da08f73112c3dc473b8a3e1cea3e4c049061a1a6c30a473b8a361dcc39d80dd089610bc3db87f10fb635fc3e44d8787de3c826bcc2af04be0b9a39dc77308961cec36f8019001235e46ae8b969aff11dc1f78f211dd21f7a6bcc73b0ee610bc020803f0f5e04dc23b87b103723c5a39dc7731af200fc0208137039a112c36f80450fd238741ad873b0f5d35f61ad83670a3e0cac7064d798ee6112c020803f1af21ebc09b81cd0e7535e601f8019001235e46bdcd5d182d35e636f8045007e0d3c60c4b97808a2e5c1ad836719c52e5e022803f17320d3c5cb461188e618426b7c35b06ce38326b3c4e51c65358e2de829d0ba93556022803f1aaa39c41b98c469aab0d6c1ac8c5e98b3011401f8c5906b639aa3b9c7e90ee6010c01f8cfb98b207d46e447739e3e011401f8d5519f61b7c022803f0ee60d5c1b88d5b8fd2311a67dcd5b19f5357628f832a9ab7011401f8d551a0d0c46175831099f7011401f8cfb1aab14941ca4d4d83fe362a67dc6df1a92025c049804500861ebc2588cfb1b3236dc6a68d5299f7025c049804300821ec42108d031a1633ec6a6c49d024a2bfa6a4c045008600fc1ab837117dd351e021803f17e607fc6c74d07886210f43d84c319a0e1c2c21b8c309a0f1c2c7768d068dbf1fa436f4d3b83e607d460747cb85621dda3b9c76f0e161f2a36fc6df012a024c69d82a1053e0b0c3b94d3b8dbe07d404a809300860a8414f8cfd858636aa36fc03f0fd2308436f87e9008201140218e311c3a34546d0835f08421ec477685bb0b7a30c63ee81e30ee91fa604b809309451dde2ee8efc8ee700fc61746e38dc637346db84e11b9d1b8e3718e7109c639ca371c4e509ce3a1236fc6df0126025c25185d11c551b7e21780950126112c2248d3b0542173c14f82c30dc61b7c01f8c308dbf011402187730eea1ddc23b85b10a1212cc2a587e90dbd1b8e26f86e303c61dcc67e87749a77024c04b84a31a5a3cf4703473b81c61cea69ac0451c3934ce2518e069a5b16f42ea4c3184d216cc78987290cfe09ec0fa81f7186134967898d218592345e34a872c982707cc6094d0f856601d411547fd85661ff2686cc411f61341e3b787cb83c61ee2371c043007e341c3dc87cb0fba1ddc23b83ef0b7212cc37086e30d861b3c203842706a60d545fc4d079a0e1f0c3ba84770b6e09a425986e30cfe09ea683cd070f5e33f623b8cfd0965341e02280430a220ccc6dc4cfd87de1b8437186c30d9e101c790830719f313743db4cef83ea3152676c1f3059133ae022804319bb130c28346598b6a19647904cd78c320d6c0244ccf8b2e166c0ee4cc985d60d4419b469d878a0e6c185869d0d6533161f08344998309247914cb1811602242b24c97818e05940a64631807206843184c6f86061672627c23503c92fc605b804e8aef2a342e54445888a1a022bac5750aee313a362c4770d891466261851888af11cc2478456948b0acc03a82268fb336146cd85351b490ee65e583b88eb3110c23c8a4487730ee43ac476d80c2017c5f8473780c2016c24183bc8a33146476d43b98e6e0ee43b6474181c61d4a1dccc6f1982325c3aa83b918161f643a043b9992e1d046608c970eaa0ee43ecc091011a01743ec849d19610ee63aa83b89983018402e8489198211fc2354cc1992e3302637c4870562167c63785ec9983123c3ec4cbd80c20174240846a996b16ec2ea4c978eaa0244047808d192e127416284911c0d32c60a48d42995f00740f44c978eaa302c1dccc970baa175c23f806100b632bc1c283b8995f018402d801f0016147c19583be992f0244046806100ba1634251846e9433286437e4c65890e0ef25f8c58b0a892b7e3738ade8ec71b9c38485ca8ec3331465e816318c91d7638486731f611d561508bf1192e2f2c39bc7550ec619bc13685ad0e6e120c3ae47378e6e32bc21a8760995f038c656c275191319e438985c88ec71d542d682b119121d7423b843f0b921c2436181cd00b601740c78189090203746348762992f2f2c3ac4c8f84d209d2644c05b00ba1214077819098e716842f64c6f811e023416286a498d30fc42044c0b80c2017423e8c0a989f102413a8c418cf21b22605c3f708d92fc63b68bcb855e016c02f82289737023400d810c89df13bc2ce4b8780b601746928cbb02ce31ca13ec5ad04f92dc6775872884fb09f42e48b698c1e1c4a5b1c48f08b12556024895500cd2d7e0e682e08de31bc43944b5b8486074c0f545799e9e03f22b9c5730af2109a5aac1d903b616725a9c03b0be91c5617b871496a3030416e8264969f139c19d4b4b80b20f3c3574b47895a12c46294b418182069c04f4b3b8182) (q (ReplayFast.packedGroup 6 0x181a3b9cc13007e18d460e834f0ee6305a14bcc13007e18d414b8c1c99a3304c01f8635183a125c0208bad018a1d1c14b4c4980a603145c885fd0c41304e31a835b0086336a5a8ce351c4e14d46ea47478342108c07f46358c6a2d44022874696a3312431a804516a233446098df506e237ca609ccd10c6a07e46094cd1826631225a8c34d008a334416e8045007e190c04a8093010a33642f68b510566074266cc093010a121c0e84cd19afa36ea624c6351892011402181f51aa532e623f83bc989318d45cb8045008607d46d9477d812600543be4bc9818a17f2509ca1306851ab604a808519f118d601f8045092e3064356863517b6310c5cbc4af0e692e460b38b85814a01a231ac045007e18d40998c448c6b10f401f8045008210bc06e8093002a2e5c31a8b8517222f240ab817302712e4606e8b9717221cf43ea81490f0d2e4601f8045008218d45c2842f01ba04e401f804513ae190c38b4635807e01140208bb3018a2ddc5e4819d0c6a2e425cbc42f15fe1f0a5c8c16501c92d1e76d859708311ab601f8045183210dc622813317b6310c2578b9086ef17143568376892f2d1c24b8045007e2e5c6a48c18972f125c5a38b9697b3011401f8bd917be0d3c5ed4c3d808a00fc61e8c3518860d946244c3d973a30f41a78c54972f33c45cb4c6b869e2fca5c1cb89069e2e0a612cc07069e3032608c34f176d2e761ac8c24972f00fc5cb8b9c972b122404b8093008200fc00c80150bba135c7738f370846127c3ea4b93890e10625a3cb9506ce2e4c5a380451c3204b46734b95808a125c5c98e0d168e04b46714b9386b6125c0228c11168e125c1aa835b025a339224bcb95168e04b424b45098d2a0b2224bcb93007e125c2848d8b07a62e541a68d7d008601046dc836119e632e466881a119ea31ac1da8dbd03f233626dec095010a17fc38f826499eb028c6de8cd90086334401a856719ea08e41294dbd808607e46684db9807e2e725c9cb47172a362c01f835b0a1212bc0998b929b172e545a38509008a362c67384af0266331a6c5cb9519e304b45a3460d8c1a172a5cac03f00862e5460e8cdb83ea36725cac50919b600fc5a3835b1729336e5a38509008a336c70c8127095e35825cacb95024e12bc5eb4ce98b561722666c1f91bf52e7e2e38b999e5209d25a3cb47008a2e645cf8ce906e2339a5cfc35f06b633c25ccc045007e2e7c5cc4b478a1200fc6c58125199a2d1c6dc8357095a2f7a666c0431b7a0d7c1ad8ccc9b7b07d46094d8b808a362c6de835f06b638a26dece1b06e238626dbc045007e369c3808db706ae31526ddcb3f06ce2cca6d3c35f1b4d36e601f8be1095e31425a3c489008a00fc5ed8b47188936de022803f0e02316a6d3c35b06c23a026c7cd7d166d363639189929b17011401f8c19183e0d5c60e4d7f8576309a6bec0190012168c2d0832a9af704b46104d67812e010c01f80191dce0006000864c9ab711d46344c8999123ec26a4cc17069e3072695c35b1cb533ae6228e5706ce3992643c7090ce6323a609c045008636d46a48db286eb0dd41b883731cd90dd673283751cd12e863468706973f2e7c1ab8b9c8a1300fc2848c130fd22e82612c353186d304e2848c2497f3304c5fc46ad8d5a1c4262cc74f03821eaa612c7350b9e00fc62c8c2518a1316601f8735025a3072284cc870a1204b462c45098a120d7c39a8043199b07d46e245098b9e309439a80451cc91416284858b0a09321e39a804303ea334262cc73519be316409387351c52173c6124c59808200fc09f834d0b9e113420880450e6a304670c8a0d86aa384239ac735052e00fc0228c190e8f010c0fa8d988e6b0a5c6088c590e6a010c02281f519991cd614b8c110e6a010c02281f51b6d1cd6608834d0b9e0a5c62c8ceb089a168c0998735012e024c24e847d0bda0fdc23e84190646356c3a383b114191d1e02283bd08c61d1c63dcc7b1a5605946434c7b82ce058463d4d5b941a118c1d8818899d70dc46754c5998220dc414b8045008604b462c4d55876a1c7a573c48315cd34d62d385ee9a670eac29f4cf984420992675c045008631660fa8db4984b110c21b87e298230a5c5c8c03f008a356a360c5cf08990a5e14b86c096f73fac1cd4297869e0d6c1ab85cf012e024c01f82971872305c61d8b7b093a0fdc23e812d08312dee01f834f06b60d5c61c834d08991d76177839a852f0d342e78297089a1d725bbc093002a3cd2506c47f0126005437783bd0efb05f40aa475d86ae1d7214bc3570e6a0a5c3aec7e918b11cd604b8093007e177415ac4a10cd50a5e2078411052e0d6c2d185ed0e6a0ad41598097012a024c04282650946010c01f8bf703e6304215ac50d0822103c39a85a30bda0ad41918746856b024c04281d1081a104421785cf008600fc00a82b502aa1d743db822107621bbc3be8bd303e62f523bec097012600fc0b0849d17a11d7601f8b9303821eac3be875d0b951cd62d185ed0126021401f801500120b6c15782b100ee055439a87b717262ddc0b18b908f6f1edc5be816517791ede0b3816116f50a5e1a7835b0b460f9c1f48093010a010c020803f006a005400489cd17d22eb460b8411081e2e543b982970dbe17b415782b100ee05545bf8bc302ca01a40ce8f88852f0fa401f8041175a2e5406289cd0b46) (ReplayFast.packedGroup 6 0x19a37bc1050ded154e02a85db0bba016453a8ed114e6015c5328fd714c6154c54185910b1229225bec5dd1fd2056215ac093007e011432185dd012e2e5415a4b7780522fc2433c24310cd2dd602a805705592db61f18b2f848e027a524c4e70a1605b2520c3df0c49284e11e81ee80072db4001830493e307bc125865c936b02e44da49e985ba07424ecc5990a0d1ee62cd82948f6f3d3c024477d94920502380c3e313d110ae21a83ef08550dd61ba87008df30dd462a86f918b50dd66d383748ee7038c362474b807e02dc520473b87ee11a239ac1af0e951cbe05483cb04a51b0626780268c6b0bb41cd460189ea331206cc0d908ca3cd22ffc1f51a9912e61ed84b788c6128224bc4d1075214fa207c23d03d50fa621f84390f850a5e5d085c68033010431a8019052e0fa41af835b1a450fa6020803f17720d5c5db432f890e064a14bc2970266010401f80190c6a0cbc5d28b97176d0cbe020804306b607d468442db8906106216cc34f18a505de23a83f1080d02162f78e970b9100660bb8497018a0a5c31a8043007e04cc16d82d9010a0064197805300c602a41f4847f16ee1edc5cb806917a62f7430e82ef16a50fa60428b75065f18d424b829702ee0b6c16c8085003204cc021803f065e2e5c5e943319e4e172a197c635092e0a5c0bb82db05b2021400c83c7096e0d346be8133018a00fc1978bdd16fa01641da873507d206842118607046236f45ea432f892e18d414b817705b60b640428b97003312dc1a68d7d026600fc00c80090bfe0cac207832f0d82312c5ef8b89066202c43004331818a00fc300819905de0f3402c8097012600fc01a823109720cc42118fdd18a601f41cd46c1808600fc5f9432f807e00d419745ff826600fc01a85ff065f2f7c062832e8bff12dc1a68d7d026600fc5ef8b89076a17fc300cdbd181917fe1a6803f18960f3402c804317e6031411884b90846173c191844c810b05dc16c8019012e3b9c16d82970266125c0628635007e00d41d783b10d821cbc0428bdf065f06640b38b850c423da407f832f1891021624b834d05b235f416d8177052e04cc0548085172e1cea042c5ff012a024c042803f002a17442f682650566019c15181550c4209dc7b483430c011cbe16d8177052e04cc01f872e8ed3086c13246c185b20ec40bb82db052e04cc01f86c100a61cbe5c48b9716f91b0616c83b102ee0b6c14b81330c6a00fc3608bdf17aa2df41e380b50e5e06840ce8be3177a118c5bb472f807e010c5e98231006a094a360c2d907620b6c01f86c1172e2e22360c19905b6125c0628635008600fc01a8167014a2e1430f8b9706622fcc1188c0c8d5b168c2264601920e2ef225cc1990162181a25bc09501263eb435242d985b618d401f860105b2014c02a8b830efa2f341a78bc685b318d416d84b7007e0b64612823102ee0a5c0998bd90162066424b80c5006a0cc425c803f006a30dc17585f88c0318d416d84b7007e0b64612823102ee0a5c0998bd90162066424b80c5006a12e461b82eb0c021ab42fc83308d5b00fc02b80550e5e2ffc5e6829b135a0b8a300c095012600fc16382c118550cc631f83311fb512e616d8177052e04cc5cb8bd886630cc407f42d985b605dc14b81330c6a125c5ec8c3d0ba212e401f82d90d5a284c5c144b9807e0b6c14b817702662f643008635007e0b6c14b8177187a159c36084b70ba22e740998bd91ace0d3c4ef85ed097200fc029805917120ecc62544b9892e18d417583d50472066401a84b917923e0c0df84870e9d1b0662b834f187d18065cb8c368973031417586011d8612e225bc043007e31ac5f642db8c6a0d6c1aa8497020a05dc14b8133069a0b6c25b86c10ed207d46de8d468ed30d841ad80430ed21dcc0fa8dc68ed30d6c02187688ee717441a6835506b60b6c08281f51a8e17b416c8a128d830d6c02186c0896f18d414b817706b604cc02184b70d8307d46ab44b78c6a0d6c0bb8497018a0d3425b840f076a1dcc3a386c08ee7010c31f861f17221da60fa8c90896f18d41b0835b06aa05dc14b834d1cbe1744241844c85b735f459a4177892e05dc31a836106aa0d7c062829701ba0d3404980850086010401f8019001212dc16d84230e8e18fc3f181390c6e0a840e8815f01ca07d42018dcb1aba36c216dc635096e0d340bb835f06aa363c24b835b020a0a5c06e8041007e173c09c82db0ed233642f647698086371416e8ccc85b7024c04282db03a20acc3b444b98e8e363225bc49702ee18d41b0835b06be031406e8041007e172c09c871103721b9425b84b90e8e11dc23c89f10c7d05de31a8043007e05dc1ab84211b6e2fcc22182970fc60a7c2e68c308dbf1a4c16acfb9132505de24b80dd008200fc09c8297007e0b5404a8093185a276414b86351b6e00fc6288497018a0f1c16a87b9012602140e887730dbe2cbc4f18665006a180c0ce8bcf02ee17b2597c043007e2fd41188239181e159c62e47b9807e278c33280a9016a2e2c6078cd91b791dce0298055171605cc5e742d5807e0b5461646df878e010c01f8bf5012a024c00b818302ea0acc5c58bcf0426014c0548c01046a2cbc4ec8c2c852f1dcc01f8c13092e01045d680c5183a18d41e3834f182e0a5c0d0842319a218fc3dc804317d200d42fc82ef18360ec45bf80a90dbe))) (q (q (ReplayFast.packedGroup 6 0x16c0138551889a050459882a2850300c4243875b16ee016c2b2824b049a1a942f68187136a113409c814105460a042a88b31821204e238ac01700ea2d3c10a401789aa01d4018805b0b42176c56585450aba157c38a8213002e121c56c806d0bda027c0c389b516b62ddc0ca844d12ba3bcc60f8e251bd6386c6cf8e29006e02b402c83cd04622cc2602cefb18093c7613880269e2f092c0f54e918b4e3a42042c5a701093c562f98fbb05553c4677981409df707fc0f98be8829f053c0e3818c8f071e0c21887869deb064c0c881c71e693bce1518ef1821604e2775c07518c93ba621e893c9ceb10fc73a4c059b1207d46024003807a000a069c67f0e51034606880d30b393b2622585d298d7169c76441cb839631aa76fc1a705813a8e2d082b317c7176c75148fb83c63b6247cc8fb17c623e268dc3ff08d10b5616a8d34912b22542208435112d225644e843b11291c661f884750e31346668d8bb106b634623adc0190eb53b762d789949daf022404382c29d1b08fc16147199d1a1c62767c5b11d5e17ba764c5b10b6623aa760cd170be1330621f8cc0874f0e9c01345f7879608dc2fb46c1899a1b0275fc31b076d3ae618a84189d5f3ecc2144a4d81662932756c5a70e4527d67c389f50e512a962d68aa49d5316ec28d85d48dab16c41f984990daa17ca752c071065d399e2928e669d43050c0c647bb8f7617ca5afc2a116bd3a7e24389fc9a9335247c34e0788ee381a104c48f04113a6607784490829223e2a6888e95a311dc239897684eb2b4413a4e9783c613aa637c31b1cc90f761ee8c6f1d893a4674c85c8957f1c9c55f4e8d8da6116255fc5b109222afa733c44b1ccd35b66b6846c9d0b16bc4b14e81804200942004a6d826629b273fc08b094539f612581e89cf73b7c2e44b6387e22d8a73cc50f0a26256a470c5ad0b5223825d2c48700e22e9273bc2690b5a09ea73ac443125139ce5bb813698270e8c1db4b89983e07d46cf495d9712304c4ae4bd988ee2f62600c475180125764ba843712b9393626384da9adb0f6c2514d699ad239342588d6c9ad312b42558d689ce335ac72584af1c9d39ae02e805b032139a62248e6785421762732c48501de111c20d4df581de37d2690cd210be1398e28385031cc30f847634e5f9a42321a3d7c4310f5d3976017807698a73974733835518a505a623c81689cb7123c67a4e578a1a372e6e585689c9316f42248f1c9c8b11cc4ce4e43805e02ec03b4e3d88e611e44344cad84d232b271ac43908862582719c4c30a2a3b6a282c6ff0a09389e1658d171e25381e239889e90a311cc23c88509c033c9c2e34dfb8a963eaa6fccedf0b950b3612782cc9bef17ac1e04df5839a064a6f6c54d0b5e17ba552c2691ffa2a926f3c2070451378629285d8817302e403b45018afe160c2804ddf9b9e35326ebc525089617622f0c6f90bc1375624885ee9ba712f42a684e89583137426c83271581374628685709b9f3e9c2b84dcb9fbe15c237cc6e50da21b1c2d883ef09221be26e1c6c90fbd3706248876e8ecf0a7c3b34dbf8b7a36ea6dec43f08ee30c2166c1b9059936ee14f85d49acf038c23d8d669b7310d44724db78a9615b26d8c51d0ad131be1808c6e9b4f147c2b44d8f84ca2f72181c30305f2136a6c5c43f1afb038c6184d67887e30c62ba8c309abb11346cf4d578986145426c47af89221ebc3ef4d53871a00b41ca4d4d87ba1592143c287026d352648f872c9a8f04cc14a4d239e52172a684c791096533e625a8edd0b8933d6248898499e71a1c4fac5a713e933c615789fc99cf00643df479b80321e6a5dec1c117793396223868099c700840118219013a3b1261ec099013630f266dc24519b306b41604cd782860ab2668c31d14c533367e985c8998310e44b84c9188622642643c5b30be131ae0e3809e98b703740a181909533121c38486c315310a5e25e85a9052d315e4c98ef3146d31567d88f291325312e1ee8247187931260ed84d8987f0abc12f829b05bd30f610c80251d890b5616a87288a330c7428c4c318b922e0e38486730d862e0a559c43d1566115a612c5d117ad304e21c844312ad115e1f8845697c70fc422b85a717c51be62038427069e12ca1bac3750df130061f88c011379303e74a8f8698033bdc2034bff891e36325f8c0b514992f361f78bcc97c73bd42e34bdd87ba15b255cc3ef15712f6621f840a8efb1df409f47238e461722274c33309d12f5628f84d88a7312f42a68538979f124425a476f9f0e1e443b74bcd81c62ae62d58ab8973310d45cc4bc9990e3a42364c6c90cf2323a5ccc26901c62e647484bbd951a3a425dbc521063a0e425d6c1a3013d2e9619383c097431b9c384899295af00e456b4b9d887e10c43f14169838205a25cbc04f026d2e560e9824304312e2621e843f0862259a5c2c1a303a12d065538b6f095e2d72551cb41095612c45514b83881215ec13a4b7f96822d5a5a7c2470ad92d0655084af16c92bd61518b14953716cc54d4a83815e335a34ec2ed0d3927a606089e8885716ac215474b80b61d2a53ac3d5169d29ce054806894cb08fc5a0445b88e6116a246c0a909191c3611b870c8e0b00f43824635878a18d225cc1af0971298e2438af4949306c466047df88ee1f7a32ac0b70ca91bf601c86fc875b02fc1d640678146) (ReplayFast.packedGroup 6 0x1f742e685cf0f2a0ad404b8093094607e43fd8043008200fc3e78dc10d8a36ac0dc80dd050d1fee04a8093008633f20fcc0970fba024c25185cd0b9e1e5415a8f8f012a00fc72887cf0ff61dec1618d2503f230ba3fdc3ef08ee1ccc2d2803504ee16fc3fd833509ce17bc76787270e561b0c37287df1efa286425a4e51856a1e542e685cf0fba339c22387bf8b9e3e3c2c687bf0f9e3dd439586e51e5a2a2c3a747dd8f2a17342e787e28b9b0ad43ca80950126011402184910fc616f42dd82c30fba00647b5844b1c0a39046d485cd09ca39427c7c7ab0b9e12443ce47958f2a1f5475647959d5a1e54238847d09023e3c6c584910f853e3e248873c8f2b3ab42c6848908d2050c2d285c90e123d4c2488ab30f0d0ab67d8816105590ad615a8f790f292a2e2428a8a8e473d4c55942b5856a1e542d287229f1711fc2344f7988723de27c0c0e3191d3df606580c508113de600c87b10b1a3de27bdc0e301ba1f0c2238afe9ef310bc34083e89ee710e44fa4ce588723ab20e2c0ab038a3e74024479599ca3dcc3f187cf1e6e16947af87950fd61efc2f98477008200fc393872b0d86182437287df16c612d406e80e3028606e43a781370562121c53647bf87de11dc022803f1eea1c9c39586c30df2101c3df8307071d1e566728f731ebe1f8c3e78f370b4a17cc23b8041007e1c9c3958f530d861b943ef84b501ba038c0dc81370e9e0a6c1588481031a1dec3ca8f7782863d427bac5a50be53dce2e782b58fd20ad27b8c48113f90ad63ea857f0b1a11fc15a47d58922123c3ea4f6d80323daa672cce50b9e1fa4248857f0b1a123c3ea847d056b0ad42344f6b89221ec2672c0190f7e16346724f65863e2bda7afc4910fc50ad615a8093002a17b415881549ebb12443ba4f5b990e034c76c4f5784d61a327aac42306093d3e136827a9e97097c2b84f4784be15aa7a1c7091e7f1b0c76a4f3d8b7e33b42cc82989e6f0fa421887ce9e672d5410c4ebf89fe3c5a03cc48900f13a662428e989a37120c75f485188ee2142625c53b18951d2e0da874a94bf120468d479188fa297a301c0390c051bee1b38048860b2a0c1ad8ec30df60014182425d89661e442f9425784ba095c04f4b3b81c63ec2120c241167509d613a82ca9e5b070423c84b49e53123c78943bf80b601841df4f1d80ba01842364319898e0c6476d4efb9ec21a92324c6490c29223e2d3888e9de706d41604ced8b7e141a66bc4c909b131265ca8ba50a0530066248218974b156c2b1821893f3068c79a40719b2a07d460a401780e2005c24382b30b4208ac5b9826102ea0c9c0278b31004217b42ee89f9139a049477a4b73845208ac26d82590992131410c4b31845208ac12c8218965b157c565856c80e3121c00b81cb12ba01c2559c26b055123e61038cd6917b0c8c71948938ab61502038c071090e005c0e5c323078105d62ed8c7280e3355c0ba80711df62cc444988bb117a16bc25e854d0be21ca439686e90d2a33b42754071890e005c1de84c502ea3bec00b839900c20eac1d288f900e215b42af81cb0312037445388b3113611dc55941cb99ce072a038cf2515962cb42508eef00e123e61d58399098a136c1838143114e30044594887996215ba3e4c0611de51e6e2a58e908e4b0bac3e442058c5e0814352430388ee221a0bac1750ae214340ba856d0a963cca0bacd5702ea3bec47c87250ad105d60ba824f0a1a0cc20bacf1d002e32e477d8f1d11f21e6c11d8f1f1e4a121c03083031e5203045b985dd0b422e942f681750946346c2348ccf004d3ca677d8f1f165a3c9422684a31ce1346e0a88d1a847708ec10a4f1d9df63c7c47c8487002e3c741de4f27894611aa78fc09d1e3d23e647c824f1e4e2aba565c23b0482150247cc8f907562b2c2b38a6a91f33bec55787091ea6131426c84c50a1a159c2a08acb040e0e6451b88f89e4b02647aa4b2d942e2cb2392ccb10e493c8e2b38aca9e3f022c1324f1d86063b1277dc2b1002e168424385ed039a27e60c7819313f21a92779c2f9004d393606280fe879f097c1154079879e01e200bc017090e393276ec245043139361588b770b4217b44e686a505a618bc35280750409389620c859709b537ce2478491131537c67d582c8969f05fc2f6488f8b623b723adc24903d501c62268e7080db09342b24017802e01d43ad806d169e016c2d084db0b2e1324038888f0746009c2cb848102a211a42cc84a30366039c06d488f89021774447846c9b1f0f7c1a2406d9be22d3c03a801700da121c1db8ec5013a363a6f8c01716a3131426d4b4f802e39322a8cc0d1be20d546f940179aae005a140c5bf0e2a167200bc075002e02ec13282410ad22ddc03a8031002e02ec1d88265047a000411d8a3b0482027404c8095062e0c8c243824f0b42143426a85ed02fa061c4da83b1090e128c235803116ee016c2a8802703ba09bc1518281117a22cc2478b508503264c74d87130a120a0200bc0170ae12cc644d85111175005e1d88016911f05f42f6471584de3c7200bc0170ad9100644d843d114d0a2e0d9813e8503223c448401780ea1c5400b84d50b422b6418b8031090e2ddc140809d01360f8c16086a50bda05f40c389b508d62cc4010844d12ba10045a781ef03ae0a2c7024b4f889a077413782a302812cc63ad803116ee)) (q (ReplayFast.packedGroup 6 0x33f603a825f1ece3aaa673c47308f220b2672c05f00c228ea194c32909b5334e2648ad899933b04165409381260b2a663c9eb16ba0d6c5a44cc386b62d0a57cc4631d6d02b605780ad15f132fe062810099772c24657c3c707d532261ed83e30a7d321617182a298ef12c45884c758bd20e0c1d68b77044d0e7e1cf81f898cf0dac1b88b3498c710bc5518a9d095a12c45ac4c59815e1bea620c02d133d303e2d085a3133d2fe604d8eba8e8303742f385e90b3e168c73587410fa52e76120856896e32dc42d0859f087e2642325c5e70bd2192a5b8c5a10b4625c25b4c5e70b0a024478e849c968b108420f8b44963f16fc14c4b018b6e3a5a2b5c6f1142615aa230c5a305663c3a180c30108c23b12545c0dd1f6210bc69147358dde1cd42334a7589060c8c209424187c609023e7c5ad0a1e1f3c5b4899294332fe40fa81ff1b25224e0ce8197033e33fa400c037100102c605680b0840b17941118204816302c405a8bde900300e401e8bb28ff7168c2ee847d0bd91fae2478d348fc70fbc2d88f87092210c475747b18996224a3d5c7e30f561ec23f4c55b067d1f8e0b387b08fbb37fc2728d948fb7091c10c47d58b6e1f3e0f18f4e8f9b120c20d47bf8f7e319a3dbc7b718c51f0e008804e8f7f331c0b18cbe8f6f32ec0b18cc28f6332140b08c768f570594694479d995e027a3cac0c901fd1e1e22781568f072df41a5477b80ae015463a47758d3e189a3b7cd691ce11cf6261851709b1090e0e9824303d11cee4bd843f13491cce1ec82fb057d09fe01c803b04fd1cc67b485fd07ea3932391c3ab0ddd1bc612581ee8da3038c362c47b18611a362458b008c930f141f5460d87de10d430684088c2f1bc42f946078bba3dc22f7c5db13f9173624183c08853152c53343e9855e3fda178c43505a33d0c55742b58b662dc47894287818e0584055814d0c920122128c3c70842332210ac4cb057d07e61e682ef066d076e0638197029903ee10a821303b614fa07cc2d10bd9025e1758351080a0c2a04ac4c50a81024e3918690808311f439d40199f6231043ef400981561edc37e40038006002400c842f13e900d6607870680330024001842f003203742d38c890f0d00660018009012610bc3ce8aaf0e261a5400c87b10e6201140218041007e00d422387c308ee30c40708ead092a124c1658e910592070c11986071f063dfc30b8049174e29d45d94093800600242178ead00321ec404b809309461f542d3842f088e1f0c23b80f901f6025455740fb87da165c2e487090d862c7c3ed40f98b4e010401f850d0b8a1c247a986c301f60fb42048f7b0e7a12040e682b1026e063414d814301f103ee2d3850d0b8a02563848f531f16050c04a80f98eea3d443c340958126010401f8015053604dc0e681548013002404a87e28013000c07c80090b9e037436281f88013000c0048f5e81f3000c04b809309460a1c00c80f90b9e112c7b540f9803210bc7af8ce7088e1f3c23b8dc1056a03e40cc87ab038603ec12881f31a4909463d58ce7088e1f3c1f784770b621ccc2178f8704ba1c9c394872d0d861b3c34a82c904a23df421383c70c0503ee021803f0ff62fdc6698277009203842bc40f988ee0ad43998019008a010c01f8035058e0a6c3bd80f904d20fbc23b877301f50ad61f785b1008a010c020803f08523b3c5dd8d0b1a3e1b341ea84e701561b0c1888ed481f703ec0e28c4717ee03ec2d881e11f0e097439380b3078e3ff417885fa850f000c2178041007e04dc0dc80951ebe1dbc0fcc2870f9d025600185cf0013112c7b640038012025455787071d2a3e1c004809500063ab43ea8aff0f8611dc00c87b1155e1c4c34a8041007e04e40dc8c311ef61cf40e682cb0f3902560048019008a00fc21c83e903f21ec2004c009012a124421885cf0f9e339c022803f03f30c6c1c74095803207e43d88eed0fc5002600181f900121f8c00c8eed0f610026020803f0922173c09c81b91b821f3c57f87eb08e61f32001c0dd056a000c24885cf1e6e124475686c50f9d000e00a8009056a03d406e80970126128c0fc87c30bde173424a84931b7a3d7c0018eed1a0d000e77f809501260114021803f0d1a0a7c09280190eea0b0c6b58e411b5230b40f080ab00051a3624080950126010c020803f027e05c4234859b052a0b0c70245cd88ee17322f7c4770faa17362e78b9d18621f8a15ac2b50faa173c2e687e300321ec4022803f1b1a14341ca45cd856a1f542e78ce50fd6025c04984a30b9a0fcc2d885cf01ba03bc368877b04d2323c3388e950da61a342f78e8b097614cc2a583990a7e20022e6c0450082173468a46d18b9e025c04984a3024a0a6c62c87951b05173671884211c390ad604b809309460fdc23e846901260054545815483f316342e686d11d3217342e787d50b1a1fa4368848108d2050c2de8f5d03f212b415a85c31f1e1e0c7a88f530d220b2a368c2b503f210bc020803f1d6a04e42e685cf0faa1fa42c68093002a002407a847d02aa11a22e6c1f91ef207e415a858d0da2173462c46d1856a07e43688eb50f2b1f8c04b8093008a01047af84a319fe10846ba46d183f216342e6c7e3085e2a2c79b41f98fba1e542e685cf0b4a07e472887cf07de109c368872b0be50a1e2238ce683f30ad43ca85cd0fba1efc2e78ce7088e) (ReplayFast.packedGroup 6 0xee4195852713a60d3c1b189d713c613ec6a341e584be00343548109136609dc2d080c30046167c2d189bb0cc20d341dc832b0a4e159c0cc80fd13a6137c4f78645069e197c4eb84fb137e08e40f2466193761a3c33046a98b3e0a8c4e5468f8962278c09689ca8cc326ec059826104b21984252856713de0f2c34786bb07d51a3e4f789af0046005400d85830b0e16147c6861f172226ac10e8541138608dc106853513b60f6c75e809f08c6041c06d46619376173e25789e68a6302bc024861b0d7e14c41018b6e8a630f241f544a5802a006c2c385851d7606cc0d780da884b161c2c281d1034a068c06d436d9fb20faa1b0c261069a0ee41b6842516ba2cd459f83610576277a24ecb5b045110961b683b9069a179c2f48569166a11bc114842507790db61dc849d06da2d7224ec3b9093a277a250c59f05462c6a24ec3b9069a0984027802d166a0ee45ae836916ae04d458843b987720d941b1836716ce27ac228c13516350ee61a683b916ee11442378b3d06e6274a237c031181d1146663835906e6275a1dcc569069a179c2d085e90b4609641dc83bd045214ec17c832b001e0862212c53b0b0615fc17b8c0f198a003c62443b9967a0dcc1b789d3166e04d45834337800a0cda12ec25d1b4607d4611425d83ee080c5f4420187923d520aac20303ee2f4a06bc4a1011a027a05dc0d702a9023e50c8201040607dc5f3400b80163b8424d401f8b623a12005c5690aba373c2b8808f001609740d7809f017612e400f425d893611fc2b4849b075615746e785710bb609744fe4065853e0a3a00fccb90941002e005801f19ca019419542f5817e0aee016804e84bb11b4251858d0b2e021c2ea854505421da2051c00f004a0caa047cf6d0b9d004e009851304ba028c6ab808f0f79097628780128147028c5e5876481471e9c3c7825d00b6017c3b280a3044a1d2412781490d1d097612e80130fce023c28987b484eb0fbc21a8408842b120c19183be8147016c02f82f480271cdc009408f80c2016c18e83ba8027004c0478091003e08541a9408f811e028c12ec47f011b0244046806100ba3c9a051c803012202343f784a10fa6123c030805d01461d4c12e87990292352c298871884bb1d4c02d801b0016017c02e8d39192a059407a8cd48147018402d8c64811f004c048801f057e004c048806100b61c2c31283ba810709ac13a406581220234605849c8027080c009405181462552009c0130a1a36fc032805119ca020c04787ff003a07ac12e81f71b310976048808f09c213942b28da480cb020c028808f0ffe14443e0801d03d62edc02d805d025e04a40c4875300ca13945c387b702c2059464140839aae0142009c0510a1a0974009808300161464027401387720244047808d0026020c15d879d19ba16ec1518c1484bb014467280911cad019663d87be80a3014403287f683e3163c4ec40658106002c286804f1e16112c3b68d350ad10146028825d011e023428680650ffe358c160808f003a07ac0fb8bea80cb014412e87550a1a1394047808d003a1fdc6b182c103d62faa028c25d0eaa1094272805100ca07c43fc433d854217520f8c08f011a0b1419e406580c2017c2a140518ef216cc047801d03e200f4048808d00c2016c028805f00ba152c2b2852900ca0f3416283b90f5233245c08bc517f6058c0cb80a5046a1c6c7ed4425811e00740f8808d058a2faa1a9c06100be151219ec08f0122017c2948565067a2fec29a8c32867b0184614425d811e0234382825d0b7e0b1212ec353094a0cf43828755011e0234286846f058a36ec26584df00c2016c028805f00ba1fbc40187e5084210942118c4d171a2f4460183cd05de14d40ce845118c213f45fb82350d720972237c50d0a0e1c146ba85d506a612943f7848f18410d4e382806100ba14346058b7b08de32f42c685970a0e35d42ea87e50fa61dcc3a9433d81220234251870500c2017c02e850d067a2f045fe8ba9180611541a9433d8d6a1c14046801b067a0434030828518350d4e046801b021a018402e85bf050a0a34676859708de17543f7433d8eaa0bbc1e6870509be023400d833d0cc20e6c3598f7f1f3e0ce41a9810d04ee0a346278bec8cc30bbc1e684df011a006c02e810d171e1984355833906a62f1c22a8c3a867b1d5438284df16f21c1426f8755011a006c02e833d0d52197c5c7810c867b0bbc1e684df011a006c19e810d050a12446104b8f84ee0a346278bbf08aa2fda5bcc2ef079a023400f801b00160e6c3598f7f1f3e0ce41a6835d021a0cac13b828d1816313c5fa84490fdd1ad626f875500c2016c00f800b00ba2e8c5bc8bbb176a11541e9819f05de0e6c35986b51efe2bbc19e8339192e10741a68353171e2ee45d88b9b88220caa382c7550fee35a45cd87048d7300f405486b88e0b137c030805d18522f145bd8baf0e0a30ba5bdc091011a128a382c2ef079a11545bd87049ad316ec2868dba8eab35a43aa8d6a894b024404684a49aeb023c0468f4c8eab14342dd85d5053e1d54047808d1afd35ae048808d0946311c24887e49ad3023c00e81eb03ee2fba69ac091011e1c2c2b24d29863a148426e4273804a008c13943a787ee106407880ef0e6a03a41d34d1f89060c8c712482988f211dc4144d0b88f220e2683c47710b133fe23c847710a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a081ca8f0156040410e8ad3006e080c0fa8b1b156a159c0218b11163a0f2c083861300921bec1a6835b02062c1a083c23700ae198c357820d032a066c29a801b162e0f6c586410388de2c22080c25f020e040405780490c2618f40a68a070b3e0a8c081827713e6044c099812113f61bf44fb41138d1e283a081c59f054609dc0968113024a283c4fb810313f5053608080af020e2552081c4250332040a080c101020f17a411480150bce16842cf834d06c2149c0838a0b03ea2b0c02184fb03a6090c59f827706aa0d7c59a8b57077a1f240198a2716220a240998a5106862a72083c59f0b420d341b085270bd208a412f837106b6041c2cf85a10a4e07d40a684fb04862d0c5848277051204b40998a4b144a0d0c54b414d8b3e2ad456382a3025a04840998277143a28d41a18a84820f282427d81f513fd04060288a0a805f00bc07a40ff806603d207ec3c51651006e2f4826115223ebc02d8228802b041c00a812501fa05342d185a102020034011832b020e167c12f8015024a0d341518277019a03f406180ff0035040607e825f0b3e00541518277020e049406780cd029a006c0808a6f148e241c761861918ce01220a6c0af01562a72080c25f0b3e00541518277020e049406680fd0186006c1b580ff8092184c31e8425020228c42588a508037097c2cf8015054609dc083812d019e033407e8a790c8a295448e8048802b03f400a80af1621005608380cd01fa097c13080ff002a006c548814d008e167c2d1813f0e0a2c420a6c0e703a103fe04d8107019a28fc06780fd008e005400d85e70b0a2c0c0da8a65162e11a4547813f029a03fc583414d8156008c00685a10b460cac1bc8b0904022c4207fc0fd002a006c08380cd019e29a45818a65151e02ac51f8055006e030c011814d0c26186431e85f501fe1d1c176816316122c3450382bf1da208743d8414d8df62c4207fc19d1d862bbc07f848b0299041e25285870b0a041c06d825f0b3e03f402381a3026e0a8c13b81950676030c2d186b3089a0d3429880490af2294238dcebf149d14c612c8021094a161c2c2810701b606b42bf825f0b3e03f402381a3026e0a8c14c81eb035e0d3428e8530894b0cec07e802104b21294084812103d21c660fa8ab48d5b167c35644a581fa0cec00a801b15221acc2cf85a3094a1c1622680fd07860d3435ccb290091129607e80c30676096400a801b15221acc011800d0042098452886b90c2618f43828719167e1d1c5ac84a507b614745a681eb00b20bbc5a98ac28e330f841bf85688e0b0f0c01b85a10b3e168c1958b3504062d742b3852716c2137c1888b3f07b20f7c27d8b4d16b22b0c0d0823916951ae607e8023001a16842cf85a3009207d41a6836115860cac29384fb166a0d5459f46b3815e02ac54e813316210cee34780fd008e097c0f28109067604f2322c0fd004600342d085a3069a0cac59b836716ad0cee0fa8b2b05062b1a0f2c59f15e903f6006801500360084130825904be079402780fd0ace0eb428e838b03d60cec54883c30d6619141dc46b38186167c151812f023a09dc3478b57168629545b58ac71542139c11c80b3033205b4301468f96e210962d0859f0b4610c421c897e867715fc2c3859f0b0a041c1dc82a302520cec14c43b98b422c7458a8a3f16122ad421084e7131903f6130800d03ca013c12f80150036167c12c85690772158404f810701fa1a3c21282a303ee2ad2347c569020e1584010857f0b0e22a434786b3052604a409784a50d6b318c5bf46b3804222a400a801b14ba0a0c5328c6316291a3e083857f0b0e161409a812b05260cee0d680da81fb065426f834d01862d742508a5904ee03f432386ab084a13fc5a483c706760ce421082eb16ce0e1c59e44258afe161c2c28b1f052a06b409480da8773097c12c826103ca15a400a801b004215fc2c381eb077212840848299052a296452e813516de2d9c20f8b7087730ee412c802103d6097c0f2857f0b0e1a3c3598425021204d414a442584be096401081eb077209840f2868f0d6615a400a801b0afe161c32f829914ba1ad42728a35158e10945b846b594962d0c5a28b708d67167c1518b0909ca2ad2347c569004619821dcc56900460ee4330c3e1057d0ee613081e50772168409a811f0256129458b8a3f1612108c4c643b984b200840f583b88cbf0474322c117151e2c442588b14884b15a400a801b084610845b28a5d16550ee62d0859f0b461cec0fb8ac683cb07944ef4241886a25820f2c25f001a1aa408489b3004616842d18645065607944dc838513ae278c2108b7083cb0ee40f2825f04c21aa408489b304ee030c00a801b0ad209044f383c9034203f432386bf07d602a425589ab13c601d409384248c8b0ee40f2825f04c21aa408489b3007209dc06180150036008412c89d30c8a27ac2b4824113ce068407e863f0c3e06044d5821d1386015c2fc82eb03ee275c75f89be8c8b274c35481091366005400d80210afe161c2b389ef0796191428e81eb05320a545328133071e278c1ef8b71083e279a322c6a9021226cc13b85a10b3e149c26f864513ae0bac19c86a30d4e187c7618181120e26ac4db817317091916084857f0b0e167c2d184fb052a04cc4ae89e28773079412f800d0d52042401185a10afe161c2cf85a3069a) (q (ReplayFast.packedGroup 6 0x2a1a3b0c2b10ff51be623b86f88eab0704713441781e20c8420b474b8b620b2468b85f28deb0c4c209445987e231a422c80dd1d41156637a85588af30abc2bc44eb897a153427547498fb6089239dc4c5002e1cde18e8af68e372e742b8470d8906104a382c0571f4909ce0198b9a80d709cc03546fb87962fc2378c293052a09240eb46b3857a3812254c4791011129e25384a90aed1ab6185877500d11aa627785970e4519a656f8aaf1d5a1c4c254891e8cc710e46744305878e0c12249c44307ce124c6fc465f89ee1bc232ac31d09b919160358ec68c7300840128ac10655178615787fa82af033c0d18156892f01ac1a34285804a084c10b8247092d080e21b85e083ef3b4414287b082ab18e40aa820303ee2fdc2578bf28c7318e432281f51ab212bc6e6464597ca12bc62f463999de371a2afc55f14ad0b6e19282da8c33156c6d8418d856606322fbc225045617ac62583bc8b9f16342cd82928af3097c16f453186361f32281c31f082e165c57b44f38c720392277c3ab0a89132e23c8d06894b3b94132449d816619a222fc439087e24ca212c34d0dfd0f5e22f815683af075c0f543b9878e0d3c4e2436187b62be219dc08b1d8d0c360cf845507ad0c067c58ec485d30d3c52d4285899614ec2814201836204320f2c69b061907760da84a280fb01f431a417987b60c02081c37d057504062318ed080b706a41ef84a2808713cc277403f807e34ac61c403f869e0d54628402f8f561d8200dc487076d00560808015005e26ec01f81330232278c4d98b710842107c4eb89e7008a006a01fc101139600be00a859f04be00bc1518a8f007e04c40f2403f84be167c01782a3002a2a3c08b8a3f007e2dc4210841f16122c5c00dc1a9003500be00a802f025e04d43478aa0805f0054547802f02622c52017c015151e00fc5b88117002a2a3c2bf8587147e0a4c210841f034e2c2458b801b87be006a00ac1010b3e097c00a827705461aa4017812b18ee0792017c25f0b3e005413b82a3144200bc50381010d522c445c886270d7e02942cf82a30b4612c40f2844d07020d3465d402f84be167c00a827705460404354803f04c200a434781e5050a2c0a00ac1b90202097c081820105d21aa400a81370506273a00ac25f02020ba410089b313be1aa40ee8103008600542bf85870bd2098412c812d0526016c0bc849d03d600bc01283c3057d05e60f3871a80b715fc2c3820104be040417486a903ba04b414989b313be040c021801504c2275c1e3802f0206097c08082e90d5217a424e81e703ba08a45d285690a3a1ab2017c1990166168c02d821d005e05e44e189b700ae0324301823713de29742e742e983ba04ac08181dd026a08042f482e9048628fc510822915a600e406286fd16ee015c31f8381070e17e458482eb160d0ba608181dd026a080402185e70afe161c1308293050a00a4144c02d07810a1609a804f071615a41428b11095e2c5a142ca5d036a2da2100c1dd0202047c0e941dd8226167c12f810305460a0c0e3c68f165505361f08ebf09fe009415f4103820215fc2c3859f04be040c4df814d158e2ad41518129023a0a6450e8a3516e20d0c210841f13fe2aec5648b770e960e0c2b4414d826a2ad2081c101020605340e381d38242272a0e3c101038d0536081811f0cbd044e3478b148207040c0e98113029a04d451f8343025604d4510414d826a281a089c1d30206097c0a68113025231da0a6c57f0b0e07940a681290529074e08181010afe161c12f86a9136626ac14a8343135e04b40e3c9e30962277a089c4b10225058e11c872e829b283c52a83431451044e5058a2706862942081c1030226161c2c1821d03ba040400a814d03ee27aa0a6c04500b6179c0148b7706fa009c17d83b68227040c10e810104be044c0fb89eb15d629645ae8b490252015c11a819901660f1c0b18a2a822715fc2c3829503ee1282081c1030ace0874080857f0b0e097c14a86a916ee19541c5814d0771040e081821d0ace074c08081c705fe053408941c79366270c4ef81c700ae02cc1e5812d15ae10944f1414d805231d2089c1d30b42160c2bf859f0a16149c08981c707161a3c0a641c79366270c4ef89af0332015c05983cb02c70314301414d80762b945a18b5714aa015c38683c7016606647a44113825204b41c741038ace04044f78b7707161a3c5b54101802a167c12f8101043a040c1518277029a0a0c1428113038e159c0fa816283a708d411c8aec82c702ac01b8aad146a058c5618acd00ae066476185f6838f044c055810304be167c151814d050a0a0c13b8101002a0d8402486130c7a07d40b1c5a3146a1bf44838a1d14c205e401741138206097c2cf82a3029a0a0c08981f5150905360898a93020605340908a43020605340968a230156058c02b85870afe097c2cf8103054605340908299008609dc080805b006e00542d080c50dfa18fc76185f90c320ba4024834d06c2149c0f384fb004e00c459386fb06b62cca0b1c5870afe097c2cf8103054605340908299025a044c13b8101043a168451c8a1f15121bf40558ec30c3201241a683610a4e13ec570835b15b505360898a93165612c45934113820604cc080868f00ea27a40d38b2a820f330c5ab41038206096412f8107038e0b0458141078206098412f81d1034e) (ReplayFast.packedGroup 6 0xc1c76a446d99821e6c216441b8ab615a2082c42d0a961334082859b085a28c420d870d05ee3982082c42d0a9628c42d185bf00260414244849b010a17741fb847d085e11b42ce4105885a15842a58a310b7e041420d84cd885e3a4220dca310026143420d8ced03ce0c562418325082a104c18a87aa864b120c1fc832507f5106e009848308d904162d18e610c8a0fe417b85e3020a104a192c7ab064a106a236c4cf099905c625181af08d904162d186ff1d8e19140b880110f2a04143528f311cb635ea266c597099a1eac20a4a31885a152c74885130481289e00a8f248e9b06b43a64a2582c2203a511c1b5013d288623d8bcc943f3dcc49f4a1d8572027a50cc49108720212507cc871bf60b22505c47708f221124b7ca0712dd0aa6794848f02920aa439344618bb611824acc2af15f50906120895894133e1c4b0478f891e1e3a503cf7312c1063e1598075090e063a502ce951f2e3c4c2448a051ea118462478610940b050c0204505848614124ffc0e3173d085e5aa821693f7098c2b649f9855e15f24fbc50f12d927ce23c881893cf022475949d9991e275606e82cd8ffa0b34687468385661a0a369c43912c5000e00186d28ea7000c3a943fd80060ff23a6c0030e991eae00187aa87c3000c1f0417b800605ea38dc0030e3518e600186388d83000c360455f8006157a140c0030501274e0018a9e81af000c06b464b8006192a4e7c00317f1095e00182568f93000c3e4471580061c524e2c0031581270e0018a649373000c548494980062522235c00314b9027e001809e804f000c01343fb80060fea040c08108d526de1648207049e29124d5c2b11d3d17be24385ee934f167403fc00300fd268e18a870c8303108c0c043a5800601d4687825904c2121c3fe81910ea63bac1d283a3166200844fc499b86aa36ba4afc2eb061525560718dc2923f07cc4df491d97ae30842578c1c88b311dc247845883c309b40f0827a920f11f457e48ff83ea34023b4c4390ed11fbe13487ee918316ec2eb48bd9a66165c562489383fe2fd22b9c6cf0ae5205e4d2851112dd09162488cf883ab09140ea48038646120c5a34503888e140a3fdc26b1ffa12ec26c47f9890e0f023f8c02b009d1ea65bb83ba86772ddc37f833b07751d4e02e8bac86fb123c4ce433b805a0df402782f706fa0cea3a7ce751dd118fe029805918f90ffe0a486d483cb079431f43fd87fe0ff4013474d8b2e1ea2311c0f70332224c0d08d2e881f103c78b856e89a703fc26d42e989a608442a0418185d2188c0c046d380be2db2302c1ad017515f62d189d48313039c0c4457b87c615b21d3c75d1fd607e2101c2b310de0acc694884d074e216441a88610fe221c410185b504d60fbc37c857c84070acc1d3885910c220d400c80e11a52132c426874d0ea212f425f85fd0c0a080a19fc3ab067d106653a859715b1024e0a1809284e309c450243a7874e0acc45e886e874f0acc438883510c210647d886710da60e9c43483f309163a2c2bd83991a3621321d3c2b30e9e1d4c2f5886f0646334c1d34419856620d443080dd0ff20acc06e85eb07ee1064191886e8ff321a41f9848b0af6213432cc4470a6115ee13584370cb212ec56c886e814f029c3ea42a99ea61824154857b1d391fde0d78158843f087c26d83b10a891fc66ab886e8fdf16b45cf45f78bee15b23f3c43f1ab51f962d4850f0b8d1f4e287884a8db31b6c36c868b0e5623fa3e0c98f05811b7e36f82ca8f7f07ac5ad823d044903d6011801101e91ef62d38b9e8f73205c07188c08f6b34346ad47a981b61b022ccc5990de11b3623b8d0a8b1f14ac10645479272153449d453799e62aca299ca8d155d020e071808285b714f42ce426782c20b2a041c1c1010507660a18ace83ab163c2c385950b363cca022c447008a07540ec85990b1e0d1c731842f1aae143413385ab006a1712133c6ff1d8e0f7c0b885371309076622386ff1cc20d1c76383df008a076413785990a8e10bc2248d5705b6269c73086ff1d8e0f7c133832d0a661b3216dc44902e22672022c4470dfe0d1c3f487a9088e11240228ec701221eac16d46cd9dc6264216dc6ff1d8e0f7c04e80911cc2099c2cd832d008a3b8c16d871504321b344d38991085e14ce63585328d9b10bc29bc48f1d5914ce1f9848b084e1b343048ffd1d1614cc29b8de28f53111c37f8ec707be05c402284491cc202443d587a9068e1fa43da8ee30f6f3dcc4c247b582e2166c3db82db134602743da82191c8e14d46ed47b78b360b6c3da8e528f53111c76386ff07be1ea23dac09b013a024438a82c48f5703a407880268f5305c47718cf489d716bc27546f988661be2143c197050d1e9e2d88dd48f3b11ec53e475d879a1d7220bc447082d125e2c1849685d30f1c174477b89063ae20c5c25f0315076e0b081da82e311f454a415782e2055a305c0530ef506ae0d5860a879f0abc1e7414f8902053a3ccc47516c51e5617b82fd08311e3e248895e8ef31bfc1de43e18a7e15141f08b2e87af06743ca417b835a2c92067c1af019e05ec1eb47758b1a1ee201fc775007e0d7c1ab8351186d1dd6675877506d60d8c62147759caa0dc461a47738fe2386224bc58b0b32164424b476d849207ba222c4450b1a294a291c523063a3b6c2c58ec88ed3266c6744765888e))) (q (q (ReplayFast.packedGroup 6 0x37c06d8279082e236c6b3881c882f09e435985cb0e221b9438387090d8616ac20b8a2115720fbc76a83071c66208c25e8f570f71105e35986f087d70cbc06f8417065e037c06d85cb0e261a5443c88c907d6237c4ea8c30865f0cbc10ac2150646120c71280e901e2274c56c432f81be0cbc21c88e4865f037c06d8879119223942e587110dca0cbc2168820865f01d407782b3065e06e45e7442b9026038c45243e788ee27a206fc0df07ce16b406d85c70e0e19ec51c889087cf16b406d86550b8e1c4c34a8f0301be10ac36086fb10ae10fc23b80db0b5a171c38486c307cd195606f842b0d821bec13485ad01b6195442146fb84d216b406d8817173d1b0606f8269085616b406d894f173e1b0443680e312f91b062d680db04d22e7c06e865910da170c3ca896e8cab27fc49d445f96ee08aa1f3c3e710bd10ae2d680db0856171c38487130ce61a544ec43e787de0f9c76a442b81be250c06f85ad01b610e42e28075085624ec1f786fa885703bc1d243e7954a0c1c189c4bb09b50a5e25e854d160109fe42788550666211213cc5c3048334a400b41d996ee0bfc11541699e5a07640b4413f8b5a04fc2e341e18d82090206fc5ad01be036c2e381bf8e261a543838e95141d06ee399838e81bf0a5c21580db1d0e037c0dd85ad0b8a1c1c365870f0dd61c243398d57037e3e044948933146224e20dfc837107620e413c88408377037c06d85ad1d0e171409fc9f70e11037e2d680df0bbe20fc3ac892c81bf036c2d68e870b8a1c243398c8f0e0e19ec134827f0e221b9449f87a5107e24b406f8491096a39ec0df81bb07ce078409f85fa83c316b40f088fc852f34a4215845f01b6111c3b2868109fa0fb428e8269052e0c4c32a445f926e359c41f442b88be10ac2e1801688bf34a4215c42b08be293c1d2888c949f03745e4442b8856287a51cc0db14711e6e3cd87629487334400b4a398b5a380451ac1f31ced28c625e81e3066613b24fbc67301e7205c64740eb81e603ac4e9442b9a3e2b6407980eb042a274a13cc3ef0b5a12f414b833309da09e421549cf87de0a5a40bc0dd1a3d0bf61a382fd08250e9615983a4820b041440b49c1815227022c7c2370b1d127600e849c860b02ac1824159835a05623bdc08b139d18fe02a863e8e630fe43bd45e39f0a00345be85e50bc61774014802b1de9032e06587308df711dc54c463984661bea24ec00f0c71066e0cd849c8e6b11fc39a4401912a10024e7c091139d133636184cc93d311e442b498988e6231e23c88628fe711dc46f47ab88ee228237ac473121d130623d883a87eb06d43f9413f89820fd455240cd827e033410046b3887e10e446d462788ee11e442a427581c609d220bcdb911bd0fae46f8d8b10410b0e6b3886c819b0504066813e81b7036c20b850d088e13f20d1c447082a111c37a87aa81b7105c06d81a314c6334403a80410a1a3d2c15e815f069a170c1518e03193202a403486270d7e0fac1e38dff06f2330435940db918e036c4c48041034614347a58321013a026c16185c300820a8c7568d5f095e380a4c4c8c71cad1ace02086b28e2b11dc49b46559d5a0dd6247898883e30dd420b41a38a1a105c38a81f10346346a0f8c9e90e2a105c28685690a9619540f8808493d3036c38ac715118e31bc20b49c58b423b924adc47711c5231e20b85191b62152c6608e90910f11dc23c881a9007111c3c84715882e146438a8479101d1e6e23c88208e2b105c38a85ad101e1e6c2178cad1afa03743e9c65911411e6e20b850d09fa362c4504715808221e227ec31b1a362a1c27e44178e2a105c32247158fa6144c38a879a8fa7170c00b86448f3739e45058d8b0fa51e562218bbc8e9b1a5478147159aae1912386c6710cf63b62378c8c7103610b446d46c1887611044b846458a26281a2dfc32309b911b65ad846c8ac701bc1de456186463b6a27eced1071911b60f5823d0445036e21f84390a1e25ca020c0db00820dd62868654868319842b441a39bbe15a209cc4dd062e271206dc4fd0536004c020846d062e0c9c38a85c3082e11341a080170a1a13644e28a6b0b2e04241ba80db034604e402780bf110d068e28681a3170a27a444343758b86257455787090d863ce4183844d0a1a037409483751416102c287895a89fb004c020846d062e0c9c38a83410b42004c28684d9138a165c2c8858b02121bc2236c0410a1a1372216c4911e59105e009850d072f0c6419188031db60e4e26487aa8683355c02043218116026c0e8431388722502141c50f133107c624881f0808310b42a5804105050a364c687df12f50a0e50c81f085030ac46fa41f78b9e075a0f8c50f131907260e482e0820b144c4fb40fb81f6150a025c0871cfd01060828281008206d43228db080830a04082846d088e004c2868db10082079c0a6828d05060c841c681a706261eac09d4041820a11b41408db10ac6158422380130a1a0104025839519da07c4360804d021203a43a6809e8083041423682810b7e143419081ad008207dc68d4281820a11b422380130a1a10b4190810b0682354c1c68f3d06261a940f384fd05010c86082846d085a15842b184470026143404f804d06360e5a025c44700960c841c943418682053458f859b082e1c52140c5a307f60a02322c5610945133e79f8726899b) (ReplayFast.packedGroup 6 0x942ed85f1039e07a410586a500023b74102420b8bba176c0088023004a3b443e484c083d322a40f4824b0ad9073e00885f1139a00442f8820b132e073a105cdd10f9e00442f884ef12de082c28d88d3002217c401281ed0c56078c4b645f1809e3cec35244ef8bba209c4b58017109a13bc2f848278b12147c2e9820b026a17523e7c5db0022170c50380db002e17c450385c3002e176c06d87cf117e209c3f780e3042a240a3e7c5c3140e005c423814910321f3c6ab884a908f281c2ee88d10f9e355c4b445f196fa16442ed8783150228c4027851519610796469877103ca0e5e1cb88cc81a73e1c00f40958b6609ec0698f12803f225c482801f12ce02544b08a4f12c61f9438486730a1e211c62a8b3b01ba347c4ab401f803e24ac4b0851f1e95025600f892b12c2005c28f8f4b112d007e4828a4f003e09ac04a85f10e4e1cb47a9869501de0a9c1648847040e093c5228896812b258452789630a9615344b284c5012a081c26c8bd50a1a315c4b34a4f9aae2582521c0bd05e503be34a86790d1603ba51cc967126212443a541fd982a36540fe8e089463136c17f856c8dfb19241768aa88c671afc1e944b5838222321eec3dd0c65109e60d8c2108aa2f0a19ac5150a0907961f785af08ee124421887a7099e3b3c39387290e561b0c36786e50fbe109c25a86fd066a079231ec6ff1e720eda27ac4f516710f4e1a78cae866f18f47b1842307a60cdc3a34a21889639ca47fc8ff03fe07cc2ff8421174d23fe2ff842111fe2eaa507cc2706ae30aa506c2bd0d491e56006879493ff0d5c60649f78b7a175a3d2c3471c351a1624087a48acb010474d45078a7615921ffc51d0a0d089e5558685044d0fee1ff892281d70c7c0758eda85b3314c16c835b06ce3962194c59706520fea281c5dd08fe33c21c9cb0b1e0a356a13ac47b04e9006e3998f3900350c662908f650a060c641c9456381c6158c77b8d5a87c30f641f049f38f920ef22afc55f0ad1260e3968f868db3123c2b181490db121ce43980e3130527a64c080e310e1242e50081ba911f229c07188148c0f0acc3034723893619aa0fbc5bd0b3e07dc147416f8456088c031820702de29dc51b42b9911e17ca0e4c2b105720722076c2b1039a03b2267c4cf0f4d13be0a4890a80072b1469984ef0e46012c0d780029107058444144a988ee12a2239c47708e50a265bb8289009d27665bb83c08da7110c3694825904a0eda4eac0dd074924d604c809b0ac91bee37d801a88e711cc49a49d39eb20b8242bc3fb10ad15164e9854519ed274e0ce819f1a292746609809e81db03b475249a7962e2a3c2578b108ac705243cc4325855e158a0d1c483088e0c940d149438d5234cc345854b1285268e24488bc8ac711fc1d587770b0a160c23386ef1a6606bc2b1855e933710a43f549959f0e216a4adc7090e2619cc7a9869501dd250e3968c86902f168c40b43f987f2268a065c0390195087e262821e8e9f0d343a749079b6e1faa477c54b1d3523ae43c87cf110123a61f78f5691c7027479740eb8b2e03ac5c945998b2e16442cc4281890a0a0246dc0d109a515ee2bd84a2919f12042ee89c48aeb038c2ba8b830b89232e60f81ff1bd523166918f80828317ac115413d828204f40d2810c91270e14226489195963f4243dcb5b1809217e220817690af176c4d3485582460e522ffc5ff17de07cc60448438a3a15ba41cc2590ad920de648897e8b7316e447585b511ed16e62db85b913292096399838c8f3721bc0e089508aa314344f280da8a2f15443cd851688d3336477984688b5716ac2d4898c837706ec1db46a99ea23a3c10381430d51173618d85cc903b28444e8853e902f120c57d47598eb22e2a3becb390ad11346145877c87531774783428589a20a141d447b9892226521a2ce4b185a0d6c72040fb868a3314508809d01f515160d08d4287530ea42a247a59ada11a23acc75919650d2e0cb819906963d1426b479b86ce0d6c6f7479580460caa282c55b0fd214143d847738992136a3acc37106b632aa2a1c2430cbe0252272c54317d10d5668c835518222eca270c4e109c6139471044e19b3213846d246fb8dfe0cba378c7b1012a149a2a1cd9906b6367216ccc3b05b2311a03fc5410a86018403f46c19a76224c6c846b380660caa27fc4ff1671195632a8bf306ae2fba32ac35f06e236ca320cbf51b6a0d6c6e24235846a08e46ee45778aee1902066c0cd05c106066898e311942386c71481811c2519065f98bed069e2fba2bbc57706ce0d6c6d64577933636ca28bcc07069e30221aac36706aa3472260c65b0c820d3c321432f8ee60cbc5068c1c887f16c46e944178a2e32d2197cd6f069e305a189c09d1f29099e5f28c2517c10916260893281df2acc1338fb081bf037c19780ef104a232c122843911d109160e080db0aed03be06f832f048a256c23980ef11de241c19188f2848b0cbc06f88e90b56036c21c85c50e121b0c383824511c60fbc76a88f3060e23141898f56848b0cbc06f88e901de21ec21c85ab01b61ff40dc824487d71104368432f865e037c1f58215082e10b623b8874882f221c2e18a4287d70fac06f887887d70cbc06f80db07d61fcc221847308f2105c40f876513e5105e63788ce87d7177c3cd87f31192172c389869501de0b32197c32f07d6)) (q (ReplayFast.packedGroup 6 0xcc6cb8043017a36743f880d18936113c5f48c590c261a5c31a8d9b07b6057414584a2817b36846cf80331b2e02f42568d4e817b048c0878be91a060dac20f801e8067010c01980d11b32058c6cf80bd1b42107407f40bd82c606146cf895d01a236646ce8357003e02f42108d03021e27dc2684163830a049c6a781151a0604ac5f480ab01a236646ce84e5078e0c142118da104ae1acc17c849b1b36113c0b1875c84af113428f8da700160f8c20b8dca81ff007c1af825681a300cc0c28ab5156e267c18580ff1e72130c06885bb12ba3572185c1850066267c021804f090e039c1858043156a2adc252823f1b290c2e5f481ff1b1106161a58d9906b20bdc6ce830b1b3e061425589271b410d666ce830b1b3e0d2c6cc87910619067e2558da082af2a0c0cf8ec31a9e0f5c0ab8d3086970c2c6cf8d9d06ae061400f84211a06043c0bc418586160c6c3c88d9f1b3a06141868d98830b0c6c1858d9f1b3a0cb41c784b103090c3625884ab1a9e3b4c6d0430b888e36742088d970606100c0958be918b2185434d895f0616366417686ff1b350c0e1b3812b17d1095e0278be8830b048c6a741839a9e060c0c28ab5156e17b2117c9c30add07661e3806981520db403441d58236340a0e4c4af1b3906de2588d9e833f108418241919b3e12c46ce41798962353a05ec4210222340a021c04b00850286319861a80cf19246cd40439b42021c044808b1b3a12bc6a78949191602f45f483c9008602841b6806682c71a5c77c40439b3a022c1a680431b3e0d8c1ab8d97142a3662021cd9d0116010c0b18da306ca05e20b1c043069a13d4021808b1b4a058c0bcc6251b2d058e0b18da11b3a0d9c0bc8be882c736741e58043069a028452086ff1b2e366c1b3805917d204c405f80b7023e353c6c48c8b1a06058c119803903323e22021cd9d014213946cc80bf016e02f401e83c706b236246458d4f1b46014c0b1861f00863694119819e808700f46ce83c7017a353c05b8c8b02c618746ca86970c3e06446d080431b361d742278700808702fc6c480bd1a9e02dc64580531b2a028455a8ab700863614117819f9fb6066408f8d02832336740bcc0bd095e353a021c53b03aa05e40218cb082c72e440958cca828f335c73e4139945a28ac2f640a78a42005a046c5dd1355017e0a380a70272017c0b18471011a0a6c03a82b1039208ac12b83a31dd504e60b1805f08e2051c09c808d0649051e02f80a702c614bc568413980be029c0b1852f0272051c3f980db0272017c05381630a5e051c0e687fd01ba1fba0b1ce070bba029c02f8471138a1eaa09cc16300be167c05382b10271058e02f80a708e233c403a825f1ecd054647c819080bf017c23b8150828f11dc4bf405f80be058c70381470606067c24481b7085a010425341b784ee037c56285971285067e02f81630b4e381c0a385f30e4e3d4c0c4842d0d52037a0c4c0411b19058e23b88a682a3029c07382b308e21c5422b891080bf167c053847100be04e453d85dd02a211dc37a4151814e11c453d85dd012611ca09cc0a70752381a02fc0a70566017c28f87aa80bf029c15987ab02c6029c1598e0708e229ac35884dd1aae34a45ea8327093a3c5c2cb8f1d0272054452f805f07621c6c0c44163814e0acc6d387aa828f11dc43e40a799fe029c23888510bba058c63940a7828e221c42880a70996037c26289431051029e366851f10523d040a38887014e1cf4313414799fe21442ee847118e6051c28680411b7e132a0a3c1d9033e051c31381b70b6a33fc6948a0b06661d9c265895d03fe0dda0ecc1470c4e0c1c67f8b5107ce12f40db8d2914160ccc0cf85b503e61d9c27684cb0dd61c3c3f241b788ee11e4427419f833e142467f81470c4e1c4c3f287670995067e3668163855e12a20a3cd5719fd02d62198d8680bf1bbc66783fc8003164426c85db028e2e540738b7d0aa617942ee859109b60c7418b81d90f0618ac01d805f04560e840008c4b0dee196c350819f02c5017e2ed8b950c5600ec02f83b100de0874352864d0cb618bc1e280b5046236dc350860108d6190c186866a828f16442f2822909b6088c1d882ff1df61a94000862d0c9a051c1a58a490ace06dc53884d70a6a08dc01c870486970d2c2a740e7874a121c33780e70c2204e2297c52f0c23147c120452f8a5e097c522452f9d4630041238f4685730acc57d40eb81d62492049c09301ba3ec433886731f2e1a444db8a368127121c03a82b30ffa06440dc809281d703ac51b868b057103ae10380eb0d0622ea075c0eb12a621c407782b98e5a1ee415c445780ea115c34886731ea63ec462d8ab288af0b241278d0e81d7249445d89a5055e03ac4d083458bba11fc63940eb868a23dc07582a910e109b62908f4a81d726943ff826d1302005c29080ea84db26942d08641068a23dc2d989a504da0fc43088f29091e1c9c30b8f530c123a3c22b82070a5e0e6451d89a88ceb3a547944655855e205a308c5b30c2119063e589a0868b0d140e6829b05620b9c12f88ba868b0d140c588ba868b24941038a370d0e19d47d880dd13d2347c4d2420b868a082c50744ef91fe1b02260c4911a121e9a125c24b09822f7c1ab8be089830d6c1af8d80849735c45ed83711ae5082e1b8835f1c7d081632a864083d3113c24d41cf8022) (ReplayFast.packedGroup 6 0x166ce80291b3600146cb803117d2316430986150d2e01dc31a848f1b41001600282f71d8e36741ef8da1017a001417b8ec71cc23ce401c8d4f00e6046c00283df1b4200c45f48d9d015e36941e184df0052366c02c8d03034200f401b8d890466180c6ca8277062500f60188be9015e36940148d9b00b236143ec82370ab218c201bc0391a9e365404d82d70e3a086c10e82268063001408180311b3e367400280291b3600cc6658d9706c6101434e844f061900c601c81311a9d0016002805d1b3200e46a780291b36367408b8be909ca02bc01b40059b3a36640348d9f00ba00e46a7811717d20d7c0d280291b360bbc01e8059015e01243098005021a030c2fa40059b3201a46cf805d0072353c002811717d20d7c05780490c26185430f869700c2365c02181a503a22ad455b810900fa322c1da8031017203e42bc407d8072353c02e81a51b3200a46cd80331996270469887870eb901a601c8d4f02360172002c0391a9e017408d815f00d200146454069806600e46a78d991b3e01a45f4835f1996057c0b98d31018e367405780490c2a18dc21880e480d300e46a7811700bb366401c8d4f1a0601a402e84210262367a02ec0691a0600a46cd8d9900ba07e401c8d4f026201f2036c3e300d901f66ce83571b3d01760198ccb018a00a46cd82ef079a010c35186a71fba3b0c1ce8cbf0e8e0f5c13b8da11a62365402e846b135a1f62034cbe909ca00a46cd8d99079a367405786b880c300a46cd8c59015e03f201cc1c90322368401c806100fa01a42728b77191501f66d080291b3600e46cc83cd05de01f435d8d9d0166192203ecfdd0052366c0f4839a80ef3f740f4863480c301841a680291b3600e46cc82ef079a010c1c383851b3a2fa46d180b30092004c3098f630672032427040619b2e00e46cc8d9d016601841c58be900c7028462c40619b2e00a46cd8d9d016636646d180611a6206bc1e986bd0d763dfc7ee83b90c6a13842278adc80c300a46cd8d9d016600cc66583d3018e0bbc01e80590bfa1af201cc1b90052366c5208d971b3a02cc01c834d07022fa407e8c5880b705c424d403987be3b1c0198a4100520eec398844d076e11fc7668a20805336740318d4f022a00e46cc80631a9e00a40198ccb0dfe016c1a683811a622fa40f4828680b706bc02d403980c6353c04b8d31032e015403e80771b3a00e46cb8061008602a4116809f036a3652067c53b0d6102a61a783c7007a293204bc07700fa06bc25b407d9b3a018c09340779b3a018c6a783db0229018e03080431b3a018c6cc83d900ee027c0d38d9480ef01840148d9d00c636641ec86ff06fe3654126822e80c700e46cb806317d2316430d86bf015e00e41e98d9680e700cc66580c503a9018e0988028808b0d3c1e387470846191c3558a5a807300a40198ccb0762322c03e8d991b3a0014054816702ca353c698813117d2139402486130236340c19b810e805300a40228da08053018c64583b11b3a365c068806319160ec46cb8d9d1b3e00cc66580291b32025c34c8f6304a212c468181171a9d00a60318c8b005201cc0198ccb1b3e0ec46cb84051b3a0d8c0678d31018e0bec01c89ed0c761a7c18740399b2e367c6ce836300aa00cc66581611a9e045c6818039033a01dc1c183ad0c02362431c8da480ef00cc6658d9f1b2e10143e68da309ba17644bf891101b6052477089768053018c64583b11b2e010c6ce802900ee06440c140298066332c6cf840506c600a45f48c590c2a1a6c18740cf9b3a367c0318c8b008a368423187f702e605e2031c0331996033c0318d4e821f0d846d041038086040a067cd9f0066332c6ce800502ca34c41b0819e80d300cc665806382ce0012022cd9f0956367201bc39f009100166ce80a90066332c0228d9f006e365c1b1840514e61ab4310800509e500de0228d9f1b3a010c03182f7006e366c1e28069069a0dc41b78be91b4600b431484ab1b1e368201bc063084a010c381803680c701146cf8d9d1b320d5c0ec4045808a367403180cf1b32043c0988a41024f353c08ac4af1b41043e1c086ff0775033e6ce83c7019e365c1a78068819f01140218387057501165f480450e0501f61bc86fe808b36745f4848d1b2e2ad455b834d09ca0dcc6d18f3909f213c428d82f7089a1034022859c80b70f7c25b403782062fa2019cd9d006e367c2588d4f021e340c6ce80371b3e033c6d0807d1b2e00cc1a6805b1b32108408a838917d2055c541844f1d860f5c6988463074e366a08ac0371b3e016c0198d9d096221546a7405b9b3a00dc6cf84b11a9e033c02d8da0819f367401b80bd8956367a03ec0371b3e36740cf807d1a9e048c01b80d11b3901f66ce81b7006f36740198127025604546a78be91a0602f46cc837906fe365c6d18c590c261a5c2578da100fa00dc698407d87be12e40d7807d1b3500de62c8613002636640cc80370166010c02a816303361abc6d083cb019d058e021822d1b2a12bc6d083df1445033e6d280c988d6365205ec12b006602f41c2825c817b045468181271a9e36740958be9060a108c6d08d9718b20bac30a80bd1a62033c25c83b6817b00dc02a80c90bf100ce05e8033024e353a019c0bd02562fa40198d971b3a0c0c6cb8d9d18b2186c35f80ab195e366437f806681ff09a43868c8e817b)))) (q (q (q (ReplayFast.packedGroup 6 0x5262d087090c12194402a805900a605440a4875682a31c247a98b748293116c3c585e10f9603643c24147937a1e2a06cc79d0e7102d65ba8756814301ec2e5408d8142023406c80b5028e1cfa06cc05500ae05ac3278e951f2e0aac7c38788811b0234067c77f0f3e051c5ba40b58142015402b82ab0e7102860508797011a02843d6876b16ea05247a980dd0d220b32050c08d016a028414f805500b2014c5878c9d01b234fa05ac0a1057a283402a805900a6351406c8ca4814302d424480a102ad02d602b80b5019e05440298c9502fe2ba40b1415780aa015c3ab8f150b621d7a067c0a109221d7a05ac1510142167c0298f6f10ce033c66d8157016a119410b85bb0e6605b40b28ca9191a139c6514165814202d42408f6f02c705f44fe41578a7a054405080cf165a15b410980211e4a22f479a41518142054406780a102a2055c11d856c82af0544050805500a614f40ab81631901055e0a8853d01420154029815718fe058e448856c82af054429e80a100aa014c257856d165a3f447778c7082a3015402b8d390b3e182c2a9805500ae34dc25787171a4d03662cf817d169d028606c8075014218fc029805900ae324c6528a1702f5036603a80a100a6016404e863f19b23292050c07501b2014c02b8a03014103660a8860700ea03642de85bb057a1ccc0b281ab02ad0366303859f02c62aac0b28b2301b202d42ed82da82cb01d402a805318f1058e3038c3d056617ba0abc053194e328c6368423091e1f5a0a8c6070935051e3458982816b30f46718f34811b023405a87ed00aa016422d86db0d16051a0a4cad516e902d605a800d08921f1c22587b30fae1be43448b750f1502d6006844908960a840a486db0d162dd40a486d70d9e1e143c48781091602d43c6841702d9052602a8059137a3a2c3e2408d829202340a8878d0a3e3d2c3ab415182a2003402a80530a06203c5ba86890ca61e7422488a082a3140c28f8b751ea62afc3af41498fea0524467875082931dac0a485e10fa1052602a80530f3a193c7cb814796ea1e5a0a2c2b7143904f61d58734827708140f981f50d8227fc2ff40f780122962006c2a10019033644080191141031e31585e30be1003678c80c70bb2147c292808f001a3c6443c80f7086e22aa063c5791af2069c06382c480670ac45af400d8bb2147c4608f1911e200cc00688c10bb2263424880cd1c62126c3c886c9051903364c684370a4a023a019c5d9118200cc28f88b480670abc46085d91e3204ec0a280cd0a06126c1ba8032819b051c06685d90a4a176415781451e321e5409e41478a3e1762066c5d70b1227e2019c03303ea3082006c147001a052406688c10bb2149428f8f870e5625ec07186f91095052606680dd118205240a889728293230406680e3001a21720a3c5d701ba05220a2c2ff14860b9a066c5d701ba163451980cd02be051c46085d91e32010c32f86b70eda07b409d800f00420abc03f842b0a9a382a066c0cd0bae03742c688c11e3200340ab876d142604ec0a282af082a20220abc043028d04ee3b68a1305bd03de2eb85891182176478c81e3000a1db40f781ed1426022404c809d001e008401282e5028a0b7c46582f309460afc0868cf1136a0602066c0e301ee1764006851f10b5003678c82b1039a2d7c06682e7017e003207bc40300be124421885d701ba16943f180f7027606e43dd414781ba175c2c68a33028d05462eb81498b1a28ca0a3c5d70b123c640a489ab028e206a0a4c5d90a3e175c2c48f191356049a0a3cf190bb2038c28f88de824f038c410411593220fec4ce407b80f633042e1895d085e0c7428c87370a420e34263834080f7049c08a842f00f5049e21784191c6901ee3408593150e0c6c1fc84831a3615f427e85cd1d8a14740dd807b17b9045622184390cb2007a087c4fd0b9a1474485410983ea307204ac2691a4a07cc04a410384d21c8464740fd91061a3207cc29d139900ae4c98c550e12037401540e5898a1582069c65f028d03465e583248173162c05c40c98b4e16e2063c24d107102e62c18598814f07046a4801e812707046a4400b811e002c28f80a711b220646b382151199002e04780930172355c00f849111aa15ac3be80c911ae002c06386e2819315340f240c78a96079205cc8d914d6037a049c7710126236400b88191ace0e5a049c2a11cd2175400f88cd00be162c2188abf099a3b6a047c90912de023c4698093018e24b2049c0c901262262047c0b9125a023c33e8f53146e081c0c58898811f02e449685b312de09ac13d81df0faa22644b6825f079e146c5bb808e8173282406487270e5a3d4c34a8e8f01720b22064c849019224b4077872d01a503264b78899018e097c1e7818b16ee090c1508c04818f358c14e851b1132030e12f83cf03162ddc43d40bd9ee6007a05cc207049e291444c40a9876a0f3a050c59f1d55027e2da851109d1025e05389b1002d01f6020899280ef13147b24073863e1542034c03f02660cba033c00118e5018604d8087013206a43a9830080bb12d4407404988f615d2021c1e3000900f630c850480573d4c24382b300ea0544341400d8bb21494027800d0056080409d40398d6e284c11140378a561592018c37b1e7100a607587dd1c1100160188be9000a0d346ce80af0092186c35f802900cd) (ReplayFast.packedGroup 6 0x38c325885a818303045a040bd85362c6a004c009017a179c20d873313ba0eda004c34d0bce17a42c2815100f6036c58d8b6702660e040968121154e27ac09c8a590012066413b84a1058e07140b08b4114fe0f7c080805a82a316842cf8145802a22e2069c583191102f604d808b0abd02d603d80db16cd02c62f382888153179c2d085e90b46228405487e70f322c2c22c8a248153168445840a7944e167c1518e8d160502962d0859f1171023e58a82d3165500be095813116ee00ba046c1cd1af1020607187ae80df01bc00f808e80df02f40374079890e0ae400a8d0e80df226c0478017001601ba035c01f12e101a62d685a911c2208c46a806788820122030c5c90e1219cc43c880f1f021f4a028c0db10f2203c46288a0807f09ac03d816b101620244e78810803f007c28f82a10169007e01f801f1e3e147c39e8b211b9500fe28f8570803f00fc26280010b161754291801f0ae205b466b84c3081e174c0998154807f000426c40298b6a23a2013c00119ae009c06988a90add009e00582a301be00042d082bd004e1464261800100160a8c014817103f900a61518e09000a09840fd8de4804f0af458280290b8201ac00280eb057a00a4704866109c6382a00fc0011aae1dec6e5401d8a9a1592000c515007e007c3b98067004e0bfc290801f004a14541a3851f007e085403c877300ce009c00585670992008400e80e70a1a000411485eb077a134c02883a3014d01464ae8051049e017c4dc8f1103723d8403080eb00e6172c2d38ccd0e2224bc37c809e80a332dc7378c5d1d060d6c028406199c237642a68557041a21cc33685490ec50006290801f004a14541a3851f007e085403c877300ce009c2b382590992008400e80e70002168410d8c731dfa0ebc046849b0b820f944dc84d31de2126c4ae8f610151009e11582250bd6083c2b68d4d0779007e01f801f1bee2dca00fc51f007e0854290895d00f214543df805f0016039c28684d5062e0c9c79c8067166201a42f58a310102093c12c821b0cde0ef401380a707460ff423489b9032a01840a98301036620045c482a304e20374052801f147233a43068713013e1d3442240a58eb2092c10280a503ea08d46228c5d07aa094a053c95d1d8a3af447180a8810300fc03380690ad9019e290851f00ce0ef41d581750bee159c10d86f080cf17ac1d78f23045500fe290851500ce136c24b821500ce1dcc2908b770a3e145404085eb08fe11b4226803f0f1e257424d8cfa81031dcc2908b770002147c28a80a700f2257404040a78b421c7a040c6c11e2e15b2033c521014e2ddc073851f0a2a002c19183b50762019c110856d00f23ce44ae89350af61f0404080a99c9e082c3c74067876a019a053c0010b422d441da821f0bd901e610a844c80df24c4053884c80d3159c3a4400b801601bc1e7400b80162f2c0348145187d01a612f856d055e16842ae80010bda02a43b987db0315002e7a58a67055e019c054826d04be062c28a81730f5209b40bc800b04be062c28a817316b618440b48b3904be0b1c2bb803f0a2e01a401d8121016208c41f4835502b21c0431182d900f205420bcc18b048e15e46bc81a70589002e2a5818b0a2a2d6c28f850d04da002c0bc800503c63a6c075417984da097c0c5851516b613d400f817907d20464099812f09dd05e628a818b02f20c4c32b4179855e16842628afb0152136a0b9c24717ba141a0b4c2af068901ce0b9897300e6263445680e710ba359c21e80eb0a46007a039c98d115a039c42e817312e6038c039894102d211fc4c381c1072505a64c688ad01ce21740b9897301c611ec0398941122e3ec43da8677130e194c36386e508120fb40b4417382e619e4389898d0fc2334c1948a75085e05e428685cb089203aa0bcc5bf131905ce4c68d1f01ba3ec448b40f384d21a543078fbd059101ce456898d00e60284157800118e6245c4b98073001a10bc243850310ba158c4c3407381d626340b9817911ce032407986790e26172403986d282f305cc075817906ea06220bcc5e1115905ce0758973131a22b46b380e710b9027e0bc809f127a05cc49c850f1b19027e49b817902e624e4590893b097a151c6f687290dd2148c494809f126505e6248893282e7355c49b41718576136a0b6c2f509b9051e0a3803e82d7204c02488a482cf3efc03e41658b42236a029c0531435032e02980ca82c7014c2fd415780a62d4a0a5c0530295001e029800682a3014c12a414996e22c520a3c12d065d036643782a91245033e1c88131071902d62ea858b17a90286224800c811b3ccc740821880e701cc2e34055913e0154406405992ee218c02ac0e30f79010e47680431331014e04680530e121f940b680550c320522029c0531ea601540ab805786462d42029cf5302a2015c0a3805507563bac02940579ea602d202ac05900aa015c067808d058e037c03e87091ea60aac3c94059811a036c02c86ed1f72028202cc08d019e0b1c06f805902da355c0b1870900f9016602c80570a71033e06c808d019e264c28680db007a143c0b64149811a169c03e808d0b8e1f9428680db0a0a05b206cc0cf00fa0232067c0cf02920592029cf530ca201540298b7501b1059638481639ea6055e5ba878c828f18247a9805500b2055c5ba814682af3d4c0a8cb750f09)) (q (ReplayFast.packedGroup 6 0x261403d8bce80ab0154036c869038235244c5405580da01546948d5703e2017c03789930886124c38980ef0dbe19a474886950e86219416481bd038615341198549029501b602c886312b601f202cc03d002a23b202ac1f108322a2c68f403d807a01b402a804100b2021c21482d4810f0164248800b13090166458821500da015402c800b101a359c44f405980da015401e8041123609ac02c406d810e018c047801901c601b2047c01f12350156459803d10d2248412f8e3d055e0a6c6bc81b900aa25e424d8df3163215f202ac0e302dd00f602a808f11da029428680db007a0a0a052c99311621c240c58f53040e3a3c48d408f80aa023c4ce4055811e015400588b280ab002c05280db10ee09a409f8054814b002c69484c515b201bc2218a6b0a1a02941348054814b207c36888dc811f007c043898511da255443140878142007c4bb4085803e23b2036c01f10c5018e00f8984809b139c64d4015802a24fc41f8b99013e10e43318bc90e121c1c38886090dca03f4022c947140a23f200ac045049e00546db8e9a808b16b470080158a1a15a42a5850d0b5a3d046904013822a21ba004c0a7009a00540048013071615c2009c68f010a004c0368741009a018c00a80090b4217a42cf8b6707060e245ab8b43166e22e411580b7023a2954062804516ca11ac59540858a1a021a036c0630d1e005409a808e809b005400485e908be00545bb801500c604a409a804d0026179c2f4819300de167c2d188a7111e28a421988ae809b018c09780148027018c00a812f00da152c24482d5010a01b40318015001217a42cf8013008201342358c84810b01b4244854b00de021421d8b70811f04a4514406d80c6005409a86b480c700240318571002a0e2c58a8b11016a12c4547406380c62c6c03684f5161101b6588806f00da0d3c583406d802a179c2d085a3005a0cac17c8b770779018e2cf806f0b46018c584835d00d9018e2cf806f0b46018c583836900db113458a4063802a16842d18c4080b70d8c03740158bce161400a8063001215b41f1805a802b02a4004856d014a00542c1857f011e0ffc03180ad075601b2056c063001215b41f1808f0afe161c2f4859f02ba15ec17181b305320a8c58140a98936018a053c0090ad9023e0528063091200242f485710ada143428e854b16b6088c2d0859f05aa22e2043c0090ae10056004856d029a0052031c08f0d1e00242b880a5014e02b40438a5114aa0dfc1c28a4b00c6291a043c0870242046c4d340878d1e2d5c0438b14814f023c34789b303a6278a052c68f001215b42b8859f0b4613d4052806f0b3e168c2268106811f1a3c004856d0a9615c42d085e90b3e023c00a84f716b6053411188b9010a108c57981ff13ad023e004856d0ae2023c27b8014811f00242f4801516b6088c2d088aa810f04645514061824e237a00ac01503fe247a00ac009138e07d4558400980c2023c00485a10b3e041400a855b01b622e2030c08f0ace002404780a709fe021c03040a7810e00242c1857f014e02a473189eb00223ac2054c567011d029e0478087001216842cf8b390a4e01865a489eb16ee0182047c087001201bc2d0859f011e149c08289eb017e0bd40278b3d00220d1c5a4835108a22d9a047c08f0a1a021c004806f0b42160c2bf859f0b460054053850b065a1bfc05489ef13be26fc4ed83d1117200ec11c889513c6272c2d38121026604b41bb89b3137626bc17680c5016606640b140a9801202a2053c009011e13ec0548087001201bc2cf85a3014e277a047c087001216842c1859f0a021bfc29f833b13d6036c0a240878012023c37f85e7010e1de2047c00900de167c2d180af167e0dc404740af801201bc2cf85a306b60d7c2268b56815302fc05840a793ae0d5c052c44d13c5023e2268b42810f11bc1db406180de179c2d085a316ba27ac1a78b3d0f2a127401689f2801300242f3866e8013002404380a700c20a6c547829b069a034c588837f07160e140598b0913961c94583406180120184057851d03dd018606080a700c20a6c047406181820184047c71913950186067859f0192002404380a70bce168404785a3112610bc00a8263015e14342f4812d014a171438487110d86182437280a913a2053c030408f8d1e023a060c0090716005406085a10b4602946608b1481a70a6c08940cf8a3a0022060c0a705a600241c581c6817b330441b40af84b6029e004859f0a1a093c2d080150d1e223419888b8810f02bc043823f047a029c2bf8587052102be16e8009016a02bc4e540b5822e0e0c1c58a3f16122c542108148815f0b5c16e80090afe161c2cf85a30d1e2c54449837f02362c1c5848b1105260f1c05781f50622001426f8a12810f0054777400982a20d342f385e9010e002413b8041017a2c6c06080b5026a04cc096812113d62a9c07b81388183289c2af4009810e002406083070bce160c2f48391071a033c09a8b1b151e2c4406d84af15962c5c06981dd01ae0b8451340c18182168c2d08cc10b4e172438486c31ea6017c2f4858505a205dc20588e5130a0374071885b029e1a147bb89148183168c2d08971157a2862043c5a10b4600240448087011602fc02583950722017c21783070b4e172438486c3018204044b88a190a1e152c280897a82031684168840b01ba) (ReplayFast.packedGroup 6 0x14ac15688fc8163036c02c89930e0e3a544ca40a98152223202cc0590166023a02cc0b100be016406f803780fa1c2401b86e680b3016401580b381b62ffa058c0b100260112058c48500fa1c243838fb90ce63a5405882b100261d840298ea700561bcc4408fb1116e037448387eb172608ec17a852b0c5902c6009806f088602c401bc88100fa1c247a9826b116e00dc15340b18cd22232057cd29004d015e2388056815b0acc02940a980fa1c4c34a82c91bf61592052c07d0e0e3a5402085651e562ffc2a580a4814f119c01540a5934600aa046c8b9014e39140158991014a254404688f50daa03640a181cd031d02360528951055e029c24d802b1322124414d8b19011a15f44bf408d814a254414d89230db2023443740a78bba02944a8847f00a60abc45c40a5814a248c135899106fa16c43a585f3049e1c9c3968f5301de0a9c4378207148a22e2052c2c7014a26443cd8d48814b01644a889911f0e1cb434a87271ea6057c16581b90386248c55980a50056391445c820313220fcc7c387270c12124436a8e890286029c2428f00814f26447c3872b0dca1c9c361849112fe02f437c84070dfa12ca031c2b100c5029649186731f62120406e8143031a22e204ece151c1e115469e4087810e24fa047c02b0bba01b2043c01f010b24fc10a8087107602140378945013e1d3c1228d7c810f021400b893e810b24fc042883b128a1e8418c8d67013d02160738888801300246aa407f8012075a036c0091d55015e0048eca80a700242f640519bda20c2009c44518de004c22385cd00ae280430c80508027014c3b2848306360efc0d1877318de01fc042806d1c7a004a042c00912b101fe18d8483076e17343b2844708260fe476285930afa08845ee406d802a262472d882111ca23240e0876880c7002457d405380120c6c24184471cca1964074841301e216342cb859b00a60d4c42b85cd076e018c29d82111402390c42181ba80c7014c32c80e901e201fc2a5831b0906111c209858d1006399420c87b1104a143452989891d36004a029c05300af0c6c73284470906043a029c4470636120c20983f90cb2200c02983b703763b1409481110246027404d85cf1af20b02029c0090636111c4018483077e0c54209859b0b2e164c2c681e707ba346a028c31b090606ea01ec32300de3b8c37f8146804f01142e1806f00a2005c01e802700c6130c06d84430b961c3c375805301b6015a034c47f0055018e0228d57008a018c26d40538da2014a031c06f008a0144221803d0b86005c18385c3004e036c2d385c50e1e1bac38486c300a62f64071805782d6204414b880480a7228c43a870f0dd6036c0f18bc909d610aa01ec0450b86014c0058001066a0a8c15e803d1c11014e0228b51008a014403784430b86005c029850d0a2a01a42e2830700ae1c24361802b02ee1c1c74a8f2910e9015e02280530a2a131440e85430b86014403783ab1a6632e4449856716ee04ea029ca6b008901460228057008a01442e1801700a6120c68f8e5d0395014e06f804500a6145465889fa80a716fc0224051808a170c013800101c901160288063127e014403188c90b5a01bc22185c90e0e1b2c384860900a6037c022844309160fcc7458f2107321fa44a6406380c638d40df8aae80c721e4028806f00c60054472843b13e9018e029805108c2037a029c05100de014c00a882107d6237a029c0df00c6027c3d188c9088209a45578bc90e1203843618ead1d2209f424481a10a9601b40bb84990612014a036c8bd0055018e0318443155e1c1c389867b0d2a21e451a82c880c70acc2218aaf0e121c4c7a986950592093c1118207146e03cc461405980121f2a028c06d00a2169c031805910f217243838a051101018e036805107ee018c2178aff027a01ea028c1e1010a2a6c244806d00b2018c322805111de22f2042c0631042237c03086c480db016443c8e5b1c6a2a6a031c06305022ddc15887610afa396c39140638012121c07682b100b201bc57d85ed0752036c2f8802b139a228443c83f108ea11044c98aa50ec619943848a6d0c12050c22e852d0b010166037805900c601b42f0802a80db110c55787071d2a266a031c00908860abc03688df00c62abc33a870680db110c55787111ace1be442d40638eee00aa01ec06f0a2201bc28980ea805700ac00f803d00da251a021c32f00dd00f6015801f007a0ac403182a116be3aa43b6804280ef0a7400682b101f2178c0988f3105c101b6015801f1cb6025403180850055018e0048063005622c401e8e5b09360a7c58c8eaa80c7007c015c02b007a018c03680df0e761eda036c03d00ee01b4073891a80db00f4036807780c601f43838e9504123caa036c06300fa1c2433989d51f6100ae0158097007900ae48d88b10056002401e82b117c500ae031803d01b600aa031c03d133a039c4594059801233f202ac1e301fd00f601e8055003e218c02c88ed1cb61d5202cc01f038239244bb808100c500f602a801f007a251a02ac03d00aa252c01e883d1ace027c445808f128d0156036805500ee016403e87110dca20b467381c115c6244a03bc08700aa20b467381c11ace243c03b806f08863a4c38886e5179e244a043c055010e20b46b3890f10fe023e00085be810f231c01e80df00fa1c4437288630382))) (q (q (ReplayFast.packedGroup 6 0x35e0068ede80cb019400040d3801a3c7a068c00d142d033e7648000819b3c2400040c9801a3c6a062c5d90001030e14f80008153112c00040a78ba60002052c5bd0001028e2dd8000814300344a7409f801a210204dc00d013d022e00687a2810f003441f4085801a2532041c00d11910206006826480fb174400040778bae000203ac00d111901ae00688fc80bb00a442940518052206a022c00d0862021a016c00d0579008e0068086803f00046eb8001003e0034011802d183a042445581ff000a37a411e826500960142016c001001a01ac2248b770262359402e80258ff200b43ca80a30f923192011c06b004637a40128c9f044a07fc60e811f025604c46888cdf1aca0d0c13b824303e60012012cb7703fe3072011c025193e2ddc000807504422c4c75489fd001201a41d9804303d20d241a380a70136008c3c34025800201ac754826104b2009408f812b02620bd40278d1119be3594708800f002203145c881eb068e18740028e1905d6055a012c00100d61124084800503d60094051804480d700043858e2900ee01f40358c1c80fb000403b85d9006a0d1c04587c280ef3864000800d1c52029471680b1183a025c70885d705e616f476b8e0280d702a479c8e1080a31244715400393c2000a020cde1000100f622480008067120c79c82fc80530034014806b0001003600082a10002007c0008e67001a00cc02888ab019a014401e403380ae030a00ac4d502c9003600082b100fa121c4d580770066073407682e7000208fc150800d039e3cc400a8041026d01f600089ab0a4a00042c4833c80af3aa4000404180020b3c4fe831307ea010403e8ee7093d014605080008093385c717806f1c4101161a38042804307bc0f6809900420432020c1ad054a274a01fc49100e500de28d8000806b000428d834880571c2c00040278a4a000200ec01f0001000e37f801c8003000c10a8000803b001c015401981323c3200bc1e31eb5000600080028017070404040018482002c00b801d000234a400c401d8092009c0288083010d006600c801d0053024c04f401987de006401a85b11f0e1fec393401981c61f7c00c86c3008a1b840424017807e00a406480408017002c01b8029007e34a400b8057003103260718019006d027604e80af084d03061338bdf016a2f6a05ec08d1831029e0538e228123026c045809107c1029e71584551a8100ae01580a6816f001c0158414810b12440428f2c80df0d3c03740b586ae01ba059c35b00dd02c61af806e815f0d9c03740a986d601ba052c35d00dd025e1a8806e811b0dc40374085886e01ba015c47d005501f62ee802a80f310c403c407b8df601ba03cc477099d0166418884100b228ba033c82103c621aa031cd610ba235ca02ccf531bce28da005c00b0007000c04640578006223a028c00312e901260018918808b000c48040418006205201fc003114d00de0018884806b000c41a4029800622ba013c00310c100760018858802b06c4162400787ee00aa001c003000e01e400e4007807e001c01b88eb1169001e001801d0b861cec00e8003090e018c0544003803a001c2628737000e01140008007008a002c0378513003a001c072803713261c4c34a87090d86110c02f84c513ca207418385c30006113404f8e6d1e0609fa003c037000e00544c688e50a1e1fbc0138050802b011400a84291431001e00a8007003a1954022400780fa005400e8707008200dc2d580450bb614a402b8fc1006a1d14435885310b620bc014860d097e038436e8006806b01f438886e50e1218243618673006a25c44888fb1198203f4068802a806b09d459d8914802b005450f807d0e0e3a544ca87110dca256c23c81c10091005600a88e5006a00dc3f288f08007217c203802b07da000a028c85b01c625c2024cae312290116022803f006e22d440788a10a1e012421a88aa808b007401f80370b86004c03781050a4e011445a880f050a03ec455843b0666387c736829b026612d46bb403f815e029400e4037806e355c00e8619008900f645080e3101d00de03e801d0ab60cfc01587071d2a123c795401d803a085401b401d803a02bc01b401d806e0074005807d0e1219cc06d85c3007a34a4037840102d6019c6ab8051167600fa028c06f00fa1c3c37588a3087e227201ec5c3012d007601b8059003a00042df803700b2037c03e87071d2a01ec01e88331aae0144248882a807b01ec01e85df01be01f438886e51ace027c0e08ae3121901ee01b803d00b2037c03e8d2900de110c00e800109ba0c1c26c84bb0bbe1c1c06d85a71eae01ec04f82f1010d01ee03e87090ce63ec42998ead0a6e159462b845303b6056c2c7401d81be01f406d8d2900de0854221806702d6355c03d801d102101ee38486731676256c04f406781b6201c033887c80b309e401b403d81be059c06f807d1f72017c379803d0055009e0098026807b00dc00983f715ce0c8c23e89d9007900de02c8085101e11e4042807b006e011203dc013010a016403d80db11420124407408580b20214058897d10da036c4c987130d2a1c1c74a8f03129e097c2f08907005502c604280590585021605880b30056177406d807b010a0abc23f8052810b11e44c987130d2a1c4437287091ea619cc2e18ba1016a3c0c04240b588f2124450c8ae31e5a) (ReplayFast.packedGroup 5 0x40c33e8f5300023a3c5598207041a06742a086670976032c7fe400184ee09a4016806b1d1e0ad424a8d05003200043828d5101562faa00dc01d0115002600485308003047400040198232000200ac129000100460978000801f030c000400d80fa0002004c1250001001600081330055000602b8021006a02a40028059001a0004018801a800300d40068021021602a400289cd0086003c00081e907b601a42bd83bd0012034a000c03500020032007c021001a042c25180350003001408d8021006a02a402c801f0002003c059891c801f12bc70e400d806a02a4002803d001a010c03d8349068e03d406d8136801b008401a80a9000a01644e6803d014a003409b8015090e014c0c38021006a02a40028059014a00f44e6800d026e005463282f9003a09ca006c021001a003c012898f051d003e137859b014a01fc78b865c801b008405282950526092406b4005804200d408f80b901522ddc052800500ca0a4c2e78af116b6165413780df1e2e022404c80190576013c008854107761fe405d8300800b00d405480c901a2039c1a4803501522ddc010811f01720aec027800f003a02943ad82950eea001400883bb0ff237dc0708605005e151418083c1165a00342b38141101d003600f803b0ada0124127808104720034397804c8037007c51e86ff0c7a006c03480d5013900960108035023602c2010c057004a00d4010811f00a1009602b80350152012c2438025139a02b4016801f13e2301406980af0081009601a803d009602a400e8b770049012e01a803d0095014601680708097007402b805b009601746e1805500e5012e028804b11ca002c041405b80b6015c06e8077000a01840f1807309220254031407783de07b404480d9001e2e5a02dc0a90069012e42d8dc3104101066ff80b3182900d602080bd011a00ac062801f016a00d41798031009612ac70e4035816a016c03b80a5018a383401a83131bf902f601580bd018902360158041018a01dc05280bf0ada13d400f8e1b011a01bc70982f31e76381205fc0c50082007c04680bf05ea013c709801100de1e9205ec08d003d02be50889c9076d023604680c1006202f470d408d815e016c0468c16815f384c0578c1e818302d40598c1e8163035c147409f8162027c04680b5184d02c66158e3f0162392a04fcc2d0166390204bc0971c82392c0378e3a812f027c71f80971c71027e02d80b51c6d018e04d80e3013d000628680c1011a02cc000401581ea0054359400180c60002060c0c1000101666df8000801b003402c40e7801a238a072c00d14190386696800081bf07dc00040db801a0c8206cc00d13cd)) (q (ReplayFast.packedGroup 4 0x20c2d982690146026c05380cf0032008c217805f07de124455f87a700f213047fe872900de15ca000c00f0006000404d8045000a001c000801d0106078c26f800901520acc047803903d2123c6e44009856600e4063806c800f0074001800703c616dc000809b010e038c0814007800e000600e800f0012137c0058067104209a40008f5a8017003c00280e500d900260018029001619cc7c0800f0006007400480288017000400e8727190e003c04988e48013002c4724005803a00140078878800f00740078082800b000413480168007003c0018005005a00f400880090066027a001c013007a00b4003801b005a02dc0018015013d001e241802d0826001c00dc1e90edd006600c80371579006600c8001010a00fc04a401980020036478802b010600f407288e511be002c43c806d1041000655e8027157a003c00d8001008e0034016809e8003137c00c854d0002003c00f401b957a009c26f854d0002003c00d801f803a007c479401b8032003c55e800d0a96006c2b682ff005a025a00dc01d001e00042a688f3001e000443c84df0a960ba40f6802d0035007e1a484970121006e61384e717d500662a580cc800309a42a685550aae152c00088fb0cfe1a4c6f84001803a006c13b81e304d216bc26f80a100ea0ba40f6806b0faa) (ReplayFast.packedGroup 1 0x74007800104d2000c00c8e5f03e63d6a000c0010019000e0008085006e000c0008085001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26784 : (runProg 6 (evenMask 217) (s26784,get4 s26784 0) p26784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h26 h28 h30 h31 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u17 := (R u26 (R u20 (R u18 Z866 18) 20) 26)
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26784 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4714,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 (R u18 Z983 18) 20),Z6052,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R Z2131 u107 107),Z6825,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,(R (R Z7735 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,Z6288,Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z6929,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3579,(R Z7844 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z517 u12 12),(R Z5519 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1703 65),Z6532,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z7216,Z2660,Z2660⟩,Z3837⟩,⟨⟨Z689,Z5781,Z689,Z689⟩,⟨Z1853,(R Z6722 u31 31),Z1853,Z1853⟩,⟨(R u121 Z2950 121),(R Z7479 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4960 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R Z6130 u28 28),Z1116,Z1116⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,⟨Z3375,(R Z7753 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z334,(R (R Z5271 u22 22) u50 50),Z334,Z334⟩,⟨(R u76 Z1439 76),Z6334,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6997 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3642⟩,⟨⟨(R u76 Z582 76),(R Z5564 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1753,(R Z6572 u31 31),Z1753,Z1753⟩,⟨(R u120 Z2704 120),(R Z7278 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3878⟩,⟨⟨(R u7 Z723 7),Z5830,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z6745,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6196 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z6863,Z2256,Z2256⟩,⟨Z3425,(R Z7778 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z368 71),(R Z5421 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6428,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),Z7062,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3707⟩,⟨⟨(R u76 Z598 76),(R Z5620 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1794,(R Z6636 u104 104),Z1794,Z1794⟩,⟨(R Z2767 u118 118),(R (R Z7357 u28 28) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u48 Z774 48),Z5980,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6767,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7621,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),Z6242,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2332,Z6882,Z2332,Z2332⟩,⟨Z3506,(R Z7818 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u26 Z450 26),Z5468,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1655 u128 128),(R Z6474 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,(R Z7141 u31 31),Z2619,Z2619⟩,Z3759⟩,⟨⟨Z653,(R (R Z5674 u50 50) u107 107),Z653,Z653⟩,⟨Z1828,(R Z6686 u104 104),Z1828,Z1828⟩,⟨(R u120 Z2857 120),(R Z7446 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4220 u22 22) u107 107)⟩,⟨⟨(R u20 Z922 20),(R Z6012 u104 104),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2022 71),Z6789,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7674,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4927 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z6074,Z1038,Z1038⟩,⟨(R Z2159 u58 58),Z6832,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3331,(R (R Z7739 u28 28) u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5238 u22 22) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z6302,Z1375,Z1375⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u76 Z522 76),(R (R Z5526 u50 50) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1714,(R Z6542 u28 28),Z1714,Z1714⟩,⟨Z2664,(R Z7222 u104 104),Z2664,Z2664⟩,Z3859⟩,⟨⟨Z699,(R Z5792 u107 107),Z699,Z699⟩,⟨Z1860,(R Z6726 u104 104),Z1860,Z1860⟩,⟨(R u121 Z2954 121),(R Z7578 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4969 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1127 u82 82) u118 118),Z6154,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2212,(R Z6850 u31 31),Z2212,Z2212⟩,⟨Z3382,(R (R Z7759 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5277 u22 22) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6344,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2458 48),(R Z7008 u31 31),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3649⟩,⟨⟨(R u76 Z586 76),Z5588,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1758,(R (R Z6584 u31 31) u104 104),Z1758,Z1758⟩,⟨Z2719,(R Z7297 u28 28),Z2719,Z2719⟩,Z3883⟩,⟨⟨(R u71 Z740 71),Z5864,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1903 102),Z6752,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3020 57),(R Z7601 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4452⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4996 u50 50),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u71 Z1172 71),Z6204,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),Z6867,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3441,(R Z7785 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),(R Z5437 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6438,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2542 121),Z7076,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z609,Z5628,Z609,Z609⟩,⟨(R Z1816 u107 107),Z6646,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z2795 u22 22) u38 38) u50 50) u56 56),(R Z7383 u104 104),(R (R (R (R Z2795 u22 22) u38 38) u50 50) u56 56),(R (R (R (R Z2795 u22 22) u38 38) u50 50) u56 56)⟩,(R Z4100 u50 50)⟩,⟨⟨Z787,Z5988,Z787,Z787⟩,⟨(R u7 Z1986 7),Z6772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7627,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4566 u50 50)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5034,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6254 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2344,Z6895,Z2344,Z2344⟩,⟨Z3522,(R Z7825 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z470 76),(R Z5477 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1659,Z6484,Z1659,Z1659⟩,⟨Z2634,Z7154,Z2634,Z2634⟩,Z3787⟩,⟨⟨(R Z675 u30 30),Z5682,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1832,Z6696,Z1832,Z1832⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z7456 u31 31) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R Z4246 u22 22)⟩,⟨⟨(R Z964 u84 84),Z6020,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u48 Z2048 48),(R Z6808 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z3206 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4932 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,Z6088,Z1056,Z1056⟩,⟨Z2177,Z6836,Z2177,Z2177⟩,⟨Z3341,(R (R Z7743 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),(R Z5243 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z6312 u28 28),Z1389,Z1389⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6966 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3615⟩,⟨⟨(R u76 Z574 76),(R (R Z5545 u50 50) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u102 Z1739 102),(R (R Z6550 u28 28) u104 104),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u20 Z2676 20),(R (R Z7252 u28 28) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3863⟩,⟨⟨Z703,(R (R Z5805 u50 50) u107 107),Z703,Z703⟩,⟨(R Z1867 u104 104),Z6732,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2958 121),Z7584,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4974 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z6174,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2243 48),(R Z6854 u31 31),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3388,(R Z7763 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5286 u22 22) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1542 126),Z6406,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 Z2472 48),Z7024,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3663⟩,⟨⟨(R u76 Z590 76),Z5596,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1770,(R Z6600 u31 31),Z1770,Z1770⟩,⟨Z2729,(R Z7322 u28 28),Z2729,Z2729⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z748 71),Z5960,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1957 102),Z6756,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7608,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z194,Z5013,Z194,Z194⟩,⟨(R u20 Z1187 20),(R Z6214 u104 104),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2304,(R Z6874 u104 104),Z2304,Z2304⟩,⟨Z3452,(R Z7792 u31 31),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z421 65),Z5446,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1635,Z6452,Z1635,Z1635⟩,⟨(R u121 Z2550 121),(R Z7102 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3722⟩,⟨⟨Z632,(R Z5641 u50 50),Z632,Z632⟩,⟨Z1820,Z6660,Z1820,Z1820⟩,⟨(R u63 Z2839 63),(R Z7414 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4115⟩,⟨⟨(R Z808 u112 112),(R Z5996 u31 31),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u7 Z1993 7),Z6776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,Z7637,Z3117,Z3117⟩,Z4583⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5049,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 Z1277 121),Z6264,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6917,Z2348,Z2348⟩,⟨Z3563,Z7830,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z481 76),(R Z5494 u50 50),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1675 1),(R Z6500 u31 31),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R Z7163 u104 104),Z2642,Z2642⟩,Z3816⟩,⟨⟨Z679,(R (R Z5755 u50 50) u107 107),Z679,Z679⟩,⟨Z1836,Z6704,Z1836,Z1836⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7469 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z4324⟩,⟨⟨Z969,Z6028,Z969,Z969⟩,⟨(R u57 Z2089 57),Z6812,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7707 u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,(R Z4674 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u93 93),Z6108,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2187,(R Z6841 u28 28),Z2187,Z2187⟩,⟨Z3355,(R (R Z7749 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5252 u22 22) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,Z6324,Z1393,Z1393⟩,⟨(R u63 Z2413 63),(R (R Z6992 u28 28) u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3632⟩,⟨⟨(R u76 Z578 76),(R (R Z5557 u93 93) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1746,(R Z6560 u28 28),Z1746,Z1746⟩,⟨Z2695,Z7265,Z2695,Z2695⟩,Z3873⟩,⟨⟨(R u7 Z710 7),(R Z5823 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z6741,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4981,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6186,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2248 48),Z6859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3415,(R (R Z7771 u31 31) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5301 u22 22) u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1585,(R Z6416 u31 31),Z1585,Z1585⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7048 u104 104),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3689⟩,⟨⟨(R u76 Z594 76),Z5612,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1788,Z6616,Z1788,Z1788⟩,⟨(R Z2745 u61 61),Z7340,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4067 u93 93)⟩,⟨⟨Z758,Z5968,Z758,Z758⟩,⟨(R (R u102 Z1972 102) u104 104),Z6760,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z3034 57),Z7616,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),Z6226,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2318 u61 61),Z6878,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3472,Z7800,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z431 65),Z5452,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1643,Z6464,Z1643,Z1643⟩,⟨(R (R Z2608 u82 82) u118 118),(R Z7123 u104 104),(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,Z3739⟩,⟨⟨(R Z649 u93 93),(R Z5666 u50 50),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1824,(R Z6678 u104 104),Z1824,Z1824⟩,⟨(R Z2848 u56 56),Z7421,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4200 u22 22) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6004,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z6785,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3123 u128 128),(R Z7656 u31 31),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5216 u22 22) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1355,Z6278,Z1355,Z1355⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6923 u31 31),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3570,(R Z7835 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z509,(R Z5511 u93 93),Z509,Z509⟩,⟨(R u65 Z1692 65),(R Z6514 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7182,Z2647,Z2647⟩,Z3825⟩,⟨⟨Z683,Z5766,Z683,Z683⟩,⟨Z1846,Z6714,Z1846,Z1846⟩,⟨(R u57 Z2945 57),(R Z7474 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4352⟩,⟨⟨(R u20 Z976 20),Z6040,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2117 121),Z6816,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7719,Z3319,Z3319⟩,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 (R u18 Z986 18) 20),Z6056,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2136,Z6826,Z2136,Z2136⟩,⟨Z3324,(R (R (R Z7736 u28 28) u31 31) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5231 u22 22) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z6292,Z1372,Z1372⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6933,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3589,(R Z7845 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z518 u12 12),(R Z5522 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z6534 u28 28) u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z7217 u28 28),Z2661,Z2661⟩,Z3840⟩,⟨⟨Z692,Z5784,Z692,Z692⟩,⟨Z1854,Z6723,Z1854,Z1854⟩,⟨(R u121 Z2951 121),Z7483,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4961,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z6134 u31 31),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2207,(R Z6846 u28 28),Z2207,Z2207⟩,⟨Z3376,(R (R Z7754 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),(R Z5272 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6338,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7002 u31 31),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3644⟩,⟨⟨(R u76 Z583 76),(R (R Z5575 u50 50) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u102 Z1755 102),(R Z6576 u31 31),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2706,(R Z7283 u104 104),Z2706,Z2706⟩,Z3880⟩,⟨⟨(R u71 Z733 71),Z5833,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1899 102),Z6748,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7595 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4445 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6198 u31 31),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2259 48),(R Z6864 u104 104),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3427,(R (R Z7782 u31 31) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z387,(R (R Z5425 u50 50) u93 93),Z387,Z387⟩,⟨(R Z1604 u127 127),(R Z6430 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),Z7069,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨Z599,(R Z5621 u107 107),Z599,Z599⟩,⟨(R Z1813 u107 107),Z6638,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2769 u118 118),(R Z7359 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4089⟩,⟨⟨(R u48 Z778 48),Z5982,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1977,(R Z6769 u28 28),Z1977,Z1977⟩,⟨Z3071,Z7622,Z3071,Z3071⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5030 u50 50),Z247,Z247⟩,⟨(R u120 Z1228 120),Z6244,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3517,Z7820,Z3517,Z3517⟩⟩,⟨⟨(R u26 Z459 26),Z5469,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1656 u128 128),(R Z6476 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z7145,Z2620,Z2620⟩,Z3760⟩,⟨⟨Z654,(R Z5675 u107 107),Z654,Z654⟩,⟨Z1829,(R Z6688 u104 104),Z1829,Z1829⟩,⟨(R u120 Z2858 120),(R Z7447 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4224 u22 22)⟩,⟨⟨(R u20 Z926 20),Z6014,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),Z6790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),Z7686,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4928 u22 22) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6082 u104 104),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2162 u58 58),Z6833,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3333,(R (R Z7740 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R Z5239 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z6304,Z1376,Z1376⟩,⟨(R u48 Z2402 48),(R Z6961 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3596⟩,⟨⟨(R u76 Z525 76),(R Z5530 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z6544 u28 28),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2665,Z7224,Z2665,Z2665⟩,Z3860⟩,⟨⟨Z700,(R Z5794 u107 107),Z700,Z700⟩,⟨Z1864,Z6727,Z1864,Z1864⟩,⟨(R u121 Z2955 121),Z7581,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4970 u93 93) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u82 82) u118 118),Z6162,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2213,(R (R Z6851 u31 31) u104 104),Z2213,Z2213⟩,⟨Z3384,(R (R Z7760 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6348,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2459 48),Z7018,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3651⟩,⟨⟨(R u76 Z587 76),(R Z5589 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1762,(R Z6586 u31 31),Z1762,Z1762⟩,⟨Z2723,Z7300,Z2723,Z2723⟩,Z3885⟩,⟨⟨(R u71 Z742 71),Z5954,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1905 102),Z6753,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3021 57),(R Z7602 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4462⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4997,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1174 71),Z6206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),(R Z6869 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3443,(R (R Z7787 u31 31) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z402 1),Z5439,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6440,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2544 121),(R Z7097 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨Z618,Z5630,Z618,Z618⟩,⟨(R Z1817 u107 107),Z6652,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z7385,Z2825,Z2825⟩,Z4103⟩,⟨⟨(R u76 Z795 76),(R Z5990 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1987 7),Z6773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7628,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4570⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z5042 u50 50),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6256 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2345,(R Z6896 u104 104),Z2345,Z2345⟩,⟨Z3524,Z7827,Z3524,Z3524⟩⟩,⟨⟨Z473,(R Z5479 u107 107),Z473,Z473⟩,⟨(R u1 Z1663 1),Z6486,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7158 u104 104),Z2635,Z2635⟩,Z3789⟩,⟨⟨(R Z676 u30 30),Z5685,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1833,Z6698,Z1833,Z1833⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7457 u31 31),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4247 u22 22)⟩,⟨⟨(R Z966 u84 84),Z6022,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6809 u31 31),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3209 126),(R Z7693 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4933 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u93 93),Z6092,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2183,Z6837,Z2183,Z2183⟩,⟨Z3351,(R Z7744 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z5245 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,(R Z6314 u31 31),Z1390,Z1390⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6976,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3616⟩,⟨⟨(R u76 Z575 76),(R (R Z5551 u93 93) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1740,(R (R Z6552 u28 28) u104 104),Z1740,Z1740⟩,⟨(R u20 Z2686 20),(R Z7253 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3864⟩,⟨⟨Z704,(R Z5807 u107 107),Z704,Z704⟩,⟨Z1868,Z6733,Z1868,Z1868⟩,⟨(R u121 Z2959 121),Z7586,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4975 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z6176,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z6855 u31 31),Z2244,Z2244⟩,⟨Z3390,(R Z7766 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z343 7),(R Z5290 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1546 126),Z6408,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7027 u104 104),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3665⟩,⟨⟨(R u76 Z591 76),(R Z5608 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1773,Z6602,Z1773,Z1773⟩,⟨Z2731,Z7326,Z2731,Z2731⟩,Z3967⟩,⟨⟨(R u71 Z749 71),Z5962,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1959 102),Z6757,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7613 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4483⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5015 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1199 20),(R Z6216 u104 104),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2308,(R Z6875 u104 104),Z2308,Z2308⟩,⟨Z3456,(R Z7795 u31 31),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z422 65),(R Z5448 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,(R Z6454 u28 28),Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z7104,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨Z638,Z5645,Z638,Z638⟩,⟨Z1821,Z6664,Z1821,Z1821⟩,⟨(R u63 Z2840 63),Z7416,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4116⟩,⟨⟨(R u65 Z849 65),Z5998,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z6780,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u128 128),(R Z7646 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4584⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5052,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6268,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6919,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3564,Z7831,Z3564,Z3564⟩⟩,⟨⟨Z484,(R Z5495 u50 50),Z484,Z484⟩,⟨(R u1 Z1677 1),Z6506,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2644,(R Z7165 u104 104),Z2644,Z2644⟩,Z3817⟩,⟨⟨Z680,(R Z5756 u107 107),Z680,Z680⟩,⟨Z1837,Z6708,Z1837,Z1837⟩,⟨(R u57 Z2939 57),Z7470,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4330⟩,⟨⟨(R u20 (R u18 Z971 18) 20),Z6030,(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u57 Z2095 57),(R Z6813 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7713 u104 104),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,(R Z4675 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4956,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,Z6112,Z1104,Z1104⟩,⟨Z2188,(R Z6842 u28 28),Z2188,Z2188⟩,⟨Z3359,(R Z7750 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z331 71),(R Z5256 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),Z6328,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6994 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3633⟩,⟨⟨(R u76 Z579 76),(R (R Z5560 u50 50) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u102 Z1749 102),(R Z6562 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2697 120),(R Z7267 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3874⟩,⟨⟨(R u7 Z714 7),(R Z5824 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1893 u38 38),Z6742,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z6188,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z6860,Z2250,Z2250⟩,⟨Z3420,(R Z7772 u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z363 71),(R Z5305 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1600 u93 93),Z6422,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u76 Z595 76),Z5613,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1790,Z6620,Z1790,Z1790⟩,⟨Z2761,Z7347,Z2761,Z2761⟩,Z4074⟩,⟨⟨(R u48 Z762 48),Z5970,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6761,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R Z7618 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4495⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5023 u50 50) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),Z6228,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2319 u61 61),Z6879,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3501,(R Z7808 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z436,(R Z5464 u107 107),Z436,Z436⟩,⟨Z1644,Z6466,Z1644,Z1644⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z7130 u28 28),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3741⟩,⟨⟨(R Z650 u93 93),Z5667,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1825,(R Z6680 u104 104),Z1825,Z1825⟩,⟨(R u120 Z2852 120),Z7428,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4206 u22 22)⟩,⟨⟨(R u65 Z856 65),Z6006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),Z6786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7657 u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4598 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5218 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6280,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2367 62),Z6925,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3572,(R Z7836 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z512,(R Z5513 u93 93),Z512,Z512⟩,⟨(R u65 Z1698 65),(R Z6516 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7189,Z2649,Z2649⟩,Z3830⟩,⟨⟨Z685,(R Z5774 u50 50),Z685,Z685⟩,⟨Z1847,Z6715,Z1847,Z1847⟩,⟨(R u57 Z2947 57),Z7475,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4362⟩,⟨⟨(R u20 Z977 20),Z6042,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2119 121),(R Z6820 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z7723 u104 104),Z3320,Z3320⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4922 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z6060,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2151,(R Z6829 u28 28),Z2151,Z2151⟩,⟨Z3325,(R (R Z7737 u28 28) u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5233 u22 22) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,Z6298,Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R Z6936 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7852,Z3591,Z3591⟩⟩,⟨⟨Z519,(R (R Z5523 u93 93) u107 107),Z519,Z519⟩,⟨Z1706,(R (R Z6536 u28 28) u31 31),Z1706,Z1706⟩,⟨Z2662,(R Z7218 u31 31),Z2662,Z2662⟩,Z3854⟩,⟨⟨Z693,(R (R Z5790 u50 50) u107 107),Z693,Z693⟩,⟨Z1858,Z6724,Z1858,Z1858⟩,⟨(R u121 Z2952 121),(R Z7568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4962,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1125 u82 82) u118 118),Z6142,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2209,(R Z6847 u28 28),Z2209,Z2209⟩,⟨Z3378,(R Z7755 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z336 7),(R Z5273 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,Z6340,Z1464,Z1464⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7003 u31 31),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3645⟩,⟨⟨(R u76 Z584 76),(R Z5579 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u102 Z1756 102),(R Z6580 u31 31),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2709 120),Z7294,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3881⟩,⟨⟨(R u71 Z736 71),(R Z5855 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1900 102),Z6749,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩,(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6200 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,Z6865,Z2282,Z2282⟩,⟨Z3428,(R Z7783 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R Z5427 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6432 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),(R Z7072 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨Z605,(R Z5623 u107 107),Z605,Z605⟩,⟨Z1814,Z6642,Z1814,Z1814⟩,⟨(R Z2770 u118 118),(R Z7364 u31 31),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4097 u50 50)⟩,⟨⟨(R Z779 u12 12),Z5984,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1981 7),(R Z6770 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7623 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),Z5031,(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,⟨(R Z1229 u84 84),Z6248,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,(R Z6891 u28 28),Z2339,Z2339⟩,⟨Z3519,(R Z7823 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z462 u2 2) u12 12),(R (R Z5475 u50 50) u107 107),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,⟨(R Z1657 u128 128),Z6478,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,(R Z7147 u104 104),Z2623,Z2623⟩,Z3762⟩,⟨⟨Z657,(R Z5676 u107 107),Z657,Z657⟩,⟨Z1830,Z6690,Z1830,Z1830⟩,⟨(R Z2877 u127 127),(R (R Z7448 u28 28) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4232 u22 22) u50 50)⟩,⟨⟨(R Z943 u17 17),Z6016,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2024 u104 104),Z6791,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3199 126),(R (R Z7688 u28 28) u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4929 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6084 u104 104),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2164,(R Z6834 u104 104),Z2164,Z2164⟩,⟨Z3337,(R Z7741 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5241 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z6308,Z1384,Z1384⟩,⟨(R u48 Z2403 48),(R Z6962 u31 31),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨(R Z545 u107 107),(R (R Z5542 u93 93) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R Z6546 u28 28),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,⟨Z2666,Z7242,Z2666,Z2666⟩,Z3861⟩,⟨⟨Z701,(R (R Z5802 u50 50) u107 107),Z701,Z701⟩,⟨(R Z1865 u104 104),Z6728,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2956 121),Z7582,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4399 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4971 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z6164,Z1129,Z1129⟩,⟨Z2214,(R Z6852 u31 31),Z2214,Z2214⟩,⟨Z3385,(R (R Z7761 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5280 u22 22) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6402,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2461 48),(R Z7022 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3658⟩,⟨⟨(R u76 Z588 76),(R Z5592 u50 50),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1765,(R Z6592 u31 31),Z1765,Z1765⟩,⟨Z2725,Z7301,Z2725,Z2725⟩,Z3886⟩,⟨⟨(R u71 Z745 71),Z5956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1923,(R Z6754 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3022 57),Z7605,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4463⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5000,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1175 71),Z6208,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6871,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3446,(R (R Z7788 u31 31) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z415 65),Z5444,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6446,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨Z621,(R Z5638 u50 50),Z621,Z621⟩,⟨Z1818,(R Z6654 u104 104),Z1818,Z1818⟩,⟨(R u63 Z2836 63),Z7386,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4113⟩,⟨⟨(R u76 Z796 76),(R Z5992 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1990 7),(R Z6774 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z7630,Z3106,Z3106⟩,Z4571⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5043 u50 50),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u57 Z1248 57),(R Z6260 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z6908 u31 31),Z2346,Z2346⟩,⟨Z3525,Z7828,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z477 76),(R Z5482 u50 50),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1666 1),Z6490,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z7160,Z2637,Z2637⟩,Z3805⟩,⟨⟨(R Z677 u30 30),(R Z5693 u50 50),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1834,Z6700,Z1834,Z1834⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7458 u31 31),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,(R Z4248 u22 22)⟩,⟨⟨(R Z967 u84 84),Z6024,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7699 u31 31),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4935 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u93 93),Z6096,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2185,(R (R Z6839 u28 28) u31 31),Z2185,Z2185⟩,⟨Z3352,(R Z7745 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z328 71),(R Z5248 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z6316 u31 31),Z1391,Z1391⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6979,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3619⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5553 u50 50) u93 93) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u102 Z1743 102),(R Z6554 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2693 120),(R Z7254 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3866⟩,⟨⟨Z705,(R Z5809 u107 107),Z705,Z705⟩,⟨(R Z1869 u104 104),(R Z6738 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2960 121),(R (R Z7588 u28 28) u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4977 u93 93),Z88,Z88⟩,⟨(R u7 Z1141 7),Z6182,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6856,Z2245,Z2245⟩,⟨Z3412,(R Z7767 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5298 u22 22) u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6410 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7031,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3666⟩,⟨⟨(R u76 Z592 76),Z5609,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1779,(R Z6610 u104 104),Z1779,Z1779⟩,⟨Z2735,Z7337,Z2735,Z2735⟩,(R Z4054 u22 22)⟩,⟨⟨(R u71 Z751 71),Z5964,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1968 102),Z6758,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3032 57),Z7614,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5016,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u22 22) u56 56),Z6218,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2310,(R Z6876 u104 104),Z2310,Z2310⟩,⟨Z3469,(R Z7798 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),Z5449,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z6456 u28 28),Z1638,Z1638⟩,⟨Z2589,Z7115,Z2589,Z2589⟩,Z3735⟩,⟨⟨(R Z646 u93 93),Z5648,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,⟨(R u63 Z2842 63),Z7417,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4196 u22 22)⟩,⟨⟨(R u65 Z851 65),Z6000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z6782,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u128 128),(R Z7649 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5212 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6272,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),Z6920,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3566,(R Z7833 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z491 u90 90),(R Z5497 u50 50),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1678 1),Z6508,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,(R Z7166 u104 104),Z2645,Z2645⟩,Z3823⟩,⟨⟨Z681,(R Z5759 u107 107),Z681,Z681⟩,⟨Z1838,Z6712,Z1838,Z1838⟩,⟨(R u57 Z2940 57),Z7471,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6032,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u57 Z2097 57),Z6814,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z7714,Z3317,Z3317⟩,(R Z4687 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4957 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z6118,Z1105,Z1105⟩,⟨Z2194,(R (R Z6843 u28 28) u104 104),Z2194,Z2194⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5268 u22 22) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R Z6330 u104 104),Z1427,Z1427⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6995 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3635⟩,⟨⟨(R u76 Z580 76),(R Z5561 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u102 Z1750 102),(R Z6566 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2698 120),(R Z7273 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5826 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1894 u38 38),(R Z6743 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2964 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z6192,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2253 48),Z6861,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3422,(R Z7776 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z365 71),(R Z5308 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6424,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z7058 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u76 Z596 76),Z5615,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1791,Z6622,Z1791,Z1791⟩,⟨Z2764,(R Z7354 u28 28),Z2764,Z2764⟩,(R Z4086 u107 107)⟩,⟨⟨(R u48 Z768 48),Z5972,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6764,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z3048 121),Z7619,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4496⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z6232,Z1222,Z1222⟩,⟨(R Z2320 u61 61),Z6880,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3503,(R Z7809 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z440,Z5465,Z440,Z440⟩,⟨Z1649,Z6468,Z1649,Z1649⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z7131 u28 28),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,Z3756⟩,⟨⟨(R Z651 u93 93),Z5670,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1826,(R Z6682 u104 104),Z1826,Z1826⟩,⟨(R u120 Z2854 120),Z7438,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4216 u22 22)⟩,⟨⟨(R Z859 u82 82),Z6008,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u71 Z2019 71),Z6787,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7659 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5225 u22 22) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6284,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z6926,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7837,Z3574,Z3574⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5515 u50 50) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),Z6524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7196,Z2652,Z2652⟩,Z3833⟩,⟨⟨Z686,(R Z5775 u50 50),Z686,Z686⟩,⟨Z1848,Z6716,Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7476,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4370 u93 93)⟩,⟨⟨(R u20 Z980 20),Z6044,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R (R Z7733 u28 28) u31 31),Z3321,Z3321⟩,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),(R (R Z4923 u22 22) u93 93),(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R Z2157 u58 58),Z6831,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3326,(R (R Z7738 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),(R Z5237 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,Z6300,Z1374,Z1374⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6939,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3593⟩,⟨⟨(R u76 Z520 76),(R Z5524 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1712,(R Z6538 u28 28),Z1712,Z1712⟩,⟨Z2663,Z7221,Z2663,Z2663⟩,Z3858⟩,⟨⟨Z695,(R Z5791 u107 107),Z695,Z695⟩,⟨Z1859,Z6725,Z1859,Z1859⟩,⟨(R u121 Z2953 121),Z7572,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4967 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u118 118),(R Z6150 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2210,(R Z6849 u31 31),Z2210,Z2210⟩,⟨Z3380,(R Z7756 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z337 7),(R Z5275 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6342,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2455 48),(R Z7006 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3647⟩,⟨⟨(R u76 Z585 76),(R Z5582 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1757 102),(R (R Z6582 u31 31) u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2716 u84 84),Z7295,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3882⟩,⟨⟨(R u71 Z739 71),(R Z5858 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1902 102),Z6751,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7599 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4448 u50 50)⟩⟩,⟨⟨⟨Z141,(R Z4993 u107 107),Z141,Z141⟩,⟨(R u71 Z1171 71),Z6202,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2283 76),Z6866,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3430,(R Z7784 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),Z5433,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z7075,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z606,(R Z5626 u50 50),Z606,Z606⟩,⟨(R Z1815 u107 107),Z6644,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2771,Z7377,Z2771,Z2771⟩,(R Z4098 u50 50)⟩,⟨⟨(R u76 Z785 76),Z5986,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1984 7),Z6771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7625 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4559⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),Z5032,(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1235,Z6252,Z1235,Z1235⟩,⟨Z2342,Z6894,Z2342,Z2342⟩,⟨Z3521,(R Z7824 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z467 76),(R Z5476 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1658 u128 128),Z6480,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2632,(R Z7153 u104 104),Z2632,Z2632⟩,Z3763⟩,⟨⟨Z663,(R Z5678 u107 107),Z663,Z663⟩,⟨Z1831,Z6694,Z1831,Z1831⟩,⟨(R u120 Z2911 120),(R Z7455 u31 31),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4235 u22 22)⟩,⟨⟨Z958,Z6018,Z958,Z958⟩,⟨(R u48 Z2035 48),Z6807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3205 126),(R Z7691 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4628 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4931 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1050,Z6086,Z1050,Z1050⟩,⟨Z2173,Z6835,Z2173,Z2173⟩,⟨Z3339,(R Z7742 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),(R Z5242 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z6310 u28 28),Z1388,Z1388⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6965,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3614⟩,⟨⟨(R u76 Z573 76),(R Z5543 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1738 u2 2) u38 38) u50 50),(R Z6548 u28 28),(R (R (R Z1738 u2 2) u38 38) u50 50),(R (R (R Z1738 u2 2) u38 38) u50 50)⟩,⟨(R u20 Z2675 20),(R Z7251 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3862⟩,⟨⟨Z702,(R (R Z5803 u50 50) u107 107),Z702,Z702⟩,⟨(R Z1866 u104 104),Z6731,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7583 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4973 u50 50) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z6172,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z6853 u31 31),Z2242,Z2242⟩,⟨Z3386,(R (R Z7762 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5283 u22 22) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z6404,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2463 48),Z7023,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3661⟩,⟨⟨(R u76 Z589 76),Z5593,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1767,(R Z6596 u31 31),Z1767,Z1767⟩,⟨Z2726,Z7304,Z2726,Z2726⟩,Z3923⟩,⟨⟨(R u71 Z746 71),Z5958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1955 102),(R Z6755 u31 31),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7607 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4474⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5012 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z6212,Z1182,Z1182⟩,⟨Z2295,Z6873,Z2295,Z2295⟩,⟨Z3451,(R Z7791 u31 31),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z418 65),(R Z5445 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1634,Z6448,Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z7101,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨Z629,(R Z5639 u50 50),Z629,Z629⟩,⟨Z1819,(R Z6656 u104 104),Z1819,Z1819⟩,⟨Z2837,(R Z7413 u28 28),Z2837,Z2837⟩,Z4114⟩,⟨⟨Z798,(R Z5994 u31 31),Z798,Z798⟩,⟨(R u7 Z1992 7),Z6775,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,Z7631,Z3107,Z3107⟩,Z4582⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5045 u50 50),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1276 121),Z6262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2347,Z6911,Z2347,Z2347⟩,⟨Z3550,Z7829,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z479 76),Z5484,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1672 1),(R Z6496 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z7162,Z2640,Z2640⟩,Z3813⟩,⟨⟨(R Z678 u30 30),(R Z5696 u50 50),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1835,Z6702,Z1835,Z1835⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7468,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z4322⟩,⟨⟨(R Z968 u84 84),Z6026,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),Z6811,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7705,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4952 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u93 93),Z6100,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2186,(R Z6840 u28 28),Z2186,Z2186⟩,⟨Z3353,(R Z7747 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5249 u22 22) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z6322,Z1392,Z1392⟩,⟨Z2412,Z6986,Z2412,Z2412⟩,Z3620⟩,⟨⟨(R u76 Z577 76),(R (R Z5554 u93 93) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u102 Z1744 102),(R Z6558 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2694,(R Z7259 u31 31),Z2694,Z2694⟩,Z3868⟩,⟨⟨(R u7 Z707 7),(R Z5812 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1870 u104 104),Z6740,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z6184,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2247 48),(R Z6858 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3413,(R Z7769 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5299 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1584,(R Z6412 u28 28),Z1584,Z1584⟩,⟨(R (R u48 Z2479 48) u64 64),Z7033,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3668⟩,⟨⟨(R u76 Z593 76),(R Z5611 u50 50),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1787,Z6614,Z1787,Z1787⟩,⟨Z2738,(R Z7338 u104 104),Z2738,Z2738⟩,(R Z4056 u22 22)⟩,⟨⟨Z754,Z5966,Z754,Z754⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6759 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z7615,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5017,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z6224,Z1210,Z1210⟩,⟨(R Z2316 u61 61),(R Z6877 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z430 65),Z5450,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1640,(R Z6460 u31 31),Z1640,Z1640⟩,⟨(R Z2607 u118 118),Z7122,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3737⟩,⟨⟨Z647,(R Z5663 u107 107),Z647,Z647⟩,⟨Z1823,(R Z6674 u104 104),Z1823,Z1823⟩,⟨(R u63 Z2843 63),(R Z7418 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u65 Z853 65),Z6002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u128 128),(R Z7654 u31 31),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z294,(R Z5214 u22 22),Z294,Z294⟩,⟨Z1341,(R Z6276 u104 104),Z1341,Z1341⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6922 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3569,(R Z7834 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z493,Z5501,Z493,Z493⟩,⟨(R u65 Z1689 65),Z6512,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7178 u28 28),Z2646,Z2646⟩,Z3824⟩,⟨⟨Z682,(R Z5762 u50 50),Z682,Z682⟩,⟨Z1842,Z6713,Z1842,Z1842⟩,⟨(R u57 Z2941 57),Z7472,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4350⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6034,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u121 Z2115 121),Z6815,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7718 u104 104),Z3318,Z3318⟩,(R Z4688 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4958,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z6122,Z1110,Z1110⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,⟨Z3373,(R Z7752 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z333 71),(R Z5269 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u76 Z1430 76),(R Z6332 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z6996 u28 28) u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3641⟩,⟨⟨(R u76 Z581 76),(R Z5562 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1752,(R Z6568 u28 28),Z1752,Z1752⟩,⟨(R u120 Z2703 120),Z7275,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3876⟩,⟨⟨(R u7 Z720 7),Z5828,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1895 u38 38),Z6744,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4985 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6194 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2254 48),Z6862,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3424,(R (R Z7777 u31 31) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R Z5419 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6426,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2521 57),Z7061,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩,⟨⟨(R u76 Z597 76),(R (R Z5619 u50 50) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1792,(R Z6634 u104 104),Z1792,Z1792⟩,⟨(R Z2766 u118 118),(R Z7356 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u48 Z773 48),Z5978,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6766,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3059 121),Z7620,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5025 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),Z6236,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2325,Z6881,Z2325,Z2325⟩,⟨Z3505,(R Z7810 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z446 26),(R Z5467 u50 50),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1654 u128 128),Z6472,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R (R Z7132 u28 28) u104 104),Z2613,Z2613⟩,Z3758⟩,⟨⟨Z652,(R Z5672 u107 107),Z652,Z652⟩,⟨Z1827,(R Z6684 u104 104),Z1827,Z1827⟩,⟨(R u120 Z2855 120),(R (R Z7444 u28 28) u31 31),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z917,(R Z6010 u104 104),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z6788 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7673 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5227 u22 22) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z6286,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6927 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3575,Z7839,Z3575,Z3575⟩⟩,⟨⟨(R Z515 u12 12),(R Z5517 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),Z6528,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7199,Z2658,Z2658⟩,Z3835⟩,⟨⟨Z687,(R Z5777 u50 50),Z687,Z687⟩,⟨Z1852,(R Z6721 u28 28),Z1852,Z1852⟩,⟨(R u121 Z2949 121),Z7477,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u20 (R u18 Z982 18) 20),Z6050,(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u121 Z2128 121),(R Z6824 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R (R Z7734 u28 28) u31 31),Z3322,Z3322⟩,Z4704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26784 ok26784)
