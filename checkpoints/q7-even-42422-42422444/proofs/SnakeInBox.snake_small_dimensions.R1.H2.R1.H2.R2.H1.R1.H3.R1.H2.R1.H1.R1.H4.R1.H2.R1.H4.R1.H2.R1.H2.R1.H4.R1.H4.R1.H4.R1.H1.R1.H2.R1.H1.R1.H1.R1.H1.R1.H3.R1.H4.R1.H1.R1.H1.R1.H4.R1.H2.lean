import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s30309 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080966173204283450) (lf 548869) (lf 548869)) (node (lf 1044931881915957412) (lf 1103500667773452336) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16175079633) (lf 8191210137324945391642) (lf 16175079633) (lf 16175079633)) (lf 3195163)) (node (node (lf 385035) (lf 8855446081551400173658) (lf 385035) (lf 385035)) (node (lf 106114751766697) (lf 7674476113383164837896) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224362949183415074970) (lf 7969786166841337839658) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 102262634921995)) (node (node (lf 118757994446996) (lf 1103490769752735756) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228341791) (lf 7969903241739952013320) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 8781650092559614853200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 8633886966795087544360)) (node (node (lf 2617548835) (lf 1130500274231050272) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 7231979442191768993812) (lf 58829979623499) (lf 58829979623499)) (lf 811059) (lf 864790090273521716))) (node (node (node (lf 872488965) (lf 8486484164185122619456) (lf 872488965) (lf 872488965)) (node (lf 1053944578930204834) (lf 1130512371275055172) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933972254741) (lf 1044939577892519968) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 1812127763) (lf 1103463281693196296) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1044919785072312328) (lf 12550824083) (lf 12550824083)) (node (lf 6510338135) (lf 7969885249331675054128) (lf 6510338135) (lf 6510338135)) (lf 6346436651858344083484)) (node (node (lf 102265051635858) (lf 1130512368053829652) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115624206496) (lf 6493920523659648335884) (lf 106115624206496) (lf 106115624206496)) (lf 60480320978986) (lf 918826688732299304)) (node (node (lf 3020234789) (lf 1103489671851704356) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173263995074) (lf 8191048005539336503318) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1728691) (lf 8855392017465150701620))) (node (node (node (lf 13221601413) (lf 112158239801420) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1103512763877933126) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 7674701308757696561188) (lf 52232641470535) (lf 52232641470535)) (lf 3260743)) (node (node (lf 10182836931262867980292) (lf 1130507969201946632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434217) (lf 1044926382142177288) (lf 434217) (lf 434217)) (node (lf 1013431976714764448) (lf 7969930293024530235454) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 8043618171436002656284)) (node (node (lf 86322065875085) (lf 1130500273559961622) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 7969687071156861091852) (lf 15235375299) (lf 15235375299)) (lf 1080994218401956012) (lf 7822230229749414133804)) (node (node (lf 810742502000967812) (lf 1130512369261789222) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 7453340372176197894166) (lf 130306155323589) (lf 130306155323589)) (lf 901214) (lf 1080962874669400116))) (node (node (node (lf 614411) (lf 1008922872817385556) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1103503968992739416) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 7674701309857208188966) (lf 15101272277) (lf 15101272277)) (lf 85769960259595)) (node (node (lf 117110136348821) (lf 1130534357481406472) (lf 117110136348821) (lf 117110136348821)) (node (lf 32438948806682) (lf 7674701293364533772296) (lf 32438948806682) (lf 32438948806682)) (node (lf 1892455) (lf 1044949475913236548) (lf 1892455) (lf 1892455)) (lf 8634058096983858167836)) (node (node (lf 4228112407) (lf 1130500273828397082) (lf 4228112407) (lf 4228112407)) (node (lf 6912925767) (lf 1044939576550342668) (lf 6912925767) (lf 6912925767)) (lf 62129789599792) (lf 954857687056285740)) (node (node (lf 2751782921) (lf 1103496269324222506) (lf 2751782921) (lf 2751782921)) (node (lf 1663175) (lf 8191327228716233981974) (lf 1663175) (lf 1663175)) (lf 3178765) (lf 8265096210403906191418)))) (node (node (node (node (lf 286739) (lf 918839885153534016) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1130534360165761072) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1044943975536443418) (lf 5839167571) (lf 5839167571)) (lf 3178785)) (node (node (lf 2214731789) (lf 1035947769116541018) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944616) (lf 5903633718300100444168) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832853197) (lf 8191210146121038413866) (lf 14832853197) (lf 14832853197)) (lf 1053954470104891403)) (node (node (lf 1269787) (lf 1130517865075179532) (lf 1269787) (lf 1269787)) (node (lf 1573055) (lf 8781587002582412951560) (lf 1573055) (lf 1573055)) (lf 9076870067985174806694) (lf 8043618178033072422952)) (node (node (lf 6644129827) (lf 1130514567882424352) (lf 6644129827) (lf 6644129827)) (node (lf 12175328519691929477130) (lf 7969876226739257507860) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2056437) (lf 8633941016587685855284))) (node (node (node (lf 1409392645) (lf 8634085138372831739968) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1103503967650562116) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216432660) (lf 1044953871543894048) (lf 48384216432660) (lf 48384216432660)) (lf 3309867)) (node (node (lf 10403094675) (lf 1130488177992351752) (lf 10403094675) (lf 10403094675)) (node (lf 29140413874196) (lf 7674566185375712411656) (lf 29140413874196) (lf 29140413874196)) (node (lf 15034212570) (lf 7674728344649111994430) (lf 15034212570) (lf 15034212570)) (lf 6641602571436743295004)) (node (node (lf 119859250946194) (lf 1103500665894404116) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 7453151215494289850380) (lf 5033730115) (lf 5033730115)) (lf 131407411765419) (lf 954855488033030184)) (node (node (lf 88253503491431971867082756) (lf 1103496268921569316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 7305631311597431685142) (lf 42336231399437) (lf 42336231399437)) (lf 2023654) (lf 1053941275965440052))) (node (node (node (lf 73735) (lf 1008918474770874444) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 1103500669518282826) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 396364601467912214) (lf 1044943976207532068) (lf 396364601467912214) (lf 396364601467912214)) (lf 3195211)) (node (node (lf 14295408787) (lf 1130512367248523272) (lf 14295408787) (lf 14295408787)) (node (lf 991273) (lf 7674611221371986198536) (lf 991273) (lf 991273)) (node (lf 1859683) (lf 8191327250706466537534) (lf 1859683) (lf 1859683)) (lf 8043645193033766928412)) (node (node (lf 720662262378037388) (lf 1130512368188047382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 630853) (lf 1044925282898968588) (lf 630853) (lf 630853)) (lf 7584211047) (lf 7527109346167288709164)) (node (node (lf 127004935774371) (lf 1103500667102363686) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793800333) (lf 1044939577221431318) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 8265006138411358617658))) (node (node (node (lf 81000833945388945089052676) (lf 1053958869091172436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 134705745477726) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 7453367402570055188518) (lf 52232909840411) (lf 52232909840411)) (lf 918828887084204043)) (node (node (lf 1237138) (lf 1130488178260787212) (lf 1237138) (lf 1237138)) (node (lf 102816351084699) (lf 7305793433487435923464) (lf 102816351084699) (lf 102816351084699)) (node (lf 60480052543526) (lf 1044957172494745668) (lf 60480052543526) (lf 60480052543526)) (lf 1035913684256079900)) (node (node (lf 53330676293661) (lf 1103492969715548186) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436399685) (lf 7969885229540465754124) (lf 5436399685) (lf 5436399685)) (lf 132507192074449) (lf 981879284820557868)) (node (node (lf 3288670217) (lf 1130525563669954602) (lf 3288670217) (lf 3288670217)) (node (lf 1958087) (lf 6125039693076896153626) (lf 1958087) (lf 1958087)) (lf 3326221) (lf 102262635151418)))) (node (node (node (node (lf 1204357) (lf 8486457142587358347328) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1130514569895690302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1044925284241145888) (lf 6107619411) (lf 6107619411)) (lf 3293473)) (node (node (lf 3288473609) (lf 1035951067651424352) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 7305586267904576503816) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 1044953872214982698) (lf 15101304989) (lf 15101304989)) (lf 1008926169741606923)) (node (node (lf 85231410240267290920763402) (lf 1130534357749841932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 1044957168468213768) (lf 4362592289) (lf 4362592289)) (lf 131957033582760) (lf 7822284270745919422504)) (node (node (lf 11476983971) (lf 134705744969760) (lf 11476983971) (lf 11476983971)) (node (lf 15772262603) (lf 7674755343157132083220) (lf 15772262603) (lf 15772262603)) (lf 2056439) (lf 8265060178308352278580))) (node (node (node (lf 4630683653) (lf 1053947873974894656) (lf 4630683653) (lf 4630683653)) (node (lf 216197523944275980) (lf 1130534361507938372) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 9003002018649834406084) (lf 7305658340891777351716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244337)) (node (node (lf 12013723795) (lf 1130493675550572552) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 1044925282630533128) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332622901280) (lf 7674737351848366751806) (lf 53332622901280) (lf 53332622901280)) (lf 774704905868115996)) (node (node (lf 15944730714125) (lf 1130534358286712852) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1044916486805815308) (lf 13356277955) (lf 13356277955)) (lf 9224435015574619766954) (lf 8486484150990983086120)) (node (node (lf 99517413531813) (lf 134705745002532) (lf 99517413531813) (lf 99517413531813)) (node (lf 43985633099788) (lf 7305649325995941199894) (lf 43985633099788) (lf 43985633099788)) (lf 2056379) (lf 8634058110177997701172))) (node (node (node (lf 1122313) (lf 1008922871206690900) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1103500669920936016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 1044953871812329508) (lf 66526426882133) (lf 66526426882133)) (lf 3277151)) (node (node (lf 10537312389) (lf 1130517864806744072) (lf 10537312389) (lf 10537312389)) (node (lf 8120705065) (lf 7231916385199915925512) (lf 8120705065) (lf 8120705065)) (node (lf 15504007363) (lf 1071984267414585406) (lf 15504007363) (lf 15504007363)) (lf 918820093944234012)) (node (node (lf 990879889489035404) (lf 1103500666028621846) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289221) (lf 7453250294686092181516) (lf 117111747289221) (lf 117111747289221)) (lf 16175194347) (lf 8633941012189639344172)) (node (node (lf 15436415143) (lf 1103512761730449446) (lf 15436415143) (lf 15436415143)) (node (lf 8707800064226900869260) (lf 7969876227838769135638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260675) (lf 864793391090106426))) (node (node (node (lf 112711552966797) (lf 119854821228630) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 138004683096174) (lf 62125695672337) (lf 62125695672337)) (node (lf 51683154018330) (lf 7969885243834116915238) (lf 51683154018330) (lf 51683154018330)) (lf 864790088797028363)) (node (node (lf 10805764233) (lf 1130493675819008012) (lf 10805764233) (lf 10805764233)) (node (lf 1126002723126591642) (lf 1044942874816839688) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407277777063) (lf 1044953874094030918) (lf 131407277777063) (lf 131407277777063)) (lf 774711500656181288)) (node (node (lf 10625756967207516225552) (lf 1130525562596212762) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436399625) (lf 1044949472155140108) (lf 5436399625) (lf 5436399625)) (lf 132507057660081) (lf 1080958476622889004)) (node (node (lf 97318121824393) (lf 1103486374122078256) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223437) (lf 7010510430214329516058) (lf 6510223437) (lf 6510223437)) (lf 3260687) (lf 8855419042361449857082)))) (node (node (node (node (lf 1597587) (lf 1053947873035206720) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 134705745215550) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569923) (lf 1044926383752790048) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 5436219409) (lf 1080990362460094566) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1044917586049024008) (lf 12550840499) (lf 12550840499)) (node (lf 8265136760400524181660) (lf 7674728336952530599984) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1080992560946429963)) (node (node (lf 102814874558611) (lf 1130496974890811412) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691323553) (lf 5903624713299868942348) (lf 106115691323553) (lf 106115691323553)) (lf 61030076801099) (lf 8633941009990616088616)) (node (node (lf 15235113123) (lf 1130496975964553252) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 5903651740395191353366) (lf 14698504387) (lf 14698504387)) (lf 2056419) (lf 954862082821095476))) (node (node (node (lf 11074084997) (lf 8634031101774372962380) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1103500669249847366) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 7969786163542802956324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 1130496974085505032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 319511) (lf 7305658325498614562824) (lf 319511) (lf 319511)) (node (lf 123710025179297) (lf 8781541996272953114686) (lf 123710025179297) (lf 123710025179297)) (lf 8633886960198017777692)) (node (node (lf 15944663597068) (lf 1130493676490096662) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624729795) (lf 7453160222693544607756) (lf 13624729795) (lf 13624729795)) (lf 15906726061) (lf 1035920281325846568)) (node (node (lf 6641602578041397330052) (lf 1130500274633703462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 7674593214670058078230) (lf 114912724082829) (lf 114912724082829)) (lf 2007261) (lf 8855446060660679245876))) (node (node (node (lf 11275411588) (lf 8265123246295321624660) (lf 11275411588) (lf 11275411588)) (node (lf 7449485359) (lf 134705745363024) (lf 7449485359) (lf 7449485359)) (node (lf 6510288981) (lf 7969786164642314584102) (lf 6510288981) (lf 6510288981)) (lf 3342703)) (node (node (lf 14295408773) (lf 1130525561388253192) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 1044931879700398088) (lf 34638576050203) (lf 34638576050203)) (node (lf 802884) (lf 7674755369545411149892) (lf 802884) (lf 802884)) (lf 954848890963263516)) (node (node (lf 6375612447) (lf 1130491477735243802) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 7231979437793722482700) (lf 116561454579844) (lf 116561454579844)) (lf 1974385) (lf 918828890037256236)) (node (node (lf 2751782949) (lf 1103489672254357546) (lf 2751782949) (lf 2751782949)) (node (lf 1712331) (lf 7674755344256643710998) (lf 1712331) (lf 1712331)) (lf 3178761) (lf 8633995063081749282874))) (node (node (node (lf 112161730035853) (lf 126451891093590) (lf 112161730035853) (lf 112161730035853)) (node (lf 91882494649641645491191848) (lf 6124949611188743929864) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122610245066907) (lf 1044949473899970598) (lf 122610245066907) (lf 122610245066907)) (lf 98964099989511)) (node (node (lf 14563942549) (lf 1130500272888872972) (lf 14563942549) (lf 14563942549)) (node (lf 4362592315) (lf 7969885227341442498568) (lf 4362592315) (lf 4362592315)) (node (lf 135805726941383) (lf 8191291228506517274698) (lf 135805726941383) (lf 135805726941383)) (lf 7084360464600666636328)) (node (node (lf 123708011454621) (lf 1130493677161185312) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973254153) (lf 7969687075554907602964) (lf 5973254153) (lf 5973254153)) (lf 1085498367919390896) (lf 8633913994989921583156)) (node (node (lf 128104984289445) (lf 1130512369932877872) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223377) (lf 1044926383350136858) (lf 6510223377) (lf 6510223377)) (lf 3227925) (lf 8855473085556978401338))))) (node (node (node (node (node (lf 548871) (lf 7822338327135587500096) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 1130525564072607792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353741) (lf 1044939577489866778) (lf 132506252353741) (lf 132506252353741)) (lf 3244315)) (node (node (lf 385031) (lf 1008926171352268890) (lf 385031) (lf 385031)) (node (lf 132503030833321) (lf 1044912088490803208) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956382669815962) (lf 7231979454286396899370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1053947873035026439)) (node (node (lf 118757323341960) (lf 1130512367516958732) (lf 118757323341960) (lf 118757323341960)) (node (lf 12886466746) (lf 1044946173351772168) (lf 12886466746) (lf 12886466746)) (node (lf 8781695141208057757862) (lf 1071984268622544976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 8855247895680004816936)) (node (node (lf 2885984291) (lf 1130507970812559392) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 7305766418486741418004) (lf 58829979607107) (lf 58829979607107)) (lf 679987) (lf 8043645206227906461748))) (node (node (node (lf 1409359877) (lf 8634058116775067467840) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099490) (lf 1103492972534120516) (lf 128655344099490) (lf 128655344099490)) (node (lf 48384216547396) (lf 1044942876427452448) (lf 48384216547396) (lf 48384216547396)) (lf 3326247)) (node (node (lf 3422773267) (lf 1130484879457419272) (lf 3422773267) (lf 3422773267)) (node (lf 837768498751226002) (lf 6125039683181291503624) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376087639) (lf 1044953872617635888) (lf 6376087639) (lf 6376087639)) (lf 6641584557038233780252)) (node (node (lf 119857237680274) (lf 1130514567077117972) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953452704) (lf 7010429357724455305228) (lf 12953452704) (lf 12953452704)) (lf 60480320782378) (lf 918826691014000680)) (node (node (lf 3557105701) (lf 1103490771363348516) (lf 3557105701) (lf 3557105701)) (node (lf 1679437) (lf 1044919786011836438) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450) (lf 954862085102796852))) (node (node (node (lf 11074183301) (lf 8265123241897275113548) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1130534361642156102) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 1044939578160955428) (lf 52232641372183) (lf 52232641372183)) (lf 3293511)) (node (node (lf 10182981046450943836164) (lf 1103489669972656136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 991285) (lf 8781397851398063046664) (lf 991285) (lf 991285)) (node (lf 1013431976714698912) (lf 8191291221909447508030) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 8633913981795782049820)) (node (node (lf 121506572230805) (lf 1130507970141470742) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 7969714092754625363980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 8633886968994110799916)) (node (node (lf 810742502202318980) (lf 1130514568285077542) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724033677) (lf 7674701301061115166742) (lf 114912724033677) (lf 114912724033677)) (lf 901182) (lf 7822284280641524072506))) (node (node (node (lf 1155085) (lf 8634112170965712289876) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 134705745428568) (lf 7449468967) (lf 7449468967)) (node (lf 15034163412) (lf 8191210143922015158310) (lf 15034163412) (lf 15034163412)) (lf 864783491727163403)) (node (node (lf 117110136283269) (lf 1103463281961631756) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 7969849198544423469064) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808365607) (lf 8191327254005001420868) (lf 61029808365607) (lf 61029808365607)) (lf 981870488727535644)) (node (node (lf 6375596055) (lf 1130507970409906202) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 7969876222341210996748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7583957040) (lf 1008900880974135340)) (node (node (lf 3288670245) (lf 1130517867088445482) (lf 3288670245) (lf 3288670245)) (node (lf 1827019) (lf 1044953870872805398) (lf 1827019) (lf 1827019)) (lf 3195149) (lf 954865383637680186)))) (node (node (node (node (lf 548883) (lf 954868679890862144) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1103489673596534846) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8191291202118238208026) (lf 6107603027) (lf 6107603027)) (lf 3211553)) (node (node (lf 3288473613) (lf 8855491117547673960538) (lf 3288473613) (lf 3288473613)) (node (lf 131953275011240) (lf 6051207670890045292552) (lf 131953275011240) (lf 131953275011240)) (node (lf 14832853149) (lf 1044939578563608618) (lf 14832853149) (lf 14832853149)) (lf 112158239719435)) (node (node (lf 50029725442067) (lf 1103500665357533196) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564858) (lf 8191327221019652587528) (lf 1564858) (lf 1564858)) (lf 132506789404841) (lf 8264979106917989695528)) (node (node (lf 11208532131) (lf 1130517866417356832) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519691862294538) (lf 8191237155624174780436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007267) (lf 8855301945472603127860))) (node (node (node (lf 2483134469) (lf 1008911877701107776) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 134705745264708) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237843) (lf 1071984265401319456) (lf 121510599237843) (lf 121510599237843)) (lf 3326251)) (node (node (lf 12013707411) (lf 1103469878763061256) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1044923083607244808) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 7969876249829001691198) (lf 1843297) (lf 1843297)) (lf 7527046286976412385308)) (node (node (lf 1286173) (lf 1130525562193559572) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 7674512144379207122956) (lf 5033746499) (lf 5033746499)) (lf 9224444023324234498250) (lf 1008898681950879784)) (node (node (lf 95119098552483) (lf 1130517866685792292) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 7674566193072293806102) (lf 44535388872717) (lf 44535388872717)) (lf 991320) (lf 98964100268084))) (node (node (node (lf 188423) (lf 1035940072535146572) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 1130525565817438282) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 7969903257133114802212) (lf 1777753) (lf 1777753)) (lf 3260747)) (node (node (lf 99516339626131) (lf 1103492968507588616) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362510377) (lf 7969759126551875895304) (lf 4362510377) (lf 4362510377)) (node (lf 843875) (lf 1044953873557159998) (lf 843875) (lf 843875)) (lf 8633941003393546321948)) (node (node (lf 990879889489084564) (lf 1130514567211335702) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 696389) (lf 7231871351402665394188) (lf 696389) (lf 696389)) (lf 7449960551) (lf 8043618180232095678508)) (node (node (lf 11275657378) (lf 1130525563401519142) (lf 11275657378) (lf 11275657378)) (node (lf 130305886822541) (lf 7305793441184017317910) (lf 130305886822541) (lf 130305886822541)) (lf 3195139) (lf 8486367067296275890234))) (node (node (node (lf 81000834017446539126980612) (lf 1080980466855444564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 138004280361054) (lf 26941055115281) (lf 26941055115281)) (node (lf 50033349713947) (lf 7674728331454972461094) (lf 50033349713947) (lf 50033349713947)) (lf 1053936877918584843)) (node (node (lf 10805764245) (lf 1103469879031496716) (lf 10805764245) (lf 10805764245)) (node (lf 1126004372998078634) (lf 7453367386077380771848) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777123) (lf 1071984267817238596) (lf 131407277777123) (lf 131407277777123)) (lf 1053928082765594652)) (node (node (lf 10625612834976808796176) (lf 1130514567479771162) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973270597) (lf 1044943974596919308) (lf 5973270597) (lf 5973270597)) (lf 132507192074417) (lf 1008900882584829996)) (node (node (lf 97318121824421) (lf 134705745051690) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958111) (lf 7010483408616565243930) (lf 1958111) (lf 1958111)) (lf 3162383) (lf 8265123232001670463546)))) (node (node (node (node (lf 1335429) (lf 8634031095177303195712) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1130517868430622782) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 7231871362397781671968) (lf 14698586323) (lf 14698586323)) (lf 3326241)) (node (node (lf 5435957257) (lf 1053965466160939104) (lf 5435957257) (lf 5435957257)) (node (lf 434227) (lf 7453160220494521352200) (lf 434227) (lf 434227)) (node (lf 14832804045) (lf 7305766433879904206896) (lf 14832804045) (lf 14832804045)) (lf 1053962166686400519)) (node (node (lf 85232590831888008332066826) (lf 1130485979774369812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1071984263790706696) (lf 35738356162593) (lf 35738356162593)) (lf 15638249640) (lf 864783493203755048)) (node (node (lf 12013854883) (lf 1130534359092019232) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 8191291198819703324692) (lf 120410282221763) (lf 120410282221763)) (lf 2023651) (lf 8633995059783214399540))) (node (node (node (lf 4630814725) (lf 1080969471739166784) (lf 4630814725) (lf 4630814725)) (node (lf 26391299309580) (lf 1130514570432561222) (lf 26391299309580) (lf 26391299309580)) (node (lf 9003002018649834406036) (lf 7674593222366639472676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309873)) (node (node (lf 14161207443) (lf 1103473177297993736) (lf 14161207443) (lf 14161207443)) (node (lf 134152566636692) (lf 6272640657369000624136) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332622835744) (lf 7969885257028256448574) (lf 53332622835744) (lf 53332622835744)) (lf 7527082315773431414812)) (node (node (lf 18143888187405) (lf 1130488178931875862) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 8781316788803793485836) (lf 13624713411) (lf 13624713411)) (lf 9224444022773874507946) (lf 8634058103580927934504)) (node (node (lf 95119098552453) (lf 1130534359360454692) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336164282380) (lf 7674584207470803320854) (lf 42336164282380) (lf 42336164282380)) (lf 2056429) (lf 981883682867068980))) (node (node (node (lf 2751602697) (lf 1053958868151484500) (lf 2751602697) (lf 2751602697)) (node (lf 3288719403) (lf 1130522267685158992) (lf 3288719403) (lf 3288719403)) (node (lf 6510288983) (lf 1044957170347261988) (lf 6510288983) (lf 6510288983)) (lf 3318163)) (node (node (lf 12147990677) (lf 1103500665089097736) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058732654632) (lf 7305703361494888349704) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15772442819) (lf 7674737355146901635140) (lf 15772442819) (lf 15772442819)) (lf 954848888681562140)) (node (node (lf 2214846491) (lf 1130525562327777302) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366530) (lf 7969759128750899150860) (lf 116561924366530) (lf 116561924366530)) (lf 16175194343) (lf 864785694508711980)) (node (node (lf 15436406946) (lf 1130534359494672422) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 1044942875756363798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3285391) (lf 7822338323837052616762))) (node (node (node (lf 94568470126724) (lf 1053965465221333078) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446953) (lf 5460866824533992112136) (lf 62126769446953) (lf 62126769446953)) (node (lf 50033282596890) (lf 1044943976341749798) (lf 50033282596890) (lf 50033282596890)) (lf 918833285130780683)) (node (node (lf 14563942551) (lf 1103473177566429196) (lf 14563942551) (lf 14563942551)) (node (lf 9224227823600260169882) (lf 8781532959386884407304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288199) (lf 8781623065464292442182) (lf 135805324288199) (lf 135805324288199)) (lf 8043555127638289121320)) (node (node (lf 10625756967207516209168) (lf 138004279803930) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973270537) (lf 1044953870201716748) (lf 5973270537) (lf 5973270537)) (lf 132506789224625) (lf 7084387492795500675124)) (node (node (lf 128104984289447) (lf 1130507971886301232) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965261) (lf 7231871359099246788634) (lf 7583965261) (lf 7583965261)) (lf 3293455) (lf 981886981401952314)))) (node (node (node (node (lf 1597603) (lf 1080969471202082880) (lf 1597603) (lf 1597603)) (node (lf 102266125508770) (lf 138004280098878) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 7305703374689027883040) (lf 14698569875) (lf 14698569875)) (lf 3211559)) (node (node (lf 1204243) (lf 1080992561483350122) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8781325793804024987656) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 7969876242132420296752) (lf 1826911) (lf 1826911)) (lf 128650914381835)) (node (node (lf 120407060603027) (lf 1130507970007253012) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624206496) (lf 6051198665889813790732) (lf 106115624206496) (lf 106115624206496)) (lf 61030076604459) (lf 8855301938875533361192)) (node (node (lf 1351717) (lf 1103478676735262756) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 6125012669280108625942) (lf 15772246211) (lf 15772246211)) (lf 2056371) (lf 8043735278220454035508))) (node (node (node (lf 13221568645) (lf 8855392030659290234956) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1103503967784779846) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1044931881579446308) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 1220629) (lf 1103478674856214536) (lf 1220629) (lf 1220629)) (node (lf 4228276263) (lf 7453232278088559411208) (lf 4228276263) (lf 4228276263)) (node (lf 123709890961617) (lf 7969903271426765963326) (lf 123709890961617) (lf 123709890961617)) (lf 810733702887145500)) (node (node (lf 17594132365324) (lf 1130494776001740822) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (lf 16175177933) (lf 1053934679835361320)) (node (node (lf 810742502202319010) (lf 1130507971215212582) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 112713566560397) (lf 1044926383081701398) (lf 112713566560397) (lf 112713566560397)) (lf 1941725) (lf 1008905280631341108))) (node (node (node (lf 106507) (lf 981901275053113428) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 138004280246352) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1044931881713664038) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 14295670933) (lf 134705744773128) (lf 14295670933) (lf 14295670933)) (node (lf 32439015923739) (lf 7231979435594699227144) (lf 32439015923739) (lf 32439015923739)) (node (lf 802852) (lf 7969903274725300846660) (lf 802852) (lf 802852)) (lf 1008892084881113116)) (node (node (lf 2080595991) (lf 1130493676758532122) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 7305766414088694906892) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856716849) (lf 954857684774584364)) (node (node (lf 22542605918217) (lf 1103490771766001706) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712327) (lf 1044946174291296278) (lf 1712327) (lf 1712327)) (lf 3211529) (lf 918836586618650682))) (node (node (node (lf 918828892453707908) (lf 128650914381910) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91882494582086001678942224) (lf 7231754255613330292744) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956933029675210) (lf 1044953871946547238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 98964099989515)) (node (node (lf 14563844233) (lf 1103486371706159116) (lf 14563844233) (lf 14563844233)) (node (lf 532543) (lf 1044943974328483848) (lf 532543) (lf 532543)) (node (lf 131407143297191) (lf 1044953874362466378) (lf 131407143297191) (lf 131407143297191)) (lf 7822230227550390878248)) (node (node (lf 15101075617) (lf 1130494776672829472) (lf 15101075617) (lf 15101075617)) (node (lf 5973352457) (lf 7969714097152671875092) (lf 5973352457) (lf 5973352457)) (lf 1085498367650955440) (lf 837768494790950964)) (node (node (lf 128104447385737) (lf 1130514568956166192) (lf 128104447385737) (lf 128104447385737)) (node (lf 12396716473473078755344) (lf 7231979445490303877146) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3227927) (lf 1035930176930496570))))) (node (node (node (node (node (lf 155659) (lf 8265060184905422045248) (lf 155659) (lf 155659)) (node (lf 1044931881915957384) (lf 134705745100848) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131956429430988) (lf 7969876230037792391194) (lf 131956429430988) (lf 131956429430988)) (lf 3277083)) (node (node (lf 9961448981879765155846) (lf 8634112174264247173210) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 132504104607917) (lf 8781280757807751200776) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305051) (lf 7674701312056231444522) (lf 15101305051) (lf 15101305051)) (lf 105561169854471)) (node (node (lf 118757994446984) (lf 1130514566540247052) (lf 118757994446984) (lf 118757994446984)) (node (lf 12886466746) (lf 7969930263337716285448) (lf 12886466746) (lf 12886466746)) (node (lf 9076843046387410583718) (lf 1044957173836922968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 810740299956912168)) (node (node (lf 2886000675) (lf 1103489671583268896) (lf 2886000675) (lf 2886000675)) (node (lf 12175256454401242972170) (lf 7674701299961603538964) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 6577340466) (lf 8265006135112823734324))) (node (node (node (lf 2483101701) (lf 8855419045659984740416) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1103496271069052996) (lf 1417261) (lf 1417261)) (node (lf 48384216547348) (lf 1044943975939096608) (lf 48384216547348) (lf 48384216547348)) (lf 3195179)) (node (node (lf 5570256915) (lf 1103464381204840456) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 7231844327605877866504) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756520478) (lf 7305793463174249873470) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 7084306414808068325404)) (node (node (lf 119859250954395) (lf 1103496267847827476) (lf 119859250954395) (lf 119859250954395)) (node (lf 1597507) (lf 7231790286609372577804) (lf 1597507) (lf 1597507)) (lf 58830449360938) (lf 954855485751328808)) (node (node (lf 3557138469) (lf 1130512369127571492) (lf 3557138469) (lf 3557138469)) (node (lf 44535388921925) (lf 6125039690877872898070) (lf 44535388921925) (lf 44535388921925)) (lf 2007253) (lf 981883680853770292))) (node (node (node (lf 13221666949) (lf 8855419052257054507084) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1103496271471706186) (lf 130304007577741) (lf 130304007577741)) (node (lf 423386749323591750) (lf 7969876235535350530084) (lf 423386749323591750) (lf 423386749323591750)) (lf 3342663)) (node (node (lf 10537312403) (lf 1130511267736879112) (lf 10537312403) (lf 10537312403)) (node (lf 532521) (lf 7305676339897124077576) (lf 532521) (lf 532521)) (node (lf 1013431976446263456) (lf 1044949475510583358) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 7527136358968959959068)) (node (node (lf 88521223348365) (lf 1103489670912180246) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 7969732107153134878732) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 810742498980167724)) (node (node (lf 6912548903) (lf 1103496269055787046) (lf 6912548903) (lf 6912548903)) (node (lf 121510062301325) (lf 7969849206241004863510) (lf 121510062301325) (lf 121510062301325)) (lf 770110) (lf 864793388808405050))) (node (node (node (lf 42334217805837) (lf 1035944470581657684) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 138004280311896) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1044939578295173158) (lf 1794139) (lf 1794139)) (lf 92367030124551)) (node (node (lf 7822230220957683957892) (lf 1130484879725854732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 1044939576281907208) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808136231) (lf 1044953873959813188) (lf 61029808136231) (lf 61029808136231)) (lf 1008892086491807772)) (node (node (lf 6375858207) (lf 1103489671180615706) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1044942875085275148) (lf 15503777987) (lf 15503777987)) (lf 132507192107241) (lf 1053936877918928940)) (node (node (lf 26940786647049) (lf 1103500667370799146) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958091) (lf 1044957169407737878) (lf 1958091) (lf 1958091)) (lf 3244301) (lf 981886979388653626)))) (node (node (node (node (lf 548899) (lf 8043735284817523802176) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 1130511271360757822) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 1044953871141240858) (lf 5704933443) (lf 5704933443)) (lf 3244321)) (node (node (lf 5435957261) (lf 1053962167626055770) (lf 5435957261) (lf 5435957261)) (node (lf 131954281685164) (lf 6124994647185017716744) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101305045) (lf 8781505956480817807402) (lf 15101305045) (lf 15101305045)) (lf 116556286296075)) (node (node (lf 50031738724379) (lf 1130525561656688652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1044953869933281288) (lf 1581121) (lf 1581121)) (lf 16108036326) (lf 8633913988392851816488)) (node (node (lf 11476967587) (lf 1103500666699710496) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1044942875622146068) (lf 13758980291) (lf 13758980291)) (lf 2007251) (lf 864790092555223092))) (node (node (node (lf 4630618117) (lf 1035933475465379904) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 138004280148036) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 6494001601647080685604) (lf 121510599237829) (lf 121510599237829)) (lf 3178801)) (node (node (lf 14161191059) (lf 1130491476527284232) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751396) (lf 6125057697579801018376) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332689952801) (lf 1044942878440718398) (lf 53332689952801) (lf 53332689952801)) (lf 7822194192156302082076)) (node (node (lf 18143888236565) (lf 134705744871444) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570650179) (lf 7969660049559096819724) (lf 5570650179) (lf 5570650179)) (lf 9224444023324234498218) (lf 1053934678895673384)) (node (node (lf 99517145063587) (lf 1103500666968145956) (lf 99517145063587) (lf 99517145063587)) (node (lf 43985633099844) (lf 1044923084546768918) (lf 43985633099844) (lf 43985633099844)) (lf 2056427) (lf 8265123228703135580212))) (node (node (node (lf 319495) (lf 1053954471044661324) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 134705745313866) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348821) (lf 8191291207615796346916) (lf 53332287348821) (lf 53332287348821)) (lf 3342667)) (node (node (lf 117108525670547) (lf 1130514566271811592) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705077) (lf 1044928581165465608) (lf 8120705077) (lf 8120705077)) (node (lf 876643) (lf 8781623061066245931070) (lf 876643) (lf 876643)) (lf 864776898415689756)) (node (node (lf 990879889489084556) (lf 1103496267982045206) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704884293) (lf 7674593209172499939340) (lf 5704884293) (lf 5704884293)) (lf 13503521126143666995246) (lf 8633913990591875072044)) (node (node (lf 126455112851618) (lf 134705745018918) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854109071898132676) (lf 7453367393773962166294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3219847) (lf 8633941019886220738618))) (node (node (node (lf 95118293049477) (lf 1053962166686400598) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 1130534363252768862) (lf 62125695672361) (lf 62125695672361)) (node (lf 51683154083914) (lf 7969876236634862157862) (lf 51683154083914) (lf 51683154083914)) (lf 1080958476085461003)) (node (node (lf 10134659209) (lf 1130491476795719692) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078618) (lf 7674728314962298044424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805726957799) (lf 7969930297422576746566) (lf 135805726957799) (lf 135805726957799)) (lf 1080949680529866780)) (node (node (lf 10625756950164884652048) (lf 1130517866014703642) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294601) (lf 7969930265536739541004) (lf 4765294601) (lf 4765294601)) (lf 132507057856721) (lf 1035922480349102124)) (node (node (lf 92919941079177) (lf 138004279935018) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978771065159878) (lf 7969714100451206758426) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3211535) (lf 8486484160886587736122)))) (node (node (node (node (lf 1597573) (lf 954868682172563520) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1130522266477199422) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 7305658338692754096160) (lf 14295916739) (lf 14295916739)) (lf 3178789)) (node (node (lf 3288604689) (lf 1080987063925211232) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 7674521149379438624776) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 1044939578966261808) (lf 14832803997) (lf 14832803997)) (lf 119854821228555)) (node (node (lf 85232590957989897477251082) (lf 1130488178797658132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362477601) (lf 5534689831825006821388) (lf 4362477601) (lf 4362477601)) (lf 16108036264) (lf 8043645199630836695080)) (node (node (lf 15235080355) (lf 1103473179177041956) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1044953870738587668) (lf 129206375243971) (lf 129206375243971)) (lf 2023635) (lf 8855355988668131672116))) (node (node (node (lf 9463472261) (lf 954875276960628812) (lf 9463472261) (lf 9463472261)) (node (lf 24741830492172) (lf 1103496271203270726) (lf 24741830492172) (lf 24741830492172)) (node (lf 9002984002601856041108) (lf 1044926384021225508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211577)) (node (node (lf 12013756563) (lf 1130494775062216712) (lf 12013756563) (lf 12013756563)) (node (lf 516135) (lf 6494001586253917896712) (lf 516135) (lf 516135)) (node (lf 53332220182560) (lf 8191246185913173721150) (lf 53332220182560) (lf 53332220182560)) (lf 7822230220953321111580)) (node (node (lf 17594132414484) (lf 1130491477466808342) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161584323) (lf 7231799293808627335180) (lf 14161584323) (lf 14161584323)) (lf 16175177963) (lf 981877085797302312)) (node (node (lf 99517145063557) (lf 1130496976098770982) (lf 99517145063557) (lf 99517145063557)) (node (lf 43985633050636) (lf 1044925283570057238) (lf 43985633050636) (lf 43985633050636)) (lf 2056413) (lf 8486511179185817124916))) (node (node (node (lf 9740061023700435124228) (lf 1080980466318360660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1103503968455868496) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1044928583178731558) (lf 66526963769431) (lf 66526963769431)) (lf 3285391)) (node (node (lf 14295474325) (lf 1130522262853320712) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 7674638242969750470664) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 7969885260326791331908) (lf 15772442787) (lf 15772442787)) (lf 8265096193911231774748)) (node (node (lf 2214846487) (lf 134705744887830) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 7674638245168773726220) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040943847) (lf 7822338316140471222316)) (node (node (lf 1384489) (lf 1130500274902138922) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 7674737329858134196246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3318163) (lf 8043699252721969889338))) (node (node (node (lf 112160656171140) (lf 1080987063388209238) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695639569) (lf 5534653800828964536328) (lf 62125695639569) (lf 62125695639569)) (node (lf 423388398255423514) (lf 1044946175365038118) (lf 423388398255423514) (lf 423388398255423514)) (lf 1053941275965161483)) (node (node (lf 14563860617) (lf 1130494775330652172) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 7453376393276635529224) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1044957172628963398) (lf 128108608413863) (lf 128108608413863)) (lf 8633850937998068514856)) (node (node (lf 12953329821) (lf 1130534358689366042) (lf 12953329821) (lf 12953329821)) (node (lf 5973352517) (lf 1044957168736649228) (lf 5973352517) (lf 5973352517)) (lf 1085498367919587536) (lf 8043618184630142189620)) (node (node (lf 128104447402121) (lf 1103489672657010736) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 7453232287984164061210) (lf 62128917192781) (lf 62128917192781)) (lf 3326223) (lf 1008908579166224442)))) (node (node (node (node (lf 106663500726404) (lf 105561170034752) (lf 106663500726404) (lf 106663500726404)) (node (lf 128654404575394) (lf 1130534361105285182) (lf 128654404575394) (lf 128654404575394)) (node (lf 1744981) (lf 7231979448788838760480) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 1543675923) (lf 1103458883646619656) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 5903651732698609958920) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 1044942877501194288) (lf 53332690034775) (lf 53332690034775)) (lf 131949449314311)) (node (node (lf 120409073885339) (lf 1103489670777962516) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953567408) (lf 6124985642184786214924) (lf 12953567408) (lf 12953567408)) (lf 58830516477995) (lf 864783495485456424)) (node (node (lf 3020202019) (lf 1103486373316771876) (lf 3020202019) (lf 3020202019)) (node (lf 15772377291) (lf 7010456384819777716246) (lf 15772377291) (lf 15772377291)) (lf 1859795) (lf 8265096207105371308084))) (node (node (node (lf 10000375941) (lf 954875279242330188) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 1130525565549002822) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 7231979450987862016036) (lf 52232775720983) (lf 52232775720983)) (lf 3211591)) (node (node (lf 29139004465157) (lf 1130500272620437512) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228177943) (lf 7674593206973476683784) (lf 4228177943) (lf 4228177943)) (node (lf 123709622460577) (lf 8191264200311683235902) (lf 123709622460577) (lf 123709622460577)) (lf 7084387479601361141788)) (node (node (lf 88521223397525) (lf 1130496975025029142) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 1044917586317459468) (lf 15235342531) (lf 15235342531)) (lf 16175177901) (lf 1080956277599633448)) (node (node (lf 774711505958748292) (lf 1103489671985922086) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121509793849485) (lf 1044931880639922198) (lf 121509793849485) (lf 121509793849485)) (lf 137455329968348) (lf 1035926878395613236))) (node (node (node (lf 221195) (lf 8634085149367948017748) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1103512764549021776) (lf 4228243499) (lf 4228243499)) (node (lf 8120901717) (lf 7231979452087373643814) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 99516339626117) (lf 138004279656456) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293674) (lf 7305766411889671651336) (lf 34088820293674) (lf 34088820293674)) (node (lf 6577225764) (lf 7969930296323065118788) (lf 6577225764) (lf 6577225764)) (lf 1053928081825906716)) (node (node (lf 4228112411) (lf 1130494776270176282) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366468) (lf 7674701295563557027852) (lf 116561924366468) (lf 116561924366468)) (lf 7584202832) (lf 8265096202707324796972)) (node (node (lf 3288670247) (lf 1130512369530224682) (lf 3288670247) (lf 3288670247)) (node (lf 1827025) (lf 1044949472826228758) (lf 1827025) (lf 1827025)) (lf 3227913) (lf 954865381355978810))) (node (node (node (lf 253969) (lf 131949449314390) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 7305541231908302716936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9224371956933029675162) (lf 1044957170481479718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1008908577555300359)) (node (node (lf 14563942537) (lf 1130507969470382092) (lf 14563942537) (lf 14563942537)) (node (lf 516155) (lf 8781541966586139164680) (lf 516155) (lf 516155)) (node (lf 135805189808295) (lf 1044953874765119568) (lf 135805189808295) (lf 135805189808295)) (lf 810740297675210792)) (node (node (lf 123158188531868) (lf 1130496975696117792) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 1044925283435839508) (lf 1663051) (lf 1663051)) (lf 1085497268139327664) (lf 7527136372163099492404)) (node (node (lf 128104984289417) (lf 1103496269726875696) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101206733) (lf 7305766421785276301338) (lf 15101206733) (lf 15101206733)) (lf 3277079) (lf 8855491099955487916090))))) (node (node (node (node (node (lf 548875) (lf 8633995066380284166208) (lf 548875) (lf 548875)) (node (lf 1044931881915941000) (lf 1103512762401538096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 1044942876024799258) (lf 1728595) (lf 1728595)) (lf 3326235)) (node (node (lf 1140957193) (lf 8855473103149164445786) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607913) (lf 5682272789415183171592) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853205) (lf 7969849217236121141290) (lf 14832853205) (lf 14832853205)) (lf 105561169854475)) (node (node (lf 118757994430600) (lf 1103496267310956556) (lf 118757994430600) (lf 118757994430600)) (node (lf 12886466746) (lf 1044949471886704648) (lf 12886466746) (lf 12886466746)) (node (lf 9076870068535266164902) (lf 1071984269159415896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 7084387486198430908456)) (node (node (lf 3422904355) (lf 1130512368859136032) (lf 3422904355) (lf 3422904355)) (node (lf 12175328511995280900106) (lf 8191210134026410508308) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2023669) (lf 8486367063997741006900))) (node (node (node (lf 4630585349) (lf 981890279936835648) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1103500669115629636) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734747664404) (lf 1044949473497317408) (lf 46734747664404) (lf 46734747664404)) (lf 3244331)) (node (node (lf 10134659219) (lf 1130485978969063432) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 7305631303900850290696) (lf 3557072917) (lf 3557072917)) (node (lf 15101321435) (lf 7453367415764194721854) (lf 15101321435) (lf 15101321435)) (lf 756690507358601244)) (node (node (lf 981886983818403986) (lf 1130517865612050452) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 7305577262904345001996) (lf 4765294659) (lf 4765294659)) (lf 130307900137643) (lf 8265096200508301541416)) (node (node (lf 3557072901) (lf 1130514568150859812) (lf 3557072901) (lf 3557072901)) (node (lf 44535388921869) (lf 7010483406417541988374) (lf 44535388921869) (lf 44535388921869)) (lf 2007221) (lf 1008905279020646452))) (node (node (node (lf 13221798021) (lf 981896877006602316) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1130517869235929162) (lf 130303739076749) (lf 130303739076749)) (node (lf 423386749323591702) (lf 1044942876695887908) (lf 423386749323591702) (lf 423386749323591702)) (lf 3162443)) (node (node (lf 12147925139) (lf 1103490769484300296) (lf 12147925139) (lf 12147925139)) (node (lf 991297) (lf 7453250292487068925960) (lf 991297) (lf 991297)) (node (lf 1013430876934635680) (lf 8781587032269226901566) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 864776896133988380)) (node (node (lf 121506572181645) (lf 1103490770423824406) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704884293) (lf 8191093036038052151308) (lf 5704884293) (lf 5704884293)) (lf 7584211051) (lf 7084387488397454164012)) (node (node (lf 88859811084653856798556166) (lf 1130517866820010022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 8191210135125922136086) (lf 130306155323533) (lf 130306155323533)) (lf 7382745150) (lf 8043645209526441345082))) (node (node (node (lf 80999653353768227677749252) (lf 8855491114249139077204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1103512765085892696) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 7305793449980110340134) (lf 52232909905947) (lf 52232909905947)) (lf 92367030124555)) (node (node (lf 10256777031044682629126) (lf 1130485979237498892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 8781505937789120135176) (lf 105015911211163) (lf 105015911211163)) (node (lf 60480052543558) (lf 8781623064364780814404) (lf 60480052543558) (lf 60480052543558)) (lf 8634112140179386712092)) (node (node (lf 1318945) (lf 1130512368456482842) (lf 1318945) (lf 1318945)) (node (lf 15436669122) (lf 7674737324360576057356) (lf 15436669122) (lf 15436669122)) (lf 132507192107185) (lf 94566053756972)) (node (node (lf 2751766537) (lf 1130522265135022122) (lf 2751766537) (lf 2751766537)) (node (lf 1827015) (lf 1071984264730230806) (lf 1827015) (lf 1827015)) (lf 3293453) (lf 1008908577555529786)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096213702441074752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1130512370872401982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 1044957169676173338) (lf 5704933395) (lf 5704933395)) (lf 3277089)) (node (node (lf 2214731785) (lf 1080983765390327898) (lf 2214731785) (lf 2214731785)) (node (lf 131954281685160) (lf 7231799291609604079624) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101305037) (lf 8191291210914331230250) (lf 15101305037) (lf 15101305037)) (lf 123151745466379)) (node (node (lf 50031738740763) (lf 134705744805900) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592305) (lf 8781623031379431981064) (lf 4362592305) (lf 4362592305)) (lf 131957033582760) (lf 837761897721184296)) (node (node (lf 15235063971) (lf 1130525562998865952) (lf 15235063971) (lf 15235063971)) (node (lf 14698520779) (lf 8781532965983954173972) (lf 14698520779) (lf 14698520779)) (lf 2007219) (lf 7822338320538517733428))) (node (node (node (lf 2483200005) (lf 8855491103254022799424) (lf 2483200005) (lf 2483200005)) (node (lf 26391299309604) (lf 1103512763743715396) (lf 26391299309604) (lf 26391299309604)) (node (lf 119311307415701) (lf 7231871364596804927524) (lf 119311307415701) (lf 119311307415701)) (lf 3211569)) (node (node (lf 10403111059) (lf 1103472077786349576) (lf 10403111059) (lf 10403111059)) (node (lf 134152566751380) (lf 6493992579054663139336) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332622901328) (lf 8781532989073698357310) (lf 53332622901328) (lf 53332622901328)) (lf 8633850931400998748188)) (node (node (lf 18143888236557) (lf 138004279754772) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 8191020978444014092300) (lf 6644392003) (lf 6644392003)) (lf 9224444023324234301610) (lf 92367030501416)) (node (node (lf 99517413499043) (lf 1130525563267301412) (lf 99517413499043) (lf 99517413499043)) (node (lf 360330306353922060) (lf 7231862349700968775702) (lf 360330306353922060) (lf 360330306353922060)) (lf 2056411) (lf 8486484157588052852788))) (node (node (node (lf 581639) (lf 1080976068808933452) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1130534361910591562) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401685) (lf 1044949473765752868) (lf 5973401685) (lf 5973401685)) (lf 3342673)) (node (node (lf 117110136283283) (lf 1103496267042521096) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606761) (lf 8781415865796572561416) (lf 8120606761) (lf 8120606761)) (node (lf 15772475619) (lf 8781650082664010203198) (lf 15772475619) (lf 15772475619)) (lf 8633995046589074866204)) (node (node (lf 990878240020267148) (lf 1130517865746268182) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 1044926382410612748) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090855) (lf 7822284272944942678060)) (node (node (lf 126455112851618) (lf 138004279902246) (lf 126455112851618) (lf 126455112851618)) (node (lf 8117504253868195217548) (lf 7674728322658879438870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227907) (lf 8855301948771138011194))) (node (node (node (lf 112710479093893) (lf 1080983764853276758) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 134706148212846) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083866) (lf 7674737338654227218470) (lf 51683154083866) (lf 51683154083866)) (lf 94566053412875)) (node (node (lf 14563860629) (lf 1103472078054785036) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 7969876220142187741192) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407277777095) (lf 1044949476047454278) (lf 131407277777095) (lf 131407277777095)) (lf 7822194198753371848744)) (node (node (lf 10625756967207516225564) (lf 1103500666297057306) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5973352519) (lf 8191291194421656813580) (lf 5973352519) (lf 5973352519)) (lf 132507057856689) (lf 1053936878858616876)) (node (node (lf 128104447402149) (lf 1130534359763107882) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 1044925283838492698) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 8634058113476532584506)))) (node (node (node (node (lf 1335443) (lf 1008911876090413120) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 1130525565012131902) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 7674593220167616217120) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 5436088337) (lf 1053968764695822438) (lf 5436088337) (lf 5436088337)) (node (lf 483379) (lf 7969669054559328321544) (lf 483379) (lf 483379)) (node (lf 14832738461) (lf 7305793455477668479024) (lf 14832738461) (lf 14832738461)) (lf 123153356161035)) (node (node (lf 85232590957989897410068490) (lf 1130491477332590612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738289045536) (lf 5682263784414951669772) (lf 35738289045536) (lf 35738289045536)) (lf 1925227) (lf 8265006128515753967656)) (node (node (lf 12013887651) (lf 1130494776941264932) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 1044957169273520148) (lf 129207314784459) (lf 129207314784459)) (lf 2023603) (lf 918833288083767348))) (node (node (node (lf 10000343173) (lf 8265096220299510841420) (lf 10000343173) (lf 10000343173)) (node (lf 26391299260428) (lf 1130517868967493702) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002017000365523092) (lf 7969759141945038684196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227961)) (node (node (lf 14161240211) (lf 1103475376321282056) (lf 14161240211) (lf 14161240211)) (node (lf 516119) (lf 7231871349203642138632) (lf 516119) (lf 516119)) (node (lf 123710025179345) (lf 1044943977952362558) (lf 123710025179345) (lf 123710025179345)) (lf 8043591149838238384156)) (node (node (lf 17594132414476) (lf 1103472078725873686) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235326147) (lf 7305586270103599759372) (lf 15235326147) (lf 15235326147)) (lf 15906726093) (lf 1008898683561574440)) (node (node (lf 99517413499013) (lf 1103478676869480486) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 7453232285785140805654) (lf 130306155323595) (lf 130306155323595)) (lf 2007277) (lf 8634085131775761973300))) (node (node (node (lf 11342520453) (lf 116556286312532) (lf 11342520453) (lf 11342520453)) (node (lf 4228259887) (lf 1130525566220091472) (lf 4228259887) (lf 4228259887)) (node (lf 8120901719) (lf 7231916401692590342182) (lf 8120901719) (lf 8120901719)) (lf 3309935)) (node (node (lf 12147925125) (lf 1103503963624030216) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115739) (lf 7969786148149640167432) (lf 34638576115739) (lf 34638576115739)) (node (lf 6644342821) (lf 1044943978355015748) (lf 6644342821) (lf 6644342821)) (lf 8634031075386093895708)) (node (node (lf 4228128799) (lf 1130534358420930582) (lf 4228128799) (lf 4228128799)) (node (lf 112163408068740) (lf 7969786150348663422988) (lf 112163408068740) (lf 112163408068740)) (lf 131957436268774) (lf 8633995055385167888428)) (node (node (lf 26940786663461) (lf 1130507971483648042) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 1044943975268007958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3350935) (lf 8486421110491804434490))) (node (node (node (lf 112161729912964) (lf 123153356161110) (lf 112161729912964) (lf 112161729912964)) (node (lf 91880723694654925561987088) (lf 5903588682303826657288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610379350171) (lf 7969930279830390702118) (lf 122610379350171) (lf 122610379350171)) (lf 1080962874132037643)) (node (node (lf 10805747849) (lf 1130496974353940492) (lf 10805747849) (lf 10805747849)) (node (lf 4362592315) (lf 7674737322161552801800) (lf 4362592315) (lf 4362592315)) (node (lf 127008828350631) (lf 1071984267951456326) (lf 127008828350631) (lf 127008828350631)) (lf 774711502937882664)) (node (node (lf 15100813469) (lf 1103472079396962336) (lf 15100813469) (lf 15100813469)) (node (lf 5436383241) (lf 1044917586854330388) (lf 5436383241) (lf 5436383241)) (lf 1085498367919587504) (lf 8264979113515059462196)) (node (node (lf 97318121808009) (lf 1103490772168654896) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 7674593216869081333786) (lf 7584096337) (lf 7584096337)) (lf 3195157) (lf 8634112156672061128762)))) (node (node (node (node (lf 1089541) (lf 8265123235300205346880) (lf 1089541) (lf 1089541)) (node (lf 128655344107691) (lf 1103490773510832196) (lf 128655344107691) (lf 128655344107691)) (node (lf 46734814781461) (lf 7305766425083811184672) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 1812111379) (lf 1130480481410842632) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 6125012661583527231496) (lf 12550824099) (lf 12550824099)) (node (lf 6510338139) (lf 7674737344151785357360) (lf 6510338139) (lf 6510338139)) (lf 131949449314315)) (node (node (lf 120409073868947) (lf 1103490770289606676) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953567392) (lf 6272559594774731063308) (lf 12953567392) (lf 12953567392)) (lf 60480320979018) (lf 7822338313941447966760)) (node (node (lf 3557072931) (lf 1130507971080994852) (lf 3557072931) (lf 3557072931)) (node (lf 129207314768067) (lf 7305604289999667413014) (lf 129207314768067) (lf 129207314768067)) (lf 1859763) (lf 8634031088580233429044))) (node (node (node (lf 11074117765) (lf 981896874993303628) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 134705745281094) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 7305766427282834440228) (lf 48934106488855) (lf 48934106488855)) (lf 3227975)) (node (node (lf 46732801187861) (lf 1103486371437723656) (lf 46732801187861) (lf 46732801187861)) (node (lf 532533) (lf 7969741112153366380552) (lf 532533) (lf 532533)) (node (lf 1013431976714764496) (lf 1044946176975650878) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 7527109337371195686940)) (node (node (lf 88521223397517) (lf 1103478675795738646) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 6272586616372495335436) (lf 14161633475) (lf 14161633475)) (lf 15906480301) (lf 7527082324569524437036)) (node (node (lf 810740302977712260) (lf 1103490771497566246) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301381) (lf 7305766419586253045782) (lf 121510062301381) (lf 121510062301381)) (lf 7449862207) (lf 1053941276905127988))) (node (node (node (lf 352267) (lf 8855446078252865290324) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1130534362313244752) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 7453340380972290916390) (lf 8120967257) (lf 8120967257)) (lf 3219847)) (node (node (lf 117108525670533) (lf 1103512759717183496) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293658) (lf 7453340364479616499720) (lf 34088820293658) (lf 34088820293658)) (node (lf 557092) (lf 8191291225207982391364) (lf 557092) (lf 557092)) (lf 85769960734748)) (node (node (lf 6375596059) (lf 1130496975293464602) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8191210129628363997196) (lf 1630279) (lf 1630279)) (lf 7584202800) (lf 8634031084182186917932)) (node (node (lf 26940786663433) (lf 1130514568553513002) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958097) (lf 8781587010278994346006) (lf 1958097) (lf 1958097)) (lf 3260681) (lf 8043735281518988918842))) (node (node (node (lf 385041) (lf 8634085152666482901082) (lf 385041) (lf 385041)) (node (lf 91882494649641645491159056) (lf 7453115184498247565320) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9224371956933029609626) (lf 1071984265803972646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1053944574500093959)) (node (node (lf 87970997764232) (lf 1103489670241091596) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228341807) (lf 7674755336560062316552) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 1044957173300052048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 8264952085320225423400)) (node (node (lf 1335331) (lf 1103478676466827296) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1044926382947483668) (lf 50032947060803) (lf 50032947060803)) (lf 811091) (lf 7822284277342989189172)) (node (node (lf 792726454291169416) (lf 1130517867491098672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948557) (lf 7674701303260138422298) (lf 16174948557) (lf 16174948557)) (lf 3162395) (lf 1053944575440011322))))))
set_option maxRecDepth 524288 in
private def p30309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c2ba46298b5a16c46d045e98c9e18ec2f445e78c52194c2f34ded848237b270dc1750295384e0bd84c68baf175c327470182ce0c7a2fbc5f705fa1c02396c96d06e2259a38cc011006a054409345f78e020bec70c82f50e321cb449985f701d60c7a396c9170bef16c42d685890b3617dc15787788bef0b042fb4719856e1c062c485af0b3616c46bb89630e0204a405482ae8e0317dc2d682c905821efa2fbc5890b5e166c2d685b10bee1cb438c8e13025202a415f82af0e01384e2d685f70b621c34396871905f20c144b1472d8b62389470d872d0b5e16c47094e258b5a16c42fb82fd0e1917ce2f980848ea3258c0e189428e5b16b42d885f70e1a1cb417a82f90ea11cb62fb85af0b5a1ccc39685c48ea30c7c38c472d89461cb22fbc5f70e9a35dc71381c31c4a250c3a8898302aa012c4f985af0b6204a400b8e2913ae094c02f8dae9c5316b42d882228ea3389471485af0b5a16c40948d9b002e02a411185890b3616cc2d6824d0ea20abc15f87429c5327cc2d785ad0b620c341908129024a366c00b80a9025623f448d805b011600a403385e30cbe18bc13b82530446275a712c2fb1c49389e6bb896305f635dc4b1874d1c4b0c7470cc5ad0b623862711c55b0ff9386617e87cc8e9b17dc6bb8e1912c60bf43a64e1983861d3417e8943057226ec70ac1f314351d362c4859b0b5a16c43a682810f9a35f470a81c305f6250c15c82bf13761de40f582ac9c2b0bec4b145f79aee17dc70a89630b5a16c42c4859b05f61f3470c895b055a06943bc4e158b5a16c470a87cd058e1ffa70ac5b10b5e3852710c1790641387e20185789c3b12842e245f785fa38740e18d771286388470f85f69c4335dc707c1c31c170ae44a145f7838635dc4a1804b044a16b42d889bb1c42267c0f6818b03d6230411089f31c1a275c048822900aa23f42ed8e0b0cbe246c2fb809d1c1e0afc16188309c43357c2cd858903360ab46bb85ad0152246c1538789058e1efa70fcd77044a16b42d882b9063e0c744dd81eb1b36087c4cf88fd0456275a70ec2fd0b62386e18589629c330bd418e81eb1c2f0ad44ae4e15863e384e0ba812485bf0a5c16f4e11844e256a707c5af0b62382c48d80c102560492705c5af0b62382a706c5af0b62008401188fd1236382e0548141024d38260ba81509c0f0a5c17e82de9c0b257c28d896a9c07102c2c24d2d9a5a22a26fec1dd1395245e0548d5e922b245c48a88e5025a23a248ac133025e245248bc91712b204c447646338b5a155c2ac86329bef37f46fb88f69c03277c1f089dc9bff196c30e4dfd845a08a44cc4dfb8c1a177632d85dc9b3301340ef8d989bf3151c13f4df7844e23c26fac65f0bc509ee6b5827a9be70f642bc4df187b228da6f7ca3707ce295a6f6c03f00e537ae6c48dce9bd3017c02681851b82084430d8de78cbe18926f2c0f11199378e0268d751b8137860bc83229bbf01346e04ddd87b6291a6edc34909bd37662f5865d0bc1375e1e18dd5808201da6e9c0f106453746045822d04f5373e01a80729b9b16c42d685470fed36262da80f11b11372e2da8035006e053a4f3c9e306de03d44f345d7810a175c2fa4dc98bde02126e3c65b0c7d3716026804f1381370e11f81c09b8306140e34dbf8656110c1b14dbd802e088a6ddcd9b130136e601080871ae136de1f08a3c9a6300e469846338c6602126dac03900b136ce2f18db18cbe18ba6d7c095062a35b26d6c315131d36ae2fd865b0bdd18ce2f9827d0bab17543194da980ba017c4af4da7828a359a6d2c04b004a023c6b8c055010a35c42ec46058caa18126d1c175064536860c882229b3f0a0402c4d8383aa072a30ccd830c31367607689309b3704fc6c24d99804601526cbc1ed00b1365632e86189b27197c300464b8b6616c42d6824d04a2174e0c682228b9b0f9c52140038226180430285cd0ba617b4325808500060e126c8c5b1060f0c641834d8f80be094c18a809502d636360428d8b9ae218226c4c0ed0295361e01a80589b0b16c42d781249b0719742ec4d8183e629c26bfc5b10b5a087a6bec5b1060918862ea86209af7133428f4d79812e05aa6bbc5b1061535d631080850baa17ca0e1c5b10b5e35ca0ddc1bb0026070a6b9c0af025135c632e85ea9adf02646b6c2771ad718b42e4c5c90bd602126b4c12b025a04bc49889111acf00f40394d6594860f8452746f38b5e1bcc25186f09ac7062c0e54d61807601626afc5b11abb16bc0944d5b889616aa6acc17b064506560c981950b45355e2d285bc9aab117c2d54d5386c211126a8c0d50295353e2d2829901b60aba679c45306c233ca6a6c179098d352e2d882ed05de0a7c10e4d49889e351e20484229a8b2d8c1168c9a9a870bc46a0c18d043934fe2d382ac85e316c41784d3d86de2bea2fec6550bf934ee14c82ac9a73123c1e94d37893e12ca69ac53f0b7934ce0fb80589a6307ec02c4d2f818e06bc00e4d2d919a11a446c4d2b892e16f2694c38108d9349e0c8821a9a4b123c2de4d23870211ca690c5a10b1a03741574d1f89f6345242ac85510be114443a485588aa116c42a4d1d882a105c00e4d1b84de158a68cc2971a2f0bdc16e4d158322074a689c49d1a2310442364d0f88ae117c40b4d0d858e0b2438984550e2d342e40e8453105534261f983f71091) (ReplayFast.packedGroup 6 0x1804312864914420e140008e7f12072774720821f120608940354a2184c201741d183a5074e28844818e4100822774732807691eb26d472088f49b9b23f472089d6831303a40ae805d0b5a16c400b809b014e088c08b811305b206226d5c0851b56039a3fec3dd14251fe62d881530616260a085c3dd1b22284a03fc5b1021601fc1f387f90616283a3fcc5b1021601fc1ee83711d811f663ec85490ff91f662d88dcd0ff11f5e2da85b300c60e9c1e985ad0b621f642a587d6821701fc08580931d8e3b3e1ee83e7146d3b1e03f83e31d8d3a665238a5f0a363a62766c3dd1d97242472089e29d9327bc72089109d8f042c0498087012201fc1ee83eb0b9a291c4ff89091c82278c16c851b1d32024404989ff0b5a16c4029870d1d6b07cc52d41878c4a061a74cc35f0b3216442d685b11d32271a085c10b07c601fa4cbc3130f99042e085825d02ba01fc02e8049010a17b432f8625132e3b1c0c38eb49d8f265c754807e9d7b15ac52d4ea987ce0fac52149978216097402e815d009202142f6865f0c4a265c0c3807f07ba3aa20c3c2d904ba01740c34ead807e01ea4cbc07f06e217361ee83eb14bd042e03f83e300fe042c3148ec306ff18a4756410b8b9a09940ae807f1d8a042c1bf89971d6b0f9c519499780fe057402e89a508d6265a4d2c3e71381265e1328049010a16b42d8821f044608940bf818d07ce17bc32d861d0bd6197430a8265009227e44d281df004a06a40e382931d790dfe132815d00ba0124042837f137223c62f5865d0bb201242d685b1044606344cb802503ca01521bfc0490b5a16c4272837107ba088c4ff817f1d69042e02e8049010a01fc2d685b11c6e390410f8223044a05fc08583e7146617b432f85cb0bd619742f0805d00922694481802506fd042e02e8049010a17b432f85cb0bd619742f088f1004a076c4e188f50656042a0edc04909ca076c6ba48f18bda197c2e585eb0cba178402e8049134e23c419580210217042c0334ec59d5a3b0e1f389dc9d5b0dc41ee89e28b9b01fc1f585cd06e20f7452f4eab8bd619742ec89ef0c52274c7308e5c9cf3095c13089b88c4f01242d685b1138227744fc822303be05fc0e3407f9cf201fc15dc3e1147a0dc41ec8a5680ff3aac73c8a6d00ba292c15d808f0122021c049898f1406243452b8d91142e39044f4851b05b201fc53585ad0b6207cc2b9870d0516079c12089ae80ff16b42d880911406021c4868e4113d2024c52b807f14da272c0c282130c4e196c30e8ead0a921ff4758c57314d53ab603f804900a63702751c9cb14da16642c885ad0b6228f474cc50909c713943fb42bb9cf2292c2d88eb11d5639e4536805d0092057413280850bda197c31282bb0c523a644f442bb9d5639e4536805d02ba012413280850bda197c31289cb057627a428d82d9030a084a15dce7913963aac536805d02ba0124132808508d63a8c50181df0576156c2718a568a3314642c244e39406077c02485ad0b62088c0bf83db1aea139451e42bb84ca16b42d8827b044a08840bf8d7509c60aea751c5ed0cbe172c2f5865d0bc239e402e80490b5a16c4720821f04462434112817f00420dfe75f806706fe042e085800e9cf33aac7568ea31aee3a441b88e789d830c2c5094ea38b7e0f8452183711d4528766bb8a1c9ce339c45214ebf804201aa756ceab08d216c47428eac9d7b138c2c24ebb856a270a755c3df1d56295c1f4837114793ae6048808711f13ade1b88a129d6b077c6ba4905920a0934759c2291ced3ac61858a169d5f0f7c52b4ead86162842755c4691d560f941f48a329d570f7c23483e51d530dc45234ea78ae6286a74ec6291d393a96536844312ad3a8e1ec8a5e9d433a6c5274e79942e284c2348e789cb316fc72c4e9f932628746b482d9044a045c004820e9d3b3a0c4eb45f58bea021274dc5bf14953a6616c81878a3611ac0c382129d2f254c234894a9d2b290c2df8a3c9d27196c2e74e8f9cae3a3a729ce5312793a465078a1707c211a45084e8f93ae097c50e4e8d8886039a741ce8313dd06264be812d1231061e0c481870b093a2e2fb8e0512e93a26482891108d23a1e28d838a9d0b16fc5274e838b7e27a272bc25d1cad3a061b88a5a9cff097416c800b001a045c1c182129cfb16fc5014e7b85b6161273cc3d9142139de18982d90e8d39d672d825713ad39ce739826304ca26ea739c9d304c22872738c36d146136de6db8a4a888311042c24e6f8b7e275a736c371141d39a616d8e6885770aec2c24e6b8a361fba6bacd75038d39a6196832f0b09399e0f081c69ccb061416c8225041d398e2d785b105fa1f1a3e2c4a30f89398602481db004a015272fc5dd0c6139764f78e37136538062da805f00c225f44ef8e0107b2110c26189e3095a1a3a72dc25d04a627ca72cc51b1495395e13289ee9cab0adc5084e53856e275a728c5bf13dd393e2b9828a9b1702146c581709c9b08941444e4b85f61f32724c56b0aad391e72389749c6f063471b4e4785b227ba722c1bf1c87063412646458c761912720c5ad0b6208ec10f4e3f9bb2021271ec65f1c7717b40424e3993aa0b644f94e378b5a16c411c82209c6b37ec0b54e338bba1792718c2d9041d38be208849d08dd38b602f820e9c4f154c2cc85910b66389a715cd5f01520542713c4ff1c4b)) (q (ReplayFast.packedGroup 6 0x26ec50e81df09ca3702478c5910b32142403f805d0b5e16b42d887ef022e04543f68009013e04ac2a5820f126239c41128229008a01cc48848878b22222c2cc835f0a1239cc1978a210c4e01fc02e80490b5e16b42d888871376275c50e81df09ca22146ba817f0a8e0884112827a910f0cbc4458a2100ba012473980850c4e221c47889b4910f01fc000832f1116221c510805d009239cc04285ed0cbe192431385ad0b620f746c887f98ff2087a6c8c9ef1cde0aea443c5910b320d7c28485af0b6616b44e3857914be13947558886944305743fe832c9117222c1ef8001065e01fc2d785b114260b6418e82fb0f8d222e1ef8627065e16b42d889c713c6284c130821f02ba1fe61128eae8c4f35dc0008627065e1fc64ff83dd1441189e000832f07be27fa197cd770c4e0fbc00085b3065e15e41b8807f111618a474787f902ba1fc23fcc5af0b5a287450789d70ab60f843fc47f180ba012404285ed0cbe192431286010c520fbc00085b3065e15e41b8807f021216bc2d887f107ce391a3f8c5af0b62290c4ee855b05b21fc2445c62707de00042d9832f0af20dc403f8d9107ce0cb42d685af00fe0dc419783ef000216cc2bc86271b220f84739805d009216c473e8a1d137628442ad81df111609ec28d82251d87087c4eb4e7d80fe0dc419783ef000216cc2bc8d9107ce16b42d88e7d043e08947578ec69d7b16fc4e54eaf80ba01240ef8e7f85f635b273ec05d009202142f6865f0c92189430083ef000216cc197857906e201fc08485af0b62391e73585bf1aca27bc7238e7f0fe20fcc1c24d918b32164452185091b21189e000832f06e227cc4fc8a0900020f9c73e432f8b620c2c1b8800100fe017402485af0b5a16c475786270c5239d41f583e507d20cb45198a0f13ba021416c85ed0fde197c28e832e8c4f0dc4757800100ba01242d683eb07d20cb44e08a0f04c2077c04285eb0bde197432d862d0c3a189c27085570ab20bec13f4627938201246e086269d5f00041f489f89d57151c4424d918ab6028a510c9f31cfa28223fcca110a36222a085c5470fe1028e2d785ad1116152c4434001944200040ae87f91b22042c19640018b620c2c0518a21000218a403f837f9d9e0dfc7438e9b1d4f16fc7354e9b94260f6c5074e8786fe297c1ed8a429ccf278c1ed89dc86ff0f7c1f48a36814716c41858a21000218a402e80490146208474780850bda197c3248a2110420004314807f00ba0dfc15d83dd07c617347348a4690430fac75740a394420004314807f00ba01244108e8f010a17b432f86490146275c052ca13143a0f647348a108147017402480850bda197c3008a2100fe16bc2d685b11cce0b643f781170b7e02940518a5f07b23a1428e8584904301742d785ad0b620f941ef8a47142620844f14e6b8b5e16b42d88a3d13d229b41f082d91cd6292a15dc07f00ba29b44f482bb1cd2292a510c5b106162882734c32b1d0d399643f84a110d928c62d785b10fd612843f24a2186e228840ae832d07ce283a510c371000218a45108e8f00fe017402485af0b5a16c404285ed0cbe192451889d7141e28741f08a110a36399473487ee946300043148a211d1e0174024808506e20fbc03f85af0b6616b42d88a310b7e39ec16c87ef0a36151c2a587f10fda15d427a8a3d07c628ca73dcec313d10dfe314837f13d1399e2df8eaa94430004314807f00ba01242d785ad0b620fac1f283e9065a0dc450789dd1466208616c825d0fde021428e85ed0cbe0cbe300832f022d0cb60ae815f142d08361f785b502ce12b4261820c85ff260c12e897c841b16bc2d685b10fd621fc10682ff13ad00066bb8001065a284c4dd807f0b5e16642c885ad07b60f7c5078509143a139444285471d4e221a196c32d000201fc2d785990b2216b42d883dd07ce0fac1f185cd1d9e271c523850909ca22143f6851b05f2151c7628821110e0a1410f432d80020cb47398a211d2a0f6c529ca570b7e297a510c5990b220d7c2848ec700fe16bc2d88a2109ca0bf43f64a2182ba017402480850bda197c300807f0b5e16b42d88a6d14be3aac1ec8e8505b21fbc481c1170a3a0cbe05280a30b090cb60ae800100fe017402483e507be0fa45238a57138e28dc13080850bda17bc32f865b0c0218fc0068dbf129e0dcc7688a52801b16b42708ebd0aad0006000800d07ce39b2000c00d07ce0fac739800106e22702000c05d02ba012404285ed0cbe192431285eb0cba17841f183e700fe16b42d883711d5228cc5108389070a146c0008902801b0dc403f805d0092003450b8a0f02be0f841f48a111ce6287404285eb0bda197432f85e10c021924732800100160cb419781171cce39ec4eb4e678b5a16c4720821f11fa08941d3806a9ccb3a1c1c289d7074e390447e400d86e201fc02e804902ba399473980850bda197c3248e9507c228c40068e671d0e3a6a733c5bf149627a41c28e41074e2432006c371009201fc732805d02ba39cc0428e951d8e17bc32d861d064a00341b384e11ccd3b460798188946317b432f86250c02057402e8d651d5639fc5184ec7939616fc4e94a318bda197c324860102ba01fc02e8d651d560e1416c83a3074a0e9c08a8a31122204ac760c04100e939960ae805d0b5a16c41f283e91466270413080850bd617b432e865f0bc2) (ReplayFast.packedGroup 6 0x3400085f7111618a431381c30e5a1fb472b85cd0c4e16bc2d881290136070c00085f7009223c403080850bde196c2fd87e511ea146c75280e691eb012474689e88fcb1f944ab48f18092277c4a58a4b00be110c6d548e993f6275428d8a088b9b0dc42e6488b814623a42d785b10252005c0e185ad0b62222a474c0011c2d1cb604780911b763ae20edc4f112e5028e0068001009216bc2d685b107be0fac1f480a300a6076c09480170152088c443872d13f228cc4908061004602142f5865d0bb2366402a8d8313811cb62d885af03b604a400b83df0e5a074c2788e80910f396c73a89d48e5b16c42d685af001a076c0948017044602a40e1800107d6014c1ef80a3009239e4478805f010a17ac32e85d906e2028c4e389271b3227fa0edc00107be0fa4396400d800217dc00681db143a221c28d8a1107c2283c1ec8eb6910f076c03f462780023a2a0edc0010bee189c0ed8629110e3a1c733851b126237745194887801a18a447485af0b6204a400b81d30b3216441af888691d300042fb896d12ea0f6470241db8002189c2e6800d0b5e16b42d881db11d2070c0948017044623d4498c3e11be123a64b683db12cd173600085f70b5e16b42d883dd0b9a0f8c4b68a470252146c00b822313c5076e006862703b60f6452941db8002014c0068e730b5e16b42d881db038604a400b888b844623d20edc0010bee16b42d8897512ba25ac70280611c6e3904111895b11d205fc04381da8c4f003400085af0b3216442d883710c4e014c49886291cae222c094801703a625c41f0888692e318a400083ef0bee0fb427a8e8314e2146c4a9c5bf1b6d24c600083710c4e014c0068e731261189e00085f71d520f9c1f186270a3628ca498c5af0b5a16c444581c30252005c11188f507c22704488c2bd129123d600085f711e223d428d890993860af44a548f592ae0af44e948f1936a0af449e488b812600042fb80490b5a16c44b3897507c238144b58e371c82087c030895b11d208940428025074e3764035488789fe22160f981ca8fdb05844ab894b0fcb146c49e432f800225d42df8970801b0f7c197800d07be00042d785b10fda0dc44b688210386253c22182fd0fc91fb600083eb00a60fa41ef80a30092189c4b3805f04ba070c04289490bd619742ec87ed057a27023f8c261136900361ef800d065f284c1f48e6c801b0f7c00680a38002023c0438093131624246cd896c801b00041f5805307d2028c12e805f07be01242d785b1010a17ac2f7865d0cb617642fd800d0fda0dc44b68821038604a4197894e8fdb000402485af0b62259c094801701522484399c0230707360c02a432f81363a32006c0a300be097400083eb00a6012404285ed0cbe172c1f483e507be0cbc1b8800d148d0cbe02f80010bee01242d785b112ce27045198129030a0e0c04d80a9001e008c49040a387be028c31489e307d20dc4313407f800216bc2d685b112c601fc4eb40a38e6600041f283eb07d20cbc31380a300a609840064733810e024c765400d80c2000402480850bde196c31f837112da208400681c31b7e253a313c0010b5e16b42d8896700fe2772197c0010b5e16b42d8895d00fe26d2051c0010b5e16b42d8896b13be01fe6de812880a705840b28953038625c2000cd770002024c048832f0fe2028c03f80010122021c049832f0c4e16bc2d687ed07b2221450e8a110a36014c70a8732910b01fc0008091010e024c197862707b2028c2d785ad0b620b643f783dd1cb201fc19787ed0b6216bc0298d810e111fb6051807f000202440438093065e189c3f68a1d07b2284428d83db0ff326ec50e85af0b3216442d68509141e139444247ed800201fc05182d901260cbc04880870c4e16c42d785ad0fde16642c883db0a121fb42a5863d856a274a051c0010122024c19787f10002021c049832f1d9a373474e8001010e23d40498ecd065e3b2403f80010122021c049832f0c4e16bc2cc85910b5a0f6c2848e9509ca22142a385bf1d62028a313c5af0b5a16c44ff8a1314be3b2c16c85bf0fde295c28d83e3148d0cbe1ef832e8c3b364c31e432f8002024c043809100fe16bc2d889ff14263b2c16c832f00a63ad4384405380a60002197ca13056a271a15dc3130f8d042e18e80a585f6398a005c3e10a1100066bb832f00fe1874314837f110e1fe41978a2100ba012431380010c3a18a473a80850bda197c324807f014a221c3fc832f144201740248627000218743148e75010a17b432f86490c4a180403f82d9022e04540058009013e04ac10782250452089c085805d07ba0f6415d8e890b7e01cc49880431365042e2d885af0b5a1fbc2d985790216297a443c7f9065e288402e80490c4e000430e86291cea02142f5865d0c5a01fc4f789d71cea16bc2d6831d061e07a46fc88228ff30cbc510805d0092189c000861d0c5239d404285ed0cbe189430087f9110e0f7c5094887865e01fc02e82d9022e0454004809f0256083c1128229044e0f7c49389091356010c03947f98c520f7c4f1461d8c3a1fe403f832f04120dfa3fcc61d065e3a6c30e888b0ff2274c4d28ebc8ff30cbc510888b1ce61fe430e888b00fe27bc7628ea68ff3189c2d685b10ff118761978a2100ba01244458e73010a17bc32d861d0bda197c31286010c4e0d7c44388f105b2))) (q (q (ReplayFast.packedGroup 6 0x26416c8185010a17b432f86010c4a083c1128229044e227c458803f0fae369c4518073013e04ac08847d785b20fac0514733942628442da85b30b5a23f41e9814d074e1b9e09786ce8bf7004c02c43ed8a36392a1bfc5b1121a263c52b812f074e1afa051c5b5098600042d785b11a5a236446888ad00ff12b43f54053857226ea006c00d12ba258c2fd88f0801b16c400685ad0446000402988c107da286a029c05d00a616c400685ad0446087c1128e411c6e057403f835f07ce0f6c1bf80a307da1b9c4a98a4e8dcf1b9c15e89ce87db004c1c1437f80020dfc46640a380fe0f9c078831f01450dfe00088b5009a0dfa03fc053001a17ec03f83dd07da2422396c4111a510fb672085ad0b62087c11282230b2216642848dc502fe082439683ed057a253c47382fd0fad1cb602e895714be3b2472e8a4301421cb203fc0531d4216c400685ad044638dc720821f044a014c02e815d0e6617ec009807f0fd91cce6e28001119a0dfc1ee87328bf716c400685ad0bf6088a399c00111c2189e2df88d880a716c400685ad0446014c4b1895d0bf623c2029c00d07d20fac2d985b51c820f7c1e985b10b5a088c10485af00a628445098dcd142e283c2fd83a708d2250c221883e80a7017402983df0b5a00342d8821f044a088c7208e371b8a189c2fd890907d6371402e8e4107be16c42d6822302fe004c10f82251c6e1b9c050873308d21fb66cf80a48e67295c51e89af121a1cb6195802b074e0234035800f1d261792373c5b30b6a0f4c2d785b11d2e253c47386e1874e0bf43ea462780020dfc46645fb802e03a21bfc001116a2344458889f04c200ac1d3808d021f38fc035400d8b3216442d685b1001a014c745815d065a28444dd89d7143a0f9c28d8509141e1fe4272810f0fed014e1bf896307d6014a1bfc3eb0659003600684e306fd144600088c106be16bc2d68e9100b200dc01a8dcb122a1b82271c2b507d90fe617d86bc87db0adc49d438383fa016216bc2d708d614621bfce0b137501fe2348e97057a272a006c00d00fe3a2a109ca17130616d42d785ad0986284c256887e80ff00341c1821301e201fc75d8a1080ff164400685991b520e0c109837f07ce14241ee849b00fe16b42d883ed1376283c50e84e50a361fe43fb810d1b121b9a1f6cdc50b5e16b42d882d907f20fb43f7851b1326025c04285ed0cbe18043128e9f02290fe674c8dee87db0b642c885990a1237142d685b107da146c0c387f70cbe17b4042809712f613944c343ed93a6264c0c28097010a17b432f86010c4a083c1128d690222027c6ce437f87da0d7c1ed85110b6a130c03f837f142e272c536898f14ae39ac02680971c7a061a1bfc5af0b5a11a41bf83f913062874256851b10fd0fe62d785b105b216fc3f584ad13250fb62cc85910a120fb41fc84e30a233a8450844e389c6285c53682d90a363a8a271c46909c61fe428d8a1c89c716fc53843f983fa0cbe2b98510842700042d785990b2216b42d888b51182233447082d90a361fbc69683e70a12138c464400d801a000410980f11151084e1f5800d00020cbc10980f111b10cbe0008de484270fa46e2800d070601fc6d482130cbe17b404280f108d20fac1ef80010b6a16bc2d888c111a20b641fc87eb01e612fa109c0f10c4a18042348001116a23040c282d91206084a006c3df00fe00344b6832f12b100361ef838300fe0fac00685ef0c4e17ec4c780971041189e5238097131117ee16c85b5098611a451845ef9426025c4c145e3800222b404b88d087070e0c4f78001117239bc4f48e7b07ba279a1c1c001117203c41ef89e300fe25f4197c097001901fe03f825d04b626ea03fc7f113ad00361f48dc507d636a4042800d063e01fc0c4ce1712c501fe1f5800100fe028c46081fd1435028e0528ebb08d20ad44e5407f87d2371404285ed0cbe189430083eb051e0a242b5822500fe0b6450d407f841e00240c28117138611a44e5400d8bda197c30089d713be257c4f48469031100066bb8001009216bc2d685b1001a028c4b18751038604a4396801701360cbc50883e1141e0f941ec83e300fe088c7478a1700be058c2f78084865f0004051875112c616bc2d88129002e00343968e0d0bee018419789bb0c52275c443851b143a0e0c0b185cd87d6285a1c1c04907050cbe030800101461d444b185af0b6204a4054891b1b0a04ac006872d1c1a27cc6cc85db0cbe178c197816302aa285c4c187fd1b3623f41d38068865f003405189f30002258c2d785b1025202a448d872d1b32176432e85eb04aa018402480848147003400080a30b9a18a444383e50c4e0df41978d6507c6254a197c5af009216c4399832f02521cb404d83d907c617bc042805f00b624f44f488f71b3638022f7c0490bde196c2fd8371129e3a3452b473383860cba313c3e300a5173605183e1000217344b389c1038624422e6c0a307ca0dc41ec83e314a50cbe1f1832e814700042fb80a3111618a431381c30fda028c44586290c4e16bc2d881290152005c006872d1cae01242e6892313be008c02f8383810a01242f5865d0bb20e0a2e6c0a3111618a431385af0b6204a40548019002e00343968e570b9a01240308085000217dc31480490bd619742ec88f50a361ccc48c48f5948629c427a836691e30af449945cd8146) (ReplayFast.packedGroup 6 0x358c156877885af00240068629000222e40788e52857707c40e887c51c4d084e006820d0109062600d835a830f07c46b141118b5e16c43e387f3059a1dd2042c00111ba01fe2d684f11c91002600686291b5200042d985ad001201fc4608a1113e6275c0428a1d0a36042c02c8037007200d46e5824b1bee2454357410b800223040fa8a1a810b0f7c4c1815313e60254314888707d2283c02780850be2195432889d70b6a16bc2d88a1307d6130c50b8469095a084c3f584a50a3a0b6c220407f80120c840068629000216cc2d685b100fe23344fd898913be1d2418982d9006a1f343a583eb149e151c2a587cf0f961f142bb407f80120c8400686290b6616c40c3807f03120b64085805903da092c08883ed132626cc1138e76841f062c0de4189864218a44ea89ef12fa0c4c0c4803500b207d44f6418992fa16d42d785ad0b62053416b88f680ff0f7c03f410b8b6a16bc2d985ad0b6200dc01a8dcb007624541ea86c10d860e0435f407f801a002419081870c52221c6d483eb05761fb43ea80350b6a130c31483e90216057402c81d503da02940c4807f08d202641138dad1ad9061e3148001117a083c1f5837e8013003400085990b220bfc00488c103e20cb40048a11001a18a44eb82ff143a146c00088c103e2260c6c3873280130bfc00680010b32164400488cd03e2061c196c3db065a15cc2f7418780120004466800d05fe178a004c00d0c5236a400482ff030e17ac1ed81f10c0215cc19646018b3216442f7c4ff0bdb17ec0e645eb801a18a46d4800905fe061c2f1c5b3065a15d40f881d10f8a144600981ca865b07c418f828e830f05743148e8f000216bc2d685b111c222e428d82d90fde19fc0c3865f0bda02141ee85e285ff0fac004420d83e204562fd81ca8147000446e4009801a18a46d480010b5e16b41968009118228444eb8983142e07c423480a3143a3a3c28d86930a22283c73486490cbe17b404280891b0e23f2051ca17000223044c1862907be0fa450985ef141e0834256804f010a17c432a8651094a110c21d894301ea2852004c00d0c52002452589df05b23a1452589890b6a16bc2d883df0986291c25687eb09461f9a004c00d0c52002418f80a3131e27a416c83110d79028e72882d90b7e1af4188899280130cb400686291b5216bc2d883df01460fa4085811503e20c7c144828f044a15ac0c48009012e25f44c782d908d21fcc3e382d10e1106262d785b11316295c4f1846905b20c443e34009810a17b432f86250c0229ac23489ed05b238c40048116822b097417f89e913c611a4106410b8b6a130c2d8804f13ba28f451b898705b212b433e407f8b5e16c44cc89af12f20b64234807e8147000445c82d9014500360c4810b022a00322e6c825058e223a08ac9bb000223040788e0a801b042c4dd800d13e609540268a1100ba260c0a980950b9a287404285eb0cba18b408a831503ba09fc2ad87fc822b260c0a9805d13e602544dd804d04aa02142f5865d0c5a28741908a11000223042d785ad142e11a450d8d31022a267c0c083151aea09fc2a288228b9b27cc4c1809502a60c844dd8255009a0c540ee85cd00ba16bc2d685b108d235b43e38823044a082c7614115800223040ea81d700b200e44cf410b821600342d9811507ba15e418e863d0fee0c3c3fc85b105fa1f3a3fcc5471c311fde15a89b887db16b42d882d907d911ae23585848fe300042d685b11172234416c851b1c451f5e1f38508822b042c08a8ea08c4f000431346bd8b5e16b42d887c70f9a11a428d8a6c85af04bc36486bd05ae1b2a1bfc0010b5a16c447088b9115a146c16c8996822316b42d888e91c72392a085c00d1cf2057402e85ad0b62044410f8223044a063408583df07d2270c4fd89a7148e37140eb87d6821700342d681110b62087c1128e7902ba01741f583e91b8a0dfc0858469104237f43ebc0991cfd1f562da85af0b622604501846907be130c4ff84ad103e0be43f54115801a0ad408a47c58a160162088c1111d751d2e2d785b10f8e1f14525474993be27ec2d985b1120904461ef81108dc317c4042437f8e92280a15dc5b50b6616c4126814d05760b641bf86e108d2263c759890c8dc316bc2d887c70e960c4c11488ec86ff16bc2d8898111f2280c09784690d810aee2d789d511ee25f44f4812f062611a4364420f800216bc2d888b9117a22b469682d905750446006811107d604563a489ca822300343eb811507d6013473c815d06fe1b8416c81850e92295c02e8a03013202142f6865f0c02189410782251b9e369c095892b013e0442370c74913d10dfe2da85af0b6616c412683d306fe0b643ea86e113fe295c11484690e951f56486874988d2042a370c5af0b620e9c3a487d5045211a4501437f8b5e16c447b89e913c611a43704115801a1f5c73c832106fe0fac026815d00ba1fb416c81850fe217b432f86010c4a083c1128dcf1bd604ac08a811101423a5a3f8c7f113fe262c04a80848fe3021404c809713011fb62da84c30b5e27544be89e913c60c4c23484ad103d0dfe00683210b6a16cc1e9814d07d616cc12685b50b5e16c426187ed05b20dfc23486c10faa1fac3e3874b00ca05a447647ed8b6a130c4ea88f712fa27a44f183a7062612b440247d79cf2057402e8001116a234445c88bd009a)) (q (ReplayFast.packedGroup 6 0x148a454c179063d229e244839708f5228e245811d08f911c624f8470913f0a1c191488b882611ea443c58d0b79209607082b09043035421947fd84de08ca3fcc0bf02711fde14283228fe3085c29647ef842e0baa3f6c2170fd70a6417547e7850a15e2170c29505c11f96030805f0f891f6607082b28fab0a0418e47cd87ea0ec23e3c169026d1f1626685248ef3102c239477585ce0c2a3a8c0610b9106e600881b88ca71224240416b82d6194c033474d8ea2056c3a647518ea22e740b18c008ea305840ae816517411d360af815d178d1d2e049808701222d523a4c4cf0a211d1e24881508e671ccc6508379192d1cce1b6837319351c6601a80748e1b02bc09043d58a7e0f52384c1f91c9d1bd6144828d0ad6080a32bc657051505b6033865302d91bce05a829902410e0e01d83828d870c4c0ab82da8d8306ec0de829b055d04960908125016e11ea35fc3e906850b5e26a82d68d7b124c6ab4693892a16f2341c33d0676168a33fc3c10b7919f671980688cbf14dc297465d8ae216f232dc31906111966121852f0b3e063c15781be8caf14ec2de465580460152329cdf50c15030601782a701810cde19b83588ca3008409782da8c9f019c06085e30bc9193614a82dc8c930eac0344647892610ca007c0e70bfa003a31fc56d0b790f160a383c500e918f619883548c77006c1ab4639814e03a231bc539049518ce19883568c530cc41ac4337866e0cd42d14247848e16f2313c3cb0b79189601082da8c2f102c307c3470845119e2338584800701840014111802a0442087c05b021d18060268d748bff05546d245fb81ae34ba2fccd0f1a1517de02d8ebe8be3096c6f445ef86f634f202ac04900a901ae02d806a8423017c108411380ba044a08bc05d022d019e02d8066870f01841c34363809e0d8a0e3c04d038d039e02580e6870b01841c2438980c20e22034c05b00d10e2e030838a8a67196c29945eb8cb618da2f1c65b0bf1178632e86468ba318ec32c45cf8c76193a2e5c6530cad166632a86388b23195430745318cbe14c22c4c65f0c2d003e2e8800e8a67173c00745318b96003a16dc08f00920b6a158c5a7056114b62d6852c85db16c417644338b4a10ca23ec5af08f914be2d6853088ff16bc23f44818b5e120223dc5af08f510e62d28438886b169421a44318b4a10c221bc5a5086d14ae2d6852e8a3b16b429945118b5a14aa157c5a7055d0ace2d382b285e716c417942ef8b620bba175c5b105d5120e2d7848289c70df404244a58b4e34ea000c00111a9110600088d087db0004466437f800223121adc00111510cb600088c0860301dc17fc49702950b6e71a805485af134c00e42bb8a6e16f2156c0911b31076e29f824a838736c4312410b8a7e0f32052c0a50215044600d81c08217317c15c8bc0814b0ad415b8bb6810b35dc004407f8c761932029c5e10cba17fa004c00903860dfc00481090bee02142d785b100c2042c6cd8d85025204ac09e801700fe1d444f988fd1236012c045802900a618a44eb851b0452287403383e90bca074c507865b07d6138431f8dbf142d014e004805300ff00240e18085063a042c6cd8d85027a04242fb80a5070201fc3148887056e16cc314824d00c216c44a0891311ce24f41878029011608a408887470602043a085c0610012042404282ad021607540ed8751130627cc02581551c1e26ec31481ed110e275c4cf82271b5d076e08581d500120214156831d00fe18a40f68887056e01840e189351282076c189811082170024156800902160162156c1c30002230415b88a68427016c045822d0056019a0edc1c3126a250449c8157012a0c4c6b68225044e35fc49e41118c5216b4027868312920fa43f240858012042408881db03aa1d340f8808483b7044400481090bee072c2fd8085822218a400088cd1172021428d88e0830f006400883588223002403f80538212014c3a8410b806e16d42d785b10e3101fe00481c309c5003601c8d328013003431480091d1601fc08580011152258c07882b71265042e4b083e912ce013c4b1862912be097400088a91b5225640ab80950626042c0ea81ed1c2235b2085c62912c625640ab895f04ba258404a83131ac625841f48967009e18a44af8da912b6089c0ed863280ff002400686291d1601fc4b94009801a00240858009001a04444f9862913ae28442d985ad030e287428d8213133e092c11381e30de9084e0008db51181061e4f9862913ae16cc0e5818b133e092c1f5822703c61bcc50b4111800223040c381f10b6618a415d40098012003431485b304260b5c16c82ff05b607b418e824b055a04441f580f107da0d6a156c5b113f611044d341118b36162415682d9065a04442d889af08830c3c1138746865b280c088c46902210bfe16b8009001a0b6c17f80f1065a0d6c1f6837f9caa252a1adc2b712ad0cb605281d109e20fac74b8e5508d229aa17fc21306390b6e16b82d90426003431480010b5e16c445e82db063a0bfc18787c685ff00041f58d2c85b7000445e88cd0b66238431383dd0af21fc2109c00d042618a416b82db03e2061c2d982bb8576361c12742bb83e20a2c28882ba85b70b6400085990b2216cc2d685b1119a2384313851b07ba0f9c16d81f30aea13fc3ec42db8002238428d85ad0b621c342c4859b0582) (ReplayFast.packedGroup 6 0x38d622c87a69c63011c1eb4e27817e1092711c2bf106138667028e171c3a0b3440c4e179c3a21ea70acdf7102538462258429084602fc20486dc9c1f1bb405f886a9c1b05ec2614e0b8a92170a702c8931c030b344144dfd8586224a6fcc169096937de16688689be30d2c4a04def817e10a26f5c169026937a622988529bcb0a1418e4ddf815203926eec16910651e2e3c582c70f8133ce2a58cf29bb31f143cf4dcd859a1baa6e0c31d02f936fe4e482b912a134f62d5878c84d7094c135416d811205b249ac09912692d0e1f78b42985f14e469e40c3813e030a5f4c02b17d12ebe0268c2e97432e845d74a118a8e284208bc15f022d1926046864888eb104423a4d81809e36fa529c48b1b8119d624386748cdb011c6c0466b892e294a334c2fb0b8917de04385f6878b00f41e243af8cd614d433483af00b6017c29c88e90cd9372e01f81c09b8b15fc2394dc1823a11fa6dec5bb1b7704746dbc47d0b420bc26d8c05d00be0b82335c669075e016c02f87e511d219aa34cc07700260872335c6990a7a19aa6d7c2f50b8919a61d7866900c2016c1d883f30cd136b623084be9b57165c175468982f6130233bc179142919d608e8d748ce7068c26d466991da19cc29c85370cd119ce47686730a7e1f9433546738fca1a221d7c3af0ce614dc33a43af9b5619dc030805b075d36ae29a86758fca19d26d4c349076536962658a129b3f13345094d9d802e00440df4d9b86f60dcc63c83db18e536660c581ce9b27167c2824d9185320bb26c4c1eb1ac52fb631c810696830d344a0444988a210242244971968225c45f64c5f891a10ca5a1c37118bd17be17882391a85039e0738b070bde2c32073cb4301cd360e432834d109511e605b84788d571aac1a686ac9b0307e411c8d7f831a06f26bac41308f935b6178830a8d53023c02a46a38a6e134c1ca85108d431a840d081a30d511a8635081a50d4535a6144853d051d29b62488a6c9acb008c04880549aaf062c0e94d3d842e092a69dc04100e534d614985848ba313942e84d33892e0542697c493086d34b620584229a17186c0e34ca18b4a118a631c4bb0b7905ae044816a968304cc0968b4098bf335c1bb8cee985f017c0c28530818700a409880c297eb178c30140538062014a553c53f00e52a965528aa906d22a9a5f9c36915292fa6116806a8baf175c1fd44e78a92139a5e0c549176f0bec2e14baf99ae0de46784ba186da0dcc6724b55946a0ddc50f4b4386e60dc467e4b3b84b6377a59ac5890c5d2b66116827a94e32bec1b58af094db14f42de464182aa05c2271c4e307d917f657f83a91501039e677837b19e100163208dc70bfa372400280e68a0f169c69545038a0e164c2814a6b82aa2fa252fc5830889295e1cb851094a714fc03883d6949f069426f4a4b891222d2523c1670961290e11c8288947b122c2de499786c231ca029c08d02be04c4234864900a6044a315c48b02a117c60c085d184c6071a089c09f0262044a23cc479025106560ca81ca822f11a408b427583220872138c0b301d109ae02784e500c2146c0c2826b0c02071c2f8862304e217442a6426b84d608443158de70ba238ec13a854c84d709b413589970a9928de2d38d34946702a40944a3184120df428e4a218b6216f250ec41506ad286e1a58a17899a136250ac4910985284e1a484d8942327e42bf851e883f15fc20f84dc941305340a58a03807a01da4ffc4cb09b127ee03283b493f3127c23649f38a7e01c412649ef88ba16aa4f6c297137127a65d782b9185d279e0d084de93c70d3426f49df87e615724eec4cb0b09275e4eb8b3b074a2cd24ebc3a707522f3a328c1530ca127565e382b918c5274e1fa84ae939f0fc425749cb834a0aa24e3c17b0201270e1438d58938305ec18f49bb85fa170a4dcc2fd12c126d61a684d89367066c26f49af892e0f4a4d5c2870af9269e22d85aa934b0d2c211499f821a381a4ccc0bb029d265e2e585f29327102c212498f870214924c5c02100a913ae27585a29313068448949878a86170a4c1c4cd09b5260624d85c492fb0034191497b893e11ba4bcc175063d25d60bb814c92e70d1426f497182622d0a4b6c191039925ae0c581eb0399259e1a4871e92c715fc222496184160b724afc1970332168a4aec18b03de07324adc32b09ca0d8a4accbf507522fca4abc0d70565254e11d8076929f08e44a5c18d043525264a48ad903c2316a4a4c1dd03d22b024a1c34b09bd250626684dc927b14dc296493b809636aa49cc183045638b20e1c25304ee070c71649358ab609fa499c0af01d124c6173821a92570bd410482ea924f151c2e04923892e01c40a8470185ea1c02490c5490b81246e0bd848d11e124661ee84c6922b102422684249227132c26d491181a60aba486c4951041242606d82ae920b12342de4903891a10c247ec0a9024123e62a385c291ef104c21848f58a6a16f2478c4c707ba13021d7c349075d23b602d805f11d3069411a43af87e60eba1aec04506ad0d4e1a9801506b9239e53285bc91c309bc46ec3f70ac50eee020835587760ccc1aa48d9893e12c246ac487082610ca23ac4a308e923462098436919b16bc2de48c98b5a16f2462c2990561230614c82ae917b04740a748b9850e15da45ac5a70b7922c610b82f0915b112c25f45238a8e)))) (q (q (q (ReplayFast.packedGroup 6 0xa1c2bc413b871e04ea6ecc403098536ee0d28df0915b042417a82f28d5b100c45646ab880612fa09dcdd91b7604ec3558e730d6a1ab472386d69ce704ec3558e730ebe20e40328e9986fa36a2739c6ab02761abc3d186b39c8e1d82357c2c310091aae6ec8dbb027639cc35986af027637646dd8e730d66391c3558a168d671acc35c4e97869a1f141d9822b168136ee2458dba9ce704ec50d8e73017e0df43b28e151d451d963ab834d084e10243b24e7386fa3922736ce4f0ed9396616089c30ded391e0d289828d331a6408e814d1a9605d41844dd982761a647368dd91cb239cc36b848b023a053443481751c8d3766736813b041237647398e969bb30df41048e6d1bb13a5e3af8e97107139b609d820906fa39b469e87c50d9f1ae4357c6af0d9e278e0d289e29cdb04ec1048e9b1cda39cc74c4ea38eae3a860d28e9f85260aa2736c37d1cda392274dc20906fa0b0c74d4e9d834a2d0274dc7c51c913a663b7884d1d2f069474ac065046939c600b821c9c931d0c3c98e15869a384603283b29b9b00fc03a49a78efe21666e687a28eff0b0c3bf413b82763a5470a885902763a5440289a71b9b0afc40a49a7859a20a66cf8802900b367c3c746c5934e0aa209dc85902761b1440288591a7a3a543c48807105212141a68e111d2120161be86cb059a21341a68dcd05063922365ce710f7d1b1642c8d3d0d963a541be88051d2e39bc3624e978d660b3474b4717859e1c5a402c8590d9620142428db702123a6405f813502ce3a6a74cc37d13de3a6274dc3d90985201674a88048d930b343644dab861236aa09dc13b1d2b0a1471c4e858a961e1a402c6cb10b20df409d8805112620a416687b6934f160c2134805900a3a544244805934e3a5440249a7859a3a543c8413b90b234f409d89a70f7e213437580bf069a3a14214413b8d96216469e837d134e04ec74bce950da104ee09d8e95101104ee0b48e99017e37ac09d810900c60bbc12682f51d2d3a663cb8e95869a0ecc74a89409d2f099c18b4e9583363a4e031824e9c9f152c6bd4e159c2a1e7a37cc2c90df13906103871904a138e61ec8e388d971b2c7278e73058621a2365ce4f041234f41be87c50d960b0c37546cb90b21b2c1428e4f06fa08243e28e93069a02fc1498e4105513a4e161884c9c830ecc0cd806304a137de17a831c9b9b0ecc03189b304a11b2e727820906fa1b2c72087c51bed1b2e727820910b234f41be87c50d961174375884d10f602fc1a688198812109a365c7c51b9a206471386ca9b9b1f146e680bf059a21341a684289c4f10247134e7d88121092727c37d10b208246ec8e4f1bdd1ace3598e6f869a285a727c7c50f521e4c7378e3f8812183a70cc4a1096138162d082ec9bdf1f143df4d3d8916047423e858d1441216624486dd1b760ef2364c2cb0e6d1ade1628704877b1b741c78e3d0d6e0ef4126824f05060c2417582ef053e39f40df46b78dba0e3c71e837d0d6e100c26184bf1442059c225858f05e20bac08482f507ca15e413386c9062e205e2d588148d93205c18b87790d92207e1a58dee902f0c5c69e480d899a16123cdc4510db51ade36e86b705e2163c51046b78dba0e3c71e837d021239f409182a105d60bd435b879b101a216473f8850901b20341668d9d10b520366ce880c8f3738fc3cd46b787ca0ffc00b83e10dba0df435b8e191c0a205c7278283037e093c03182cd0ff21b9240bc81f1cfe205a70cc37d0dba0f841ff83e50d6e005c70c8e931c9e0a0c0df824f00c61f1c16682cb0d4d3a4e7278283037e093c03187f90ef21b22727c24b19e7066c4c146b78d6e1eb473f87a68d6f393c00b8cf3050606fc12780631d261f1c6ce86b69d271e0c6cec49f0b8933ce125857b1b3a142c2318cf29d230f6425f4e8f8b4a2882746c19b05513a06251846c9cff128c2e248239046344c40c4e7d8022048a72cc20906fa3762436c015037d1b7636e838f10d925d6204858490db39cc72c89751cfe391c72c89751cfe0df44368e551c0205dc73e486d92ea39644368e7f9cfe3a046aa885c9d033a34038849706fa05d4740814c9d1b39fc4d3887e9d170a041284975911a21a4038849706fa39544ba840b06fa11b425188729d13167427f4e878852108c153841e9d0b113443d4e83858e1e1a72cc20906fa1f14038849706fa1ec43cf8e5912eb25d4740c1090ef139fe0bc8e7d87b2285273dc7a30eff0b1c3bf4e79858e1e1273bc345142d39d624f86689ce70824736c37d0f8937166e2852490db0b3441146dd871e0df41048e6d1ce61b7410487c48dbb123c10486dd10d216ac22582cd098205ec72046dd9cea21b42d584510db921b624780bf10da102c212844b07fa12fa436c5ab08a221b273ac88d081611b4251887a9ce71f143df879f1ce316ac737c4510f5139b63e28e6b10ba21a42d5845510a539ae73588930b5611444394e6b934e39a672a888c9ccf0bd4731c10905d9397620584269cb70a441764867881634d2431c86310cd39663db879f1caa1ec272bc2050472080a431c54910c5395620589f89ca70c241764cf388b216ac3d58cf30f79394602383589c9f1ec43db8e4b9a261ea2724c2cb059a1cea723c2cd102539063e288129c7f1e7468987989c7b0a1471dc3ff1c730f942bc4bed97da041271bc34b1a91) (ReplayFast.packedGroup 6 0x157a762c4b11d870c442e24ebf9a86129275ec34708b234b275dc041029d3ae617a89789d6f0d1c6a44eb581763aba759c175113d3ac6205846e9d5f01dc0a74e998a8e15720c4c013031125ee205897a8df30b1c37c4e8f85821ca2407c45f101d3a0674087bb08b21e8a740c45f08ba1e7273dc2c31cdb0afc160871c9cd739b422c845f1cd539c66de82ea9cdb39c422e8e6c9ce3214422b88609cdb113c43b4e6b88a6215a734c49501aa37540a74e5988be114c3d54e4f8f6212743d44e4b81c20aba3d2c4a1093e1e9235bc6b70f1938f61c087929c7724cc07f4e159b7a0bb2700c7691c5e1d9a6dec29f05420072508c381142131361f88cf8971f03547044999858637ba411c50507d21402402c49f08e227e4084857f0a4a17141048804902f128c2e0479f85f623e23c9c4111d011d9615482350e87018c4cc46d781f20c7a35cc5491d5504ee09d87650dae02f435c87b706fa392c3d846d78d7202f436b837d1b791b5e1f283d90dae1f9c05e8e010d720f941ec80bd06fa1f9c16688228daf1ae436b83a1002a006c1ec80bd00ee07041618893111a1dbc42681a5149e127c40b8c4c8d7304ec243841308fa042433a80bd0b4a0df436b8a210a7a2e3c35c87930f3e1d0a5c7c487082611f42d28a210a7a042433a837d05862134375879f0edd1ebe29e8a2087630d245c7433f834a1aca05ec13b0eca02f43d7837d067e1ecc3dd8d130f550cfe09d833f076214f466fc5a5092a28821d8c0bd0dae0f941ec833f0fce0ec219fc0bd0dae04ec66f83a1067e0ccc48d4cdf817a1b5c3d783a10032048c00d834107ca0f841be8cdf1c8e39b26fcc2fb104d37be15f882a9273128c24f88768f6b0afc41347af817a1b5c1d08333067e0f64161813b1bde24e448d83a100360f941ec87e7068200641f0837d0246352c66f82f51c9e1ed46ce87ae9bdf02f436b83a106660cfc09d891b076313341d0801906fa0ec26d5c2d10df9337e5a3859719bd2d1e10e82f092731234706491b892a035421b48298b061aca1d8c3b1100f0824292480585ea0bba3b2c48d10091b5e09d86cb8b4a14ec2498a2086bb167c17540bd827616941be8413090e19d423e8109144214f429d835d017a1aec3cb879f0e8902f61ae813b017a391c2d28487144214f429d875906fa0d2472c876b07e20eb2359c2a90dae13721aec13b090e1694510853b06b9179e230891a817b04ec33a86cb0826121c23e8b471b561acc403876506fa121c209847d10520e8c08482d5017a391c3b540bd9af61f1412f87c71bd602ec05e8433086e112c1a28df9128202340d289390bce01aa359c13b0cea1b2c209848708fa2d1c6d586b30da21ac46d4c1a506922502359c6cb168e0df435988091b521d4a359c13b0826121c33a847d100a1b2c5a38dab06fa1acc3b588491b5301946d446b38826121c23e81090d6536ae084837d0e8a36ac41486bb0f1a1eec6f78169026a04dc05d822b086e0d144a04dab8d761e3408488050f2e1eec6aac0650f8d0d7620984871ab610c446a833306b92d1e09d84870826356c73b84309053100c6d6480587b236b23cfc065076604e436bc345017610da365c53d0276121c74746b39bd602ec21b8345054e2502357c0470d5b010c21b413b8d5a04ec434813b0d5a0ef6161879e82770ef435686af02761b2c16186b28d9714ec71e413b8d5e14ec1de86ad02761e8c36586d71aaa1e72365c53b050a1b2a357c3bd0d5a0f641f288050d5e1f9c359481787562d1a3f3c53d0fcd0ef673483d90d5a0ef4414848f097e112c40b43bd82760f643568e151cd636ac35683bd0d6536ae1f0837d07420f941a087c51af608242a588651c7636ac27f4e6b859a38521dec53b077939a63568e15027639a416188149cd30df4166885b10c2344c42b4e498506094271dc50b1306285c0d189669c2b1ab473d4dbd912621ec689888c9717102c20488708d5b04ec356853d0a760e8400d821d07b216ec5c584c302f600640bb83b099bf13fc284850b03952e3e1f88cde8d5b1ab450d8b8b07b227bc36e86ea9717286c09d837d1cd5269622c89a4907316c469546d787b219dc36b48079c8e1ac23b2ce470ea51b760bb8a14877b1b741de866b00e20ccc728824e8ebf152c2e046cb877a1b744f946ad943604ec3af86cb017e0df44f7876f111a38542058e69109a224c212848f0d591d7e09d812b077a0e8400c83d907ca1f9c1d88a1b002a0394091833306fa1d7c05f8e5305c61d941a68b8f171616fc5c04765857e201a3afc7b10f26102c1a684270ef204c41d946d7891e100c51084c31c76163c18c8d4b05d639c409146cf8b0e162c27f46ab891e1aaa1d8c12306120bba09dc6cf027614ec29e85bb06fa36f43b28e4910721b5c3af8065034a08d411b83b10412099c1f78db7021204dc0b384c310ba1f1c19188129c9339243b2813b0d9e391c29e87609c930b0c3b2c13b0a7a14ec6de86cf0e821e3c35a80650a763a643c746cf827614ec29e837d1b7a3abc367853b0a7a392405f8ea1017e1d92757ceaf1c8e39bc09d853d0a763abc16187589d5f04ec1be8eaf1d2e14ec4f787969d5f04ec266853d0a7626d439f4eab894217026dec5bb0d3236f2754c1c518693a9e1f784b490a7115c4294ea5850e0c72751c2b7088d3a6e1a584289ce7)) (q (ReplayFast.packedGroup 6 0x1be616186f8904314e42d687b0827f1a64410813e90a70d2c5274821877a1244225817910410ede1f18d38827f1a6422583bd09220edc29d84031dea131c25f858f1ca604fc1f183d2876f1a641db83bd08963a5a1dbcecb076e1a6422e877e8f6b1174429467588ae202a1dbc6991d963c041db867510fe1ed415f881d1066128c49343b797960ef424885b112ea3b6c2d0858f1aa20edc2de4bcb9e0213345e582931c9d2f2e3d587b31c5e0a447314975877a112c2488974951f2f3c547837117953afe16087349d2f124406a81771d2e3a76499814a9aa3047424048a38b620ef43d8c4910b7919d61de84a70ce91a6634c88a3077a12443d88d5112663a5e06a81009cb31db40d287bc9c0706940d186f69b53145427f497582ee131a451c3bd08c21a62433c33106cd21661c088408d3316ac34c47919b6e34fa34cc3bd0d3216842c782990f223bd442c88a310ce25d40bc8ed10582227c39a49758f2e185c3d948a38ec221a441e8da90f45219e25388a290b3163c77a82991db221644ba8e23099a219c3b48e9d108d1e4634c858f077a12442d887911a8925d63cb87bf0e8a3a5c3d9487f8f823c143a2479185320a444ba887f14361dbc43d81a508120d2c3c8487f877a124442b88691c06216c251887e9c07168470149758f461efc3d584cd12e9393e3da87650b0938be3d987bf0eca2032701c11d1dc135162a085bc92a71dc40d287c08f6f351462247b182ee0ef234cc7b712a61a643d88dfd90f638fc42647b1899a24443d886170ed23a743d947b1908e1e5c3b28d348d330ef43db869902f2124408e87b092a71edc34c8869107a254c084811d10b61d946914953877a05e424887b1968e0bc40a6801312a60c8a34ccdfd0d321ec430b8e6310811a6608e86989bfb215c6fe8e6310b537f640a811d1d7e0afc3d14829882211ba3dbc7b7105221ec731888c905320a47318a1b10ad21fe493886a90531edc50d885a90430ff426347b7877a0e3c2538a528f6321c471f88468f23108c4a088688ecb102c208885688d7151477d43bd88d60a641de87651bfa1eda3b2c765058621fa3b2c765077a11ac14c8ecd0f211d9641484cd077a11ac14c82910f3a3b3470187ac877b11ac2d083bd092a1d9422588208ecb16ac3b283bd092a396423582910b421dbc766888d093e171419f82b70afe111c43d4765877a396423582991d9a393c762878905321ec424a87a901aa05d40a581091c5d0ef672c846b05321d9476f845b07793b7e2d587649bef0a1c6fb4e5990fe0b0c43f846b053239642d54ecd9e0e11aa694c4cd067d21fe266846b0522168476f887f0ece1ee43b4487f88d60a4414c84cd0eca168476f887f092a0cfa43fc7ab0f661ee6208858488d711ac3dc8d2910e637c443f8e638946398a3dccecd05861ee2766c7b908d634a46f8888310ee10442668d349cc7104473f8e4b85ea398c2374d298f7220a616187648f7311ac41487b91c961eda3dcc8291be211ac76687918f5a1e9c20884a3124e1ee43658d290f213b367258829922211ac3ce89ef10513ae622b87a69c370d3c21b482988d620a43dd4e01808e0d5c6ddc01b037920a6725876488d711ac22f85ab08d51d6e22a845b0eb51ace2a58ed688d71acc2328765092a2444235849f1b760424700846f034a101c2bf882888d71efc3d584cd08d6344a70bc2bf0ea51ace3b289111be21da444687b3034a133424a86b29be3104c76f4db7835a06d400e4715858e1c52402c2c70e211d963b2876b1d961eec0d288931be236da3b2cecb1b6e1d943a2876f099a20142d08edf10ce1da2402c8051dee1da2402c11d05da0bd47664765900a36dc76587650522168470b8e1b1c8e3ae44464e1b834a0aa405d811d0916386a70bc7bf099a3b7c70187b28ecb36dc76587651dde385a77bc49f12f604246dd4eef9c8e1ecc77781091ded3bbe24f8dbb9b5e0bb23b2c11d05da0bd477787bf034a1d92402cf091b761dbc3b484cd100a11ac3b34dbb9e1236dc7658dbb05223c0477e840b101936ee6db8f091b76385e446897b02120bb417a8e169b7736dc7658f091e1604244bd8dbb0f653c2e7848f0a9dff3bfc4044f0b85da0bd470e8d9d10e13c2676d8f078b423b7a782c5471df536de3b08ecb1e0a1e8a3b2c48b023a0a4c3b285c50412126c6db4f059c8e21a26f7cdef0f751e0e16382c30f053c0e15f87be9e03388c3df4eff857e1e5a77ec7b50f653bee4c1855f044e3b5a77cc1b5056109ee04c855b04b209ea77bc7ab1c5e1eca770cee109013bd629d88389de701bc6994ee1891604741c98ee08d670a4c69a84070d653ae624f8eb89d47128470e844d08123a8a778c44d1a8d3bbe08e82ed05ea0bc410487c506fa3bba75cceb90b893bbe4c08a529cb7113471f446b9c3a38bc72d846a9ddb0e046894e5b85ea042472d4e9787023a5a775c3f50ac53ba622984ae9dcf127c4934ee5868a1372437c49f094221ba771c5471dad3b6676c811d1dbe168434cc69905e13b8676e8dbc9db3047476c85a11ca51a6624586989dbf122c08e88a307c6120276ec0d100de053a76dc11d1ca53b6608e838f0ca53b5e26685209dab07142744ed3889612c2768c34b1a59336e1a38cdd19b60e9c5b14ecf87e60eb2766ce1d0ecd3b2e14c89109d9309bc2b04ec784da) (ReplayFast.packedGroup 6 0x27f2363c45f0e4d0b367ce817702f6007c2d38f99059a1b1a392c5a70d6d0b3e2d285a70e4a215c16787989f3b112c2dc85a511e239aa350c1330d413e6e2b985148eff05e426046439456011c7c8401f803e112c2dc85a50b4e190c3bf8323001a07f44788f9d1361190e00f844b0176169432181069b87268c1b889a88eff1694321c17b1cd5007e00f86430efe370c07885a506a6112c05d85b91cd63e6426383c30e8d370e22580bb0b4a04047cd8e6a8c87190c6e18a2a8c87007c69886431b8626820e3c37906f62892018c26304aa281a00fc031089616e42d285a71b86007c1bd81c71f220f9c02383db097e26a47cec2a71d01071e1ed8a24803f075400f80311b86071c2d2805506f60dcc0438a35143e05fc48041c79b8600c40e38373143d071e2ed8df5003e00c40e385a506a60e8c22e837b06e628d41e18901010e01a40958f989b8710840e34031806222bc321c2a70b4e1dfc3d540319f3a236c28684e103aa16e42c585870b4a16dc0f781f9116622ec12a81c70842230c1a980470c520d644638509064a0ccc1b186430c4200c41ef83d2838f16943bf885682ff0f0c1a94031807e169c0e38b3b02fe370c45b401f8b4a007c01180290062230c44e83530c520f0c463836f119d3e8e1e18ec09f4302fc3cb4f9f83a607fa7ccc5a71f313e767ca89c30b4a169c3bf8c39057e1eaa3bfc45d0b4a169c3bf4f9b8b4e05dc7ccc7ab0b4a215c05f86de9f2f1b9405f88609f2b16947354f93807618a27c8c5a50c5121460ba81069017361c08347a78b4a169c36d87a7017e2142363c5a50b4e202c3c080bf0d8d35ae04c8d6a9f1f14e47c6c4cf0a593e2e10b821903793e261338f308d2716943494f87832a142266cc1cb032634fa055c0ab00390e8628b83810742336231dc0130c75294e1cb8a529f0b0fac1f187489f070124025804f15212cd60ad81531511089e04882530306009411381e504ee2cd40d44f818b7605327b1cf5f03ca3d8a799c5a50b5e3cca7bfc4850922048a7bec5bb04993dee01a80769ef3011421842dd85fa0a5c16e4f778a8e14825abc4cf16ad280e1dc8a029eeb125421b4f738a9e1d227b8c5b902951f2e17e87ca9edf14a410e4f6d8412042416c82ef0fc530ee61d81d903c6316a61dcc3b03ba30d25bdc49f0b812de65968b79025e2dea7b5c705034a1bda7afc0251ebd3da62d289049ecf257c10d412585ce04927b2c4f1039908a6114825304ed3d8e72f82769bf737ec02a4f6182ae2e727afc1e500a90d6e6c2835a9ebb00447ae4b3f80be017459f4d6b84b235ac49a4baf84b62eba7aec01906ad3d6e2708181038d3d660158068888301046eb80770882189a685c19103952ebe5d78d0a9eaf14f41254f55872e194a748c4a71d2211ea3bec2c705861df27a9c04703813d46762801d018e0aba7a7c0db05653cee1408f3b06393d3615a8e0a9e970bd42e14f49899e002c3a44f47841219327a2c30b06393d0e71c85510a213cae17a8f2a89cf152426584d909ce0da42ae4f41873e11ea79fcd1504013cc62668f3109b53cf618f8f3b85ea23e2525c5af14953ce60238f06843f20b415f87bc8333087c10d81990a2135d62438d749e6f133c3f84e05823a381279ac37d0a213cce24385bc9e633b5c0cd820904953cbe29e82850aed3cb603a82509e57099c18e4d5d8fe2085c1ae47f18a721fc249ac25912692d5e29a8b5687ab01c41ea4d51891635425f4c08b17d123de24388f68cb316c46ae43d184721962002c04b00090f3e1e885bb079d3ca60d88d3e9e4f036c7914f2581d20a741574f2388c2317a790c26f062d3c7e0d884a48d1311843444f1d82d212c278dc45d08be2172693c52d1a4e142278ccba116193c5e2ca859701713c5607e8150987330e440a4e79933239e2789c1771c7738ec0a44f1182f21d1a066cdbd092a3474066801c9e1f153c1114e8592723a144414f0d803a046470a4f0b8446093a671c3f1190312842574c39889e207233ac45d0ce91bfe22f86fe986f16c43d84b578a9e14b25a9cce319552d165a28c8116ae08ac61c4b45968a089c1168b52968b2d141148c368ee70b0c3b94ce399c616fc6734e2b87c2140a324c5bd1c560532016c02d0c913c260c682208373005c0dc485990e2216443d4f07866600723f0c45f08ba1f82780c28504a13b4676887448423146c1084d5d802e357264fc5a1055d3266201807695ab2b5464c836d193d28f62d78a3c819b39b40668119017203cc0a54efb8afa0f7c2bb4ef78e52116439b4eef8e6e0fc43914e9785f63a5a770c7f509421fa276fc3311d893b6e07480fe85971cbc165881c9db302cc2d14ed18ef6082c3df4ecd843614ba065c0cb00393b1614d829d003936ae3b584590ec11c1e17d82fd0e0d0b361668daa9d2f0bf43e84e85894221c23c4ce850f111b263ff854b0ff50b4636482d09cdb125468e801d019a10ca731c129029d26be03889ae9c9f034c1594e2f9d020afc407c80f102a1164415480f88ba203a5e7c17709891f7e07481028fbb0bf43e140ad8fba128c3ef40ab815602b42d14bcb829a03e40a747858e52113c39743d5892e0f5238bc48b08f51b26364871710550b463dd86ff05a21e124bac3f30ac523261f888c88d6f1be435b48c9868e116466e487f8a72232235bce6d0d6d))) (q (q (ReplayFast.packedGroup 6 0x1fe1298b1d03ae094c58e80b3022e2c7c02680af162e0174040827d164e0f9c1f083e9165e2ca4599815f08d2146c2fa807f065109f61c480b3022e2c7c1298b1d015e2c5c04083db07be0f745938b33165e13940af8de28167094c58e80af0166407c3018b2b07b60f741ec8b270906075c1c58a73011e09f458c438b962e407c59583d916520f74597846907b62ccc7f58b19012a2c841c58fdf0a050e2e7f58b19012a2c8458e901f16560f6c59384e50e6207dc0038b1a83af075c59081e11fc229ca08bc0af162e045c0af8153165e2c641f383dd1ff22c9a08bc11707c20f64593838996560dc41b7900114e5045e0578b1700ba02041298b1d009a1b8430285f500fe14cc04d801716520e2411182d5022e2cbc1f38fe7164d0e265948b3300ba020402685f500fe17cc2e58517065211a459783e707ba2c9c59584e5065615341f9838686530064008838b07120ca41d18357164914ce04d801707d20fac1f28b27165e2ca42348117065614ca301d01f07be2caa129c0b30162005c47288e303a6094c59385ef89ee13f42d14253802e072c0578b1701023fdc53985ef04a6057c7f28b2e8bdf024480a453387160b5480342539fee29cc02781d500ba35c40128b3103de2c6a040c2531666005c040900b03a5094e12c8b210102020e00b901b0395020658e826116460c2c1318b3307ca2ca41f48b2706560fac5978dff1656096c58f82551642098459180830102026c00c801105aa36f41738b1708d2045c301860700fe0e2c28b85ef16360604299802504a629ca6ffc26307be2cca310c01b06cd001e58e8181164e17443118dff0c4219140038f65163a0f745958fed06de2c9a003c26309ca01347f58b1909da0d8c59280070076409459783dd1656407c1b785f31fe62cb2812cfeb163205646e4809500b22c840fe8b309fbf0f7c5998383164a34c458d820d163a06047ef83db164d3f7e1ee8b2f1fbe0dac2e88b2d0c4603d43228b15088613b27d8c1fd03e2140a6c6c30d203e0c6458c81591b1a3ec2108c25f0421408e8048b14a03f024c04b901e8473063411c821c92bf257c1115021812a024480fcb191fd629ca80ec0911ebd406e0f98b30a03313d40e6501784720a2a7d8c0931f61405659881f31641404e0ec81e3163a08345904ff5856e2c527f5cb311fea3fac58e901183ea17b27facff5164d3fae15c8fea9fdf3fbc58e4ed981d202c476c500f86e22caa806c37114e53ff62218ffca01713c4598500985722c72803c51704453f7e0ea8db51fbd17b627a85eca007055c12b85c88c5b0ddc592427d81e60dcc59641ed809e018404b836906de2c94596803b07062c840c88ff30b921824316900507ee0c5413f827d03ba078c1128b1d03da2c6a7f9c15501ea2c527b2d003165d094e0308b3106d22c941c18b2103223fcc58c8097009e05642e490068323094c12a8259163e2c74599819103ea3d92803cff3163212b40ac8369164a2cc41c18b21012e1824802c31502e1400e221843b162a400607a8b2c9fff10ec58a80f316593ff60748b149ff713d45984ff99fe62caa7fbc1f516613fd60788b1505722c740fa80fd165a35841b58b249fe70dc41b78a7301fa2cb27f8c3691649378e02f8de283af075c0ef8b31163634c45394fef86e229cc1b78fed965a03d47f44feb81e22c527f4c2b9162907b60f6820e9fcf3f9453980f5165a0dbc7f14fe586e23f8e1ee8b2a9fc300347efc1d9163513b6272832706c513ae27684ea95df3f7c577837119b93f7e1b4836d16093e2e29e82831f151f2e17d87ca9fbb26a44d083ab11dd0c4e45d8313117d3f6e40a86cd017e1e325c8c49707990ea67ed8b9107522caa7edc3ab074a2ca27ecc5130ae93f5e25e8ca085a30b445284fd59cc218642f84fd3807a03921aac0410b4a0d520bfc5a502fd3f4602280e49f9f12ac2314fcd8b4a1004735472585060a143924fcb81ca22827e4c0411f213f1e61a81e715813f16205846c9f870bf42e24fc1816a04820b6c12f02d93efe1b8836915e13ef666282b717b93eee009801b06b12de6143820692e325c45bc4d2b8a7e34aa6c9c5970b3e13fa561c5971b252ace559851b158518766c0861d022d3b96203857f1dca3dd27dcc1b11c9d194e00c84190242194a7d7c38f094e11ea7cec2171f3301d41274f8b8362092a7b8c4a51182010c7c54e359f5e0b0c71a4dfb9bf605ca71acfaf054e3e747dc8e35064616944a188149c6b3e7405d8fbb1c6a07dc07f8f9912663dc271acfaf054e3eec7ce80bb0b7238d40a58f989c6b24cc07f893703e238d27ddcfaf05821cba7dccfaf061a0a9c2d285a71286269a7d7c5a71f5e1eaa7dbc463020d3ed62c585870a2a14340f985089f53236c7d48a589f6703d45314fb1895a05640b84e3391560c5445d45f79c6617da7cecfaf0b4e3e743d547998f321e8a7d7c01f0b553eb6284850c9f5705ec231464386e20ddc3218a3e9f530dc451f4f9d9f3a3e9e15f881c9f3b05d47cc4e8f926e38d615c89948f4f0b1c3c04799869a1e5a37dc56b0a290b461b88a38859f142428942cd8b4a169c1668e8f0f450b3616185a50b4e0b2e16486fa803f0b347ce801f0b4e0b3c3cc87a702ea0b4422d82ca8f4f007c16782cd0f4d1e662d285a71c6a1e623d3c7a708b63e627d2c0930122) (ReplayFast.packedGroup 6 0x188241fc5351ee51eb602d8b3e8f4b283c1f080088e9b14d476647098a7a3c2a28bc4971db902f628b80bc885b0cc419d843688570cb42498495085a10ac56d870915ba0da45708ae5080a05f42b9831c8e130f8456f83db15c20e94384442b885a2e042498495085a2e0c20e87a50e9a10b4249842b06ee0dc45ac8ca507c2329c1d38709907e1284421442b883a124c24a842d085616945ad8aef0e1232a45fd8c3d080a048c0be8de51d4a06e2384c36d17ea048c00c80b50e122f0c65883670bde0ae4630470986da10141ed817d0f5a32dc6f2870906392d6e5ac8b5d06da0f6c5ad474d89362304157829d02421d345c2836d06ee2fd40618b5b07b62d725facbfd07b62ffa5c2cbfb01862d623d2c19b05661e925c1cdcd05662fd43d28b8197020db41bb8b8307b62e125facc3d0f5b0db41bb8c3f07b631023d2c2a70f4a1eb257bc3e107b60f4a577c15f01851e0e1f4851082271e0c77e40c382262fd40614aed8086070256cc08b15b12ba62948d4086030c04577837306de0dac576430186022ba41bc837515ed2ba6669837b15d10c061808cd49a7314f43494d25877a33b629f8838935f12847e147bf8a7a0a144d78f008f531ea43df4919892224625e6c0d5020d2436230890c975f04342374b33892235323bfc4910efd2cc629f8a20965f132c76a4689891a1a22596c46109812cae2478dd88f5319b43d44301860233b209ac0bf02692ca61a98359008234e23c5c78b057e0b0c4194b27964e22642a5889a964f151c2a48896964b016c0248db8846f019411b4b238a921572590c29505512c7e0c28bae963b3dec07f4b1b825a12c258cc53710712c5e0cd8e4e962b11641a58e8695c713244c3852c94e716547444a5785f238724d7c1bb037e14f4721483b86960d2441d496782aa0b6a4aec5670b79256e229893b893a12ba47acaed074e2baa472c9d71799238e0228336910b0d2c4b341cd83e20732422c14d007a052a398c043007e053a370ccfd19ca0ddc586466d88ae16aa322c17b0fed18b624680db0866168420a84171b6e0ac2311c53d1e65188605481228c2300f403a46079cf237ba302c3f707e22112301cfc703c2076455845f58a6e295a2f9c01b043517b600b80110379175629c8217049d172e29d8d24871303741c445bf8a7a06cc724454d8b5a23d2299c53d050a15f2276c3511a5d12b6021803902050e2e29f8250871306dc46243638ee21dac1fa8758865f21bc440432996162c3c2df8ae286032bbc1bb8af885130d141be83d484fb0d144d9425385020c8a108c301029107b674e80fe83af14e410b852e839f0e5c32f4191803a34741a78f74822f14dc29f83bc817314fc4d740b38aae020e1f2852e80ff0e44003c5370e91001603f80e92046001c59583d91652020c0028b268107001c0c84005800e2cac00283dd165d00160038b2b01060014539837316620f7c5968b3301720964195806120420014539804900fe37246e380b31ffa0d8a059c2592042001453980490ea21764270895d1ebe2c6a003cb31000e13d431081d281072c84598811701062c7427a80b28107001453981e11642020c0eb8b1b04a62c7c59d861b1bce061412d805f03da073c5958b21022e0014539804907ce0f841f482b5165e2ca45998b23042236347264253839e2cac5908b31000a29cc336862c83af073c5958b21022e020c0eb41ed839e2cac590811701062cc40ea81f903e62c6c58e81d783ae17646ca85f107d22cca0ebc00514e6407c73041cf96420f6c08bcb27000a29cc8078083022e3e6c59841179662001453981d503f207cc58d8b1d004a045c59985f10c46365432285d90d522c641b88b2b07ba0f645978b291b023ffc4ad4117800a073c5394083800a29cc0418b1d022e2c9c2728b33039f0f7c8074117822e06461ed8b2a822f001453984e106ee219c59240b982b2058c58c80f31629020e2708b3103e6020c1978b2a810713840598007964e4034002cb3101062c540e78007166600141f48b26800b001c599800516563fac58c81ed07ca2ca2003c007164e001459581170171001e0028b2b000e2c840c8901f1fd62c640418b1502aa012c18a83e7165e12b412986110c1217542e4893500be077458f8d0b1639001e0418b1503ae2ccc0068b1b000e2c9c2f69008800f0014595835f022e404c00341d7800a2cac7f58b1907d20f9459381ed165100160028fdf164100161ed8004839f07d48044005832240841ef8b3301062c547f58b1907ba2cbc0aa8b2703ae110c009803b000a2c942768327163a0d8c0fa84e1039d094e810900483af0f7c5998d31163601640ea81f5000d045e7fb8d611fe102e67f78b2681672cc40f98621203102be277850c810701fc074408186320a2203fc07f162a40240408a73002e3fdc0e5408181662c9c1b880811fc62cba040c017022e2c740e5808120424052040c083162e02bc3ba8b1f00be01fc58a816301662c9c2218081013624ea041c07f162a4024041801703a5020e00b81cb01062c8408481d700fe2c540ad805d0166012c040900b01723fdc0f78a730b922c6c2ec8f5e83af02cc03f80172042180c5908885017102be0578b2281733c5c6c984ff0b3a02e205bc0b5016e17ba08bc07f1fd102ce03f8b1520123fec03f8b15002e074c80440af9fea)) (q (ReplayFast.packedGroup 6 0x4566ad843482170a6c48440c1892a10e205bc0fd1ac210e204fccd1197e146c645409b8eb61d8c228875c80a703f4261402d8b7638246b4400389ee13ec150901117b6045402b81f1039200b400e83e107b60f9c02985b70b4a16e428883cd0e323dec09586dd0496118c6d081190005014e1f384fb022a07c41f0808507b6015c0e4802d003a075427b84fd0542404405580b700a60304095800317d6118a001c01d0136027c7358ce51946303467e8d071a0a33ec04c825908d2057c1d280028183007427d83e1010a02dc27b84fd07b60a8480887191b9e089429f83cd1db2124c735846319462f8c6068cfd1a0e012c0ad827a80a72cf438c8dcf091e042a016c115039207c402b84f709f60a848088bdb07b60f841f3801d010a0f3c04d85ef01ee03f404f802d016e169c2db8be50a2209447358275125226b415385b4805b03f407b83e707c20f6c029802c813f34745bb405381ee0f6c1f083cf1cd605ec0bb864f06120acc70a8053134e10841d4877c80a7301c5c6805316b21dcc089405382620fe4656402d805a30143db8c9b17122d8c62282a7013d00b65b98c0d19fa2e54098802d0bca178c02980c11895014e0298d048bdf04541f080850392015c00e83e707b60a8465980ed01ea09c449980b1098a10d42f78e6b125229245308a2712162944029896e99670f6c15083e1022a07c404281c900ae0f9c27b84fd20222f6c65980fb0156131439f4cb383920f6c1f0808507ce04045f581010896118c261848505660c8c1e781130efa185c4d34beb8b4a065c68e85ee97cb16e425f473f8b4a39ac53145b5968a1d0466d873e854300ec19882a110ce0d647c880ed01ea03a40588271086616d42f742a190ce083401d8f9106620d641f080590392347415080850bdd0a8668e8b83032e0a847368c5f02020c2c6e04bdb8072365a5eccce519e20da467e406b80d60fea5e9c675187117a6163873c84d309a4139877080d717a40354b5180be016c0308b50974f123421c4ba39a3a10da21fc43f088610f4659443f996a10fc664471397462074164871297470b1c162872e96ef2e0c21a4b398b5e168c20dc41b16712cf60bb849102952ce620c801c8d4b1a9416282c90d991a9635382c70d49027e04580298052027a4ebcbd317ba2cf45d18b7717ca014c5ed48e593ae239459c83ab17b11cae228845b0e552e9639e86f704de1c72354c1e70d512e6e18c828c87930f247604b9983ae0f943f84b3590aa225443e844d10d52a7668a81fe94d729ac0a9815b174929ae5358b9a950f2cd454e8155150d05760ae815b02aa05845f5415d9732054c0ae8ba697333d845cc427b80ba09ea67cc4b70809333e0d882b299870b947e04cbd8122012412c8d70994f04ec4214c8f809601345dd4c8985722f22055c037015531864608304989b00e43604c3f97c6302e15c8c7a8c9f1214253847e813f027c098864e97ff05243158d72977f10ec21e8bbe97fb0f4c69d83cc97f70e5c0034bf597d236cc6e84b6f811a2dba5e5c2091f1d039600c801501c92f0e08682de970b011c31447739d2e0fe408682fb0ee50fe617e83f8836706ac0d9801c9317021c4c54b6f874e043a553c2f705bd12d61a383f108b210a425a813307691df63be8efe90b322546ee86ec885f165c2c7842e909b02c407444458b2e10be2cd85a112bd0a8614f81970b422e0c6de82a108690ec60908480874316ec28842a18542065c022803b0fbd0d5e05a8126832f356c1f083db07d20d9c1f380c30536065c2cf85970326208c42180130a3a11141af844b154e10bc1ab83b107422e1442043a187e20d241d043b190f6213424e83b0885f0f841ed83e906ce0f9c061829b032e167c2cb819310461474222844b08c22a9c217859f07d20f8428e83e707b60d7c5c28858954f167c28e8843111a1ecc16087350a16223c1fb8b6f154e33e4680851b191d2dbe6cf8846888b118444984610b42133426c8a13068a21242178d2e81870f841b383e908c2112c2cf85970b3616842d2835f1706030c2228511107e14e4003851d0b762dbc7b382e9086e2f2c1a285ab178622543b588490dca34244fd4bc3970a21f43b388410dbe2e4e1fb89fa888b030c2308b831ab60f841f3884307b6112c1af885908223a1422244ed89da3b1242cc8430b4221dc42c8e8509da36f47e187e890b321644208e8518992e1624e84110889181620884a30889030e1f083e71086118422580c30b56220a061c3e107ce112c1ed83e917062f0c1b380c3107e356c3024b6f9baa246c03c460590861684446860516de13b442383f10b8a33e428d8c8f043a1f9c6fc4b6f911a36f45c282230fe60bf465e851b191118162d08d0107e2211c2768dbd170a1fcc17e8cce81870f841f3884306ce0fa41ed80c30b56223444783f70a8e3402061c8430b3e165c2cd85a10b4a10742888539000e14742dd86051ece10dc5c982e305d237546618c0b16de05740614bc387c20f9c42184611ab63a125c2cdbd06152e0e06480d900392a9e42184610b42001c2178d2f068a285c732442f892610bc06c80d5079e2a9c1e64b8196323492329c3930ca508a6045822896b712147484b3f8a6a3d0a525c53f149508ee11d828a95df124c70d4adf890a3eba507c2851ead222e29e8f009087121c445413d827a) (ReplayFast.packedGroup 6 0x3b143c84e0583da125c7024e1581aa12540a54e138a8e3aaa0f6c17503d9382617e88f89c0b05d403b8e3a8f233d4400b879092df25bc4604dff82f62fb26fcc1b512ad37be07889708c3b05ec08340a1814218722dfc06d0b7d378e00981ab1e59349e29e8d27141d37761618e829aaf081c6ab82049bb3330c47ec8fd055d37566e681b5035a032a6e8c0970bad373669f82b301ba3b123e1c57b1b12140a065cec501960aba3a7c7c30e9d204e1848dcc8f871f0c4f688129b9b0a642528d4105d537262d0847a9b8f3e2c0d882831e7d3706693824a979b126c5e64db98a7e1af20adc49501aa05d40a8815b02952dd62308b749b670c243f54dad890a0ec26ccc4851169365e1e08352888b169c0d88f1f1f16111469f4d8d9ef605426c0c03f008605426b9c2811bc135a66b081068e5705ec47846c78e561b1a3cdc48d07d636b236ac79b0da935361f1813a9a4f37341264d259e5e0f7c2994ba38b622e8a5a1c5b11685341e24285bc837b006c00a81bc833306642954d05806e0162680c47b0b72168a071c5b70af9033e07180ce9707124c680843308620d3c5c14d018926105468e8b8306a210e20dfc24b037e093267dc5bb097615d2678cf790865336e2dd8576997f03cc2614bcd86fa210a093c177179902a60548126819f033c00e4baf8822128c5d74cb582f63cf2659c2c31d01326e29f8c0499130bf46ce4a478a9e22e218dca47063508de0d082368c5b11843164c7d8a6a2b8a635c53d0506092a62ac071092e0532626c2fd0b8a126c16f81091ae9312e6858e2a988b0a046ac4c0f858e203a602c547155d2466267893c8eff05e448c877e97e312440bb814b1ae604025f5c2c70ce928de1a9834291a3123c51b41bf807e06fa085cd39021505be0238d1c8217169424a816e814b036c08580a48bfb0b5c28e43a591a217f41d283ab14fd2f9606a849502ee11840a884c71bae03025e3c1fb03d911e624a890d01aa11840bb84c108f2052a5e2c53f155d2eee0fc857897471244536854d0d312e765988b19027d2e5e2d3854c971b0f7c33b4b8981a6052a5bbc1e9156d2dd6201848f1c25294e2668a529687169c2e54b3d899e349a59cc2f50fa92c7617a89c0955f3e242af4a53852e1612524c44b1a590d7610b835d03ad27a67028d5093af275c1738f5493af14dc1cb83eb0a5504964538a530b3a12241cb81cf024a11fa4eac41b1e8200724b7c0c70f2124260d68db709a62ce247ac17d17d9032e06e80ca91a323d453d482586da31aa3b1c34b13d11d6e29b86db891e22d2327c0e1104a1684219417386160c7a0b7c54d077901f60b9807d02dd17d61058ed68bdf121c468443f887e2f1a2f2c0710715178e0708c9f1ee916d60ee8aae88a314f445a442d856e0ad45dd442b991231921e8c4850a990b662fa859d114d072621f8bc482bf08641784115808a3aea085c90905660a746db81151212168457782b3036a333c0af81c908c20b6436f87671082042c43b42d988a2072415989090b422bbc230819b1bb626bc42442a18b7613da085c3490541030e1a489fa814b0b6448485a101b60acc0528197086d029605282d90392112c06d89090b423c8c14e810b0566353c2d28495090e049c0de8c4d002a00fc06185e31b3212a42d58e85181e2dd45888c7d172e04c40f086a6832f011c36040a59a9e0c2c0e480db121216847918451053a042c1598d4f063a072c00680a51e7210dc7ba8487024e0c7c07982fd090e12a424389d507a210ac251849f021a1b6a052c10b1212165c18e81cb05b2167c05285150a2615ac28440a58392036c48485a11e46114414e810b0566353c0cb801515de10b40af8487063a0c7c09384a90396003407980a505fa0f444ea846908550f465f882b917390b66484829d0b42042c06d82b31a9e06dc667801d15de16d42168339092a0f446f2851505b10f462dd859f056621341838dcd0f0610bc7be4307801a0c1c07f42d99a9e036c484829d02160acc0db801d0b6a10b424a8487024e0ce476f85a115de333c0e4844b1e4611446f2831d063e1014254894f039609041e880f313ae0fa41b285e505b20ae462a45e597f20af460145b59212168406d829d0566333c0e4844b08a2165c2cf859b1a9e16942da85e31b3217bc797864f129e0904121800d0a5a1d6c2f2876302420c643b982d9154207845fc42d985b216ac3dbcb2719a11dce62a81e115991d8e06d82b30c9e242414e800d1db51d6e06d84951c11179606d82b30b4a24242d0859b0b2e167c0e48ccf0b6a17bc797829d021606dc00e8aef0c9e090c6a7894f0a5a178c22585ab0bc9193e48480db056617bc14e810b036e353c19181750b4200745778dcd0b3e193c29c839b0a21193e0cd842f1efa25cc5d145e5964e17922f7c0db0566333c2d289090b42166c2cb859f0b6a06dc6a7830b0b4a178c6f2855707ca0f4418e45e58e7a277c39145e38b3e165c2cd85a1032a14122dac5150a26154c7c341c981b624242d081c9086913f60f78fac89ef3d9c297427b86163a9208ac90904f6168406d811488a324242d080db04f610d42258d2f0566066c6a785ab1bb61f6a1fcc3f908432d0c7df8afa87f32c1c670836d19dd0ea6787851285430fc44fd427b81b6072613e82b282bf036c24a8eaf02ea05440adc9331639))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6c1868277039608e430184eb06a601d444289c118462d945788cc30ca2301a13bcd5909d508e669f859b0b4e13ac468848f0cad08a611481da814705ec2318e6b161a028c11c85ed01d212b4107cbe3041e302a11ccca3012207a41868225035e072c63d825504ee18c42ee8655172a0ae40758be2814705ec14584630146169c0db8243105e16f41ac8353077e0cc407342298a1a111428a41db8452129433f82290566035c11c80f700b203ec07681db1cd60c8c0f88c3e847308a415980d71a7e0a6c0ed823902f603e473584f904063d440e9836512fa364a27ccc51161a079c56642398e9608a611c81b5035a06c41148d5902f600340f58ad31a820aac6ff830d02f62b4c25582a503aa0b4c2f5860d03b603bc27c8b270aae30ac5f38b13011e190227cc17b15a6031c039801d03b6028c18685a7054a13443b984f906a60cc436d848f0a060f04379c3eb098513e62ca84f907b61f3a114c30d054a08e40ea82d30b32177c2f58631036206d40ed8e6b08c625ac03986f301ee00344608f0904511bce2318e6b03aa1bca544c1eb06ca140c4bec3df01cd25ae4be84ea8f9f134428183e506851dce49a850484532dcc648822919451bce586898b16e508e60ed82391b6a05ec7358463161a2e8418c90170fd6332c64886f3181a286c3e742399b6a2a246168d591bfe08e46f681db051625ac051830d0b4e0a9412188d118c60d4c1fc83e107d21dca616cdb509d52a260ed8a891ab239ac2318b0d1743328c0f48acd94361ca2544c1db014637b46c484eb1bfe2b4c11c82ab0086031c14588d106a6028c18685a7054a06bc1218c63151213e61fc83e109f21dce3b98acc951324d41fc482f9cd6118c316cce5161a0ddc67e83db17410cd61ed850883b7145419a8df90f220acc69f859f0b421294286862d1ab239ac231832301ee07fc6d081db185a369c5a241db83b60d4c417462d866a143428a8df90f2234fc0f983651cee18b23a5c4a509d619fe18589c089d7118c5f643358a2a14340d881fb036a07e40ea830d0b4e0a946ac82d31cd6118c2f58599000218c42ef867f00e61d2c314835900320cd40748103055613ac544474b8e9613bc180467f8a2a07e46ac846303f639ac000850d036a169c20283df07b60f643c884d109fa16541a183bf0cfd30b650d876096d3341415944f389e624d6341801c8ee70fe41f0877316d224d23b9c1e10ee631fc28d8c74969b07a40f381e118592d2e14584bd06452ade55e8ab706d22ae2569c2af109a03fa412c82506ee0dc46334825904a31ba53ecb4d06ee2d2a53dca7b15020da453e4abb95a20da45694ab395662aea6fdc1d3040905c604781709bd32a3c5b6c37706da2f525b4c5df0b320b4a49ac98b16e20ddc5b2474b926a1d2c4c5805516c7009c5b14b05894a0acc18586d6959b2c0c566851b16252a2649a898b16da0dc45b44935960a2b5c49a8b0e94e32a2415c8aa2800b262c32a800490df2e84538481b869e206a197c86f065d37762cf83429b57082c3b0487587e2213a197c87509460cba6b8c0a5084a21a2439c44f10f5217642e8459089e21ca42ecde910b935a607b897c9a1f132c1a584d8993f0d2c26c857f0845248e06a89228e1301d43844435868a0ed2138c43504e2040a47ec3f51a3520de17e8e0a906b13642bf84268de71bcc47e4675860a0022336c2c70cd917362e6867489db036c57784ed1221115641b84551069317e2088d34882f12342308439082e02dc6b446758b4e14f466781b10506172c06b8f2c8cdb19b433a85aa8cdb19b471d8d0e943b123406d8c9f086519b6161866d0f01105e2308c5f0206105c074492382ee12440a8806d124624342308a1d0181343e68785aa903713b415747d990361f62674cec51a7d32d614785e48f2b0fc43ca466b8cd63c1c05c41978fb203840cb85e28d67082c35940b181620aba276c5a109d92fae230877e92df0a644b7410b8b62042a093c461024d2e7624b8b9c8eb716b43ad48bd891622f2327c4950c9d1aa601286a896230b8c2174aef882a2bba56cc5b31c52093a529c0491ae1238e0478dfa8f9f0bd47b64095812a400a36ac5391f391b4e0488f62843f377410f409b813636aa22dc6d508b61154369457b8a7a3da20edcf291e3e06c4140842f03b511162bd84450af63c7c0d88f4f11c6311470487ce91c715ec0d88f4f0fc123561a185950a0921566748cf506da2c42417c4f503ea0d0c1ec83008c5b167c2cb85a106860f9428445cd8b363ca22bdc5cd0a1618b46fc8287113e1e4400d827b053223045a38553027a336c2bd874f88360e641ee847a8c5b18b46a787e08c5b20bc31685ab08ba1d3a417ce1b0b551f4e1a583490fa50cde2d388e31df20cda2fac05b15b117362e68df90f2200642fa8d5902f627040748d5b020a07dc252830a8beb173405285f50f9d206e13e85e28b9b17d42e6862d0fc32fac2d545cd8b9a1f3e42a85aa8b9b353c06d85ab0896235416385cd105e1f3c40d841114a51d761fe84c28beb1d7405285f50b561f8472145f58eba02942d585f50fc332d43da475d8b5638ac70d45f588ba117c3f08f1b0a8e17d43ae4e098b561f847048f1a9c87353c7354e3b81b6327c7914e2b8c5a2faa70dc2c71a1d033e0678db7056513b614d80cf09d91d3e163874e8f23) (ReplayFast.packedGroup 6 0x34fc762829b0002040c1138202820700040518df9014234fc2cf829d05361294140821b02063b1428681e91bfe080418083e109de14720f4c0a11609040e1a98f070cbd028605180010142270c1438df908c6040c06382d7167d028605181ad1bf200040f480a1040a1e44113c4d303a615541b2839b09fe1a8c2ca8a36814307a40518df900020284113817b1cd61e4410080e71512219c316422781422fb20efc3df07b217f2050c0a303d607a40d68df903aa00042318fab0eb62b4c1a980c701de1e4416b830d01420fe41f083e707d20e8426140a185ae37b41ed8cf909760f7c1cd885513aa188428e81df129e0b541138ac115f62a645818b1315421394050422786da3094604865116d5080620283df0d4507a605181ad1bf200042d681f91ab2143423181e9020608a43c885550d460d4c18041e9814607e46ac850d1bf2000420287910aaa1a8a051c641014505c6684884f10d6232444a40a38146000429a85ad061a169c13581e901ae089c12a8d3f094a05c45f6831f0b42165c2cf829b1bb2118c0e584f71ea21d6c039860306660802113c0a304d607a406380d7000214d46928551044d0b3e1ec851084d700042d380a30a9a14d41358d3f056612942cf829d0536035c7a882cf02f6154428886a3073e1262167c5350fee0c8c2b5821b03b509ae1358fab0206010c06382cf0a2614d42a78df3107d0b3e29a82850ad6089a135c53506462b4c3fb856b0086031c113cd7f03b5028e0518001061a0a9469f82b3094a0a6c06b8515044e072c30184eb0eb627041a98075110a37640ef420f8a72086a051c5150146083c00088c10086031c16b826b07c23dc413fc3e90a3909ae10780011182010c06382d70a2a0a642d685a71ee20bc45f6862108c6073c24283530b7a14e45a583f8816702cc296420f82e6145405141db85ae14b20b8c53311160f142284045808a0d62000c1db000205c409ec00d1ad20c74460830a800300040ed85a703d204f406b8d3f0536083c5bc82559a7e0a6c0f482a5044d083e2cd830d0fee227c18f8bed0396330c23180730c06172c1a98201910a077e6118c0716ca1944578413d83b600040f481df050e06b46fd8287113e06b41558f290086031c13d8db71a860d942a9813d0f86336c3a741e995a605ec1fd41df83b600040ef80f902f603ac0218d251cd6083a0efcbed063e077c2a18f4a83bf169c0ed832308c600043fb81e9008633ec26183e703bd07a62b88c6307b2138a0efc30707f100060ed80011a6205c6159803701ee227c02c400183b605c44e182870a16118c08180011a7e0a6c7cf400183b605c444f80eb0556031c6fc81b100e635040f781ad1386118c73580010a160a1c2ac830d0b4e07a409e8db7073216a419b893504020c040ef856907ba2b5c54b8af916022c3c5658b0b02c609aa0f4c1db02e20aac0d88ea51a8235b20b8c1db0b4e05c469f82b30b42166c2cb80bb01ae09546ac831d1cd6118c0ca8b1103d2283c0398b450de239f4377425582e2076c15980d71a7e0a6c7a8859f0b2e15ac0e582cf06ca144a11cc25f0b2505c60b88d5908c6040c02181db02e235642318e6b00020c8c6b18239060e369c07581e9061a095418083e1079e22145e882b918d909562ac83db0402077c15c8a9683bf1ccc12a81df00422d8a11cc2ab018e010c2d381af0a7a17ec28985531c72134427987e704fe14220b8c17111820abc14e823913820fee2318102865316bc6cc417183b60a140638d410ade03a40b8832906321fac0904329820a195c231417183b615ac2b98d89050a010c18386310ade0f8427188b51bda0d7c6a08559061a05c40bd831901f239ac1f3832907f61b5a0b8cb51020a118c255848502e201341fd8a87095a0e942248a77155202342eb4449895a2a1c0268b510572374454a43fb879e078415c88e50e461c7c224872082e30f3c535817115662a8c53c8a9f074a1b9a0b8c3cf14fa19fc04381710c1a184c2ee85cf13160fec164812f0dd61b6436886e3068e0e0463446d798da0ddc63b467f98260ddc60b43fb97ee25641fd463183b60a140218307018e36246f685730ad615bc18084630dae03bc31886579b0a3dfc45a46318bd612ac7c18319050a350418687ad0c622a1c53d84ad0b262a92318c5eb057237a22c9c0891b1512b612d8263159d07a60f481dd03c22b5a0f4cabf03d23162100c201157d09fe2c9859507fe0f6c51b41df8122077c02ac27f1cbe01520edc4ad03b618c42228d59001a34fc159820d109a00dc07d805903fa30fa320cdb516d112b6318817b15a602ec0ed8445095918c60ed885d0b5621ec4348ea3112517ae4128ab689f30c645f644ad8b5621ec43484091ae1040e7928102888b1ed44398868877f1bac3ff8bc311190c1e6dd8358857b21ec71b8868847303a418342298b4e0aac06384f2840331b41b68c7083b7076c11c8229057a34fc159829b01ae016422283bf03a608021dfc2bd0566035c252805901f603b40f88c3f0cfe39aa15ec039001a2f6c6ac8e6b08c636d43c8801918f603a415c8be28473076c6798d3f053608a411c844504ef074c1014239854a33cc1598d3f053608a411c8227861a05ec07c80eb1cd62f8c5868c5104ee328c11382b91922342c63d42778632072c66582bd18f508e615980d71a7e)) (q (ReplayFast.packedGroup 6 0x2bc054866d0c7a01d42868b270aae33aa03acf290536165c2cd85a1199e06c46fc85a7054a13840ae807518790576308824880eb08940ea807504462d64641802b030606a430a85891b2a176c59d898b18ba083456d40a9800201ec0d88f4f199e02ec0578353015a12ac794829b060a37e43c881b50152057429c855507361d220aec2250a1a09dc6218c03195a184407b80ed00662d84610815d02d902b603d8f29015a00046fc829b073206c47a78ccf01760c14057866d018d033e28687b6818f118c73584a91d0a3322057c10d0c823a6a056c07b03623d3c794829b199e00041828df9015a19b43848e9706a6101431e8ca902e2342407c8859183902b603d81b10a7202b41418f8b1c8209442858719153902b66fc807b0f2206c47a78f290b3e14e42cd8001116a12641cf852f0a22333c2d08353068602bc68f8e5701f639ac1828ccb0b563a5a03dc0c7019e00041828df90b4e01ec2e58791071a002203dc001019e02b46fc807b1c76164c1a983050fc218f44ff8b5910961db403286e8835b18f465640d792820a82063c0c706ae035c00084ac81af000406380d7019e38ec3368e97035a066c4c182bc835b0acc69f80bb05220efc2fd40d79bf207a426780d7035a18c2063c001015a031c256c66d164e3a5c2e141b58f22106c00c84e2818f033c71d8353015a0004182850d018e066c2758641195a136c309834b09962042063c001015a14340678e3b06a606d46fc8305056634fc063829b04ee18ec07685930ae232b41ba8fbc815b033c71d8001015a19b474b863d13660acc69f80bb052220d42fd41b5819e38ec000844b036a12b46fc84d30f2106d6336863d142e0a82086c2fb0fb902b6067862d143a37e42d3810d035a02b40da8790815b066c27589430159184e26f82c70c790436000862d019e287426785ad1bf20acc69f80bb018e16842cb86130c7602b422e834b1716109a056c0010c8200042e28bd3015a0b1c553885b021a1b62320ce9708ba0b1c3ee463b86a60c142d58e970c7518b626784ad819e118422584ad0c43066c275c5ab0c7a137a256c0cf08c2112c2d68df9056634fc05d80c70b42165c30985ab0c7a12b21dfc34b10690d5e32880d78b5a0acc69f80d70b42165c2cf8356854337f443441b589a600642d6839f083606d42d482a0836b0064267839f08360ec42dd8ecc819f18b40da81ad033600043108e9709d6033c1df83998ca63d42067c62100023a5c067830506a60e64327463b8c7a32aa275c62d036a06b431d862d09d606d40d6874d07361e42275c0010c5a033c0da81ad03360c143108e970cbe112432b8641055e031c27583bf93060efa320ce9705220a7432085fa8caf0d4c2028d090cad197e00086211d2e18b406783050ca20d4c202839902e2195e31e8ca88c43000406786208ca306d40d681e90c6218ee2698f508c63086c32f462d873234fc14d859f0b2e0a442cd85a10566035c06380bb0002033c18286310c5a3a5c32882210bf618ec27583bf1d36026c22c89ed0fe918ee1a9807b069630f45ac8cab0c76320a328c0011d2e035c06383050e9a0d5c783864f8c7a39ac655463d86920d2c41e4631873234fc14d859f0b2e0a442cd85a10566035c06380cf0c5a000474b83050c62112411085fb0c7a19062758a1b077d18f6202807b1a1231046608b5d190a18ee115809a8c63000474b830506ae0d4c202807b02e231046608b5d1952026c1168563107518b60008621981e16aa309c5a705420e7c3c842a185420ec22fdc5fb0ec10e66067846286af169c0f4853709ed033e000830501b63d3c15781ad0b420a743098e97019e2bbc1cc8ead06ae18822bacbbb0ae9188674284a918022e1c5af81310dbe39fc3714399890e0e641d84613800219b22feccbb190e146c66645fb90d225843f142bb8b5a0aea2e7c5af1a0d164e3e584cb09b236941a587d305ee200a2b8c21b03bd15be2d686bc8adb048c729413d843604f2299c85f1f8a2202279c893094221ea275c6530039138e1cf8dac895b10a442b86d910b62ebc3f1445189a61472224c771113627b440043fb87c61472124c24904a214e44af43cf86d233aa065cdcd035e06dc06543c58d8e3bda1d0c20709ea07fa19bc35307f1050e1de82ed02862e5a183cc2706e23092073c0e70c7a09aa13fc86f1e31029613f80a506da0ddc658427f99522b6c1b88ca484f70ddc1b88c9684d71b84135837906ea2c1a135caf106f63382113c56d18c50006135822700020acc0068da284d7034c000425581c2206a0b7c22906a618ec070864f02de10ca114c495092e0d4a113c00102ea034c56942038a9e20fc6258b56814b2b741b48ae080030294000420189e207fa09ec3e104fd02ae37587ff133e2232051c2b9151e2db45f98a9081430f8404284f28003169c00085ad0146028409e8d3f094a0acc2d085970b3e0a6c07680f70156227c07d8201044e080c1cd84f6840716ec19188f10a1a07c410142278142028c09e82b31a7e03dc11383e1064607f40f88ac2844f028410080a3027a0acc2d38d3f0b3e00042d6859701f6129407b80ed0b4213dc2dd832303fa07c447882039cd630fa100c0a3027a0acc05080f704a504f609e80a083d30e543c841038a723a2a050c0a30142129413d80a1094a3d140518df90142) (ReplayFast.packedGroup 6 0x14521c6c5ad09ed0d961428d2686af16bc680412593ae049205bc0f7016d095610488e8819f1b5412a80cf002217bc5cc859f024622c21a0c5a50b5a14e448241438532050a19ecf7b02910ce64ef8ecf066f150c79a42bd892a2e3a150c1790922282214ec3dd05370fac2bc41b181f606c213dc2c904f509fe16182c90dfd09de2468d6100b2118413b427b85861c0a13bc0d90871023622f8eb880d7023403542698bee262a12ac6d500821752124c3df17f9089e22e8226845320f40328760844f0b24402422199121fa20dac1b51749083e13f8569060106d6134883304d206d2100c0751ee107de40488310702209a0f4c1091d69065e03a8196836b09b43a94183830621220d6cd0d0b5506a63b380651081060e226884082df1b9436c844d0dbd05761fb895a827b2b5413d8aba81c30e046e240cf8daa00f42ea40c7899613a2057c5370add02b6246890319e218ca052c3e91c49027e60f8315192501d603a8ecb00020c1404f8075092204ac0528fb901a6393c0bb8dd5029624cc07f8bdb03ee17cc3368e97191e30846458bc9192a05546c740a580ea027c24880d31c9e05dc5e3409f80ea3b2c03a8dd5014a027c05780ad018e3ca42178f8a818f000403a809f015e0294056866d1d2e0c1406783450662031c09e8cd0819f006c11080010cda0c142f18e971cd6118c65580e1190d02b629a84d3019e14447948dc70672364a052c09f015e000418280750b4e142c0568fb9019e19b40ae8497014a0d141998331001218fc0d4816f027b1b244ff876d13da225a052c09f02ba14ec03a849700363ee400080af019e088433680ad0a160c142d385e3030606b41a58a0d0c7e2e4419c8ca5014a04f427281f518b906b6434854b10c9060e6578c8d01c30d2c070415d80ea027c7dc8001019e142c0ae87d906a505be65c8cc706e22b9a0aec66d0bc618f44ff813d942e225a067c01b07360572056c001014319b474b409f80ea04f4057809f014202b400083050d4619b4067413d868a2c5c26f40e190d236ac3f140ad800201d405085e30159031e6c989108143027c03a8001015e1a8c33683051d2e02840b7833107aa178c73584630be617f4655834b10d102860008075015e027c351866d1d2e0c142d380a104aa0ccc00485071a560f042f984491cd6118c2fe8cc107ee224a050c4d1002a006c2f180a10686106c06340a18726031a04fc18301420cc409e80750bc600040b7801b015e03840d68fb9060a08846568cd1013e0d2c43141ad8002164a070c0a1067a01d40b7801b015e03820c1c365014104f605083650a19038628885390279028603a818300020c140508009035a169c07041ad814201d40d6891081c308a41a980e1199e35120d6c5a11bb9028603a83330682060c05780010cda3a5c182840501422c9c65c8cc706d232ba0c1c01b015e134c0c18511041e11420d4c1fb1c9d060e19980af00ea060c2f184050a1a118c08641838666134c050c5e30306028427f41838bc6028427e8e4e8143165c69f8463014102be1f480ae82df0ce46ea40e78852107c21140af80020c141f2800900ea02bc24b850702de0f2c48880d30b420a740738e6282df01d40d4891081cf0fac38b40af80020c1403a8e4f01ce19b474b818302de02bc0d64183800201d41f280e70cda3a5c182800112223ee414d866d1c9e034c00485a7030606b4114895d036208142a981d2835b178c0d641838aca02bc11485bc81cf01d472780e7014310140b780a081cf060c000807501a63ee4488830507ca00242d381a9045216f42a080e703633dec78a40e78aaa039a0d4c59f0b420d0c6ea4183889601d472780011f720c141f280090b4e14340c182290b7a15542a041838bc618820aec4d30e99039e1468d56815f15a40fd80a481430c040fd810c80eb02bc050807512de3c7c0008019053215b4244841908f60fac3518812815f028403a8f1f1bf200040f48812814301d405082990b62169c4b7868306ca16a2050c0af014201d44b78019053200042b6841916b5028607380af014201d4460896f0036353c78f80010b4e03ec19b84bb0a9a08746d940e7815e028403a8d4f06a612944b7801911820a642d880010b4e07ec0f780e7060216c431f84850ad9039e077822701cd028603a8d4f06a602bc4608df9014225bc00c801b1e3e0a6400085a702ba060c086cbd9021a33841b78cd682bb16c407d83f90976318c25b854113aa15b2050c075094a07bc0fd8d4f06a602bc78f8df912de006400d88c1053200042d3850d09a2057405081839ca615b47bf841902e30f741ec847a82bb0d4c00c801b0b6203bc0ae834301ce318c2a0839f0ad9057620d856c815f01d4057815d12de00642528f1f053237e400085a70ada16a4484881282db118c13f415d894a25bc6a78f1f0002142c231815d06ca140c5ed88f482bb153c409410d86ea0dac67740e786a6028e05185ea815f101403a896f003602bc0e98d4f1bf212940cd88c10002043423180e701da30fc309880e821b1434057c07512de37e400c801b094a353c14c85a706a610142318e6b01421b845ed836509a223541f28502814307ec0508300815b043468787ca80f7151c435407580f602b4794859b11a201d2054c201040d01d6056807b0b9a01ec66780bb03623d3c000830506a6))) (q (q (ReplayFast.packedGroup 6 0x3547c181051aee0a040348b0915fe233c03082b9157a07cc1fc8463095612443d8830b08823e041738a8104722b22034c30d02ea0f8c1ee83eb01fe023c03482b9012e07ac0f98ab0812f2ab40fc8ac080d30c34095817507c60f741f580ff011e05546bc8609012e03547c1828100d22bf457a875104c6097c55c8ac503e6345413a83f900fe0d4a034c30d025605d41f183dd12f20fac07f808f02aa35e43058df50c12025c06a80d11f0635dc140816b02a6050403441538056054a0b5c28703120da41408077028e05ac03085c90b7a0f2c2108af303e6098c2f541899f6a236a0b5c8cb0c4e2baa034c49b02ea04ac143814d0922122c0a9806907e60fc41d3853282a72a0c15c81f314f105060958d790c12025c0a0815314fe2a0c54281f30ea2098c53c41539af2182c6fa809700d205ac1d183a7074a08ac0c48931158d023e09581d5011e2a6c5498a951522018404b8a9903f207cc5458a8d0302098c2e884e50c02186c30f8a871bea16440a0807d14ea0fc47ac408f82560754047845b06e2111c01286a905b6238c2ed815307e237d45cf806902822cda22dc1d517be2f545ee81f903e62ecc5dc86a9030218642e8444786e22ec40fc8bd6871b0b6c0128c4e867b35e430685dd0d52312217fc0e90c72004470242e388ca12a2157c0ed05fe03b419e421b87be1bca100c84b1242213a0e0c4fd0e89063e0dd89b1031b3dac0d08e030e89060e22382b71c3905be29a8217050a283c0df818f173105b616087968293116c0b74081830620f2037c3fb0cd9010e1fd8e84807f0634037821b05c624c432086bf02da0704021803f029202042b98da31ca5020629a85510aea02042bc406f80de190435f853502da0804574854f1296337c28989e90d590806100818d0382010c01f88bd043508060e080470c821afc29a816d0d8e070428981bb0086169c10082af1a42165c1c646c782da07e432086bf0a6a15e40c6807515da01bc32086bf0a6a0f64288859d1eea1ab675280750d8d05b60b68641892207040bb8d8082db252c3568075031a07047a9803902da1254417416d831a1afc35680751b962bb445e81c1007201bc0b68551031a070401c86bf0d5a01d47a985351172190428883e107f119062ce86410d8f1df44d381131d7a181a0b6c0751ea614d41ec83df0a220f6c2ce864102d901be1ff806e8d8b1cc40e046bf877a3c22037c53b00de0702356c94b0d5a0ef20e0c18d038201d46bf44e39d8e138c11744ad8b0212b457146bd889e183a2a2c545155d1ad61f083db10ce0f32356c20103750a8e17282a2887f2efc21f468382462d1a33fc3eb0fad195e3c286568cbf20544158ef11039195e39187291c7e1cba329c4a10ebd0cee1f383e106ce0cec23d465190f2219475b884a8c9f114c671461588a61852323c3e10f0519060e08f530d5918fe78383d281af18f426e80d7099a111231dc0bf06961b12319c409089e1092318c865017e1ba228fc0bf0e5113f63b080bf0d61082e105829512c23cac27e4289942e0a2428f45b58346260a124c549165d079e2508e190e0217120f1c34b01cd06ce0d98b4d0b6a2ab20d9c1e303b2079c55a406d89a6046416b81b300da17520ccc39104920662316c49501be04547ba438d899e0e341f08b3c8c4314dc1c883fd17f913de0ba84f689b30d2c26c461587ee3202309c1a5122517ee20283530bf5184622c80e689b313642bf89a48bfb12847618e188bf718f42d484631cd633722fbc4010f3615e22f1c50d19fd0d3e20a834e8b53342443a88948b3716a42cd85a91226178c1a487588be70d142d4c5a913fe1db22f1c1a509ae284c3cb45cd8a6e229c1cb85028b53293c4ff87bc8b370d24425459388020a2a2c4c0d510160af2093c48d02ee03546c681268ae3020c0ed456f9b0e016401d83d68acb079c134434f869e1a8c1ca86be8a0f0d640228ef280df125c0378e308a070fac28844578a6e125c2d6888708ad0fee00082cb811a0fec2818de10502179c165450387f602340ba850701aa0af470a893300da03fc297805887f702342b284910a061dfc0d8844b115205d40f682a1018a03443ba81730d32077c16b867707d60fea2b2c08d0a06056c28345038a06023406a8175092e052c4998d5b0201140e283808d02f2125c27b856f027e159416b850307d62e322b7c507011a15b60bc81728acb0464062814a8aa714dc1c883df172114be1408da28a071a8c49e8219003913de0688ef288af0e5c6a84227803621b20d6c4f71e190236046845700ea06b422b8075011a38ec11385aa88af16ac046845708b9023600085ab0586140c0464507996616aa281c3bf091e16ac225872a883705ec20d44fd834a08ba27bc2191ce113ae203864689d339cc7ec4125872e075c1ae859d0249138e2a18209127913462858d24884f0d3421344bb8a863e3a256c2091a2d117616187a6877f0efc33644559b4a1df21dfc455077e000413fc27f0b55115616185ab077e01d404644518a6a142c523443988ba115211bc26d046d0efe2f383be85970b0c16543bf80020b0c1df82cb93de0b2a1dfc5e705860efa217c1a51bb50efe1df8075188a27bc3c786b50e82107e1f980c2877f0efc03a89ef0f41106e23088f71ac22fb21dfc9c105ea05ec2d5844b13021004262439989fa) (ReplayFast.packedGroup 6 0x23a433d423188ea378433781a100b6017c13382308c430754145461f8ef21a3223ac61f08ea1a5402e806108e111d630f86910d1e017403084748c3f000430f86610c420ebc08e848b00ba01845108d3d07c625a2310c0010cf636c4340461f8c3e000433d461f8c3e23b4337461f8c42187c346462180ba016c3fc461f8d2e018402d805f0c461a7c3e6868b0c3e148c34d461f80ba017c09282e185c21a0230ec0750a65186e29d8e1e8c2316c433a46098da220240b488488c030fec3b3438b86a60d64020838a8be7071463f43c1878210122c8c5911eb9174e0bd89c70c3a24cc2e9444d8942113425745eb926637ba2f4c2c104f5174e6c389708ba32fb46b08ba701b3036402c45c980ea1c4a21ac495096612bc0b3844b02a2030403184348b8f0d2c2e38ad103c2315a2e3c1dd16ed16ae05983fb043d166e2298c808b23005c5c1818684e709cc7754575893e171a151c73d058e000438d40b5816a0a8a2aac48f0c410b2e16586f88a670c1c3e0407f8aaa01fa13dc27b09fb17a438d427b800209ec39e44ad85f212b2271cae503c2319225ac60707f61eea19cca130692132419c447791f21ea222ec1d50375116e2a387a8888f0bf473f444190661e2c03a82c50e7910fe6da84a4885710ac21f87f4885701d4215443f85861dda215c42b0e1510b61428efa8857000416287c8835306a436f442191b60fe651f836d14550fb61d183be879f123c59843cb9a16358c1254229845201947d043a785821eca0fbc66d03ee044c3be83811e050e962468b2c82db05b4391438d871e14ec24485af0b7a1634244847b07ba16346a8838d091214ec5fe438d8a7612242d785bd071a1c9429d83eb07fe15e21c6c38d091211ec2c6853b11990e360928a4b027508e62a38238867b155479b4337821204d2183c2cb0f150bfe5218db285b3218416182c90f3a01d439342af85160c8a144c7bb05821cda131c22d04d1097e497892d0b7908e62668288839317942e989f2835b113c047415d9c1e1f02059c0b3043e057403a873882bb02cc162882c8167057405981ad0fce07242008890839302cc11c815d035a1f9c1ff884b03921ba417a8d9d096a22243118864835b02cc2a18551112e06b41048ed6835b02cc0ae81ad0ff600043de81c90a7a0a141498a0f1b82066c3658262847308e40ae40b382ba02cc11cc00105b21ef20d1cd5d07ca0d72059c1ad0ff600043de815d047214e410b81a30166132426d423991320bd447c8896839308e40e441ad835a1ef417f823982ba14bc12f41ad85fe08e4444815d035a14e42d685a70f620aba17fc2391112267c37442d98faa097a157cc89112108e60ae81ad0a7208e47998864847305740d6853905fa26ec2e2854309360b7416c820910962b8c4da41ad835a219450d8896835b08e444b815d050a14f43118889055e212c71c838105fe06b444842ff8b4a24141f6864b1bc21c62157c1ad16ea22420d6c15d05fa188c6ce888882bb0abc44882ff02ba06b442586cb0ff632246268888835b0abc44883f106921db40d689fb0dd105760ae80010b35057615782ff11221db40ae8075060d05763de82931cb222642f982a9017617bc43c815d11110bfe17f81c8860f1ce444c826d03423c1426d88970992138a17fc1ad0c620a4c1528e5905510abe0d680010f7a0a4c72c85e704c718c4154425f85821ce211cc2fd164e170a0d6c1c9035a08e40bc82c10e720c8c03483fd0db908e60d6877f08c21942108c49f1caa082e19b85c0835b082c4328001035a224472c8d830c21082e0ad81ad8416224410887fb08ae22246ce849f05ea17042a186a309ee06b2108c9af10f1082e3b68897077a1fec10581c88347066c0d1863705021ce20e4c0010f7906260bc8491111636043df416b869639720a9c03f16ad051e25084531e39050621f81c8821b0b0416487aa812f1cbc16186fc811f11747d387aa80d305d41f3808f03fa07cc034828105fe025c60a82b91751025e04781fd02ea0a0417f83dd00d207cc04b837117560ae460b4097811e07f40ba828105fe01a40f98a70811f05d41ee806907ce3094613830706de2aac61481f101ea306415c8bac80d30fac1ee806903fa0f9c140808f021a025c7bd82bd06a5025e03481fd07ba0f9c047877f03e2025c15a8141092e296452d8cc50b7a045c1854141850e07f41f3877f02820dbc0a34141996e05045c0830a828f05d41ee81fd03e20f9c04b8497021a299453185bd07960ae469980ed17c5025e6398c7906de31ea047c17500d20c7c143817507ba015c0fe83e7001a0a041f18fb103e2023c04b81471abe03ec699849701ea075418582e702a616f451f892d149a25544d889cd13d629bc19584e5013a00bc58f415388960f2c29b815319ee0f3c68141538b562c9a0a3c1750502015c0fe83e707ba023c08c8172820b10b421540978362124423b84a8811f05d4157808f01f60842047c1750202043406a83530efe125c0a683cb1cd61cfc473406987ce0a0417f83eb02ea0f741f1812b0502075418680ff011e05540348967004a008401382b9012e04140a3833d1b1231ca0a3c1f903e630c20a0cfb5147d04165b38a3519a6051c220409786e2025c6c481f918f1025e1b881d5071a07cc6194069861a05d41f183dd12f20fac07f808f02aa)) (q (ReplayFast.packedGroup 6 0x268c11589da8633268411589d8849f271412785f114b90c3e2d382ca859f162c2db83df059d0bfe2d386070b4e128404742278b4a327c113885a85930b2c0c689a8856f16e42db856e8567169c3c588dd0c0d0a3e2c5858707be0cd20c7c5a7031d0a262ab8b2714dd09c6165818c84c30ddc515424f938a29742728a34849322cc46384e511bd064e2a485c30aba17040b280c70abe09840c940b1816212d2121ce671b39057e14f815e8483389c376423b893a3ac458d8e7c810310e40404203829a28cc0a841e19ca20e2a034c0691b45027e04f830f0622306a0eec45f08b2216a0eccd87111507164d3807500521c4202dc58b1f59003e02d800e8373016c65e409580b602520d9c05b14a506be02d8d6a8327016c6b7413380b6175a086c05b0a61019602d85fe8053019401481d51ac6336205bcf8d016501960ea82c90582019425a80b7077226bc08640b7805207540e581930582019425a8d0b05d60bd4099406580ca075435b841b016d01960ea802903a206bc16080b703aa00a468582c90f46025c75b816d00ca286c3d441af85820b24162878c8267387404b40b187ee1e52014c0290366075428a4037805a33a40d78f50805b06dc4ab4029836600dc014802d057207740ea813312922ef407681c5016206e20e2c133006e077415c80e9177904ce0d980290c4100b60ea828b187500a601b82b9056a07640d982c90582075411281c51876180c6218bb501e203b460882b30052361c5be8b49049e04cc01686ba80532df4608823b1692022409980290d762fbc1738bfe838b07540f086b703c200dc15c81dd03aa080c0e28c61129203b45de420383c200dc15a81dd036607541478c9483c3000401b82b903c207741018bbd001a2a62101c2031ba62522101c2030632090412182c1006e0784164800d11b62a0c5558249147a02da124c6bb025e24cc5504203806e0ad408284e301e20c7a01bc2c1006e01447e38949040604141388c1901d62dfc124822504822d3c043802912662fe2124c03700a207547e381bb00020922138c20302ce0c7c12442038492000417a81b3058214cc138820301b211da138c03700a211747e34249806e01440ea894903660a3a01bc1d5006e1adc01b8ac10592092407688c1060a3a5c6324249806e2b040ea8105087e0c1201bc00103aa2b046c38b4f058202dc1648db500b20a2401b8c190c562dfc09986ba84070b2405981b30582092429941b383660004101422785b232243f142038366075410180db082e0b24162882b1a9e3a5c0ea8e1d0e25080e16482c50366169c40a8c39040616bc11383d10b9620c47378808844f20541a5865e84070d2c69683a6838b0bfc18241b385820b24162878d038a075428982c1016e0b240ea81b3044e06ec31182851ac61e8c7288db50b8d06ce05b81b3073a20fa0d9c20303aa0a1429e888b0796361c0d9420385821ea416481d5031a260a0e2c2c1059207540e286b71a4a063410189830f5107160ea81d1058a0b040ea82710a6a14f40dd8c3b0ace07143c387890be507160ea82710a7a06ec3018c3b00b200dc6c382c9005a0a240e280b28513180c61d831901e20412138c2c105920b140ea82711a4a06ec0c68ea9016507160ea81c5037630d45a78b7f0d423062138c787038a1e04052899681b30cf418540b783aa0b041648097016e1e8c2cc81d50512025c16082c9016e1e8c22783a70aa61aec2e980bb132502de14481d5088e0e9c14482c90582154c0ea8097096a127422980d9016e03ac2548be1056e171205bc0b7051209c42c887de816f075414482c10592154c04b84b508a6036405b84930ba1036635d8bed1b0e03642f581008aa7075414482c9058205d42a985890f45154e0ea85528ba30754164816d058212d41f883a7093e3674257c7010965111e0bd85d085130b040ea82cb03aa17a4144844b074e075425a809708c612741658515095e0fc43cb86cb088e1dea257c4af09690a260ea82cb0bbe0b0414485e988c2154c3d1428983aa0b2c1448d25031a06ec1d38097093a12a462945df874e0754165844b075e0b042ef828907ee24ec3d545df83aa0b2c16084610f4638dc3d545539c6e025a1d3c2c90aa600041d345999d4612d22a9c2c9058a209a291cc4508e9147e2ce833484ff09fc4a4851f1582366c63d8c5b061a0c8c07c8b7f1aca177c2cc82d3054e244a28fc205129234947a6827a84ff00041028d5904fd123628f870488eb0e9c39a43b98ef60b0438743af8bd214ca04bc10d012d0ca61a589a685c301d42858287043d0b1e37685470dd50a6e0388f10846335ec5e685c080cb133c0e7405f8f2e1aec032874480b7016c163805e80c314dc1c885530a21017e02f83fb00b5017e02d805f0ce20b2403a866280bf0b0c02dc05b0d0e017c33d8075058a199a02fc05b057e1a1a02ec3b900ed016e313805f0cc211d4118866f00ba19ec03a875b0cce1a2c02d8535046e1a7a02ec2a5075e016e02d85ad08ea017403085bd0b9e123430f869480b716dc2d2805a846311d41a0853900b71a3402f866108ea0174030805b0ff21de433d83290d29017e23a805d00be08c4000867b05361a6c410858b17320b8214dc23108ea05e4030805f0a461a7c29e828508020a6c50a46278fca1a6a118c66f00b6017c118866700ea) (ReplayFast.packedGroup 6 0x273427285aa807701bc00180350b7216dc059803d0d6a0922001c5b90b0e16dc001803b03e607f4285805b07c201bc026803c8077000c01a85870b6e169c7cd85150e4a06ec02e8f490456169c0dd8d611b0e0adc01d405d80061454392820d0b4e06ec01a822a800700d42c585870a021b3c02e800311b500f601a85a50079000e02c80150005017601a805183e2236a01ec3530c7a230a01ac0350b6e0f842dc803d009b2bdc7e483db079900f601e81d5006a0f842dc858b0b4a16dc2d38353009a07e40f983e907b6144402e8a2300a21384286833b09d207da02ec5a506a600d41ed81c7007a0ddc31e8a51077e06b43364051944a26844de8a2f01263f52026c5a506a600d41ed804c807b00d41ed803507c216e42db803d049e2bda01ec03d0b4a0d4c026c26114b100f601a83e10b7216942db85a70a2a144c392883f0376087457b8353007700ec1388fdc8077003c2d2875514361d5a01ac00f0b4a169c01d8035007a28d45aa837b06a628fc51c83a30a2a118c2ac8725095606ec4d18227004a01aa01ec0350076003c2d285a706e20db452c8a250a2a0d4c39283a30376089c2b289a8806b00ec7cd8029006900ee0ea80350406075401a803b03e626fc2d28b55030e03a415c89468077075401a81f30b4a0dc41b6803b144a27140c380e90572253201dc1d5040600d6028800f0b4a0fe41a983a31f520f0c134890e801f162c2c385a50b4e089400781110376003472881f903d6208c1b38420801f0894041808700760f6c00782030067243c6eb8420801f07f40f883db001e243c01a805c801f16e42d285b71362243c4e68a3f149a375c0268181065628ac1b58033001d00ee0438079007607f452c403b80f2020c043803b044a00f44678a3506e6296452881f300e501e604180870076089410f803d1f52021c11280830076087c01e81f300f201ce2d284630896021c1128083007600f42dc81451ace01cc69d801104be130c07980a284bf12e476d4145810e0894041803b007a162c2c385a50b4e1b7424d80690dea269c04785090812354c2d540798b4a0c040c38d3b0fbe05145f6403d8b7216dc1f08fc9079a01dc03c8015007a0d9c1f385a50dba118c13588510a160a3210fc5b90b6e373c7bd821f07c2093e7e483cc843f07c40fe858b0b0e141451f81fd0b7216942db85a706de298c23180fb0dba097c0348e35031f0d8410f403b8b7216942db8907031e23fc1a98af707a62404199837106b200ec44e418f86ee243c0fe889c810f020c11285b90b4a021c0c7824f0706361c15b88ff120e18f41ba83bf0362242a127c2250106021c11385a7045709c445742278b7216942db821d120e0dc41bb890111fe2bdc1a9421d8b4e0b242d3837106ee0dec10e8271134508762dc85a50b6e0f847e483cd144e01e423183e70db9063e52c890f1b0e3ea446d809d9f920982043c2251f36063a041c2250b4e021c0418f9b0139020e04380830b4a08742898227044a021c2dc85a50b4e0c3c0c689ad0d6e1cac735422788c616e42c585870b4e1adc685867f1c1908761128087031f169c04ec2cb031d021e0418225010e02741ed8a3f03e615cc147850c82030f6c51f409d810e018c2dc85a50b6e027452c8a3f15ee0d4c51583770c7a0dd446d83bf0362298a04ec08700c616e42d285b70b4e07f404e83d70202233c4618375075618f4469877d077e06b623180690db904062dc858b0b0e163c2d285b70b1a071c5aa83e107d2144410e801b06ce0f9c2858357051a3834231804314c1027603185b90b4a16dc1a98af707a6231c51a833306f601141ac8a390026118c10e8f130aa9021e0ea80630b7216942db835f013a0144043836d06e204047d48a25135207cc1a989c507a6398419985d906b236540098f6f049d0406101810114550276027835f00c616e42d285b7035a0ee4015820311b604040f88a2b139a0dac1938181001f298c23180fb096e12f407a825f14d226444aa8159013a110c00742038ae60f7c7da41ad86be16e42d285b702e207f4467836911860d4c1e98333008a0d6445080131c6a08741b0852905c23ed20b8c5b90b4a16dc52c88db06d228ac1a981871f7600ec31f41018b4a3eec167821c810716e42db80630b4a0c641a98af70716020c6b0810106e205c411589b11f3626a20b8c9eb1f362782080c8b7045622ba041c5b90b6e018c2d2831906a62bdc1c585a70106112c735872b015706b44d3408380de020c2d28353030e08942c785a70b1a02ac0b88fd10406089c17580e91736040456f8462844f16940c383530b7216341c783b08407169c143838d040505c62d283530b4e04fc0b8828704073a5c047830314320d8417041718b4a0d4c13385b90b6e05c41e9833306b2141c27b8177056505c62dc858d02e102ae2d2818706a60d1411285b9073a006c055813f044e05dc10140ab844a163c055439d8b4a061c1a282250b1e01141ac801300761f7c2318f1301571a0c1ce8a1b0155020e2db858b01050e762d285a7149e1e8a041c0830a590c6603185b90b6e0c641e58af7073a0e2a1e5c5a5074f01bc31e439d8632018c2dc85b706da0e741eb83b9045627ac1d388b6877326c445783a783fa3e6a1cec36b06da08942dc85a50c7a0efc1ce822b135a06c4457439d8b7227940d888b68717)))) (q (q (q (ReplayFast.packedGroup 6 0x15e401d83e90b4a169c1a2820f08c6270c194403d89de144a01dc0050052000c0718513000616dc2bc854f0b4a0c3c3948a1b0e7500ce2dc844b097e3e52012c00301d60c8a002c03b007a000c0ff85a500660014461818706a6009446785b90b6e169c728804700360cc41998111118e0f4c335836f1fa6234c4508e3508c603a412f88a50886235a002c0250066233c00280030b4a169c1b488c711b6143427788df0ab61e2c6d1834b011a21aa019c03d004a01044e28033144a071c1b68a51146a296428684ef000616e42c585b70b4e163415c894d07c224cc0798a45079a1444240832303ed00ce012803d008227140018fa5007607542dc85a50b6e169c1a9818714b2143427080331ca2011c00d833302220f4c335823f1fa227844928b3b0c321952020c0050076075401e85a506ee0dc402089bd137e0d4c7e48b8507d20e8c479899513a209642ad8bf480830dc41bd8377000a00ec0ea8025000616942d380330c861434270804116aa289c2778a2f0ab61e2c6d18323011a03e40ae891c808316e42d285b70b4e0d4c0c38e51008e2e1400d833302220f4c335823f01ca276c48f8b3b0c320ab2019c03b007a00ca002c03b03aa00f401280030b4a27f445d89b71f4a00142ec8d9506ee0dc44fa89f7140a2e141f4850d133600c47ad400580060ddc4fa85a506e227dc1988fc9008a001201dc02500760104024851514b1012628a8642807700ec020c51511b500ee012805d0a2a296404e803a807b000c2db85a700820124287896d007a26c41258270807b000c2db85a7031600f2024c0030092010428682068093062c0f78041000637ea020c025000616942db85a700920144035807311b6233c27a84f103de231c46f8251115e0da42ad88c30a661e2c0c38041054e368c7e5407380d608940288049004a000c2d285b70b4e01cc27a84f103de09446e1807914ba28d412c836d06e61b4c512901d061a0d4c0f083550bb2269c1d18325148a1784696838480f3169c1b88a4104b2156c369830d0f1501ce0128051009229640398a6f09f63ea2039c1d50b16161c2a1807909fd01ae02881d500920094039806b09ea13ec52c8a6f00f301e432189b080f3156c12c85a506ee28ac1a98fc907462fd4487406b804a01cc02880491f5213c40f78dc300d629041b88a5c80d7162c2d285b700d628d41b68a25203a0d4c2ec85db074617846fa8be9120e0d542888a4504ea0cac1c3851b13c101ae2d3806a80e7014402480250b4e236c46784f103de237c457806b8ab60196183895280bb009428a8fa880a30174024802509ea13ec52c805114dd0176012805d09e23ea202ec58b0b0e36a2028c55b009f00a413d4049804a000c50289fd117613d41b889f6807726c400185b70b4e094413840258076000c01280490a1a145402788d300a2230c1b583a1118d014646985a506a60ff47ca404f807600940248515000614341d081d500061694028805d140201ac51c404991b626c453183db00b900960128ca1000635641844033800607fa012c04f1fae013c012844b00060c842d288ab0626327c0e240258006169c012831d0d6d0096012803b0006081a012c073009e00cc01d851500f200947eb80fe804b03e4001832103aa16942d380a90652000c01289f112fe281c49f826500c90096024901d0bb200945058095130900962d285a706a6061c1e18fd1025640742ed8df5004a084c47d86c311d501e628a81d500e6009402780330076000c07980ef063a0e8405480790cda01ec1b68a0b13ea28bc4c28157037101ee001831d0b4e027c48f82a70f1901e62d2818701d101ce02780330076000c2d2899b1362267428a825703aa01cc4d1836d13420d4c1e188ef00f224dc0798b2502ae25da03cc0031336095c0b08b2480e7000c1d0404f87b600ec00185a500a2013c4698a0114720794035c36d144e0d4c1e183a304c6242a027c0030b4a017445d88bf118e095c027836b11860d4c1e183a3113a00ac045822d021e05941ee88d680bb000c2d2837906e6287c4fb8353078607941d182631201014645789a306e626b2026c07b10d100ce01d80330a1a26c450c8051097a0132028c50d11b6298c1b981008067101401d80030b6e00cc12883c30a1a0f6c210403387460f7401d800307b6143401988db140a26c450c8a690042022c116804904ae0594087404d91b600940018a0503ca095c4c8815711b6000c5028091036500f60df81ba807700ec2d381bb0006162c2c386b71ac60f7c28a827f0a0216aa01dc3df007607bc0c581d307b61b3a01dc00307be162c2c3820507b60e6201ac5a50b4e0ca2007c5a50b4e269c1a6877c8007000c007803503e61bea01ac00f006a083446d400f8006003c2d3803b007a0fa40268a3f00a20a0430083610b5501462d3818f011d0136001856b0a1900f601d8003006a16e42d2803d03fa22cc02682b5117e0f7c27c83eb1c1a118a026c0350b4a169c4d3834b1186061c01a82b901d2229201ec58b0b0e208a01dc58b0b0e00ec41186fb000500ee001803507d2144c51f88db1b0e0f7c0b84003806a169c001803b0a26236c5378059002600540e68367139a28fc27282cb016500ee01a803b03e6014201dc0030b1616dc01d81fd007a0f84052851100de0a2201ec03b03fa000c2d38a3f14de) (ReplayFast.packedGroup 6 0x8e41ea83911119010e01887f30ed200943d98295008a26e402140458fe6082416e4041868a01043b48a4f0f6601d44f38734808301040078239017222341ca827d0bca032c23a82810225010e4468537006626ea020c3ef07b23a642ae8b23111a150c00380b28067150c2a480b68063000c5ce800f801e007e00f8112804f000c1e7400f801e02340188027111a151c4ef8c9b108d009e018800f011a009c1a0888307ee166c4384031801e023400f87b30ed2069401889131c8e02cc03f888c80631b8c20f8846804f023400f87b310b60d2c26f81a50ed213642918882801f003c046888e801f009c00780310dc6216c019888303ba207a01ac0bf139500ce42d803310a61da2019c01f0a4500c61618026801f009c1618027001e3afc142853d006222342688f310a9602ca018c451015e211c6d280b2801f1da40d2800f1306223422889130165009e00f808d0f65007e00f802580ea003a009c0750025007e000807500521c52009c0290545003e0148734800b135400b821902be073c0914003800a16942d380ab000a000c2d28d591cd50016002800f01ea007c00185b7002615dc002800f01da34c42d38a01135a24a415380f1131a0c8c18a802380de1e32009c00f000a000c0098027004a03c407a8323006a289a009c00f1f660012007c00f14c6004c0078951000a008c28a4013803e003c0018951000a16dc2bb8d310026008e0fa8030801f008c019800f07ba007c00180050b4a29bc4aa8a0514b228fc12c804b0ab602641b48a2b06a603f41d1899102aa3f3c099400f8066008c00f80030b4a16dc013800f0af1009e00f802680670f9c011c0230082001401980fd14c500ce00f80030b6e15dc1f780050b16161c2d285a706461e2c35b803500ae2c8c51585ab0c5213fa011c0051a62004c0fa803300463a3a019c005000616e407b80fb0646298426082fe80470014698801303ea008c07e8dbe80630ae44e44023808200146988013004605fc0fa80030646010a011c0051a62004c022850d0ab207d40ea801f000616e42d2804701fa0c8c0a8803100460d4a018c033006200d447f4033800600d44fa4031803e000c019825900622742019cbf507460fb40194047800a34c400980450a1a15640ea801f0006299c500895114c2242c12c804b02c617d2009c0051b0e01646b080130b6e000c12885a705960b340c681cb0ec501160028041003e162c2c381f50669010e01a89bd05722512020c0430082007c00185b70af2161c2dc858b0b1e16345338a01097e29845288a390ab60cbc1f08356808301045318043800a16e42d2805308c501061af801f000616dc2bc8027800a161c28a81f500b5007e00185a50b4e009c6ac89a713de009c00f81770081007e01385a70b4a000c6ac89a7000a1adc02b801f0c52010c07e80f1011e113c51c895108860fac5304043804e01062dc80410b4e169400180271ab2269c01a844b1a8e023a00fc0270b4e16940018d59134e001401a85b913ea007c4c283151fb6247407d804187d6130200fc01f000900ce00285a70b4a269c01a83530e3223fc0198985003f03f407b801e8067000c4fa80050b4e1adc02b85a5062a3f6c366891d025e377c4b240278b4a118c2d28e6b0b4a169c013860709b2269a013c00500060c8c1f580f701e22984494895107d238d42218a38804b00142d28f928047186c231400f896e118a002c00f000a000c2db829c801f01040078033000a15640018029004e0c346ac802506460f7c079804500463e545338a0104b2010a022c5a51cd624a2013c5a70b4a269c0028033001e0104013804506a6011c07980eb003f289c48e844f003d011e00189f5145216e42d285a7130a056418a8047123a03bc2608e2f144d011e2d380290b4a008c16d812b007501160028033000616942d384031c5e01142318a00808b16942d38033000a100c717800f0082009c0148045008e029c0778a2714c226341e18fd102b20c54485812b0c49011e019800f008200a42d38005004e100c2d28e2f1f6e011604883a301e603ac513892902fa0f0c0118d65025619f44854027806a009c014855900060c3419183df01e6011402182591f9a299a022c00306f22802021c09100a901060078033000a01040218a6107b628ec2d2846306da100c1a98a2880870104007803306e60f6c51d4041801e00cc022804107b60dcc4a34041808a00cc002804100862542022c033000a010421e844300860f6c51c40438b4a118c00185a50b4e100c6ac877d1d6e269a020c0330082162c2c3858f0b4e1634047804307b20d5a020c0031ab2169c047400f8b7216942d388d70082229400788d3087a39ac260817b011d003e0198005000616942318403097a0d4c4618323001d010601988d7008218e445040418082234c00f843b07b6231a020c0030b7216942d380ef01e622841918e331266052c01dc08d1fb500ce01d8033000a000c2db85790b7216941f48041114a234c65f8462808316e42d282d108c6130c079894d06e2251a01dc003000a00ec2db857907d2010402280330b4a169c02388d711a6012446340478006038c2db857907d2142c2d285a7008e0dc45288a550093118c22189c3011d011e2d285b71472118c15c89bf03a60f9400d8b28808b287c51283711185010600180050b6e)) (q (ReplayFast.packedGroup 6 0x5be0458001050a14f40f0801b002a06fc3df8fa3079215e42be805507510036000853d001a076209ec08b08c500f62bc857d007a0c02063c2850a7a1f547598d2509a202cc0b785790a860fa42a880af06160b5402a80c71dae0754142830d0a7a15641128209030a096c507824d1c5a07ec1e48de7027a18bc13c416f89a202cc759808b07be0ffc1ed8365074e0d4c68a8e6b08c6335463684e519cd022e32286231bca022c18580d505ea3674007408b81163794000816f0615022e6f2808b050a14f46bb8db906ca378c10682170615083617a8623001e088c6ce80d483e303ec4d780f4835700a4071419183222c540c641918c46003c24f85b50b8a37dc07c411b830e06340408e2681ab020c0578d9f02f901f6186860700fa020c18680e9013e114c06a40e98936329c0f840d58962273c106407d821603a4038808b092a028435b860701aa01f42df81ab1b3a053c0c8811b001d03a6045822901d208ae0ca81ad135e027a074c08b011e0afc074422981161df41148df104560afc0d8422b815e003c0f8872c8453022c0c08195013e02bc7768df1001d055628580b281d312d452b8160815f02bc0aa8029057e03a403a87a880df01bc7cb405980de0162113c06f1c2d00ce0378032844301bc110421f80de090202fc06f00bd08760378ee082db01bc0b6421380de0b1a107c06f091908360378608835301bc0d4420780de1102102c06f0451070603781c082bb01bc0ae40b380de02ca100c06f0401080e0378eee83ff01bc32b41fd80de3b420fcc06f0bf5035e03780d683ef01bc70741f580de1e620f9c06f0b5107c60378e8483df01bc22441b580de06d20f5c06f164d0796037836283bf01bc3b241dd80de24e20e7c06f0cf10736037869c839701bc34241c980de0b4a0e3c06f10ad06ee037887c837301bc3f441b380de21da0d8c06f0f5506b603787d0832b01bc415418f80de20ca0c6c06f1079062e0378758831301bc3cb418780de21020c0c06f101105fe037884e82fb01bc424417580de1a9a0b9c06f0da105c603786e482cb01bc376416380de1ac20b0c06f0ef5056603787a282ab01bc418415180de1cda0a2c06f0cc904ce0378760825701bc3b8412380de1daa089c06f0ea504460378894821f01bc3ed410780de2002080c06f0fc503fe03786cc81f701bc38740f980de1c8a07bc06f0ecd03d6037872e81e701bc3a240f180de1bda077c06f0d7503b6037870481d701bc38e40e980de1cea072c06f0dbd038e037872881a301bc36c40cb80de21aa062ce4b0b8902be014806f015e224c39d80b70bce01346ac40b7963a170a057c06f016e02bc3d440b780de12ac279887b05821cec2e282f51d4a185444d40af80ea00a439d404d80de01d414380a9050202ac0d28943009902ae03787710a8e1dba054c45b0a65029e209800e80730b5c5cc400d9b0e003401c8e4480a3123c02840a58bde003a045c0211a71020e249808280fb125c038814f0a7e011432c8ad880cf11ec00740479aea003a015c61d09f900860ba85b102e500262d883e30616002200fcbeb0a5e007c0108029110900865f5801f06a600042978179092212ac112812b061a022c28a8c23145a01f4022860d0c1617746fa80471e222d940448067005600846238d6915e1011e5168d87008e09145788c47203a3272045c08d0312361c1bf4059805201640458beb003e02746b987230e7639bc394408b80b20a940458923134d022e152805901160294225808f004e38fc3be40a580b2029429f807107fa0edc5e740a5854a0164045849100aa1e2c3be834d014a1df420e808f06a60fcc2278cdc814b022c02c82a50efa0d3424880550f160fbc59185ab083a0cf41a9830907ba0f7c5a98a170889022e74b82bf0fa20a9415f8e7b00b2022c3c588f9106214e42e18f470065022e046853d050638e4308405980b20a94045844b08c21a640538029014a024c7018ddb0e45029e4d3808f06963adc696877d08ae003a052c0930049022e15280a502ee1d1c0838f7b011604fa052c77f01aa269c052800f011e113c75b869908ae1df2052c77f01aa269c05d816a812b0a942258461193e269a02cc2a50ada11e44d3817709223a5c18280a5069601642d980a7054a01e404a878b11f2388a053c08f0812112c307877c80b3011402c861107762832052c56d060a11e40bb8491098e029404c804500b22fc45018610814b15b44d3808f089e0d2c6cb8caa814711b428c85c0813f17240474003800621fa04ec0031041026600185ce812b000c15d409380062e72048c003174502360018a6c8117000c58c408780062e02041c003166101ee0018cec80f3000c2e5407380061532035c0031a55017600188a280b7000c61b40598006192202bc0030f61015600187ae80a7000c41c405180062882025c00303290126001865c808f000c1234045800616f2020c0030b4500c6244800e804b000c759877f1152124403481b11c1a0a840f68d770eea034406287b103be150200fc00302f20a6c695891718a9003e00783fb003d003e00780250062044c2978474806300943d98769006210bc42340318062209c15f82c50f6601d439a4031800600c43f98041111e003c24b854d111a01144f68768808b000c24b854d050a0722021c0031de9010600780410086) (ReplayFast.packedGroup 6 0x3a048c2bf0301021608e825904e901a60268c4500ea02cc0348065122501a627380b2804b3114012404d809a00a413d8145044a02cc1868192809b0004059804984e2244a008c24d01e500260bd801100ea179c0048d5904ce270417a89c302ba01242e2849b00be02fc07e897502e501262f38009002201d462281c101a23564143815d016e01342aa818d07e60e9c4fd40118bce00240008029041e05d2004c49102f20024261801107b20212008c0bb1e2212440bc80090986007c02b83c71ef607b2004c069017600447888179092200241224011817601241f1808502f212440a583dd1666112c12f801f1e2201e403b8011012204a2024c491017605e40a5801f1e22130c64c80111bc2357c02442458646011412282ae84ff151c0bf426f84ae019a110c221036508ce4a080ae846303e407889fb02e908b60538257086504be1be883f0165017e097840100be06c473f82790b85017e04c812f00be0624015802307de0ed434481f4825f00ac011812f091e383209bc0f30b6216b4126412f8d1206240ac834702f604da028c5c3015209e429b899f00a2058207ec48f0eb900ae0978099005603f402f818902ce0e941a48159076a0fbc09bc4c3098a2924128412f8056026407980fd031203bc02f8137021219a41a48e1106fa11a4128827481fb00ac07e85331656059c17d8bb7062e150c133861a81fb0264079826f0ab203f40778bb7015214dc0198209046604bc11840fd81fa08b413e42798a66150c054854904f109f62998bb71782150c054827981660994003422d845a2a9c0b0422d813203cc01580fd0a6609e40b3827d02b2118411684c507de00140548ec884fb3ac425181b084f30264079823185f63c8207ec02b16561aac07e835b00f100ae18680ef096a05a4118816104fa0a246f580bb00521f1c031827f005609e424f88d912f611bc22584eb02b109e629d84b500620a3403383d304f23a9a146c265027509fe04c827f01e50a2607784b5013203cc6aa8188850b00c4132827484fb0424118816101de12d40b4809901e609f412380470062056413a800f04ca101c2d082790276109429981311e421ff417a820905e509fe47084b484fb03bc25a81690212062413e83f11a6d09f602384b503623a0470c4279814e3a02094c4650251003e23e800e84eb11fc007426b8902003a134c483001d09961cb800e84c70e7c00742618726003a12fc4a7001d047e08f800e823b0474007425b8832003a12cc48b001d095e243800e84a3121400742058b5e003a0ccc53703310726269834e832300a40e4418580ea0a8a092c225040902f62a4855e8133049429981850a86026405e803d1ab90266092853302c214f40c8800f01320494299800d004608c617c84b51c3a06c20c8c1250a66003401182f91cfe06c20c2c1250a6600345db8022824b15640c28125015e02a40c880b313fe2f1411881f48323156409280a9015e35ec1be84cd030a249c4dd849b02c209440aa84891b9104960c285390672062412b81250321061612c80af0a7206140198209042e0b740b0418584b206140574259801e151c6bd8381193606220c2c259096a0d040078159081606140c84259801e3b9c24f80af124202cc12c85430b81096679b8c8902c1095e2ac85430a9202a45fd80b284a306242ac89df0a863cdc054424f896a093c25081b0849f14cc25a89210166133c127800f08261732127c3f712b606c2126c0af13da0582124c099001d061629c8217006606141be847302123d2c177418583ae0d7426782f50237382c05940bd815e16c40068023099a092407780bd0412046c007898f031201e404184b502d23a0446c411b801a092405780230a7a0e3404c811b00fa39bc0ac40bd801a03bc26680230a7a00f417782eb02120a4417d86690b0a126c05e824d001e210c1c68099030a12d40cd8e930f8d09362d88d9d081612d42bd8158849300f46a689e9001e003401185b10a7a015c123ce750969090675581b0832326ec0b0416d854a269a0aacf77125623e209cc53d007a0a9435b82830272042417682ef0522082410b82a9015e066c76b8e410a96055209cc13900c60a4c7468250823705cc08d848502fa121c0c6813d0482062405f82bf030202bc0b6824703223a840c54247815e05fc2a385c305ea1f5418f8167066e352a120c2410316046c09e81890b76085c15f8181001a05fc01980290b862ce407c424182e6046c243818d027a062405f8ea10311046e08d8239827a062208dc173054a05b43be82930472063405f811b02fe0aa40cd824103160a046178f3b015d09060c680bf1d41046e4e1811a84730a4c20985e70472062c12080731a5202ba120c17d02fe18540c342398bce05f40068187040305fc2508eab1c2608042a18f37015d08b62308b82827b01d409e4229807a1fb20b1c16302d2044a113c02901d5088e01480fa841b0bf408041fb844e03ca0f0c2bf0359076615f80fe837f06240d2818a830b1df45a089a682df1334509877c827b00a407c40c78052054201ec309001b0a146ac82851b46031c006808b050a14f409e835302de118c01e416f8a7a10b46f28569018e144c09e808b0a7a0d4c00683a706fe011424c82851b820f741ec8d0b0eea120c2ca851e827b14f4063816f001a0a1409e83ff0079))) (q (q (ReplayFast.packedGroup 6 0x15c07782fd00a100962998e0b0166017c04c80f300b60934267805b02c2107424883a3005203b470382dd1376009408482090a86008c28e805306fa0512029c05300bb1e7c0574053802e0584553810900a60bdc2038981001d014e0ac801702c22a9c0848d1904122edc5e085430166133c28e837d028500fe01f8017008702842e2403f8922096424f803f00ea031a01fc49100f6096201cc0750445006e03a8226802f014c001805b010a024c00b803900da3b2c00d803f0c0e037c772849f01be12542378109108a04540b38ed3018100fe06f81a5037e12d424f83f10869006e0018ecb007201b402d83bd00a600fc00d808700ba13740d2804304e1021e01c803f1d96024c04281f5069a024201cc0170072037446040398006021402d83bd0a6a16ec00b809300720774094808f05ea10442378109108a0bb40b385a10c5a045c04389988073000c042805b077a14d42dd80170126047401c884502ce181c043c08f094238642598b3507ea020203dc49f0c0d005e03d800300b60ef40428ecb002e00e40ee808f1052042472940178006016c1de80170a6a024c0fc407b802e16ec001805b077a36f403d811d013901ee04285a11d96000c02d80170b76024c029807b010e15fc0ee846f12360424734407b8efa181c4d3897b081607a4213401780063b2c02d83bd002e133c0368cdf007e084400d4017802e066c48980b2802f02cc02d8003077a129403d853500da005c046803f0816277400d897b0522090a00dc05b010a181a00bc01700361354095408d80b6014c00183bd019a134c30984b500b6000c03683bd0482127c2a1851106fa34440d8408785220cfc123802280f7000c04284a50166016c0498053011a01ec3c5891311fa06fa042c05b010e026c02d808500060ef4085853500da077c0ee829308da0df441f89dd0165026e02d800302b607e2042c093010a000c0ad40858126016c7658e81036207d46a3815880e70004127405b9d9601cc02d809b017202140948059022f0bec011407380b6026c039849102f2000c45482e5108a04fa039c00300b6026c05c8025092201cc03484cf02f2045c0a586770b260c8a0a5c49100e60f8c1f5828b0a3a0b9c710414588161df40a1c34d084e1d0c1d9412b803a08642b841178922000c17886c50172021408b8003027e34fc095413f892205e403b814c82570bb417a81299cfe023a08bc49102ee2112042c11d00da045c178852704be021208bc11d0922168412f800e8173000c34c844b017201b42a084910802097c25f40b98172016411c40b980b202e40d88075005203d205cce3d015d014e0298003025201d40fd409b800614dc09f405380a6026c00185b100ae14dc01280b88137014c0bc831f0006026c17a80ab0b85026e029849102f2000c0398699089623c2030c12307ee04aa029c003022e0184029818a80c3000c0a180610266185c03080030135045e00180610286045c0c58133069a026c696414380c2000c099812300da045c0c58e5b01ed01860018061010e056a094c003017300a407840618006044c091808700c239d403640618006062c08983bd0a6a000c091812b057e03cc03a827301e101762648210807f16c401f80b300ae018201fc03f019616c402b80b8807f01b402d805d05b2127c2e282f5007d018600183bd099e01b416c849f00060ef4105806d05b2127c0ef846c80bb000c099806d00ba016c41f84cf05b20df424f8129034a11b42bf84dd068a01841d34129800601740a984a502b100fe05980b9007e032a05cc2d900da127c490403f8166000c099861302b21fac0a1803f1189010e036805300ea12d424f80430a6606244e980751d01010e03a815900da102c021818900ea12d40ac84590c1d01b62d8806c813b096c131826a811b044c309802280f7048c30984b480db09640224039892a0474053826b02be18b413180cc804f13343e2838118be061a001c003003e0c240018039004e101c48640278006009c1758291101a02740574027800601b408e85b1011a082410b80af099a009c03d403980721fbc17582090b62000c046806d023a04a405781091a4613342928ed706fa09fc1fe80b8825302bc2058ee3019500e601c80028233161407ec411013d01b6001817700d901ee290898f04fd01b60018491029a000c0368039853200e2036c00305e208fc69f803980b20262001c087000602bc266803904b20474036803d05da1684135837d025101b601c806d05ea01ec4c0808480f700e408e83e3008e07e2036c039023a0bb42d080fc800700e412c8002807300e4036807b042e22c4177859f05ea00f43f881110a8615d203dc087007202bc03d800d007a364404c81190702024208cc4cd025101ee057808700da04440bf8381099a052c2c189f880db021c03680af00f605f471e81b280f702bc508818714221564100406d807222c42cf8b988073042401c802902a2021c0be8145015e01b45cc403980f600e404c8119015e133404380af0526052c5088547102e061a0a5c7b90375046608c8d5d0a862dea08cc2f51b3900e603d8119071200e4057849f0cd2249c000818e80f70424006807b0296060417d8e7f030d052e006803d028a02bc1148d5d0132150c5bd8998828b0e042388793036504a640382ee81fb096405bc26b07c6) (ReplayFast.packedGroup 6 0x6c18684290382039c211802f034a0674206840f039e043431a8190803300640078013001a006c071827103c5006600d800f002600341e28009017a03b2009c019002e004c08880cb0376245405d88c102b9006600c801b0a6500660658019002604440fb89150375006600c800f004a00840354025820e07bc00981110032125c6448e07021200e200dc001001d004e00980cb016a06ec299844f043d0066027800f019605fc00c8c450222396c0dd4019819605fc00780130a660d1c00c810700ca039c59080091669006600b8165011a06ea007c00f040e009400c801b038a0a9401d4025857e006e05c8019003603bc03a86a48037009400d8022804b00ac012802900ea18cc07a4025805601d4012800f00ba00a405080fb13762f0468c8aa70a8602cc104812d1f1e06d418b405d81762304015c0190056126c3344025804a01740388019007700ec319809e80e302bc02e8547001e01d4075807101123b1c08940718a8e26ec0d64025813a269a00cc01700320a9401289a680a702bc10484bb016500e61328537050a09ac2ce8502804b003c00c80250072028415f818f0226278c0c08037806e046a01cc0a1001e009400c8039031e170c2a185470a9219340578bcb016500e615f8018804b078400cc019002e00e40b04019804a01d400c8226806f170c2a18547006e0b7201fc265130e001a00cc02500a60b54050800f027a00fc03a80291c9e038c0cd834d003214e4119403f80ea00fc038405385aa0094050800f00ea00fc0298071836a0b7c18b810902ce2e22029c00f00ea00fc03882df021232d40a782ab122100de05782091231009604c8023001e14cc68c820905ee056416a81fd006e17144dd849b0066009429b877c806f008c01f800f096a14cc644827d00a60622007c00f134e00dc007809b1a9206c204dc2bf001e008c04d81ad006e028435b864d0412030426e8c7d046503060cd81a518d6044a04dc00f0046009c00b809a817b09c474f40378696003c4d3403199120b62016c1a1131238440978232801f01d401481ff00ea00a4007802d002e03ec0698e4f00ea1b0470381090a2d00b603a802901d6003c07882fb0d4a171424d802d01f62d0c38983c50bfa0542016c2971c0e25844cf8109050a02ba007c0750052038c07582fb004e14f401b80fb003200b435285c505be267c24d81090062096c007402d892e01c4069814f02120b7a00cc075006e006401680f9069a170c16e85430412076c119819b1c9e3e62046c0bf103102060c68081011a39f205bc12104d502d602c8532812305f40f980c280cf0d245c9405583c20582025c5b1005235f4383832c807b000c013800d04260152005c027007a002c6ac8027001a09440348249050208f412f82eb0cb6130c10d83db07b2145453980668017009c00685b104a201a42d085970b3e0244140804b04be019c1f2800a81233564013403d894a009c00685b1007a167c5cc80c7016a024405e85bb01820eba05ac59f004e2e6414f85a1019a16ec05b80b50fa903361258b110fa902f62d88027094a00f42cf8b99001a031c2cb85a1009602f404885bb04960ba433f82688123009c006803d0b2e167c5cc85b10b42012c05e8090818f02bc2cf85970b420034140804b017a02442dd8c05075d0306057854501650246033849b0cfe024205ec0af06fa0f941f0850903d635ea048c1eb0b8100f6013800d094a00f40888027001a06ec013800d0942387417a83af0502114c18d403d804e00f405784cd02a901560b88eab01c900f600680030b6214e410b86370baa099c1408045067a00c40e880b30a1e1c6430180bd04f5009e04480c1004e015403e809100ea031c01e8d91023e04243f582150532015429e8003019a02ec158819b047e06dc00e80d501ad03360668915013d035601883ff04c20f4a048c0c1015e133404c8091080e34d2048c0c10112009c02a807d0c0e000c04c81d90132024406e8f1d02d2126c06a89a681bb207c0e240d5827604d40848268812311644d3407d8112009c02a80c10006029c12b80910132020c03e80d50efa03fc04f8139017610cc2258ce28123036c013829904ae029c060843705620d140cd823280ab094402a4027804e042406080af011200f404887eb041203740708181007a1fac10485b101c239d40be857b074e285a06ec0890b6201e4013810901fa077423740cd81a207146f582d88123026406080af099a317c04f4027818202bc044803d1b220bbc04c82090122020c01340918112000c01e8d91013202440b589a68183022401e85511ab9022618481a3015e081c2a38089099a35ec2e0837d0936055404385a1023209ba044c207015e1334001822505aa151c7bb8d7b0412030404c81d90ce605b404380bf0552069c0cf85c305ea0bbc084825d026a1fe40ab83110112072c0e18b6f0ac1030614c81548173056404ec0750355026e14982a5057e044c01d89ca8127160426e4091857e00ea046c18d017e05ca043c58105220552042c53b135501ee25a83f70a65017e50b80af13fe017c22880b280db03cc4fd80ee80bf080c118405b8046045c4c0802a80af019474f853280a30b54079824d0a6e014401182f9154e12b42e2829708ce09f2028c0f305aa093402884b500e613640ac405185aa03cc1268537026e)) (q (ReplayFast.packedGroup 6 0x24c15440298002016a012c0030002003c04784a308220d7c010800b00fa07ec0ec8293034a11b42e0846f014616141be8543015e1324154851d02620952010c001001e023c16a80a11cfe000416a83050142000c007808f00421184012849b008e1c340a040258002010a010c001003f023c70e8606801f000c000802900ea353c3898707001e029c7938e1d02a1006600080a080230614032400f9cfe03d2005c00100a9002630380018006179c004800103ba3f0a004c00103ba002c0078107085606e41fb8ee88003002c00780090002006400f802500fe02bc00882931cee000c03f80af014e029405d82a9019200841be8d7b034a02aa012c01f0032003c0f9802b0049007e00180a712360d14004801f142e01fc057401f800600640ad401b9f0a003200cc00b001e007c00c81f306920ed426f802900c6285c0cd801b020602ba00fc2051b72000a005c01f0016020c001400b8016007c00484cf03ae3cdc2a18003002e033c00185c10b86077417a8257014e098c3f786af1b79002e0078003015e00bc00581bb02fe38f4053400b815e000400f8099001e00bc0dd8293001638f40bf400b8002026400182570016066c15480bb12e610da017c0030a8e170424d81dd001a0df46bd401f803e00ba019c59b03520ed2012c1bb0b36044200fc001006a007c2cb8001001e0c340128e1d1d56114c70c859b05ea055c03083f705d60ebc0e68065041207540d7822e804b00040d880f7034a137c01b8345017600ca00fc001001e00bc01a801f0176015c01b83f70049007e004802f0006005c2d88aef00660d141a88a17015e133c002801e806f0004007800300ae0fdc2ae8ea100e602a2019c0031a5e02942038032806b000c25a8123034a293c75084db068a02ec2bf8d2f014a00ce2d081dd018900be0078017006607cc017800f002e00d401581ba806b387425084ae8067079407b8123000e12cc3808e1c806306940df80b100d900ae007803100560052018c123005f02440b8402b804a019c2cd80e4804b166c07b401f9a3a36f4020400f801e002400f850b07fe021200fc0090006003c365801f015e20fc1be826504420774688401f8006022c00082711305006e0f881508033061c0be89af021d004e01281b0801f003c0094015830e166c0be400f8012114405781d50002000c0458eb300be00644c14009800602cc00780af002a0024045801b01ee194c091401b8002003c00a8009016602bc001854b0b821acc074821c80130054007855703d6006c00a800f03d602bc00480b30002007c140853f1e61007e4c1806508d601842ae401b880a07cc2868d02802b00244e18068801f003c0598367002a14dc29a80690a1a10140f9801a802b000c00a801f0116124c36585ad0d260662012c4b5135e058200fc01500d2003c1b3850d0166007c0ee82e30049007e00184930072099400f89330a060fac26a852b03a61dd4082402599ea0d8449081ba803f099400640158006179c00a800f06ce14340f984050166006e6778361164606ea00ac0030bce002400a82871c7100560018009050e0a740068ea503ba36ba007c00309a60e6c00f84610392003c288800307be15441f581f30a1a00340ee8cfe801f000c00f839b09a611840e4801b082a0d0c00a80b30a6a14e41e081f30a1a01dc5b88cef057a003a00dc00307ce0f6c006864703ba14d400d401f8736134c0018415003e0d0c21885bb0c8d008612b80b6803f0d144ff80b2803707cc2f14019869206fa009c02901ea0544101859a801f0d840d4400d814e09ba004c04d01660004001808b0091001e09184a101ed000e00d80030362001c001800d0ab203cc00980ed04da056400786330ac6002403d4013801e004c03a80030362056400c80090c65006600181b1001a15640ac84b51d02005c250844d01de1704058823b04f1004e001807502b206c4204800d0ab2001c0b080510d7a0622003c00f0006000404c40038032000c00f842b09b20402001c007003e000c01282d905260aa40cd800b0816397426b8d348007000c0578007003e003401e80871c26151c0e385c1017e127c154819b0015000e0018007001a085c29c80331d5617040e380e5093e02fc005819b1d3d001e003801f0026048a003c1a5003e000c006802105b203440e386b91c263aac05980af0a86133c14982a90056001c1be8d1304c900ae001801f054a003409280810f9a28c411a4021800618ec0728409003e05240b884a10305007e010800f001a156403489c105ea036400f4021801e0024017800f00123a8200cc00f005605ec0108025054a00c4129801880630a54010802505520694017c1330c6603da015c021001a0b6417e883713760b7447c80370166150c10480af02fa3e3c4f18122804b000c007800900dd00860128003052a004c01089af006a0392012c00d05fa20dc4dd82dd11f2014a010c9af038d004e00182a50266070448a80f68007004c007852f0005007e47c80ae8007004c001800f003e0a94014815101f626bc04b40198052025c31980e28027005c0098059122602cc4c184df015e0d2c1d38101041a00c401f401380b2069409984d902450036014800f002600644e1800f001a071c73581e705b1003600c80211cd60032010c013001e270c00c400d8026003c1a5800d1d66) (ReplayFast.packedGroup 5 0x9800103ba19a400640018002004c0028003000e01f400b800b0efa00241a4800507e200ca005c003000201f40028075094a380406d80a4800f003c00580150006029c00c891b068a137c13881d5000a004c0068a1713fe137c05780b300360be42e281f30022346c003401980020014009800d0efa0d246d28a1709be02cc057827100360be42e28031000d00560008015001e1ada00ac0750002001400a801900361154059401b804a000441f850b01420c141f08cb6802b004c002800303e600541a48da5142e0eb405980af06fa14e400d4019800200140b780ae8027004c00b801900520afc00640199c76000a009c00f000a000c00c8127002600a200cc09900270014000800300b2023c0ec8021001611845d78018801b00140008003013e06040068225004e004c3278195007a003c01a8021012a006605380ac8027000c006892300020034013822a801b000404f800d002e06b400989af0329004e01c800d8002044c002818101fe003403a80eb046e063c1a4802c801b00040028181001a044c01181a50006000407f800503023a54104802b0002000c04f85a1014e39fc251803d115a20a2006c001013e193c0ca4005804a000400680050026027c2fc86048027003c15f8018800b000400f80030926029c009807d005e01d4252819b037a17b4357801d000a260c057402f80020034004802f011e114c70c402f803e00340008019001207640018001002601f4053800d003e124c012816302d2027c2fc84a112c6297c19f4019801a007c00084b501de008c0a381b08027003400c800f002500661528001006e003600f8003000200bc0138019007e0a9401d800d07c2008201fc02f001e026201dc001003e00bc01382bf00790066000802f004e0c1400f8001005e009c1f3803b0042009403a80190a2a32da010c021001500f6000809f01fe2ebc0d6403b805e000c000803b050609dc02580788077000c017853f0bed00be007802f003e00a42aa81a5000600ac05780030002023c2308493014e128c493878b0a76100c35583e317f900be00081fa803f00bc00f803997ca000a00fc0170006007c01c8197002500e600184ed013100de047860701423872017c001002e000c24980250a7e028418287a5008900960128017000600bc01b809917ca004a01bc7d9000500d6000809903f500be012801f8002005c05082a500b2007a012c003001e00041af8021001601f40fd8029004a029c12b81a5011e00ac30384a1005e0cfc15484cb099a02ec05980af045a01fc22589cf0ef900be00780290b02160c69a402b88c23c8c48180bb068a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30309 : (runProg 6 (evenMask 217) (s30309,get4 s30309 0) p30309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h91 h94 h100 h103 h107 h114 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have good : Claims4 f s30309 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5584 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1018 u92 92),Z6518,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2064 103),Z7367,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3443⟩,⟨⟨(R u7 Z309 7),Z5820,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1219,Z6726,Z1219,Z1219⟩,⟨Z2346,Z7639,Z2346,Z2346⟩,(R Z4415 u124 124)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6074,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u63 Z1569 63),Z6870,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2661,Z7847,Z2661,Z2661⟩,Z5084⟩,⟨⟨(R u1 Z814 1),Z6308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z7137,Z1879,Z1879⟩,(R u57 Z2946 57),(R Z5343 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5627,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u69 69),Z6604,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2151,(R Z7459 u52 52),Z2151,Z2151⟩,Z3505⟩,⟨⟨(R u1 Z398 1),Z5958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z6777 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2407 63),Z7714,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z4904⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6144,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6890,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5139 u107 107)⟩,⟨⟨(R u50 Z877 50),Z6370,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R Z1922 u69 69),Z7185,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2963 121),Z5379⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5723 u107 107) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z6650,Z1114,Z1114⟩,⟨Z2200,Z7534,Z2200,Z2200⟩,Z3647⟩,⟨⟨(R Z461 u12 12),Z5996,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z6816 u52 52),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R Z2503 u128 128),Z7787,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z4971⟩,⟨⟨Z683,Z6192,Z683,Z683⟩,⟨(R u65 Z1704 65),Z6928,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2821 u114 114),Z5198⟩,⟨⟨(R Z915 u114 114),Z6424,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1962,Z7259,Z1962,Z1962⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5772 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z6690,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),Z7600,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z4115 u124 124)⟩,⟨⟨Z485,Z6028,Z485,Z485⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6851,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2613,(R Z7810 u52 52),Z2613,Z2613⟩,Z5032⟩,⟨⟨(R u7 Z722 7),Z6252,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1773 36),(R Z7007 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5275 u124 124)⟩,⟨⟨(R u28 Z978 28),Z6474,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z7287,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3372,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5606 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z6532,Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z7381 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R Z5830 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6749,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u126 Z2382 126),Z7657,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4539⟩,⟨⟨Z599,Z6084,Z599,Z599⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6877,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,Z2665,Z5107⟩,⟨⟨(R u1 Z830 1),Z6328,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1895 u39 39),Z7148,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u121 Z2950 121),Z5348⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5634,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z6618,Z1079,Z1079⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7484 u52 52),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R u65 Z418 65),Z5968,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6788,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7771,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4921⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6154,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z6895,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2761,(R Z5155 u124 124)⟩,⟨⟨Z885,Z6382,Z885,Z885⟩,⟨Z1931,Z7195,Z1931,Z1931⟩,(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R Z5386 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5736 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z6658,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2213 u59 59) u171 171),(R Z7550 u52 52),(R (R Z2213 u59 59) u171 171),(R (R Z2213 u59 59) u171 171)⟩,Z3663⟩,⟨⟨(R u76 Z470 76),Z6004,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6824,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2507,Z7791,Z2507,Z2507⟩,Z4983⟩,⟨⟨(R Z699 u94 94),Z6208,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u50 (R u36 Z1724 36) 50),(R Z6957 u52 52),(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,(R u63 Z2830 63),Z5224⟩,⟨⟨Z947,Z6434,Z947,Z947⟩,⟨Z1968,(R Z7263 u52 52),Z1968,Z1968⟩,Z3318,Z5514⟩⟩,⟨⟨⟨Z269,(R Z5784 u124 124),Z269,Z269⟩,⟨Z1193,(R Z6702 u52 52),Z1193,Z1193⟩,⟨Z2310,Z7606,Z2310,Z2310⟩,Z4211⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),Z6040,(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1490,Z6856,Z1490,Z1490⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7815 u52 52),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z5049 u124 124)⟩,⟨⟨Z774,Z6270,Z774,Z774⟩,⟨(R u36 Z1819 36),Z7018,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2910,(R Z5290 u124 124)⟩,⟨⟨(R u28 Z987 28),Z6484,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z7294,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3380,(R (R Z5557 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5612,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z6580,Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z7409 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3473⟩,⟨⟨(R u7 Z340 7),(R Z5845 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z6757,Z1235,Z1235⟩,⟨(R u126 Z2390 126),(R Z7683 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4623⟩,⟨⟨Z620,Z6100,Z620,Z620⟩,⟨(R u28 Z1612 28),(R Z6881 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2715 u100 100) u114 114),Z5117⟩,⟨⟨(R u65 Z849 65),(R Z6342 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1900 103),Z7158,(R u103 Z1900 103),(R u103 Z1900 103)⟩,(R u121 Z2954 121),Z5366⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5648 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1099 u54 54) u150 150),Z6628,(R (R Z1099 u54 54) u150 150),(R (R Z1099 u54 54) u150 150)⟩,⟨Z2183,Z7494,Z2183,Z2183⟩,Z3547⟩,⟨⟨(R u65 Z427 65),Z5976,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R Z6804 u52 52),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7777,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4935 u124 124)⟩,⟨⟨Z657,Z6168,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z6899 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2770,Z5167⟩,⟨⟨Z901,(R Z6394 u52 52),Z901,Z901⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7208,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3157 121) 126),Z5393⟩⟩,⟨⟨⟨Z141,(R Z5754 u107 107),Z141,Z141⟩,⟨(R Z1128 u94 94),Z6674,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,(R Z7562 u52 52),Z2245,Z2245⟩,Z3754⟩,⟨⟨(R u76 Z477 76),Z6012,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1412 28),Z6831,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2547 121),(R Z7796 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z5010 u124 124)⟩,⟨⟨(R Z704 u94 94),Z6218,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1756,Z6976,Z1756,Z1756⟩,(R u103 Z2854 103),Z5243⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z6446,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1973,Z7268,Z1973,Z1973⟩,Z3323,(R Z5519 u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z5794 u107 107) u124 124),Z293,Z293⟩,⟨Z1198,(R Z6712 u52 52),Z1198,Z1198⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7614,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4263⟩,⟨⟨(R u76 Z577 76),Z6048,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1498 u94 94),(R Z6861 u52 52),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2646,(R Z7828 u52 52),Z2646,Z2646⟩,(R Z5064 u107 107)⟩,⟨⟨(R Z783 u12 12),Z6284,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1825 36),(R Z7029 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2920,(R Z5310 u124 124)⟩,⟨⟨Z1002,Z6498,Z1002,Z1002⟩,⟨(R u36 Z2041 36),Z7323,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3386,Z5563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5621 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,(R Z6594 u52 52),Z1067,Z1067⟩,⟨(R u121 Z2126 121),(R Z7421 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u7 Z344 7),(R Z5866 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R Z6762 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2396,Z7707,Z2396,Z2396⟩,Z4711⟩,⟨⟨Z631,Z6124,Z631,Z631⟩,⟨Z1640,Z6886,Z1640,Z1640⟩,Z2731,Z5123⟩,⟨⟨(R u65 Z856 65),Z6356,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z1908 103),Z7173,(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u121 Z2958 121),(R Z5373 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z6638,Z1103,Z1103⟩,⟨Z2188,Z7518,Z2188,Z2188⟩,Z3585⟩,⟨⟨Z436,Z5984,Z436,Z436⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6811,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2487,Z7781,Z2487,Z2487⟩,Z4948⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6180,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),Z6911,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2807 126),(R Z5185 u124 124)⟩,⟨⟨Z911,Z6408,Z911,Z911⟩,⟨Z1954,Z7222,Z1954,Z1954⟩,(R u126 Z3205 126),Z5400⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5761,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1139 7),(R Z6682 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2253 36),Z7584,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3825⟩,⟨⟨(R u76 Z481 76),Z6020,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,(R Z6837 u52 52),Z1461,Z1461⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7803,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,(R Z5019 u124 124)⟩,⟨⟨(R u7 Z714 7),Z6236,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7001,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2878,(R Z5266 u124 124)⟩,⟨⟨(R u28 Z972 28),Z6462,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z7278,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3351,Z5538⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5809 u107 107) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1204,Z6718,Z1204,Z1204⟩,⟨Z2334,(R Z7625 u52 52),Z2334,Z2334⟩,(R Z4305 u124 124)⟩,⟨⟨(R u76 Z585 76),Z6060,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1557 63),Z6865,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2656,Z7834,Z2656,Z2656⟩,Z5075⟩,⟨⟨Z800,Z6296,Z800,Z800⟩,⟨(R u36 Z1833 36),Z7064,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2928 u128 128),Z5336⟩,⟨⟨Z1009,Z6508,Z1009,Z1009⟩,⟨(R u36 Z2048 36),(R Z7330 u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3415,Z5578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5598,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1020 u92 92),Z6524,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2070,(R Z7368 u52 52),Z2070,Z2070⟩,Z3445⟩,⟨⟨(R u7 Z312 7),(R Z5821 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1221,(R Z6729 u52 52),Z1221,Z1221⟩,⟨Z2347,Z7652,Z2347,Z2347⟩,Z4453⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6076,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z6872 u52 52),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2662,(R Z7848 u52 52),Z2662,Z2662⟩,Z5085⟩,⟨⟨(R u1 Z817 1),Z6316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z7138,Z1888,Z1888⟩,(R u57 Z2947 57),Z5344⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6606,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7466 u52 52),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R u1 Z404 1),Z5960,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1282 u91 91),Z6780,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 Z2413 63),(R Z7728 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4905⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6148,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6892,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5146 u124 124)⟩,⟨⟨(R u50 Z879 50),Z6374,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1924,(R Z7186 u52 52),Z1924,Z1924⟩,(R u121 Z2964 121),(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z6652,Z1115,Z1115⟩,⟨Z2207,(R Z7537 u52 52),Z2207,Z2207⟩,Z3649⟩,⟨⟨(R Z462 u12 12),Z5998,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6817,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R Z2504 u128 128),Z7788,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4975⟩,⟨⟨Z685,Z6200,Z685,Z685⟩,⟨Z1706,Z6942,Z1706,Z1706⟩,Z2825,Z5204⟩,⟨⟨(R Z916 u114 114),Z6428,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1963,Z7260,Z1963,Z1963⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z5511⟩⟩,⟨⟨⟨Z247,Z5779,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z6694 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7602,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z4139⟩,⟨⟨Z486,Z6030,Z486,Z486⟩,⟨Z1484,Z6852,Z1484,Z1484⟩,⟨Z2626,Z7812,Z2626,Z2626⟩,(R Z5034 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6260,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u39 39),Z7012,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5278 u107 107)⟩,⟨⟨(R u28 Z981 28),Z6476,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z7288 u52 52),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3373,(R Z5549 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5608 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z6570,Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z7389,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3470⟩,⟨⟨(R u7 Z337 7),Z5832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6750,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u126 Z2384 126),(R Z7658 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4547 u124 124)⟩,⟨⟨Z606,Z6086,Z606,Z606⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6878,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,Z2699,Z5108⟩,⟨⟨(R u65 Z840 65),Z6332,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u39 39),Z7149,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z2951 121),Z5349⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5636 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z6622 u52 52),Z1082,Z1082⟩,⟨Z2163,(R Z7488 u52 52),Z2163,Z2163⟩,Z3525⟩,⟨⟨(R u65 Z421 65),Z5970,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z6791 u52 52),Z1322,Z1322⟩,⟨Z2454,Z7772,Z2454,Z2454⟩,Z4926⟩,⟨⟨Z652,Z6160,Z652,Z652⟩,⟨(R u1 Z1672 1),Z6896,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2766,(R Z5158 u107 107)⟩,⟨⟨Z891,Z6384,Z891,Z891⟩,⟨Z1937,Z7197,Z1937,Z1937⟩,(R (R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64) u188 188),(R (R Z5388 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5745 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),Z6664,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,Z7553,Z2242,Z2242⟩,Z3666⟩,⟨⟨Z472,Z6006,Z472,Z472⟩,⟨(R u28 Z1405 28),Z6825,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7792 u52 52),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z4987⟩,⟨⟨(R Z701 u94 94),Z6212,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6963,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,(R u63 Z2836 63),Z5227⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z6440,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1969,Z7265,Z1969,Z1969⟩,Z3319,Z5516⟩⟩,⟨⟨⟨Z270,(R Z5786 u124 124),Z270,Z270⟩,⟨Z1194,(R Z6704 u52 52),Z1194,Z1194⟩,⟨Z2313,Z7607,Z2313,Z2313⟩,Z4239⟩,⟨⟨(R u76 Z573 76),Z6042,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1495 u94 94),Z6857,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2640,(R Z7817 u52 52),Z2640,Z2640⟩,(R Z5052 u124 124)⟩,⟨⟨(R Z779 u12 12),Z6272,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1820 36),(R Z7020 u52 52),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2911,(R Z5296 u124 124)⟩,⟨⟨Z997,(R Z6486 u52 52),Z997,Z997⟩,⟨(R u103 (R u71 Z2023 71) 103),Z7298,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3382,Z5559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,Z6584,Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z7415,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3475⟩,⟨⟨(R u7 Z341 7),(R Z5848 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6758,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2391 126),Z7698,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4633⟩,⟨⟨Z621,Z6104,Z621,Z621⟩,⟨Z1614,(R Z6883 u52 52),Z1614,Z1614⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5118 u107 107)⟩,⟨⟨(R u65 Z851 65),Z6348,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z7164,Z1902,Z1902⟩,(R u121 Z2955 121),Z5369⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5650 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6632,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2185,Z7496,Z2185,Z2185⟩,Z3550⟩,⟨⟨(R u65 Z428 65),Z5978,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6806,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7778,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4941⟩,⟨⟨Z663,Z6172,Z663,Z663⟩,⟨(R u65 Z1692 65),Z6900,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2771,Z5168⟩,⟨⟨Z902,Z6400,Z902,Z902⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7210,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3197 126),(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5757 u107 107),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1132 7),Z6676,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2247 36),(R Z7564 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3756⟩,⟨⟨(R u76 Z478 76),Z6014,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6832,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2550 121),Z7798,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z5012 u107 107)⟩,⟨⟨(R u7 Z707 7),Z6224,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6978,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u103 Z2857 103),(R Z5245 u124 124)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6448,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1974,(R Z7270 u52 52),Z1974,Z1974⟩,Z3324,Z5532⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5798 u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1200,Z6713,Z1200,Z1200⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7616 u52 52),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4271⟩,⟨⟨(R u76 Z579 76),Z6050,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1499,Z6862,Z1499,Z1499⟩,⟨Z2647,Z7829,Z2647,Z2647⟩,Z5065⟩,⟨⟨(R Z784 u12 12),(R Z6288 u52 52),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1827 36),(R Z7032 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2923,Z5327⟩,⟨⟨Z1003,Z6500,Z1003,Z1003⟩,⟨(R u36 Z2042 36),Z7324,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3388,(R Z5564 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5622 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z6596 u52 52),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2128 121),Z7437,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500⟩,⟨⟨Z387,(R Z5869 u124 124),Z387,Z387⟩,⟨(R u121 Z1270 121),Z6763,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z7708,Z2401,Z2401⟩,(R Z4715 u124 124)⟩,⟨⟨Z632,Z6136,Z632,Z632⟩,⟨(R (R Z1653 u92 92) u94 94),Z6887,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2735,Z5124⟩,⟨⟨Z864,Z6358,Z864,Z864⟩,⟨(R u103 Z1909 103),Z7175,(R u103 Z1909 103),(R u103 Z1909 103)⟩,(R u121 Z2960 121),Z5374⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5714,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z6642,Z1105,Z1105⟩,⟨Z2194,(R Z7520 u52 52),Z2194,Z2194⟩,Z3613⟩,⟨⟨Z440,Z5986,Z440,Z440⟩,⟨(R u27 Z1352 27),Z6812,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2491,Z7783,Z2491,Z2491⟩,(R Z4950 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6184,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6912,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2812 126),(R Z5188 u124 124)⟩,⟨⟨(R Z912 u114 114),Z6416,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1957,(R Z7225 u52 52),Z1957,Z1957⟩,(R u126 Z3207 126),(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5766 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6684 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z7586 u52 52),Z2254,Z2254⟩,Z3854⟩,⟨⟨(R u76 Z482 76),(R Z6022 u52 52),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1464,Z6848,Z1464,Z1464⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z7804,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,(R Z5022 u107 107)⟩,⟨⟨(R u7 Z716 7),Z6240,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),Z7002,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2888,(R Z5268 u107 107)⟩,⟨⟨Z973,Z6466,Z973,Z973⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7281 u52 52),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3352,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5812 u107 107) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1205,Z6723,Z1205,Z1205⟩,⟨Z2342,(R Z7628 u52 52),Z2342,Z2342⟩,(R Z4307 u124 124)⟩,⟨⟨(R u76 Z587 76),Z6066,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6867 u52 52),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2658,(R Z7838 u52 52),Z2658,Z2658⟩,Z5078⟩,⟨⟨(R u76 Z803 76),Z6300,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1836 36),Z7078,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2929 u128 128),(R Z5338 u124 124)⟩,⟨⟨Z1012,Z6512,Z1012,Z1012⟩,⟨(R Z2054 u39 39),Z7362,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3425,(R Z5579 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5601,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1021 u92 92),(R Z6526 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z7373,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3446⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5828,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1223,Z6730,Z1223,Z1223⟩,⟨(R u126 Z2377 126),Z7655,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4461 u124 124)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z6080,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6874,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2663,(R Z7849 u52 52),Z2663,Z2663⟩,(R Z5086 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6318,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u39 39),Z7140,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5345⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5629,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6610,Z1076,Z1076⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7472 u52 52),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u1 Z405 1),Z5962,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z6785,Z1288,Z1288⟩,⟨(R Z2423 u39 39),Z7769,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z4908⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6150,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1659,Z6893,Z1659,Z1659⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5148 u107 107)⟩,⟨⟨(R u50 Z882 50),Z6376,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1925,Z7189,Z1925,Z1925⟩,(R u126 (R u121 Z2997 121) 126),(R Z5382 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z6654,Z1118,Z1118⟩,⟨(R (R Z2210 u59 59) u171 171),Z7542,(R (R Z2210 u59 59) u171 171),(R (R Z2210 u59 59) u171 171)⟩,Z3651⟩,⟨⟨(R u76 Z467 76),Z6000,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6822,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R Z2505 u128 128),(R Z7789 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4980⟩,⟨⟨Z689,Z6202,Z689,Z689⟩,⟨Z1712,Z6955,Z1712,Z1712⟩,Z2826,(R Z5206 u124 124)⟩,⟨⟨(R u27 Z926 27),Z6430,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1965,Z7261,Z1965,Z1965⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z5512 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5781 u124 124),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z6696 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R Z7603 u52 52),Z2295,Z2295⟩,(R Z4181 u124 124)⟩,⟨⟨Z491,Z6032,Z491,Z491⟩,⟨Z1485,(R Z6854 u52 52),Z1485,Z1485⟩,⟨Z2632,(R Z7813 u52 52),Z2632,Z2632⟩,(R Z5040 u124 124)⟩,⟨⟨(R u7 Z725 7),Z6262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 Z1803 103),(R Z7014 u52 52),(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2905,(R Z5281 u107 107)⟩,⟨⟨Z982,Z6478,Z982,Z982⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7290 u52 52),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3375,(R Z5551 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,Z6572,Z1038,Z1038⟩,⟨(R u57 Z2091 57),(R Z7393 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3471⟩,⟨⟨(R u7 Z338 7),(R Z5833 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6751,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u126 Z2386 126),Z7659,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4583 u124 124)⟩,⟨⟨Z609,Z6092,Z609,Z609⟩,⟨Z1606,(R Z6879 u52 52),Z1606,Z1606⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z5111⟩,⟨⟨(R u65 Z843 65),Z6334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1898 103),(R Z7150 u52 52),(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u121 Z2952 121),(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5645 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z6624 u52 52),Z1088,Z1088⟩,⟨Z2173,Z7490,Z2173,Z2173⟩,Z3545⟩,⟨⟨(R u65 Z422 65),Z5972,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6793,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2463,(R Z7774 u52 52),Z2463,Z2463⟩,Z4927⟩,⟨⟨Z653,(R Z6162 u52 52),Z653,Z653⟩,⟨(R u1 Z1677 1),Z6897,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2767,(R Z5161 u107 107)⟩,⟨⟨Z892,Z6386,Z892,Z892⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7200 u52 52),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3155 121) 126),Z5390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5748 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z6666 u52 52),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2243,Z7558,Z2243,Z2243⟩,Z3670⟩,⟨⟨Z473,Z6008,Z473,Z473⟩,⟨(R u28 Z1407 28),(R Z6827 u52 52),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7793,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,(R Z4989 u124 124)⟩,⟨⟨(R Z702 u94 94),Z6214,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u50 Z1729 50),Z6966,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R Z2848 u39 39),Z5231⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z6442 u52 52),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1971,Z7266,Z1971,Z1971⟩,Z3320,Z5517⟩⟩,⟨⟨⟨Z290,(R Z5792 u107 107),Z290,Z290⟩,⟨Z1195,Z6708,Z1195,Z1195⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7608,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4243⟩,⟨⟨(R u76 Z574 76),Z6044,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1496 u94 94),Z6858,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2644,Z7823,Z2644,Z2644⟩,(R Z5054 u124 124)⟩,⟨⟨(R Z780 u12 12),Z6276,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1822 36),Z7027,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2916,(R Z5305 u124 124)⟩,⟨⟨Z999,(R Z6488 u52 52),Z999,Z999⟩,⟨(R u103 Z2024 103),Z7303,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3384,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5615 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,Z6588,Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z7416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3488⟩,⟨⟨(R u7 Z342 7),(R Z5850 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z6759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R Z7703 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4643 u124 124)⟩,⟨⟨Z623,Z6108,Z623,Z623⟩,⟨(R u28 Z1623 28),Z6884,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),Z5119⟩,⟨⟨(R u65 Z853 65),Z6350,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z7168 u52 52),Z1903,Z1903⟩,(R u121 Z2956 121),Z5370⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5708 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6634,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2186,(R Z7499 u52 52),Z2186,Z2186⟩,Z3582⟩,⟨⟨(R u65 Z430 65),Z5980,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6807,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7779,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4942⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6176,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z6909,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2800 126),(R Z5170 u124 124)⟩,⟨⟨Z904,Z6404,Z904,Z904⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7213 u52 52),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3198 126),Z5398⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5758 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),Z6678,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R Z7576 u52 52),Z2248,Z2248⟩,Z3823⟩,⟨⟨(R u76 Z479 76),Z6016,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,Z6834,Z1447,Z1447⟩,⟨(R u121 Z2551 121),Z7799,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z5014⟩,⟨⟨(R u7 Z710 7),(R Z6226 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z6987,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u103 Z2863 103),Z5258⟩,⟨⟨Z970,Z6452,Z970,Z970⟩,⟨Z1975,Z7273,Z1975,Z1975⟩,Z3326,Z5534⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5799 u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1201,Z6714,Z1201,Z1201⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7621 u52 52),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z4299⟩,⟨⟨(R u76 Z581 76),Z6052,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6863,Z1553,Z1553⟩,⟨Z2649,(R Z7830 u52 52),Z2649,Z2649⟩,Z5069⟩,⟨⟨(R u76 Z796 76),Z6292,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1829 36),(R Z7034 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2925 u128 128),Z5332⟩,⟨⟨Z1006,Z6502,Z1006,Z1006⟩,⟨Z2044,Z7326,Z2044,Z2044⟩,Z3390,(R Z5570 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5623 u107 107) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6600,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2136,Z7453,Z2136,Z2136⟩,Z3501⟩,⟨⟨(R u1 Z389 1),Z5954,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z6764,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,(R Z7710 u52 52),Z2402,Z2402⟩,(R Z4721 u124 124)⟩,⟨⟨Z635,Z6138,Z635,Z635⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6888,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2738,(R Z5125 u124 124)⟩,⟨⟨(R u50 Z871 50),Z6366,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u103 Z1911 103),Z7179,(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u121 Z2961 121),Z5375⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5715 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,Z6644,Z1106,Z1106⟩,⟨Z2196,Z7531,Z2196,Z2196⟩,Z3644⟩,⟨⟨Z457,Z5988,Z457,Z457⟩,⟨(R u27 Z1358 27),Z6813,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2498,Z7784,Z2498,Z2498⟩,Z4966⟩,⟨⟨Z679,Z6188,Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z6915 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2813 126),(R Z5190 u124 124)⟩,⟨⟨(R Z913 u114 114),Z6418,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1959,(R Z7246 u52 52),Z1959,Z1959⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5410 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5770,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z6686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2256 36),Z7597,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3866⟩,⟨⟨Z483,(R Z6024 u52 52),Z483,Z483⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6849,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7808,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,(R Z5025 u107 107)⟩,⟨⟨(R u7 Z719 7),Z6244,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7004,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z5270⟩,⟨⟨(R u28 Z975 28),Z6468,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z7285 u52 52),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3353,(R Z5542 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5814 u107 107) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,Z6724,Z1206,Z1206⟩,⟨Z2344,(R Z7630 u52 52),Z2344,Z2344⟩,Z4393⟩,⟨⟨(R u76 Z590 76),Z6068,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6868,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2659,(R Z7844 u52 52),Z2659,Z2659⟩,(R Z5079 u107 107)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6304,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1871,(R Z7093 u52 52),Z1871,Z1871⟩,(R Z2930 u128 128),Z5341⟩,⟨⟨Z1015,Z6514,Z1015,Z1015⟩,⟨(R u103 Z2058 103),Z7363,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3427,Z5581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5604,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1022 u92 92),Z6530,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2083,(R Z7375 u52 52),Z2083,Z2083⟩,Z3449⟩,⟨⟨(R u7 Z335 7),Z5829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1226,Z6748,Z1226,Z1226⟩,⟨(R u126 Z2380 126),Z7656,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4463 u124 124)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z6082,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z6876 u52 52),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2664,(R Z7851 u52 52),Z2664,Z2664⟩,Z5102⟩,⟨⟨(R u1 Z828 1),Z6324,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u39 39),Z7142,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z2949 121),Z5347⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5630 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6614,Z1077,Z1077⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7481 u52 52),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),Z5964,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),Z6786,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u103 Z2429 103),Z7770,(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R Z4919 u124 124)⟩,⟨⟨(R Z650 u69 69),Z6152,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),Z6894,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2755,Z5150⟩,⟨⟨(R u50 Z884 50),Z6380,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1928,Z7193,Z1928,Z1928⟩,(R u126 (R u121 Z2998 121) 126),(R Z5383 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5730 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z6656,Z1121,Z1121⟩,⟨(R (R Z2212 u59 59) u171 171),(R Z7544 u52 52),(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,Z3661⟩,⟨⟨(R u76 Z469 76),Z6002,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6823,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R Z2506 u128 128),Z7790,(R Z2506 u128 128),(R Z2506 u128 128)⟩,(R Z4982 u107 107)⟩,⟨⟨Z696,Z6206,Z696,Z696⟩,⟨(R u36 Z1723 36),Z6956,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z2827 63),Z5222⟩,⟨⟨Z940,Z6432,Z940,Z940⟩,⟨Z1966,Z7262,Z1966,Z1966⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5513⟩⟩,⟨⟨⟨Z268,Z5783,Z268,Z268⟩,⟨Z1182,Z6698,Z1182,Z1182⟩,⟨Z2308,Z7605,Z2308,Z2308⟩,(R Z4183 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6036,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,Z6855,Z1487,Z1487⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7814,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z5047⟩,⟨⟨Z758,Z6268,Z758,Z758⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7017,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,Z2908,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R u28 Z984 28),Z6480,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z7292 u52 52),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3378,(R Z5552 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,Z6576,Z1044,Z1044⟩,⟨(R u57 Z2093 57),(R Z7395 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R Z5835 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u72 72) u87 87),Z6756,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u126 Z2388 126),Z7679,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4595 u107 107)⟩,⟨⟨Z615,(R Z6094 u52 52),Z615,Z615⟩,⟨(R u28 Z1611 28),Z6880,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2714 u114 114) u124 124),(R Z5113 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6340,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 Z1899 103),Z7151,(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u121 Z2953 121),Z5363⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6626,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2177,Z7493,Z2177,Z2177⟩,Z3546⟩,⟨⟨(R u65 Z424 65),Z5974,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6795,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7775,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4933⟩,⟨⟨Z654,(R Z6164 u52 52),Z654,Z654⟩,⟨(R u1 Z1678 1),Z6898,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2769,(R (R Z5163 u107 107) u124 124)⟩,⟨⟨Z895,Z6392,Z895,Z895⟩,⟨(R (R Z1946 u46 46) u166 166),Z7207,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,(R u126 (R u121 Z3156 121) 126),Z5392⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5750 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z6672,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2244 36),(R Z7559 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3696⟩,⟨⟨Z476,Z6010,Z476,Z476⟩,⟨(R u28 Z1409 28),Z6828,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2544 121),Z7795,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z5008⟩,⟨⟨(R Z703 u94 94),Z6216,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R Z6969 u52 52),Z1743,Z1743⟩,Z2852,Z5237⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z6444 u52 52),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1972,Z7267,Z1972,Z1972⟩,Z3321,Z5518⟩⟩,⟨⟨⟨Z291,(R Z5793 u107 107),Z291,Z291⟩,⟨Z1197,(R Z6710 u52 52),Z1197,Z1197⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7613,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4247 u124 124)⟩,⟨⟨(R u76 Z576 76),Z6046,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u94 94),Z6859,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,(R Z7825 u52 52),Z2645,Z2645⟩,Z5063⟩,⟨⟨(R Z781 u12 12),Z6278,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1823 36),Z7028,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2917,(R Z5308 u124 124)⟩,⟨⟨Z1000,Z6492,Z1000,Z1000⟩,⟨Z2030,(R Z7318 u52 52),Z2030,Z2030⟩,Z3385,Z5562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5618 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z6592,Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z7418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨(R u7 Z343 7),(R Z5864 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6760,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2394 126),Z7705,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4667 u124 124)⟩,⟨⟨Z625,Z6112,Z625,Z625⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6885,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2719,Z5120⟩,⟨⟨(R u65 Z854 65),Z6352,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z7170 u52 52),Z1905,Z1905⟩,(R u121 Z2957 121),(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6636,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2187,Z7508,Z2187,Z2187⟩,Z3583⟩,⟨⟨(R u65 Z431 65),Z5982,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6810,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2485,(R Z7780 u52 52),Z2485,Z2485⟩,Z4944⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6178,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z6910,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2806 126),(R Z5176 u124 124)⟩,⟨⟨Z907,Z6406,Z907,Z907⟩,⟨Z1953,Z7221,Z1953,Z1953⟩,(R u126 Z3204 126),Z5399⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5759 u107 107) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1137 7),Z6680,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2250 36),Z7580,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3824⟩,⟨⟨(R u76 Z480 76),Z6018,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1459,Z6835,Z1459,Z1459⟩,⟨(R u50 Z2570 50),(R Z7801 u52 52),(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z5017⟩,⟨⟨(R u7 Z713 7),Z6232,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6988,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2873 u87 87) u127 127),Z5264⟩,⟨⟨Z971,Z6460,Z971,Z971⟩,⟨Z1976,(R Z7276 u52 52),Z1976,Z1976⟩,Z3328,Z5537⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5800 u107 107) u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1203,Z6716,Z1203,Z1203⟩,⟨Z2325,Z7623,Z2325,Z2325⟩,Z4303⟩,⟨⟨(R u76 Z583 76),Z6056,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u27 Z1554 27),Z6864,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2655,(R Z7832 u52 52),Z2655,Z2655⟩,(R Z5071 u124 124)⟩,⟨⟨(R u76 Z797 76),Z6294,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1831 36),(R Z7051 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2926 u128 128),Z5333⟩,⟨⟨Z1008,Z6506,Z1008,Z1008⟩,⟨(R u36 Z2047 36),Z7327,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3413,Z5577⟩⟩⟩,⟨⟨⟨⟨Z35,Z5625,Z35,Z35⟩,⟨(R (R Z1073 u69 69) u87 87),Z6602,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2145,Z7454,Z2145,Z2145⟩,Z3503⟩,⟨⟨(R u1 Z392 1),Z5956,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6766,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2404 63),Z7713,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4723 u124 124)⟩,⟨⟨Z644,Z6142,Z644,Z644⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6889,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5138⟩,⟨⟨(R u50 Z873 50),Z6368,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1914,Z7181,Z1914,Z1914⟩,(R u121 Z2962 121),Z5378⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5717 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z6646 u52 52),Z1108,Z1108⟩,⟨Z2198,Z7532,Z2198,Z2198⟩,Z3645⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6814,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R Z2501 u128 128),(R Z7785 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4968⟩,⟨⟨Z680,Z6190,Z680,Z680⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2818 126),Z5197⟩,⟨⟨(R Z914 u114 114),Z6422,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1961,Z7258,Z1961,Z1961⟩,(R u63 Z3231 63),(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5771,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z6688,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2259 36),Z7599,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3868⟩,⟨⟨Z484,Z6026,Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6850,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z7809,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6248,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z7006,Z1765,Z1765⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z5273⟩,⟨⟨Z976,Z6472,Z976,Z976⟩,⟨(R u103 (R u71 Z2013 71) 103),Z7286,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3355,Z5543⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5819,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1207,Z6725,Z1207,Z1207⟩,⟨Z2345,(R Z7632 u52 52),Z2345,Z2345⟩,Z4405⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6070,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u63 Z1568 63),Z6869,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2660,(R Z7846 u52 52),Z2660,Z2660⟩,Z5081⟩,⟨⟨Z811,Z6306,Z811,Z811⟩,⟨Z1876,(R Z7105 u52 52),Z1876,Z1876⟩,(R u57 Z2945 57),Z5342⟩,⟨⟨(R Z1017 u92 92),Z6516,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u103 Z2059 103),Z7365,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3441,(R Z5582 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30309 ok30309)
