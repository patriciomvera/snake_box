import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 104464745283622) (lf 90117)) (node (lf 6778363941) (lf 981896874993221656) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285802504204) (lf 1035945568885194816) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224444023324234301610) (lf 7453232278088559411208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 352267) (lf 136347495104523) (lf 111063023288394) (lf 352267)) (node (lf 90673421238059478307602444) (lf 1116978477548437532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262711230484) (lf 8634103163766457532500) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1859795) (lf 855768600991186956) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 112155286831115) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362191382) (lf 8633977040986658373676) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765570287955625000986) (lf 1130525562327777302) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 104465953882132) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 1117021359777448042) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369674953) (lf 8634058111277509328950) (lf 15369674953) (lf 15369674953)) (node (lf 7181492323) (lf 16845881448) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8191120065332397817882) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3375485) (lf 8191327237512327004198) (lf 1138823)) (node (lf 127005875298467) (lf 1026940568519524376) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 8486421118188385828936) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 909828288926007304) (lf 1941677) (lf 1941677))) (node (node (lf 112711552868493) (lf 1035913685531148316) (lf 999913479236993104) (lf 112711552868493)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8634112179761805312100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 128649974513675) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 8486484153190006341676) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 7969930269934786052116) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 94562295316504) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 954873077803057210) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134604257418583777316) (lf 5682227753418909384712) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3162443) (lf 8191327230915257237530) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 85770966892568) (lf 909820590197129258) (lf 2483134469)) (node (lf 7046832137) (lf 8043555121041219354652) (lf 7046832137) (lf 7046832137)) (node (lf 1071978771065200842) (lf 9150566955237920948296) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16040911023) (lf 1071931485487415304) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 819749694476828716) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 137997836664840) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200477912) (lf 909804095509413900) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84023517438318590189256710) (lf 1026932874555457612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 918834384642506806) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 137999850209318) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 855777397755428886) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1035927976698888216) (lf 14966579355) (lf 14966579355)) (node (lf 12101532535098593321030) (lf 1053959967663112250) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 130857387704486) (lf 8191020976244990836744) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539285) (lf 792723701350400036) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 112159514787864) (lf 936845486496284720) (lf 581639)) (node (lf 783720904639398026) (lf 900805692213379100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 8412697194487219961932) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 6493920523659648335884) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 109960491499578) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1116987273641410604) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 1130485979774369812) (lf 8120901657) (lf 8120901657)) (node (lf 2105565) (lf 693635711173345300) (lf 2105565) (lf 2105565))) (node (node (lf 48929945346057) (lf 1035945571368353878) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570650179) (lf 8043699250522946633782) (lf 5570650179) (lf 5570650179)) (node (lf 1004422578034032798) (lf 138000521297968) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326251) (lf 972859988790263830) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 117653516058648) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 1117002666804314176) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084331) (lf 6125057697579801018376) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 7453250308979743342630) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 104464745562150) (lf 155659)) (node (lf 11611185285) (lf 1117004865827602456) (lf 11611185285) (lf 11611185285)) (node (lf 14832738507) (lf 1035947767908483136) (lf 14832738507) (lf 14832738507)) (node (lf 7315742821) (lf 747672311913824264) (lf 7315742821) (lf 7315742821))) (node (node (lf 1400971) (lf 85765799510027) (lf 999917876880851032) (lf 1400971)) (node (lf 130303739125901) (lf 8043681221830785957916) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832836821) (lf 8486484176279750525014) (lf 14832836821) (lf 14832836821)) (node (lf 991349) (lf 7969687071156861091852) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 117656804573248) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8412634126500250615852) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1130494776270176282) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 101165002719252) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 85766202163224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867525) (lf 9150611981338590085174) (lf 14295867525) (lf 14295867525)) (node (lf 15369789603) (lf 138003608223814) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 909828290133966874) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3473789) (lf 855780697632538666) (lf 1204363)) (node (lf 1035927981061849222) (lf 1035953265466703896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 104462732017672) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 819749693805658123) (lf 122058542219358) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 8043744272225569259548) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 137999045009434) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 7453277316283856453644) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 136348770959424) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8634103141776224976940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 1130496976098770982) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 999880488116797460) (lf 3326223) (lf 3326223))) (node (node (lf 120956816408716) (lf 963864884028997656) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768159698950) (lf 1117002666804314170) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7969624018563054534664) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7453232293481722200100) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 94567328481304) (lf 104465954111536) (lf 11074084997)) (node (lf 1333122667527831560) (lf 9150359765465805717532) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436448841) (lf 8634112164368642523208) (lf 5436448841) (lf 5436448841)) (node (lf 17248936145) (lf 7969930263337716285448) (lf 17248936145) (lf 17248936145))) (node (node (lf 1433735) (lf 100059450884107) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 8043600165833586163756) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 1130525561388253192) (lf 5973401625) (lf 5973401625)) (node (lf 140754200232120) (lf 909804097522712588) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1026920777310011446) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 138001461362730) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 109955995090968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564270217) (lf 1053962166686400570) (lf 14564270217) (lf 14564270217)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 909831589339938852) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 117657073008664) (lf 118760007991384) (lf 1122313)) (node (lf 1053937981793255562) (lf 981870486714007580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 8486529206778466173004) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 116557561364538) (lf 5436219409) (lf 5436219409)) (node (lf 12416491669) (lf 963864884029161516) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043081) (lf 138001461182484) (lf 136903762043081) (lf 136903762043081)) (node (lf 210014640652382) (lf 6494001592850987663380) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972893705) (lf 1026940571136852058) (lf 5972893705) (lf 5972893705)) (node (lf 1859779) (lf 7896161326730020814902) (lf 1859779) (lf 1859779)) (node (lf 1004422578034032798) (lf 16845832262) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522861) (lf 909809595080851478) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 128649974513688) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1026932871938015296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164705535475786) (lf 855774098280972296) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 7453277330577507614758) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 999890383050162214) (lf 548883)) (node (lf 1368103) (lf 1035944469373550616) (lf 1368103) (lf 1368103)) (node (lf 14832771277) (lf 1053967664244621376) (lf 14832771277) (lf 14832771277)) (node (lf 7315693613) (lf 7453250292487068925960) (lf 7315693613) (lf 7315693613))) (node (node (lf 42333143932933) (lf 900805696709787676) (lf 114361960628294) (lf 42333143932933)) (node (lf 1062946280693907620) (lf 7822338307344378200092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 8634103164865969160278) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 6272640659568023879692) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 119852807749643) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 7896161321232462676012) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 138001461231642) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 104463537602580) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 954875284611940484) (lf 112155286831162) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15772442819) (lf 1130534361910591562) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 999903581216423962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3383707) (lf 104465954062378) (lf 1597587)) (node (lf 2617548809) (lf 1117021358502264856) (lf 2617548809) (lf 2617548809)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 999903580008464392) (lf 7449960495) (lf 7449960495))) (node (node (lf 385041) (lf 900814492534374444) (lf 118754235842630) (lf 385041)) (node (lf 12819226795) (lf 8486484144393913319452) (lf 12819226795) (lf 12819226795)) (node (lf 999917878962176150) (lf 1130485978969063432) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1117028512710705334) (lf 909828289194442764) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295474325) (lf 981894678989979720) (lf 14295474325) (lf 14295474325)) (node (lf 16644513974) (lf 9150638997438796218412) (lf 16644513974) (lf 16644513974)) (node (lf 761933) (lf 138001461329958) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 738672809240461334) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 1116987273641295896) (lf 253979) (lf 253979)) (node (lf 44535120453641) (lf 1035940071326974010) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365639) (lf 6124985639985762959368) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 747687705076613156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 9328607256) (lf 909831590145245232) (lf 1155205)) (node (lf 58827831894059) (lf 7527091322972686172188) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027432137) (lf 8412670172889455689804) (lf 14027432137) (lf 14027432137)) (node (lf 17248690353) (lf 972852293282758664) (lf 17248690353) (lf 17248690353))) (node (node (lf 1695919) (lf 981884780365135883) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 94562295431212) (lf 3691405347) (lf 3691405347)) (node (lf 5973385289) (lf 1130484879725854732) (lf 5973385289) (lf 5973385289)) (node (lf 893021) (lf 828744804740546580) (lf 893021) (lf 893021))) (node (node (lf 963870385950048390) (lf 1035944471588290644) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819218590) (lf 7527172402059630149686) (lf 12819218590) (lf 12819218590)) (node (lf 778327) (lf 138000118644778) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 999900282413105174) (lf 3424553) (lf 3424553))) (node (node (lf 532509) (lf 119852807700504) (lf 532509) (lf 532509)) (node (lf 58829979623499) (lf 1053968763756265530) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032807) (lf 7674521149379438624776) (lf 8121032807) (lf 8121032807)) (node (lf 3490139) (lf 909817291662245924) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79174032212100) (lf 125353654517784) (lf 114361557975110) (lf 79174032212100)) (node (lf 24741897609229) (lf 900805692213428252) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 9150639015030982262860) (lf 14698569923) (lf 14698569923)) (node (lf 13651122103079349665842) (lf 666609717644263436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 125351036928011) (lf 11879456905) (lf 11879456905)) (node (lf 11946721428) (lf 1053936877918748716) (lf 11946721428) (lf 11946721428)) (node (lf 136354006221012) (lf 1130493676490096662) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105593) (lf 7969741118750436147220) (lf 2105593) (lf 2105593))) (node (node (lf 50031738724379) (lf 1053962168901124186) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295834819) (lf 9150539923744552026166) (lf 14295834819) (lf 14295834819)) (node (lf 778321) (lf 138004682702958) (lf 778321) (lf 778321)) (node (lf 3424567) (lf 1071939182069088278) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 963880277192015896) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 963886874261880896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 7969732104954111623176) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457383) (lf 104465954029606) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 909818391173873702) (lf 1138821)) (node (lf 6912663591) (lf 1026938369496236056) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323533) (lf 1117021358502264896) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 7969786148149640167432) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 981870489734168604) (lf 936859785918808138) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8633995046589074866204) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 8486529214475047567450) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 7453232280287582666764) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 126452897726528) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1130534358689366042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1053928081825431576) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964864132) (lf 125351036977210) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 13134604257418583777378) (lf 138003608305758) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3342663) (lf 8191264180520473935898) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3506559) (lf 104465013719082) (lf 872488965)) (node (lf 7046750217) (lf 7379472334386467536924) (lf 7046750217) (lf 7046750217)) (node (lf 16040730831) (lf 8634040106774604464200) (lf 16040730831) (lf 16040730831)) (node (lf 16040943847) (lf 936823494653034504) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187975) (lf 954857688331354156) (lf 972891875701358672) (lf 1187975)) (node (lf 16040583343) (lf 8634103132980131954716) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 1130496974085505032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583256) (lf 909831587729326092) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238247673875) (lf 1053952273028038728) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414163272303001626) (lf 981884780365168694) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241755165) (lf 1130517866820010022) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 7453232285785140805654) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 954863182198259736) (lf 6375596059) (lf 6375596059)) (node (lf 57730333810761) (lf 1053958868151468090) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 666607516339306504) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 765702103586127908) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 109960223064088) (lf 96764003139632) (lf 1105927)) (node (lf 96218878664867) (lf 8412535038512355262492) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 1153052362329948336) (lf 5682263784414951669772) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 139277) (lf 1116992772206690358) (lf 139277) (lf 139277)) (node (lf 1499315) (lf 981879282807029804) (lf 1499315) (lf 1499315)) (node (lf 48933972287513) (lf 1130496974353940492) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105595) (lf 7969669061156398088212) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 981902375571374166) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8486403093894271664182) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 138000521019440) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 972881983183716374) (lf 3195179) (lf 3195179))) (node (node (lf 10625612833327407104016) (lf 136347495383064) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 99740291233317385788735498) (lf 981894675969933376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258185) (lf 855768600722751496) (lf 7047258185) (lf 7047258185)) (node (lf 3408225) (lf 972867686445547556) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576452) (lf 128651921014808) (lf 130854232637510) (lf 109960827576452)) (node (lf 90671650296583557193433100) (lf 981870486714056732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12544308438262711230546) (lf 8412697198885266473044) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023603) (lf 7453160222693544607756) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 7896107278036934131756) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 765693307493105684) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674947) (lf 8634040096878999814198) (lf 15369674947) (lf 15369674947)) (node (lf 1585318752055656528) (lf 138002669486160) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3440955) (lf 7453232287984164061210) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1053952271081603096) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710733) (lf 1053958868151468096) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411765419) (lf 6494001586253917896712) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441003) (lf 972878685722574886) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 909831589474156582) (lf 155653)) (node (lf 11611185315) (lf 1026932871938015256) (lf 11611185315) (lf 11611185315)) (node (lf 14027432139) (lf 1053959967663112256) (lf 14027432139) (lf 14027432139)) (node (lf 9224435015574619766954) (lf 7674593206973476683784) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 614411) (lf 136348770959384) (lf 972891881070067792) (lf 614411)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564368595) (lf 9150611997831264501844) (lf 14564368595) (lf 14564368595)) (node (lf 1859763) (lf 693631313126834188) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 116557292929088) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 9150485875051465343020) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955624935450) (lf 137998776467478) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 101165002440724) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 774704900767711256) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295834757) (lf 9150566945342316298294) (lf 14295834757) (lf 14295834757)) (node (lf 15504023779) (lf 138004682752110) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 765696606027989018) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3391869) (lf 972868785957175334) (lf 1204359)) (node (lf 127005875364007) (lf 1035947767908483096) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 8633995070778330677320) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 936849886690279432) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 1053928084040663068) (lf 114361960824912) (lf 95118293049477)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 9150621013826612281444) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 7969759128750899150860) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 128652189450304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 8634058105779951190060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1130525563267301412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 936830093333495828) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 900814488306286616) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 963880277192015930) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 855760904141242376) (lf 15369789605) (lf 15369789605)) (node (lf 3195211) (lf 972862188887408666) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 85763786211339) (lf 936842187961401386) (lf 2483200005)) (node (lf 1333122667527847972) (lf 8412490002516081475612) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1712209) (lf 8486529204579442917448) (lf 1712209) (lf 1712209)) (node (lf 1076488969238724782) (lf 7674755336560062316552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 7379517379178834346028) (lf 4362477585) (lf 4362477585)) (node (lf 48934106603545) (lf 1130514566271811592) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754200477880) (lf 7674755338759085572108) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84023517546408279848181766) (lf 1035940073810214988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124061) (lf 954863182198341686) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 1053942375476805656) (lf 12819095703) (lf 12819095703)) (node (lf 12101532535098593320968) (lf 1117010363385823290) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 135255434215590) (lf 666607518621007880) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359063) (lf 104465954013220) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 116557292929048) (lf 8191327243009885143088) (lf 1122439)) (node (lf 8633859947400709554314) (lf 918820090991296540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 8486484170782192386124) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 828743704692031500) (lf 958515) (lf 958515))) (node (node (lf 5435957257) (lf 112155286781963) (lf 5435957257) (lf 5435957257)) (node (lf 12416606373) (lf 900814488306450476) (lf 12416606373) (lf 12416606373)) (node (lf 66526426767385) (lf 1130488178797658132) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941725) (lf 7453178241490100633620) (lf 1941725) (lf 1941725))) (node (node (lf 1677893641) (lf 1117010364392734806) (lf 1677893641) (lf 1677893641)) (node (lf 6644392003) (lf 8412634131997808754742) (lf 6644392003) (lf 6644392003)) (node (lf 122610177982622) (lf 1130534360165761072) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375405) (lf 999881586957139990) (lf 3375405) (lf 3375405))) (node (node (lf 3422871587) (lf 119852807749656) (lf 3422871587) (lf 3422871587)) (node (lf 129207314784459) (lf 954875276826345536) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930564976683) (lf 6272631650169745866760) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 828759099599880230) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 909818389160575014) (lf 286731)) (node (lf 15369347237) (lf 963886874261880856) (lf 15369347237) (lf 15369347237)) (node (lf 15906480331) (lf 1053962166686400576) (lf 15906480331) (lf 15906480331)) (node (lf 7315742797) (lf 8781397851398063046664) (lf 7315742797) (lf 7315742797))) (node (node (lf 1663115) (lf 85771235573788) (lf 118759604682840) (lf 1663115)) (node (lf 97318390243469) (lf 8412616103305648078876) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 8634058128869695373398) (lf 121510599237781) (lf 121510599237781)) (node (lf 958565) (lf 8191048000041778364428) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 117653516058635) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8486421102795223040044) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1130496975293464602) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 909831588266197012) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615114) (lf 900805692213133336) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15369609349) (lf 9150620988537844842550) (lf 15369609349) (lf 15369609349)) (node (lf 15772475619) (lf 16845176902) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 101165405372442) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3506557) (lf 7453277332776530870314) (lf 1335435)) (node (lf 1035927981531652230) (lf 1053967664244621336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 8412670170690432434248) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 909831587460890632) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 94561892663307) (lf 972891874627551302) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 8634040082585348653084) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 16845881461) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 7969786150348663422988) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 954873081225707592) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 1130500274633703462) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 1071938082557460500) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 981879282806915096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 954875276826345530) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 630578721601978376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 7674593222366639472676) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122437) (lf 100064618266648) (lf 909828291610361904) (lf 1122437)) (node (lf 1400875) (lf 819740897981153308) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 9150620998433449492552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248936113) (lf 8191291192222633558024) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695879) (lf 100064618348598) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 8412535047308448284716) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882121) (lf 137997836943368) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 8781559983183671934988) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 981901273039798283) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015575691422) (lf 1035927976698970166) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087639) (lf 1130514568553513002) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 792716004769005590) (lf 3260711) (lf 3260711))) (node (node (lf 532511) (lf 112155286781976) (lf 532511) (lf 532511)) (node (lf 119311039013001) (lf 1117012562409111610) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498697) (lf 855766401699463176) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 104464611344420) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899086345) (lf 119855827861528) (lf 122058542874718) (lf 4899086345)) (node (lf 1417261) (lf 1026906483658801180) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8634103159368411021388) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 117653516009483) (lf 9731940489) (lf 9731940489)) (node (lf 12349489316) (lf 981879282807078956) (lf 12349489316) (lf 12349489316)) (node (lf 136903762026697) (lf 1130517865612050452) (lf 136903762026697) (lf 136903762026697)) (node (lf 25636552814) (lf 828753600833699860) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 6376104025) (lf 138002669437008) (lf 6376104025) (lf 6376104025)) (node (lf 3309873) (lf 936831192845123606) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 136347495432216) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 1035940071326974016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355938164705535475754) (lf 738665110377365512) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539301) (lf 7969786164642314584102) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 91266445000742) (lf 548899)) (node (lf 3691307043) (lf 1053958868151468056) (lf 3691307043) (lf 3691307043)) (node (lf 15906513101) (lf 1117018059967332416) (lf 15906513101) (lf 15906513101)) (node (lf 7315497005) (lf 828759097586614280) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 118760007204934) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8043699236229295472668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 125353386082368) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8043735273822407524396) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 137999044624410) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 936830091722801172) (lf 3326217) (lf 3326217))) (node (node (lf 1946378261) (lf 981870486713761816) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878649868420) (lf 116553870213178) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15772442787) (lf 1130525566220091472) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 104463940255770) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3408255) (lf 909828291207708714) (lf 1597603)) (node (lf 7046750245) (lf 6715389547731715719196) (lf 7046750245) (lf 7046750245)) (node (lf 7449862223) (lf 8043744296414825070664) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 104462732296200) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 900814492802809900) (lf 122052770775110) (lf 647185)) (node (lf 16040452267) (lf 8634058096983858167836) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 1130488177992351752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 972878683977744396) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 981894679258415176) (lf 14295408773) (lf 14295408773)) (node (lf 33539064422427) (lf 100059853570102) (lf 33539064422427) (lf 33539064422427)) (node (lf 761885) (lf 137999849930790) (lf 761885) (lf 761885)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 253975) (lf 100059450884120) (lf 253975) (lf 253975)) (node (lf 57730333745223) (lf 1117004865827602490) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 6493920521460625080328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8781397866791225835556) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 9060220952) (lf 972881984928546864) (lf 11074183301)) (node (lf 58827831861283) (lf 7822239228152575868956) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027432081) (lf 8486457149184428113996) (lf 14027432081) (lf 14027432081)) (node (lf 140753462198480) (lf 999873891047030792) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 900814488306401324) (lf 3691405331) (lf 3691405331)) (node (lf 8120901717) (lf 1130485979237498892) (lf 8120901717) (lf 8120901717)) (node (lf 892989) (lf 855766402504769556) (lf 892989) (lf 892989))) (node (node (lf 963870386419851398) (lf 1053958870366240852) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015575691422) (lf 7822320307239519846454) (lf 105015575691422) (lf 105015575691422)) (node (lf 778319) (lf 1130534359763107882) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 101165136936982) (lf 3457321) (lf 3457321))) (node (node (lf 4362280977) (lf 125351036928024) (lf 4362280977) (lf 4362280977)) (node (lf 99739700883462732043010058) (lf 918844280247222336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274569) (lf 7969669054559328321544) (lf 7047274569) (lf 7047274569)) (node (lf 3539291) (lf 7969930278730879074340) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900799099506311300) (lf 126452897726488) (lf 118759604551750) (lf 900799099506311300)) (node (lf 33538124898317) (lf 918820090991345692) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 8043744303011894837332) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8781316788803793485836) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 126453166161978) (lf 14026940553) (lf 14026940553)) (node (lf 12349374612) (lf 1116987273641459756) (lf 12349374612) (lf 12349374612)) (node (lf 1117012018962530504) (lf 1130494776001740822) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162371) (lf 747678908983590932) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369576643) (lf 8043744286519220420662) (lf 15369576643) (lf 15369576643)) (node (lf 761945) (lf 16845881414) (lf 761945) (lf 761945)) (node (lf 3522871) (lf 7453223280784909303834) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 981894675969933336) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 981901273039798336) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 8191093033839028895752) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539303) (lf 101166210400294) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 8781559997477323096102) (lf 1204357)) (node (lf 30239724199971) (lf 1035945568885194776) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738445) (lf 7822338331533634011208) (lf 14832738445) (lf 14832738445)) (node (lf 15906726061) (lf 792708308187611144) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 999910180702109770) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 8634103167064992415834) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 828755799320117260) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 126450682822667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 8043744281021662281772) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 8191264177221939052564) (lf 3293453) (lf 3293453))) (node (node (lf 1946329101) (lf 1116978477548142616) (lf 1946329101) (lf 1946329101)) (node (lf 56629748359235) (lf 126450682822714) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304280612) (lf 1130534363252768862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408201) (lf 909811794104107034) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 909831589742592042) (lf 1409359877)) (node (lf 3288637449) (lf 7527046286976412385308) (lf 3288637449) (lf 3288637449)) (node (lf 14966972619) (lf 9150548940839411433544) (lf 14966972619) (lf 14966972619)) (node (lf 16040943823) (lf 972852292208869384) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1071971067906293840) (lf 1302673)) (node (lf 8781505959783715651750) (lf 9150611967044938924060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 999903580276899852) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 30238650343447) (lf 1117002667811340360) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414163272302936090) (lf 1026920777309962294) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832853205) (lf 1130522264866586662) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 7969741119849947774998) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 963870381587218456) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 1117009263874179130) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 7453151213295266594824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 855780697229885476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 109955994812427) (lf 7969903263730184568880) (lf 73735)) (node (lf 129204361732267) (lf 8486322014807327686684) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 140753461969072) (lf 6051198665889813790732) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1026915279751823404) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 138001461116940) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056429) (lf 675621314945531924) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 981902372551442443) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 8633977046484216512566) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 1130514568956166192) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 999903580947988502) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 109955995140120) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 1026930672914726976) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032777) (lf 693629114103578632) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 999889284209819684) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 128649974185995) (lf 936859785516154954) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1026906483658850332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632852) (lf 8634058127770183745620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 675616916899020812) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 109960223064128) (lf 1543675923) (lf 1543675923)) (node (lf 1396146124410372118) (lf 8043681230626878980140) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 52232909905947) (lf 138001461198870) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7453277320681902964756) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 1053968765970890854) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295867593) (lf 9150548930943806783542) (lf 14295867593) (lf 14295867593)) (node (lf 1859683) (lf 118760007442520) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 828755800259641370) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 1117002666804314136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162573) (lf 1117009263874179136) (lf 59928820162573) (lf 59928820162573)) (node (lf 129207851638955) (lf 828753600028393480) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457387) (lf 999900283486847014) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 972881984257458214) (lf 286725)) (node (lf 125905692565667) (lf 1035940071326973976) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 1117010363385823296) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444022773874507946) (lf 7969741112153366380552) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1155211) (lf 774704907143184412) (lf 999913478834339920) (lf 1155211)) (node (lf 97318390292621) (lf 7822320292945868685340) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 9150639019429028773972) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 3422740499) (lf 116553870213131) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 1130534358420930582) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 819740897712504856) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369576581) (lf 8486529194683838267446) (lf 15369576581) (lf 15369576581)) (node (lf 15772459235) (lf 138002265882694) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3416479) (lf 999890383721447462) (lf 1335431)) (node (lf 819750800901554310) (lf 1053962166686400536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 9150503904843137646664) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 972878683709308936) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 1116978478555529244) (lf 999917877283504216) (lf 112710479093893)) (node (lf 7449468967) (lf 8634031075386093895708) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 9150639028225121796196) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 8191120057635816423436) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 136348502523968) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 9150566939844758159404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 137999715991588) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 8191327227616722354196) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 918828887084204056) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 981894675969933370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 630578719320277000) (lf 15906676901) (lf 15906676901)) (node (lf 3244363) (lf 6494001601647080685604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 85771235328024) (lf 8191327239711350259754) (lf 9463472261)) (node (lf 1333122666856742920) (lf 8486276978811053899804) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5436465229) (lf 8634103157169387765832) (lf 5436465229) (lf 5436465229)) (node (lf 16040960209) (lf 7969903241739952013320) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695883) (lf 1053936880133685292) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 7527091331768779194412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401673) (lf 1130517864806744072) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315055288) (lf 7969903243938975268876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84023517546408279781031942) (lf 1053954472319729740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 963870381587300406) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1130500274902138922) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 765694407004733462) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 1116992771199516696) (lf 14966579351) (lf 14966579351)) (node (lf 14564335817) (lf 1026940568519524410) (lf 14564335817) (lf 14564335817)) (node (lf 135255904018598) (lf 6124994647185017716744) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408215) (lf 909828290805055524) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 972874283515314224) (lf 1237127)) (node (lf 1053937981860438154) (lf 954848888547131420) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698586323) (lf 8634058123372137234508) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 855765302456254476) (lf 974947) (lf 974947))) (node (node (lf 401425) (lf 112159514787898) (lf 401425) (lf 401425)) (node (lf 12416606357) (lf 918828887084367916) (lf 12416606357) (lf 12416606357)) (node (lf 119311441764553) (lf 1130494775867523092) (lf 119311441764553) (lf 119311441764553)) (node (lf 140754267504860) (lf 7674539170375017906196) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5972893717) (lf 1117010364661170262) (lf 5972893717) (lf 5972893717)) (node (lf 1663171) (lf 8486421108292781178934) (lf 1663171) (lf 1663171)) (node (lf 122610177917086) (lf 12752191605) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391789) (lf 82470351978518) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 125351036977176) (lf 6644097059) (lf 6644097059)) (node (lf 129207314800843) (lf 963882476215304256) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076801099) (lf 6493992579054663139336) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 855780697364103206) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 936839987327451174) (lf 548875)) (node (lf 15369281669) (lf 981901273039798296) (lf 15369281669) (lf 15369281669)) (node (lf 13758980237) (lf 1117012562409111616) (lf 13758980237) (lf 13758980237)) (node (lf 7315742765) (lf 6494019600652427411464) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 85766202163211) (lf 130854232637544) (lf 1155085)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368533) (lf 9150566962934502342742) (lf 14564368533) (lf 14564368533)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 117657073008704) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8633995055385167888428) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439179) (lf 1130500273828397082) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 972881983049498644) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 918820090991050776) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369674885) (lf 9150639002936354357302) (lf 15369674885) (lf 15369674885)) (node (lf 15504007363) (lf 138004682096710) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 104463939977242) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7969786166841337839658) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1117018059967332376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 8486457146985404858440) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 936853185225162760) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 94562295316491) (lf 114356189265990) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 9150548916650155622428) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068439) (lf 1130480481410842632) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 792710507210866700) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 963880280480464968) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8634112148975479734316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 101166210785318) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 7453178242589612261398) (lf 3195157) (lf 3195157))) (node (node (lf 120956816359564) (lf 1026915279751708696) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933703852103) (lf 981896874993221690) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616103) (lf 5534689829625983565832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 7969741127546529169444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 9060171800) (lf 972878686393663536) (lf 10000375941)) (node (lf 32438747504683) (lf 819740898383806492) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448525) (lf 9150639012831959007304) (lf 14027448525) (lf 14027448525)) (node (lf 16040730801) (lf 936823496263729160) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433759) (lf 100059853537291) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8633895976193365557292) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 1130534357481406472) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056411) (lf 936825695286984716) (lf 2056411) (lf 2056411))) (node (node (lf 819742003734659206) (lf 981901276328181844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819284142) (lf 1053942375476887606) (lf 12819284142) (lf 12819284142)) (node (lf 6376087631) (lf 1130517867088445482) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 104465953898518) (lf 3309863) (lf 3309863))) (node (node (lf 4362313753) (lf 116553870163992) (lf 4362313753) (lf 4362313753)) (node (lf 118761216090248) (lf 1035953265466703930) (lf 118761216090248) (lf 118761216090248)) (node (lf 7047274597) (lf 675614715594063880) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 90166933372964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899151881) (lf 119856096296984) (lf 12752191592) (lf 4899151881)) (node (lf 26941055131685) (lf 1053928081825677340) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 119852807700491) (lf 11879456909) (lf 11879456909)) (node (lf 12349489300) (lf 1026915279751872556) (lf 12349489300) (lf 12349489300)) (node (lf 1117012018962530504) (lf 1130534358286712852) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 25636552798) (lf 747678906701889556) (lf 25636552798) (lf 25636552798))) (node (node (lf 32437539397651) (lf 1035947770391609434) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 778333) (lf 138003608961118) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 972859989864153110) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 918844280247222296) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 1053954470104891456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13355938164705535279146) (lf 7453223270889304653832) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359079) (lf 792724800862027814) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7674755353052736733222) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 1117009263874179096) (lf 3691372583) (lf 3691372583)) (node (lf 14027432077) (lf 1053968763756265536) (lf 14027432077) (lf 14027432077)) (node (lf 1941739) (lf 855780695350837256) (lf 1941739) (lf 1941739))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 122058542137414) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 8412634117704157593628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 8634112172065223917654) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 855775198061051916) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 125351036977163) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 8412670155297269645356) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 1130514567479771162) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 972858889278636052) (lf 3178765) (lf 3178765))) (node (node (lf 1946378253) (lf 1026906483658555416) (lf 1946378253) (lf 1946378253)) (node (lf 1026937276696379524) (lf 117653516058682) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 8634112179769926238370) (lf 138002668781648) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 1071961175254482970) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 972878685991010346) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 774704901707366428) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 8412679177889687191624) (lf 14027448523) (lf 14027448523)) (node (lf 7449927727) (lf 1071961174046523400) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 936859780147445834) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 1108004270019068054) (lf 1130493675550572552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 101164465848332) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954848892909928580) (lf 1035937874518523976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 900819985864540214) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 909818392046288934) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 855775198732140566) (lf 3227927) (lf 3227927))) (node (node (lf 778271) (lf 100059853537304) (lf 778271) (lf 778271)) (node (lf 48933166964745) (lf 981901273039798330) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 828743704423596040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7453250307880231714852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1220741) (lf 4295163915) (lf 104465416650800) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 7896026204447548293148) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399313) (lf 8634031101774372962380) (lf 14027399313) (lf 14027399313)) (node (lf 140753462198448) (lf 1071931485487693832) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 918828887084318764) (lf 3959840803) (lf 3959840803)) (node (lf 5973385241) (lf 1130488178260787212) (lf 5973385241) (lf 5973385241)) (node (lf 761917) (lf 675621312663830548) (lf 761917) (lf 761917))) (node (node (lf 7896026205551422750854) (lf 1117009264881107028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015575691422) (lf 7896107283534492270646) (lf 105015575691422) (lf 105015575691422)) (node (lf 778271) (lf 138001058758704) (lf 778271) (lf 778271)) (node (lf 3522857) (lf 104463671541782) (lf 3522857) (lf 3522857))) (node (node (lf 532505) (lf 126450682773528) (lf 532505) (lf 532505)) (node (lf 99740291179273090748661770) (lf 954873077803057216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 8191029983444245594120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3318163) (lf 936838889426518052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 126450682494987) (lf 122058139484230) (lf 900799099506311300)) (node (lf 59926403964941) (lf 954848888547180572) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 8412679184486756958292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 5682272791614206427148) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 128649974464523) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 1130496975025029142) (lf 136354006221000) (lf 136354006221000)) (node (lf 3187075) (lf 855777397621211156) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 1035953267681312868) (lf 50031738707987) (lf 50031738707987)) (node (lf 14295867587) (lf 8412679167994082541622) (lf 14295867587) (lf 14295867587)) (node (lf 761937) (lf 111063426048074) (lf 761937) (lf 761937)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 1026930672914726936) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1026937269984591936) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 738665112659066888) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7969930279830390702118) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1053959967663112216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 7896125307828606435400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941733) (lf 104465953783816) (lf 1941733) (lf 1941733))) (node (node (lf 95118293082253) (lf 1026906486276390940) (lf 111063425941578) (lf 95118293082253)) (node (lf 3288719399) (lf 7896161312436369653788) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 9150612001129799385178) (lf 65426780905495) (lf 65426780905495)) (node (lf 974903) (lf 855777397084340236) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 126453166161984) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 9150548925446248644652) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 1130500274499485732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 909808495569223700) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663780156267462668) (lf 819749693805658136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 128649974513722) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604255219359170596) (lf 5460866824533992112136) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457353) (lf 8781559990880253329434) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 9059893259) (lf 999903582290165802) (lf 2483101701)) (node (lf 7046832165) (lf 7822194192156302082076) (lf 7046832165) (lf 7046832165)) (node (lf 16040714443) (lf 8486484168583169130568) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 999873890375745544) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433745) (lf 981879282806915083) (lf 999917871512141912) (lf 1433745)) (node (lf 1450033) (lf 8634112140179386712092) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 138001058430984) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 104463000731660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447000599) (lf 954875280517398604) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414162721943142426) (lf 1116992771199549494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1130525563401519142) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 981884780365135896) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 981902372551442490) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255904018658) (lf 7674512142180183867400) (lf 135255904018658) (lf 135255904018658)) (node (lf 3473749) (lf 7453277329477995986980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 109960491499544) (lf 8191264192615101841456) (lf 188423)) (node (lf 129204227498147) (lf 9150404801462079504412) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 8634040108973627719756) (lf 6107603027) (lf 6107603027)) (node (lf 140753327751344) (lf 6124985642184786214924) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5435957261) (lf 4295442443) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 1035922479140782124) (lf 1466515) (lf 1466515)) (node (lf 8120901705) (lf 1130514566540247052) (lf 8120901705) (lf 8120901705)) (node (lf 2056413) (lf 6272586620770541846548) (lf 2056413) (lf 2056413))) (node (node (lf 1677910025) (lf 981902375839809622) (lf 1677910025) (lf 1677910025)) (node (lf 5570617411) (lf 9150485880549023481910) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099679) (lf 1130517867491098672) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260715) (lf 104463671820310) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 112155286831128) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 1035937872303685696) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 7453178234893030866952) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 1071946878650482724) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 128652189450264) (lf 972888582535184458) (lf 106507)) (node (lf 90673421238059478307651596) (lf 1035913683047809052) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308436063486623764) (lf 9150566961834990714964) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 6272586616372495335436) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 112155286831111) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362289702) (lf 8412616112101741101100) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 1130514567211335702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 7969786154746709934100) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609417) (lf 8412697182392592056374) (lf 15369609417) (lf 15369609417)) (node (lf 6913040483) (lf 138003206357080) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 855777398023864346) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 954875276826345496) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504266) (lf 981902372551442496) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9224444023324234498250) (lf 855775197792616456) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3285391) (lf 101166210678822) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 999903582021730342) (lf 548869)) (node (lf 15369281699) (lf 1053954470104891416) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 1026940568519524416) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 8191102041038283653128) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 819740903416971292) (lf 114361558171728) (lf 1269899)) (node (lf 95119232770189) (lf 7896107269240841109532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916693) (lf 8412697199984778100822) (lf 14295916693) (lf 14295916693)) (node (lf 1126035161941164210) (lf 7674539165976971395084) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 116557561364544) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 8043699245025388494892) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1130493676758532122) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 85765799510040) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369674957) (lf 8634103147273783115830) (lf 15369674957) (lf 15369674957)) (node (lf 15369789635) (lf 138002668585030) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 104465953931290) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1071947978162110502) (lf 1597575)) (node (lf 1035923583015338118) (lf 1117012562409111576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 7896161336625625464904) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 101164197412872) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1116978478823964700) (lf 118760007336024) (lf 112711552966797)) (node (lf 11879702699) (lf 9150539909450900865052) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 137998776573974) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 765688909446594572) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 136347495432203) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8486529189186280128556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761947) (lf 1130534359360454692) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 972858890352525332) (lf 3293455) (lf 3293455))) (node (node (lf 120956816408724) (lf 954857684640038936) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768226848774) (lf 1035937872303685690) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757741858980) (lf 7453115184498247565320) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293515) (lf 828753601907441700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 94560952975371) (lf 972870984980430890) (lf 10000343173)) (node (lf 1333122667527847944) (lf 8633850931400998748188) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465225) (lf 9150611991234194735176) (lf 5436465225) (lf 5436465225)) (node (lf 16040960177) (lf 909801898499457032) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 7822239236948668891180) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 1130522262853320712) (lf 8120901719) (lf 8120901719)) (node (lf 136905708208312) (lf 8191264172823892541452) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 100615985488019) (lf 1117004867103031372) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 981884780365217846) (lf 4362575901) (lf 4362575901)) (node (lf 995415378645057692) (lf 138001058709546) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244321) (lf 7453277321781414592534) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 4295442456) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 1035947767908483130) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365720846502) (lf 6493929528659879837704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 101166076461092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 12752191558) (lf 1368199)) (node (lf 1053936882281627786) (lf 963856087936090140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 9150566957436944203852) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 666609715362562060) (lf 974931) (lf 974931))) (node (node (lf 663569) (lf 116553870163979) (lf 663569) (lf 663569)) (node (lf 12013838485) (lf 954857684640202796) (lf 12013838485) (lf 12013838485)) (node (lf 136903762043093) (lf 138001058529300) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986864223) (lf 7969687075554907602964) (lf 7986864223) (lf 7986864223))) (node (node (lf 48929945329673) (lf 1026940568519524363) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 9150503894947532996662) (lf 1728707) (lf 1728707)) (node (lf 122609909481630) (lf 16845881528) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 7674755344256643710998) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 126450682822680) (lf 3422904355) (lf 3422904355)) (node (lf 129207314768067) (lf 981896874993221696) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 828752500516749320) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 792724798580326438) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 972868784883286054) (lf 286739)) (node (lf 1026915284114751620) (lf 1026937269984591896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 1035953265466703936) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 855777396815904776) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 85771235622940) (lf 111063425695814) (lf 42333143965709)) (node (lf 792728653582860428) (lf 8633977032190565351452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832803989) (lf 8486529212276024311894) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 738667311682322444) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 119855827861568) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 138001058578458) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 999903580813770772) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 954848888546885656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964864194) (lf 109955995140154) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 909831588668850202) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3359103) (lf 792726999885283370) (lf 1335443)) (node (lf 3288653861) (lf 1117019159478976536) (lf 3288653861) (lf 3288653861)) (node (lf 6375989319) (lf 8634031099575349706824) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 972881982244192264) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 94567328645164) (lf 999917870841004102) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 8412697168098940895260) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621101266) (lf 1130484879457419272) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577650871) (lf 104465953816588) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 963880280748900424) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 761941) (lf 138001058676774) (lf 761941) (lf 761941)) (node (lf 3227925) (lf 693636812966674454) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 1053936877918584856) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1026932871938015290) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 5682263782215928414216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 8191102056431446442020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 3892510731) (lf 101166881767472) (lf 11074117765)) (node (lf 58827831877675) (lf 7379517370382741323804) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448521) (lf 8043735291414593568844) (lf 14027448521) (lf 14027448521)) (node (lf 15906513073) (lf 8191327221019652587528) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695903) (lf 900819990360948790) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 666609718516678668) (lf 66526426882073) (lf 66526426882073)) (node (lf 958573) (lf 972854492306014220) (lf 958573) (lf 958573))) (node (node (lf 963857191810515078) (lf 1026937269984591883) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819284126) (lf 1116992771199598646) (lf 12819284126) (lf 12819284126)) (node (lf 778331) (lf 1130525563669954602) (lf 778331) (lf 778331)) (node (lf 3375401) (lf 972878684648833046) (lf 3375401) (lf 3375401))) (node (node (lf 237593) (lf 117653516009496) (lf 237593) (lf 237593)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 7453160220494521352200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 7969903257133114802212) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082328) (lf 111063023042630) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 1116978477548388380) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 8634112166567665778764) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 119856096297018) (lf 14026940557) (lf 14026940557)) (node (lf 101167016476820) (lf 1035922479140831276) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311374647496) (lf 1130488178931875862) (lf 119311374647496) (lf 119311374647496)) (node (lf 25636487262) (lf 7453232284685629177876) (lf 25636487262) (lf 25636487262))) (node (node (lf 50029725442067) (lf 1053962166686400523) (lf 50029725442067) (lf 50029725442067)) (node (lf 13758963907) (lf 8486457137089800208438) (lf 13758963907) (lf 13758963907)) (node (lf 778329) (lf 16845832296) (lf 778329) (lf 778329)) (node (lf 3408183) (lf 999881587628425238) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 954873077803057176) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 1117004865827602496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355929156955920744490) (lf 7674584199774221926408) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 8781442903887011250214) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 7969903258232626429990) (lf 1106053)) (node (lf 6912598055) (lf 981902372551442456) (lf 6912598055) (lf 6912598055)) (node (lf 121510062301325) (lf 1117019159478976576) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726117) (lf 7453277314084833198088) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 12751536198) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 8486421093999130017820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 9150639020528540401750) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 747674508655378444) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 125353654517824) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8634031084182186917932) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 137999044902938) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 81370840350740) (lf 3195149) (lf 3195149))) (node (node (lf 6241361947) (lf 1035913683047514136) (lf 6241361947) (lf 6241361947)) (node (lf 1026937276964814980) (lf 119852807749690) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1876069) (lf 138003205652568) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7674755346455666966554) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3473791) (lf 101166479114282) (lf 1089541)) (node (lf 7046832167) (lf 774704902110019612) (lf 7046832167) (lf 7046832167)) (node (lf 14966989007) (lf 8486466154184659615816) (lf 14966989007) (lf 14966989007)) (node (lf 13503516619794991923246) (lf 909801896486158344) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 954857684640038923) (lf 972888577166475338) (lf 1187979)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101206) (lf 1130494775062216712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1693419988264583272) (lf 104463000453132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 1035937874786959432) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001642) (lf 954863182198292534) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241820701) (lf 1130514568285077542) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 747680006213517334) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 900819985864507416) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1026937269984591930) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214755541699262988326) (lf 855765302187819016) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 7969759141945038684196) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1351813) (lf 109955994812423) (lf 972874282441424944) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 8043600157037493141532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 9150539935839179931724) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 130857723101360) (lf 5534689831825006821388) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1140957193) (lf 1035927979182309430) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 954857684640153644) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 1130494775330652172) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711431637323710524) (lf 7453160227091591118868) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1677910037) (lf 1117009265149542484) (lf 1677910037) (lf 1677910037)) (node (lf 175926223011888) (lf 8043681236124437119030) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909938767) (lf 138001461411888) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 909831588400414742) (lf 3162411) (lf 3162411))) (node (node (lf 532497) (lf 128649974464536) (lf 532497) (lf 532497)) (node (lf 99740291233317385855918090) (lf 963880277192015936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032805) (lf 675614717875765256) (lf 8121032805) (lf 8121032805)) (node (lf 3375457) (lf 8191327236412815376420) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960357789828) (lf 126453166161944) (lf 12348883014) (lf 109960357789828)) (node (lf 26941055082509) (lf 963856087936139292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 855766401967898636) (lf 2023635) (lf 2023635))) (node (node (lf 936845489248239752) (lf 128652189450298) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 30239992635415) (lf 7822320301741961707564) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006204616) (lf 1130500273559961622) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1035953267949748324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369609411) (lf 8486466144289054965814) (lf 15369609411) (lf 15369609411)) (node (lf 729169) (lf 138002266832970) (lf 729169) (lf 729169)) (node (lf 3391803) (lf 855775199000576026) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1035937872303685656) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688525) (lf 1035944469373550656) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407411962027) (lf 8781388844198808289288) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391851) (lf 936849888703545382) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 936839988938145830) (lf 1597573)) (node (lf 100617059360931) (lf 1117010363385823256) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 8412634141893413404744) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 101164197134344) (lf 1941709) (lf 1941709))) (node (node (lf 112710479126669) (lf 1035913685262712860) (lf 972891881472720976) (lf 112710479126669)) (node (lf 7449485359) (lf 8043735265026314502172) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 8634112174264247173210) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 765688907164893196) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 128651921014848) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 8412697176895033917484) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 138001461313572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8781559987581718446100) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 94561892663320) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 136347495432250) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426148) (lf 5534653800828964536328) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490121) (lf 936833391868379162) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 136348770959367) (lf 104465013997610) (lf 1409392645)) (node (lf 7046733833) (lf 7895981168451274506268) (lf 7046733833) (lf 7046733833)) (node (lf 16040845519) (lf 8634058121173113978952) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 74773770584072) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1071975465952804952) (lf 1695889)) (node (lf 4362477615) (lf 819749694074175532) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603593) (lf 138001461084168) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956054201) (lf 1071961174314958860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84022336846697872777953286) (lf 981896874993221643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575931) (lf 900819985864589366) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 91267317694502) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 747680008495218710) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1026920777309929496) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 1026938369496236090) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 7969660047360073564168) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 7969786163542802956324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 112159246352408) (lf 909823888732012592) (lf 319495)) (node (lf 129204361715875) (lf 85766202408988) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 9150548943038434689100) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 6272559594774731063308) (lf 974965) (lf 974965))) (node (node (lf 139273) (lf 9328656442) (lf 139273) (lf 139273)) (node (lf 12282388643) (lf 1053936877918699564) (lf 12282388643) (lf 12282388643)) (node (lf 5973286937) (lf 1130534357749841932) (lf 5973286937) (lf 5973286937)) (node (lf 2105581) (lf 855768601528057876) (lf 2105581) (lf 2105581))) (node (node (lf 5972893719) (lf 1035945571099918422) (lf 5972893719) (lf 5972893719)) (node (lf 6644359235) (lf 7822338321638029361206) (lf 6644359235) (lf 6644359235)) (node (lf 122610177982670) (lf 1130525564072607792) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309867) (lf 936831191234428950) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 116553870213144) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 1053952271081603136) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084363) (lf 693629116385280008) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 136348502523928) (lf 999910180299456586) (lf 221195)) (node (lf 90673421238057828838834188) (lf 1053928081825726492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262509879316) (lf 8486529211176512684116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 828747003226963980) (lf 2056371) (lf 2056371))) (node (node (lf 3422724115) (lf 112159246352448) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759362289686) (lf 8486403088396713525292) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765570287955625001034) (lf 1130517865746268182) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 792714905257377812) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 1117019160754192486) (lf 87421711769747) (lf 87421711769747)) (node (lf 13758963845) (lf 8486484158687564480566) (lf 13758963845) (lf 13758963845)) (node (lf 7181475939) (lf 138003609010270) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7674611231267590848538) (lf 3522875) (lf 3522875))) (node (node (lf 3020201989) (lf 963882476215304216) (lf 3020201989) (lf 3020201989)) (node (lf 12249124504285601153036) (lf 1026938369496236096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234498218) (lf 747672309632122888) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p38919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351e2f3835b09fa0f62693c087231d339e69391c3234e1bd46a3834f0dea0ad40338081239e0d341a882f5063602ec0d781c7037e33e48e391cd02ae01c40238ce6a39f1bd46aa51b3808e01c26b8c08b086a034a693c2b500ce35c40f491b31ae20ad41a78d271aa606bc0e381c3037e0d3417a91ce8ed71dac05a51d3901a1cd28e7c0850df235548e7804f00ce01c28e3c29f19f2343c02e810301ca04fc8e391d18e6a203439151cfa39633e48e6ccbd00ba0a7c0708d0f238e0574081876b8e4a446409f4701997a09046b742c581c202d439382c50e021daa8e5c07f0102342a8e4c81d0e6146d602e91b4a31b463438551c799f235b402e8433016946f615a806723670c2411251ab8ffa1d026b8c67f069a0c241754d2781760d4237cc6cb03e209a21a7c34f1ae21bd6184834c869f0d3c69386f522ee350c11886f8a3470ac41a846f9999a0114883434f8dea45dc8d1828b009e358c37c80c7069e46ac6a1519385ea0d326a9c2b506a10d3e03382b503d20d3c1124ced836e04fa66fc2b506511be61a880c919be1be46664cdf86a20ad46a186f523460a2c11a8d628df31bd4027917700e11bd637a80c1238d1bd666f91a323860364155807d0db61bd46a98295237a471c06381c7038606fc6cd8d051a32065437c815d02ae33b237cc10300ba46248c991b3016a0a846a1822505ea04fc39986f90e7a153c0bc51c7a34646e48e14ced99da33340299122a37b468c8e182ab06a2337c8d1802f236234640ca86f51aa61b6c14a81e91a860a8402f803301b2464c03e86cd0d96033c0e381c307e2366c6828d912312040c27e91bca38b207c39e46f599be468c8e180d923260aac03e826b0d9a1b2c14182691a4e00bc0198041236234640ca80950e2a1bd439d8351019e071c0e183f11b3634146c8810309fa05e28e1c6db0d960a4c14b8089056247028bbc0bb22ed47060f58268a37f10ec2b2478f903a1e3a8dec179016a1cf48ddc81f0e4146e61558350a347468c6b851b3820601748d951b78d9a062e043818aa30f19fc339806500ce0ca48c351b5820602d48d9c7210e461be437e873d0e6a05e42a58140a36306fc8b851af821205328d6c7370ffa1d2a8d1d1a3019246b28d1d1a3234e354c36e8351017603040df82cb1ac609b41378d2719be0ba402781a7015146b61a683091a86468c8d38d53017a0aac6b1826d04de349c66f804f235701c411a8ccca353207c39651a3a34646ac1a851a3a34646a28d5c0bd01920ad41558d431ac608d41178ccd1a4e012403851a98d9a19f433981c70386366c6828d8d0972126c58d51a78d9646660449198a34b101c1f65111811644423a6c7010e99468e0e3854f1b3546860228070a33f20943fb519d861605328cdc74d016a1c04393518f8d9a463a8ccc2b104c9465e185834ca32b0f248be5193835e1b340d881b31a3234148c8c087231f04440c7518d903a1c7a8c5c04d015146262178d8ca30f031c0648354a30b02ec8c1c0bd06a9460603382b522ff07a4112517d80c601da8bdc32f0d8545e603382b503d2089a8bbc0bd06a145d634886eb21b21ad28b9c04b21f545c6366916f810e063a86ec69121b90d3e1848d70869b0d3c066834c8ee71b2c15c8643019e0d42383c7070ee545b60f981f50d0d45a627586c08e0b1c1440c46b98d1245a435c516b8d26173c35a51698a921c264078709105e459e34886eca26b44d43ba470390261c0c3c38356a2cb0b641765163838e45241a846c58d521b128b0c6a90de21b1619786c4a2bf03441a8515d8de21b0235cc6910d71456e0f78034a2b31c243c151578e1220bc8a8515583d6013c107515388c6139c8a651518d3a1bb28a7c4630a8645360988490a2971e0c3b6c8310ed945260688566a28f15e43dc88250fb1451634486b8a287187c8a0c53d0dc944fe09e82fea27b151489dc61f0dc9202640486708f7720543dd51398fa21f7c3be51378f6e1f2e41887caa26b20c440751338e061dc417f47c390621f0a898c687005e00c42ca512f8d46132409e84a0a25b0ac4130512b855e098a3edc579102620543ed51298d3a0bf2893c68d097e116c23c5125803600c41c8512380c603c4038512198ae175c628511fa23e39241d78e3aa23f0ee472683b31c71447605d80bf0ac90ee61dc83ad1c7d446e3ca91198ffa1cda88bc0c5019600d288ac68b0b42444e36b87e5102a209a0f7c1ed03de1a1a888c43b07e1443e353855ea21b10fc069510b821e11d2259c6750d0212ca884c6a50d8d441e0318070a20b0f2403951038c4e1b92880c06301e201d225bc4b70cee12c287fccc309fa332287cc6cb1781158e045836521f1157e2b180cf0abd43f621b8564a1f7018c07983c700e543e6201843507d143de36b8357104620943c250f5841a081c01a50f38d2e138435c50f18a8a1b92877c831104143b61598264a1d707c413050e98d121adc2cd90e790221f8e41287e2a1cb09ec871c6d70ece200c41450e18d0a04b417650df8a4e140286ec6b721b71bac86cc80f21af20c441750d58d0219dc2e185bd056e0892869c6890d2e1ae2868c46708d200d2867c2cf219b0cfc19b50cb83e20abc11650c98a4e152c22f84fea183131422490c0a18f131c26e8bd6a18b30142628be0a187086412146b58d121ad2860c39f0781) (ReplayFast.packedGroup 6 0x31c8bf4d2584760904692518988664622936c5510285354669292531aa149ae0df926984723602911c1bf2445499e13582ca9b370a840f080810d961c943a580b5043a16a431686432312366a932d1d30e7d46ee00a80b523761bda931c7d50ebd34763658d1d1a8a470604491c0a4c30ab4321525383d6494a92fc065038a12a40a7525d821246723ccc7810f31496e04286cb050a099292cc7210169495e15686528e5b00ec02d80df032601bc3968120a41b0224906525581da0b2a929c6cb01120a0c13351bd83d246f2928c05b01ae0254037924f81c21c62926c103027d492e293845f0a9614028acc06722b149260df91b884ab020412a5247a3fe090c3a98816a3ff1a248ff523d8c7e48ce33d86730b79489e19f8356a4430a9c134520d8d9648f2678c8330eef20943bb4ce380b6037c0d981d9027e474c3a347798ffa1d7237ccca91a4e1de433f86730df20c9c1948a25837e354a37ccca90ef20bd436586f913ae21ec4f4833f144a0d5c15e8241046a0cbc518868921ba47fc314881100ee2094912877706720cec16a82d7244d289636686cb144a275c3c2878b104a1e343bb883b067219a4670c54f0dd91be669380870d9a19fc33986db19c6058c0ae8ce1244233dc906810b065a063c15480bb0df20b2c174829499c708ec0b1815d19c20ba46784ca98ef248cc6868ca9196608d46878d0906123442654d2331952339467152339952338c919921b80c6486a919d23319651c763da87810e3948ce9198d16a48b1d7c3ea871aa487341c91fc0ed05160b2a919cca919c608fc9198d0ea3cb0214076828b23c932a6687923f1a0e32a46598063009201c405e80bb06a23442654cca90ef21b2c197816313ae27a4518833f1a220c24684823504720d5c8ff924190261e1a91fc11d0cfe07f4178523d83e20abc134523b8552089291cc6b7246f1b5c408882510451d4e4018752a31b02d48c6806ea46b006c02281ad031948ce1748d06a46302ec06391b2a457153c28047058e0a1efa8acc2a922fd1de68ac877905d20d3491547798d961de41a6922519d2055c4eb51ff8d221ada3bcc77923fe0d346b392250d960ba4674815713d148be14581aca45b01dc69551ff8ef219fc8ff82f0a45719fc17886cd1a22347c043810b031a45c409680c7017601c465f9229847e36028ffc6cb069a248c48f89e923fe344290ec8330f9b20943e651ff8d9a042c8ff818d22e2489409680bb00e2057465f51598cfe48746b34779867e48a416783390efe1e3441d834d22a248ac19f82cf06721de440a87711ace48948ac9129045e055c68f82e919d148ae36686cb0a9e2892914c34d1a22021c91286cd0d96270c9148d7f0382063c085815719d148a636686cb0a9e2e02913c05d06ae0b0415f81b304ae04fc8e9875a9027205440947278e4e02d2912cd112447349c67d522199de47fc670521f8f921f7c41c47b9904a1ee290ec2ed23fe343a90dc0f1236548661f88d76a42f09a46a45159867e482c3bac35722b21dd290ac69b0aa21bb2909c0870d96099c132802f019a45c2908c5c921d1349e0de8d26a41b021c366920ca41f021c36680390076336c674920d8216067c0c6520b859e0ce2904c02f0036083c178472d8e5a207c38652059a16179c68a470f857a4814673870f1a5e08dc6b750ffa1fe32ca902c2b9240a0d42903cb250ab22c72902c70f234e19cc33e81af037e070c0e391cb069a12e417a92051ad235b421782bf058633e4687849b020647ca902c6cd15d62ba42ac8d6c9a6710e40694a3f887e1592387c2bd0e1e01dc9028a3f069a0c246728cb704760ba468d4ce5808e47aa66ac42f1a6528fe15c92070dba1b34339867d034e33940338309230a0d5411280c1038e007425c80a919aa260c5208a33147e04f42ac8d0099cb1b740d38cf31a1233940ab81931305481e0e1830b06a9481615e807724070ae4900c1bf06a147fe08591b0a31702ec060918a99ab47fc668819319a947fe0cd819519c51c3e38782bd23fb012c8f5c0630db21b6c03880f30cb91c3e8f5870f233b01940e1919c8e1f47ac8d882350e1e32c465991fd02ae0ba465751fd8dba1b344d5899f02e2260c17481a6a3d719fc33e91eb038606fc08d82e90e1d47ae8f591fb85720d428fcc1b3036233ba319c05f0e4a1d2c05a8633043947ae15e91eaa3e3095c05a91bb0eb11d5e40e8756a39b00e404b4d3b901a1d22387c22f046a32d2070c80d0e1d01de8cb8ce70dfa038467981b300ed1bf6365807b00fe02046848d29037e4732070c0d501c232dc03191f080ef339c679805d069e47d414f80b50e461bf439a91f902ba055c0af8cb719ca34ec0318047079201da8fcd1ed00ba1b340a084930abe154469e51f781d601c28fac4311a6547ce02e80b523a205128f8c0e101b632dc8d08cd6a3db03e408191eca3df20c43ba51eda36234228f5c6db0db219526c2cd370b66361238bc81f0e2d43be33886d721de20128f4c82f0dd9479e3449167105f1b5c877882ea3cb013c05451e3903e1d62039c06500e6478636e8045008e06aa8d2c4352349477e21684311b09477639180b4a3b720343c951d980be018469951d7887615a28d2c0850d9a1b2c8d251d58cfe19cc194834ca39f0d6c24d83a8a39b45c415891c7805e09a28c7c4311ab1)) (q (ReplayFast.packedGroup 6 0x7241a782a31a9e13f46718d4a9a4306bc3668723101a1cd46b68549038e32ac6908d429adb1c8c40687351a8e488c0d7805b039235b40ae9193249935b66a380cf01821b343658d0109fa338c67e4d4799ae1cc49118077241a472c0d7805b026e070c6558d491b060a8c05a8721103e1e8c68b8d471aed05b60b8816d007a071c398803d069e070c03b920d0d9a19cc365867d0972065c67cc2a319ea353c24d86311915065e01e81c300ee1bd466b9223241a472c0d7805b016a1c8c406873519f2350c24d8d6c807b064466b8731032e488c03b920d239606bc02d8d491b060a8c0c98195016a33a466d872123ca462c40f8d1f04d61bdc3ac803c9b1b12342774d258e62033c06086cd0d96338c6924d61891a13da6a8c1590281350e02d815d028134e605d80cd0595349603b920d24461be4691d2051a31343e2f383d89a0f0bd41124cd78e6210c43fec34f1b051cde0ae8d228e63065c3268731085e108c6c981c71af11cc603b92230e62344437a8d0e8e63065c06786cb019a193432185a9035e1cc46c08d950386071c1d88d0319ae3662398c3b7019e1b2c06686430b5206bc02d86cd1a0e15240e38cab02ba040c39883a50f2a1ff439b8d9a8e63001c3984d0780ee341c6bf8d1b8dea35b2683c3b7032e033c36580cd0c9a190c2d481af24da070c6838cd78206335a683c0772446072467bc6f519f1335e02d815d19ad065e03b9223035e033c066805b0d96065c6868d570386071c6738cf71abe190c0ae81030b5235846ac83b7085e335e24d814122360e9a01ec077241a352491191cb019e030402d86cd0d9600f40ef801504ae0d642f3921899ab477c6c684291b2132ae6bf81c519f51c0638f80b4832f065c0e386e7848236021ebd2731a91065e03b922300d23494380917f061e0c240e44077819e033436580770c8619ec33985c280ef01dc0e181970667360c1528d30832f01dc0e18d8300ee070c66a8d7f00ee070c19981971a62033411a82311a39065e03b81c32446065c6884333a446033c06086cd0d960ccc37c8d0907ae338c90243d7a446494c1188d06866710cc06f81af00b601fc05a81970e3e207438a8077038601fc06680c10d963524132925b04d6354466d41978866037c0d7805b00fe02d4390881f0f461d6439e80770386033c06086cd0d96338c03f8433035e1b343658d31242e32ac6bb84fd0bce2f2412b83d707b20ccc19a86e7032d01de03b8cd719e5065e309801106c20d8c877819702f1345e06780c10d9a1b2c671c36507e1335e11c8d0299ab01dc0e281c719f51bf606680c10d96076c0f0826919e918b641288070ce101de68d919300ee345c68d862d038e34f466a91ed0dfa488c684815d01be06bc066805b249a338c39b81950ffa335c392925b016a34a42b882a31a7219346a140779a3618b409b80cf019a19ec33986cb1a5647543a580768c5b464c3164d1b9a2e346c6984d23820601fc8fa81769a3704dc91181c902ba037c0d7805b0d9a344408191cd0322463c0ec4d179a2e0bd41a68d1b1a4647368e68731007200f466d8d1f23ca08d46ab4731a446344408181370392057406f81af00b61b34037870b103a1cc46cd5217819a030436581db03c2485a8e6c3ab24d635e49118d11020601fc09b81c902ba037c0d780cf0176016c93781410e62207438a927108ae0fcc20a91cd19b549c605d80c1032606546748cdb009a1054055526f8d9a34828c7d18f0e8d49ae1d88d729a471b7491181a905ea0d346888103026e07240ae81af019e02ec02d86cd0abe124c0a08731103a1c2c69183ab1ae60ec46bc9243882a115a691c6dd244606a417a834d026e07242a4815d01be016c037803d046a348c6ab51f58d9a1cfc8c7c80d0e6a366e0a08d218926157a68dcd1705ea0d346984d1782ba037c91181af00b634843168d0900fe49343988737103a1ff438a87251a2e02d46cd8d1b047e35026cdd2231a1201fc06f80bb019a0afc69591e50596335c1358d518072366a68bc0cf019a19ec33986cb23ea350c3a5c5c30c8518b6911862d0472345a316c1af046a057406f805b00fe493439b87fd0e4a1d2c3168231231d18b63168231047235426cdc195012918b602d815d035e493439b87fd0eba1d2c392807f01be033c05d80cd0d96078415080b5043a16a4165864304d6095c6cd862d038e360a8c7c1af019e03343658d1d03c20a8405a821d231e16a43218d629a43488c36e81a924d6490c03f86dd244606a402d815d035e490c9268231046a1cd4406873f02060644690817909fa348c6af81c71aad348e066923f1a46071c68f5243a446033411a823124863432690c6dd244606a40668235046249bc690923f1ab549be06780c10d9a1b2c937526b8dba488c0d4819102ba06bc06780c100b61b343658d0900fe040c9268735101a1cfc0bc926b1a6e49be20683eca4d713f469e81c71a61488e0df926b1a6206fc906926f2452488c2178d72a453020403e808319b2352c8d29228a44748340df92231a9148a62b88d4ca447488c0ae80df037e49c4939926f035e016c91480b4a4e70a6c6ab5271a4de06fc0d7805b01be48a405a82a31b061934936c5711af148a69149223035e016c391880d0e6a49b2937c1c1037e35fa914d26b037e34c40df922905ea06fc68f917f819a) (q (ReplayFast.packedGroup 6 0xf5c0b7803d1aa505be0b7808b007a1b34365871f031e00c41f880d10e7905be1eb803d1aa605bc37c863107ae1cf415882b919ce0d3c66b85e7046a34da39ec03d06a20f5a38fc63102de343411a8d088c63338c1ebc16f007a016c36686cb1a2248940438d27031e037c017803101f2042c1eb8d7707e20fbc6b980d1083e10f421a843b07e618c41348d991afe02040dd871f01690f5e0b792251a221b34043803d031e042c674815901f2008c017873d01be1be404192691a6248346a483d70bce1ff415b8c9f0366016c3d880b4993f10a46b947b180b61c8c40687351a0e04fa38fc05b0e3e1c8c40e880d0f621cd46758cff193e364a675c3b108951e8e3d18d0499cf356c6a285e71ac5335e6a282351a511cf60b786f9007a016c36686cb0e7a344491287fd010e063c9078031021633a40ac8cd701020a8c2f38d7707e235cc20f84350876037c6bc8d7f076206ec8c64cd78c620a9c6a447a38bce33d239ec16f007a1b7436682ad0c9a037c6888d79010e46dc0c7802302161e8c0b792251a221b34043803d031e042c6748159241e016c20f843d087e35dc6bf8d7306b61cf23d1c7a301a5327e24d8d5119d51e8e07681ac8e7b0ec424d806f07461b9e3c7870a8c6305bc01e86cd0d9634446a48087238e063a0b7c0df02dd05d669887fd0d9a19ec33986cb0b8e35cc2d98c9e82df05bc0ba86e70e7a339c318473d8dce00f48fd46e78dce05d2398c3f308ad05d60ba816f19f23574398873d1ab2339c6958d630d9a19ec33986db0d9616cc2e38c9f178e08c43d1824b0bce093c6ad8b21234a0a4a3d1cd450562347239ec73102ea05bc6ae803d057210e4365864306aa19ec33985c306123552398c16f1aad18c611a8cd682eb110c39b816f807a0af439e81751b0a18c40b791891a7a3622318cd85083e0aa421786310e62193466a46318d9a15946c9417583621cf4154803d06a235cc8bf873d055233e401e87a306aa1bd417a831b02ea35ac1a78cfd0c62345c67b41758f461cf401e82a906aa0c6c17a917f241a33e403f805b02ea0d3c67e863119ee10dc21d8d4d1b1e0a8c68746318ce619f42a484b90c6133f63d1873d007a0aa41aa831b22fe483467c807f00b633fc67a8731054633f4687c0b51a1e463c390463180fe1b3436581030936322c31891f282eb01fc36686730d9619f421f843923aa12e46a68cff02ea040c24d8c8b04a247ca3d1d17f0e7a0aa49068cf900fe00f402d87a30c9a35e28eac43f0872364a3d1cd99016a1c8440f87a31a9235e43fe87311a1e35da8bfd1d522fe00f436685710aca35fa687c35b1a1d05d63668174a2ff45fc8eac73d007a0aa41a8517fa2fe110c6af51d1837235fa8bfc43f21bb15c46bf473d807a46e439e4d85883e108c68b917e9ad719346b54cdb8d12437239eccf9007a1cf46bc80f519b6107c6c24cdb8e7a35e407a8cf9007a336c6bf84371b09336e39e8d7901ea33e401e81b919b636163268d7312d71ff469886cd0cf619cc36585b30b8e25ac4b68c9f178e034c1538d49058e093c5904cdb8e7a35e4698807f00b610d421c8d771ae60ccc3fe835b0b6602d4391880d0f260e941db8d808e7b361469e8d311b0a00f4366856519f201fc21f843b1ae61ff46bb85b306b61cf466d91cd8f22463e40f87a2a317022415380d287db022c1f64d859b0a35ca8bfc4251b11364616480d299b7343c1e98d4907ea346c66d4d8580fe016c21183b122fe1d2c1998d7f037202d4391880d0f2615441d183a706b20d6c6c18d851b2145fe1d8842300fe016c6bf8d31037245fc3fe83330b6602d4391880d0f2615441d3517f884633e403f805b087a35dc1ad917f0e7a16bc6c0517f8f221e4c40f880d0f461c8c1e980b507ea0a84877ccdb1a3635226b4c0b523a2050267cccf90d9a00f46b485649b3702d438f8723103a2034385879300de001c1d14d8781da351a6c1c6cd0d9635b604583f09ad333e421f84371abf1b6436d86529a8f019c15480d28e9719ec33986cb0e9534f6366803d083e15923fbc7f7104a349641986e88e970ab43a54d178d9a159267bccf71a2d34861f9844a9a370a9c92d4cf98a9e35fc67c8d179a3634f267cc54f19ef338c11a8d5e99c700f48dc4cd7a45a34ba398c08b0d9a1b2c21a80f50e620fc204cc03901311cf6210805b06b61cf25dec05b0e7b0ec41d247378db21b6c32e4731804e034a394c26d0e1d065e04486cb056609a401986cd087a0fc20bac551177905be6ac864d1b0d00f606f803c82db1ca405a40779a0213f467e403d80ee071c01e8d7280ef05b403b922303921bd401e8d6882db00f40e18d72807b34943988077241a1b34365816d007a2f240b781c71a92360c68b85e71aed05be366816d0d9600f45e48d470e62488c33d867303920d3c31585bd178d00f60b68d47035e016c01e816f038e1cdc67d416f9a8e335c398922300ee48348e581af00b635b467180b4807b351c398816f007a071c671819682db05b46a38cd70e62488c03b920d239606bc02d81750e7a02d46cd86cd0ce61b2c33e84b9039233e41a7473d9a8e488c03b920d239606bc390881f0e7a05e40818cf719f505d66a38cd70e62488c03b920d239606bc02d81751a4202d46718d9b838e36666a482a31b05338e03b920d2446033c06086cd0d96) (ReplayFast.packedGroup 6 0x1f223dfc7df0f7d1ebe3ef87ae8f3f1f7c3cf47fb90061fea3f8c8030fe11eb640187ac8f3b200c3ce47e790061f9a37fc8310dfd1fd641887f48fdb20c43f647818f0220023dac7810f691f563ea87fe8def207c37b46d7905a1b5a413c82b0dad208e41186d69043208436b480b90521b5a402c8270dad19c640586708dff201433840158dfe005237dc6fb00291bde37b80148de71bcc00a4cbf820601746764cbd80ce48ea65dc6a522d132e62a19152996f02248954cb5811244b21f4c08b07d102be04280ae815b0214056422580ce08921f5c08b07d50fbe04583ee8bff1b2c2ff422d80ce08b2114c0670451089e03382268457019c1154269811209a2130c08904c1098e044826284cb02241324cb3811243aa133c08904cd1476366851c8c071b2c301451f8d9a147a290c6cd0a41146e366851a829b01940a6415380ca054a0aac06502a902ae04280aa81530214054415180ca05420a7c065029d180636586008c0b1b2c30245fd8d9617f203ac06300e906260438188830f021c0c3418d810e0632291c6cd0a4501c61e7807092d702244b54cb18d4a4572657c049220132b603390ca995700f46644ca9807a331a653c03d1985327e01e8cc0963700f465d4ab3807a32e23afc03d196d1d6601e8cb48e6b00f46584723807a32ba390c03d19591bf601e8cb2884300f466540b58dfa400c8288f8f2076017c14e807f03c206c407284211d7209bc0ca82570eb21d7c40f87d50e421c6c05a8095006e00e43918e2a8843414439a8420900f0ba481947a980ca46ba3d1c59100691d9e40187668f27090480c4779846e41023a4c4e90d4e1b023a0c2371f351cee0ca81931cd11cd6022806523ed1bf637e900320a23e3c81d8f5700be0a7403f81b703c203941998eb904de065412b87590ebe207c3ea87210e3602d404a80370e4743ec84c8423211d1bf68019051084308d471543f98eb61d64406881f0e6a1c840a0855701690fde2b2856708d614821ebc61b05250d863bc874080e301cc924807300e20d3203bc551163501c603b807300e2461c078867f23660bb219ac7810f5101de3fe807185ea01cc1558083232e0d448fc80c1018e02ec0e3807700e201cc15583510176031c19a91a100e60aac1a880bb06c20b2a19ac2f5066a01cc1558351038e00f465b90ff07ae00f491f8cb50466332a1ebc03d19521b7436686cb035232b40ca8ab2866b01dc03982ab06a2071c05d80c70182465c8fc8083066a01c69298d1b234e25ac135801d00e200f465990ff196a32b40818041032a036404a81790e2a0d8e40e873a866b01cc15583510176465c8fc80c1066a0b2c06391a106c31b6c0ba8294866b00f465b8cb90542179c1eb8ccc80ef01cc1558351038e033c05d919723f2108415e80830d9a1b2c6798cef194e1bf4680807708560b2c13583f719ea1e4c1508c0b04ae2f2419f875b0ebe0cd41ab880d0faa1e143a487a7104a08741ec88070d320d841b1867087ef00f4039919719620aac1a881c719de01dc65380c1057a1b743668d1b12d606a4669801d032a1c8c53c8a6915260cfc1fc83f721ed1e4e04186cb19ea1e8c150864d0c8633fc2d480e723360872391c6dd0db643ec20e407380e600f465f8c9f0f26018c36e807123ee02ec3914c9f821648c48b84c8981f6055c09f4bd180620e5a55ec0870382063a4b5c6cb24411ff601e8cbc8f63042c01a4793808e021c36e86cd24691c8e0d691b68843017402f8cf287af020c02f803d0d960ab43268cc507ae108405a8723101a1d243c9821d03b607841348cb88f2700f466585af19811cf6248839680e701cc01e91fd197d1c960f4820e80e701cc033803d0cf619cc1548725197e1cf42de8227003a43ea39ecd5f0e4b01cc033803d0c9a32fc6bc80f10aee35f402591048e3f03c48d043f1811243b2039c07307e234c237cc063009201d21f8cd57046e36021a7c72501690cce022806323ed01ce0398d1082eb0124891416f808a448a039c07f00e606bc06791d90e9633541998d771a621ff46b9921706b605bc67d810302ea179c6a490ef24a6347c02080150dee207c39080d9016905d63398d31019e1d2c3fe8d730b6600f465f867b0b8e1b74365817517a205c455e9231034d05be69880cf0e961ff46b985b30ce619ec2e386dd0d9a04dc65584fd02ea179c6a490ef1a3606540d48ab080e700f465f807301121b2c153816f04d1063e07a8173886e034a0b7c0f1004a007403840738cf619cc365807302de0d3c6bb8d311a921ff42f385c71ae605d42d9817317a105be688816f23a101ce6a48073069e19cc01e867b0d96171c65f8d771a6235cc3fe806301e216cc2f383f102e901ce68880730cfe19cc19686cd0cfa1d2c0b784b91aee34c46b98d7f19f6126c27e8b73043218fc64440739a92063c1a780730ce619ec2e3863101e201943658d771a6235cc3fe896b0b66179c1f8cbd102e22af48f08070869f348c65440739aee19cc0c7867b2396352431886f90b8e476421b841f017e0d3c3658d311ae60fc43fe835b0b6602d42f3872302ea2f4440681710f262af41d283ab00e51be66bb8d7f09fa05d42f387fc8c6300f465f418f831e1d2a1f8c0e71af10f5e01e80e7198901e60258078869f35241508d30831f10fc32690dd1af105be21f874a807b)))) (q (q (ReplayFast.packedGroup 6 0x2ef47c44cf7836603c415582a103c2020402f82cb04d6095c3ad91e323a6496467b8f99038e486c771834b05ea202267bc433084a3e743268f9684eb09d41fcc0bb237109d61fc8275088b373c8cb8e2084eb0aac15081e119ee09d416543f9888a0fe23a0c6150e812ef68ce875d8036441a222c05f03c20a840d884448e5700648834445811a0aac040882305961cec135825723c6498c92c871b012a026c01f844522e63c621fcc3f902de465c75843f98542078402f81b1066639e41558081059609ac12b875b23a632fc17a88230e760fe46878ec687f31d748d5810307f205e213ac26b04ad09361268f8e8087017c404804301f61caa126c107016a09340ca8e2b0542077c0ba8fc884e70ab4165424d816a38ac0b78eb882ef064c6dd4107816a3de47f08d011c02344474c8195177a0a8c80d81b101ae00e469a8d230e161c341b18717012a025c1398275049a14c40bb817b1042193408387cb202a15c427f4bbd816a3de46808e011a223a640d8819501ae00e402d807f1a3e03d480a8bbd00de1c2c38687010e2e111404b4d1f816a3de46808e011a223a64801819501ae0aac01c8d1f0362065415580d70072016c03f8d2320360b2c13580950e2a1c04218900a9a4f194432786e49a4701bc3269019077a405268fc70d0e2e499c04a4d1d8546477268dc0f50596345e06884569a23340470080b520060aac688923f1f51344611f90189a1f071c1a54d0d8a821b92680c0b51a0203c480182ab0596343431081fd052934360ba8fa89a0f188414a4d0182de02d267fc6510dc933f615581c7031d1e4e0e3879299f304d408682ea99d7162c30144178c76034a05ac0b5209602d420b9032998f20ac1ca48318a6a1b5a3c9c2b922191d062c286028e5f1cbc38c45578c2a180a20bc0b51f121e4c0f0829d082e09bc12b926301b6020402f80b50362065439387791c4245cc83d842320dd105e05a84171d6102d605a8cf90e823fa48158ceb1d523fa41508f85032a03640ef8fbd05d23aa47f482a11f0a065406c81df1f7a012477d803f0aae05948be83c920b5155e7f482a1036203f47de804900fe017c66391c906c61c040bc88310aae05047a381c32306441a2abc4f9083e124c2ab905d038e15a2418c2f5061604fc7a341df84e2077a395c72b024120b6070872f23a620b403747798072035c418474199f202d43c98741046a1de267dc0fd02411de63bc8cfd19f633fc683803f046e3c7492e8f6899ff33ec072829d02ae33fc6d38dbb04de06540ef8cd699ff057c01b823722fa0f2485b4cfb83c20a7467d8da71a0239e492e919d1cd2006c0b28cfe9a0f08dc7644d01853a078467d81571cd2011c0af8cffa32a3b1267ec1e1036201fc072829d00be08dc6808cfd19fe3b241378195007e095c8f1926324b21c6c04d84451e3a49748b98f6699fb0a740f0823719fa3b22682c5410921340667d8ec899ff369c6e7803f24ba36ea67ec26f19ee095a67dc0e5032a09bc41847939ef21e4c7f04cf98666105c7f48ceb99d6385a679c2e30d0d00560a09119002933ae11c905e882f0ccc20b8fe1046a384220bc33319e633aa0d1c0ef0346105c0554cf78eb60d348e982f5197d33d6019839299e708d411b8e4699df07bc1074ced82c6057476b472ba3921caa675c7931ef133a624d814499cf050493281788f93107c78c8425084e3c6c78f81c70f91338e17a91f299af0ba46f64cd58092441a669d0810b5e41ba20cc4190159333630d82909997114432e4cc98c321b92661d1130b3d1f2615c80d28f2702d466187931c0119c63e48670998f1cac0904cc399863fd2002c095000a095a661c0e505360ccc74c826f032a077c7d48049198645f46648eef24ba3ce40af8cc699930594663c3c9202d330e14d80e506663a64137819503be3ea402481b10102330c92e9231220e3ce405e80f300ba40546638095000a095c8f192590846402a663c10303621c648e9813f198b0bd41a54cc381ca3a6413781951dde03f401f8cc1812a1c643978120991303bc20a80ac977b0ef480c41df8082077c418c095248a095a416c123097e0502415c36906ce1a1a414c2b906a5209637886c89047011c883432b829e1abc1924323864619e419543f983760fe240fc1b9236918ce1528632903b10ac8e7472d81fa1cb240ac07d24a1203686390c4901306cc64448038366350a400c4231779026603e8098807b00f487f43b987760ee2037c05b00dd1676345859c8b3f1a2c2cf417780fe05da12bc08104ad05e603f817882fb01fc0be43a580c20e9204ac07d01290f5604183d4874701841d143a980c20ea21d3c061074d05ee03f817a843b017c10e414580ba05120a0c05d0281050e02e8142827f017409f43d381060f4a04bc07d012d026e03e809a88fb1a3423e44818d1a120223fc68d08fd11ee346847a87b3020c1ec46b78d121ada35dc6890d7511e634684788b431a2c2d045998d1616622cdc68b0b351ffe03291b28fdf205440447e5902a1fba3e3c8150f8d1dc640a87708ea320543a847df902a1f923d5c82510451e8641287aa8ecb20943b24745904a1d1237dc80d0df51cbe406872e8e03207438046f3903a1bca3c6c81d0f411e2e3c6878a8eff1e343bf47698f1a1da23aac78d0ea91f763ef87dc8fa31f7c3e847c98fbe) (q (ReplayFast.packedGroup 6 0x116c261847aa2ff119429051698dc606a28a9c7fb0ef5453640587e70b313b760428089010e39f40cd8edca1df082c14a50ed85fe44ac35b50c5905e1baa4a2c341218925064a2874112813e1e8768f869dbf021404390ef1dbd44b634b912ca2971ddc3b75133a26620d2896c2ff228a44ae383881aa21b022c043910588d61482382c70508f5440601480c1029943fe0cd81931d0d1fbe3f78834a1f739e423c4d4d8d12353276fcedf03363a02877c193032a3992876c1951d5d43ae15781f1044d43761549098a197014405650c78c1a18ac3d5883320b94316306824f104247bc19b41f783ee07e4343509983d2089a847c42906b60ea48e683d8885b10b41ad85b3075141fe0818d68a0f7020c2158700a0df09047fe505f8ade15dc725428581da0a14056505d8d321baa82dc2a7050641460f58260a097439c35b503380ca12da815c4632299406e2bf859ea033015c663471f8e3e0e8a180d21d0a010bee17d86690601405601c900b87ea025a7f4c2ab06a53f8604482b101a53f4630c85fe9f9f0ad41124fc9822e45ba6b4c05d1ad13f1602b80349f7b16347dac6ad0d0d3ea621885ab07493e760de811102a93e6e29785790fb21ee42404f9981da02b27cbd0d321b21bb26e7c5451b9d3e1636a8f470aa21edc7bcd0d70dd13dce10c8ff09ecf29941a38b929eaf15f42cd4f4788b612f423d4f3988b63ce27a1c7dd10713ce625e921508f63cb63dd88349e3f1bc43614f1b88d6147278cc10b030d3c2e33986e49e0b0cfc19d4efb8de23bde30a86e49daf18843724ecb8fbe1fe2764ce790901385e30e865c87331bc470b438f871e007c1cc4ec78de21b92762c0ef01593b0e028840d1d830d941c84ea98d8219d42d34e798f7e209a710c53b08ca12426a2c6091a89385e36586e49c231ee43f185990cd611e2700c53507fd37b630e86e49bbb082c1784dcf814e06b26c7c53d0d2216141f1851b1b1e17f26d3c6290dd1366610585a69b271abc25c4d918d5e0c9a6c7c6290a921ba26c4c80b0ff617ba6c2c6810b4e015c1b383908feb118c24847638fea1d8a6bfc5850bf935f629e83e30a3535e63dc85511aef1f642bc491b8b1200d243ac87503aa246a281c54f0a0535ce3e787bb08f535ae34891449ac7204c23d86672289357e2c48587006935763fa88209ab7110c2bc4d5989a611ec6abc11d03593556232851a9aa70b1c6c84cff8a5233fa6a8c13105e1353691b86b49a9313ac8ae4d45810602046804d4390261fe269ed24b1a631f3c68fc813228934062bf85ee99ff11742824ced8a7a148266bc0510155334e02e849b103a446c0a24aab807e017406c8aab10122ef68e487149557066c04a47a38b1617f238fc6e700dd111676585b31d810fe602280aa83a7156c235851a82ef06f4088818682df045c0c340b5837a0532058c20f05b60bb2021c1870316046428d40058e2e478c0024037816a010c01b80b11c22058c0ae90331dee3d0c92e903a820f191c37240b1a06603c490d8ef7220e055c00d8f43233a40ea01bc03701be00dc05a8107006e010c05a816f02ee035490d80d91b4e013405881a32436329c67f417787f2018c38f873b034a1934327860103a629fa0b7c037016a05dc0b780e71c8509361e58078806f00dc12682a103c2017c0408043016a11143d18aab177a042492e81c3029a41fc17a81b520de10bc393874d19a608725dec15d04723da2555c1c723711f260e385668f47093468f80368eb7164c3d1471b89f2157a222cced0e36465c222471b82c63c12222c1631e15077e2ca8686816702140d54037849a010c05a803707f238846ee82a11c5602cc0ef44198a861b920efcda7032a077c66b43f99b76055c2228e2a806f09341508043016a00dc1fc921b0e350fe6078882302ea0a8420c817501e2018c38f910700f21cec0d2801907961d6c1fc8bbd19fa12dc326864f0c021324555475b9d8a077c7e74037816a010c126921b054200dc38dc1751dc63dcc0b78e850336077a01bc1750542078402f803708330ccc39d8418806f05d4078806301021c7c883873b003200dc1fc82ab177a0b2c0d8826b04ae478c93192590e361f2404a81571cf1106675881df1f890fe675c81df1f9109360218d011c02058c0ae8ff51dde3ce492e90028087093402183f901be38421fcc043049a02d406c816f1d41010e12680df00850a3641583908087093405a8043020f37740b780d91d09010e1268107016a0fe40218d3d02de02ce155923f1bda08cc72340b1851a1062021c0431a6202c4059417781b2039c76140b381b23ac2058c2ab03c202cc05880d5177a0b2c13582570eb61d848e9878101b2039c73c8ec3197e193410c86371d95010e1998dbb02ee38841559197247e373c6f69193008534f690d8d3181b2369a691c2ad247d0fe612680b51c5605bc06c8eb8849b041c1268d2307f134ae22e84fe9a4708e4820477985b20baa1fcc0b5049a384408383f9046641021fcc1751f69093608380b5049a348c69582a103c234c411c83f905560b2c1358ec9032a1de269bc0650386034a69ac2ab059534c61558231047248fc7e84d2b84723e6a694d24f012d348e12681071a3f08e484e4d11838a0532687c61f0c961b9267bc6190c0509d68a58356849b041c05a824d04ea37740788cf71e5a) (ReplayFast.packedGroup 6 0x43c40c44fab8a761b9279ec0cb018e018c3668565195537566d38d9d032a36ba6d3c19b03263682397c0970e5e048a46ac61f0c2a0faa23ecf3d11aa369c23e84e909ce4a74808906b02ae1f0c6ea8deb80c6387c1d78e269bab008c00b813500c6009c35f82e91baa108489e83909bab019c03183af1bd608cc6ff47c380c6370c1d78db888fb37546d3815d1baa42cc6d38f3d09764a7c94e816309d63eac94d86a308b61f0c23e4dd5a54e019403180c70196159c6ea52a79b4e4a7c09e929aa53f369c947929ea167031c46a80cb0ace3d8a835c06500c6375c1d78dcca02301941de83b102ba3d926d3cf3d20221afc46a8da71ec6032c06385650d9a42cc224914110bd40466d386f12021369e6d392ab10b2031c06483531e7a032c274856720d5369e79e86bd0d7e12ec46a885310b213a4275886710c6116c29784790f6e435c0e888410886369c2a280cb00ce187c66586530e961b926d3c443004e005c1cb928b10e6187434f8da70ca5485e3089216a35b032c0638566a1671124953507580ca018c8d6413b8a4e47a209cc13b027246ea7b1c0631ec642cc1de8e3ca023235403186c3202241d47b1c3b1075e394a79ecf6325824ae479e52c1a572018c7b18e4ea57f018c72783b1215d4af603283b102ba3d8295dc45b08f14a3e354832f251d4ae62bb88d4a56f12f4268892ca52708bc1188e1892bf4adc95a92b3252523564af901111aa392a95bd2b510b24acc26888629c97032c06380650ace392c2b252b5a56a132426f892ca56b21642628866a5670194957c46309694a4e26a84df1255404606580c70d4e159a4afc8d512be4a4c9578f3d80ce408411c90bc92bf23549499011255e0194033895f1e794046949849911aa4abc0339011047242ca957c06500c6393c6ea84991c794a4e03288d5096e24240ea88669ec7032c06380650ace15943538e4b88d612d26e4ce2502be372246ac8d51ec6392a8d6ced11b6a0194031914382ae3722768c15d02c63b42842c21d235a05127b1c0cb018e1594366856709ce129c78f86bf2286009c00b83909ea31b3406580b908ae4ac48a04e4ba526235495790850d7e018c6558f631c963d44958848b0dc9421695780631956235406580b9210a115c95886f11a194ac606580b90c3e115a957c8d509de1a9c78f88d52526018c65580cb0172008c00b86bf1ec6392c7a88457227a04d27b1c15d00ca3dbc7b183b725393d460328063255a375246ad29309d223541978f50a55b055c6e04f51818e032c2b380c906a63d440318e309ea34ab4032815d12bf08e47b748d5a526031c06584e90ace4ab495592a911aa086494f48d5818e032c2b3806511aa3d444af52ad80ce01940318e0702ba3cf2954c6a51e3d4a4e95492ab109612ec06580c9018e0d4c83591510ace20e427387dd2526218a955c0c9018e019c032835106454aa625d86bf25520cbc42552a98192031c03182f506a6454431888390fba15e429285310dca4a9e30f885ea54b4544951c35725431e2c41d4e1b845e386a94fc1d511954a7642c81d511f54a6e0ea8908a5331044372500d80ce0edc11c900ca52f4a2c437529585060b2a949c52f0af14a4629f86e49b673bfc6d982391dd13eae43181d5120537be7d582391bdd4a3e033806505b20ca2946c2311c994a2e03392898b06170a388c7110f2a0ec41d1800700dd4a1e2fc85fb0b7907ee340868503f54a1629f81aca4eb011493a519580964652941c0bf017a190a940c40d24ff0d941f445158a2a45ba93ed16d04491e9e1ea86370faa1e9a0bec4fd02f949ee0db8103028949e602e81bb0e4d49de1b686868cb70a8410e46578cae1b7c32d43db8a7a0f6c0e94ce7836e040c0c9815719cd49d607580748ec3095c3b087810c6d49ce21e85f506da0faa938c16b067149be03382270056034a936c8110fc61662935c6930d6949a623192678d5e1a1a92ec60f24b94996023917ca4c715fc2cc525d8baa16623fbc7f70bd1496e335859e9e7314bc79c525186924942929c5cb0afa183c2cc83fd0f5e1fa2760c5a700ae3b02928c6130126100640587ad0801493e16e812b05e14936293854f09fd491631380a7052548ee1b9838500692f4600d8bd0a46f18441a2820105820a02675c08b011233aa91ac7eb0eaa090a918c62b0b6948b610c8ffca44b1a2426e85331a3d1f0e3db87c30941488e04580890cea155a910c537023e460a90ec52f0d1a47e290cc5a70d060baa90bc2010b41483e04580870a7e147a7a8c13d1ea148160158224a3130314060808b010e19dc2b385229cf339e48c451fd818603041aa51f9859e25128fbc7bf08f147d604580890c1a18444518741113947b62a2841c9283184c4a051e58c521baa8f0c6390ca9477e3d591d990221aea8eac6d70efe482a461c08b0112183c30588c30e8223128e8c085011243be31290eea39f1b8c14951c7810a021c2a18131035546de35584b48e5702dc39551b59d7a09c47e54d1f9a3e20128d9c0c50182022c043910d0ace147a8d7c57f0b353b7676e81951dba021404481931cbd469606180c101160d540394d638a5e358a8d0c8052327204c6b54d638d12134c41388050f7e358a4a0c08b011218343088940a31b0f4427f518989aa461e22e847aa2ff022c043853b22fd44fe351913ea307))) (q (ReplayFast.packedGroup 6 0x13e427e8daf035a06224aac1e500c60ec41d78dc283cb018c6dc895503ca3c4a4aac063193e0d7c1dd83ab004e005c246895507213b560328dc18d0219d425c4db98756018c64f835f077617142a480cb0172115c208840312aa3704241851b00ca3b540318db902ba391e2a7886a9b83018c64f80cb0172115c2088e470dca1afc27b49559ac21afc4ba435f80c60d7c95f8e1e86bf25541af8dc100c6389c03180671bf61ff46938f03846e384a6e0c3ab004e005c6e0839100c61ff41dd92c312ea1bc427b4dc180c60eec24692c51b6925560318dc11e0625547114f039b820ec46f54dc180c6387c83883bd20ed0d7e03187fd07560eec37084891e2a37041af8f029e2b018c3fe84890dc20d7c6da4dc18756009c00b83bb09120e4420883b112ab0edc84349498d0a19e425c45df8d2a45121ddc3bb12aa0eac06580b90822115a1ddc9550b8a15248198dc10bbe3c847bc8f150756019495b83bb1ebe123c24b89489e43152481983ab1e424adc24a848f12913c86033905f0762407417482311fa53c562b890aa92ab17144aa8f210a9240cc78a806720ae0edc8e6d065046a408a82bc54920663c540339057046a403a790c9550b8a152481983ab256a019c0318e191c0a08dc72842f785ee45d278ac3ab2569177e2ef8f211e2a0eec7894f21876a0ec479045df80c6177c6dc4dc19b8247341da83b12105473683983bb20e12556031895522d60be488f8e3ea2d7018c794911f1e7a0eb4726495592aa349a794c3b51e51417e03185711c913de62a4806320be38ea79ec063223e3942794c3b1076e42e2776c70923fd0d7e013801706bd37060318e1f1c4a0eb4711497d80c6255458d4975891a258c79447298e522aca4b1c48d0dfd2556065806700c6009c6c188d980e2329a452c529230d1bfe0138017072a188c1c8435f872a0e443118f2886bb1ad47bc880e85f30be41dd83bd21610be685583bf215907969608db883c707940f186fe85ef16cc15291dd23b60ea4008835f06ba47cc17c82f70d6a1bfc40745df9b7e0eb46de45c580c6111c2ef847d11b217146de8dc1114a36fa4a8c79523b644648ee8009028122961d580cb0172115c1f9806309ee0e1c2018dbb00c6019c6d88db91b8647342d7897512f9171646c8f3d08fa177c22383ab00ce018c4a88e391c764ac427b848b114a17142e0887303aa2462452c063075638ec27b8063026222942e78e3e91b311f42ef80cb018e019c03280630976137426884c5253225544b1897d096e4acc2b286af1c4223644a882191bfd254623e929b1dda177c4a883ab08fa35848b549518bbe018c4a88e26a2d7018c1748df09f3715fc304859a92a30eac03185df088e38940338dfb08fa009c00b85af091a13b41ca92a71f3625427b0c87f228a45ac35d868f10e6175494b4eed8bbe11f403380631dda3d843268e1b07560ecc11992c8a597160c2d352c980ce018c6b08e049ec30eac77692b1019602e422b8f610ca23cf496449758b9e17544ba52c98dca150479452c78d0219d425a4f6180ce17041d5847d00c63d8496392c912fa174c70dce1b1c114b26033806309ba39441198e04a58f019c23e80c9018e019427a83310d5e0b64935c35106593d8603380631bf608bc7094f298046005c8788134914b22940e889249ddb111c0318f61223e39322f2c57d0b31177e2ef844708fa17947948f6124d63bb494cc4dd09a213144b189550d564aca935c3ab019602e41da90b9217a115c1f98403239a42da7b0c3ab08fa3582794c3ab08fa0efc1db8d611ddb032c06390af0ace1aac72547a78c924a622f2c5df0bca1e9c1d5847d1ac20efc23e80651ec2057443f85cf10e51e9e23e929b00ca3d9423e815d10e621fc384926a8bcb0ed423e83ab0bbe35841db80cb0172111c85c845708224ac4033902300ca179479e815d10e616cc2e290be8bcb35847b645df888e0eac23e80cb0172019c77683b7076a3c8c7798f2908ae4ac4201841107e63c74214835b239a4b1c79582a50b661e9c4be85df0bca3e6c35d895110220e1c3f1859912e94b1e79e85c4a39b0d6c21480cb018e16a42b38565092613e48e683a89ddb019c77682391e2d171632486e48b83171433a85c0a58b3c0c961c3b71e114afe0338ff3047241da95ec49309d91cbe0cd872e9bbf066c0c98e8290f31aec2bf860924d9111e2238ddf07760eac23e80cb018e13d42b392be888f377c1dd83ab08fa21e42238d612579111e43c8ddf077a111c03292c302b23d92961c4471bbe4b061de8f1690f3377c1de83bb088e11241d5847d10fe217c35d8811102e203c3f187f121ae21e443790b1070e13da953c6ab251521e6953887310f24ae631492ab8d221ba2953c6930afa16dc118859c90f3019c35585c70af6162c2cc860910f14a7e1f185fca53b04c44204ddf88fa377c94dc4dd09be21fa8d6c4930acd3d8e28b85649bbf0eac23e844700c638ec27b80651b9a112471f8d611b72055c43f885f0baa0e1c4374447888e11241d783b100c611f41d583ad1ca235846e18f63235a124c83580cb018e15940ab8dde9c8f009c00b861f0c3a0e4a6efc3af0762018c23e83ab075a39446b08dc320d63d8c0d984f901f6339c0a08ddf0e66145c8c790b31c8d47368e683d2a1670d6c1e9507f836e41fa808c0c70046) (q (ReplayFast.packedGroup 6 0x3c8201ec6cd031a00c4365818b019e35b40df8072804b009436580c904d2008c06391712396019403187350dfa040c64f80270d9a032c6b68ca7085225f4033875f053a00f46558569092606dc03980e519c60d526bfc68921e532ce30b8d7e8a2b070428a48c38c26230a0d1c04d0345103e1578cb2851317cc20782891e563cdc0564f3d86ca0faa79bc01d003e098c06883ea9e5702f405f826300660faa794c43f0566034a790c5b30b8e21d278ec1e9044909f63b2827c9e2b173410086111ead366e154822a8003366c000800d0e3d3c4e18282289e0707a41144eff8d06170a77cc5850c2e169a74bc68506513a2621f8e49838e159232dc1e10cb538e67b3833f068629d26f5c33f068629da549c529152536f6840908d0bce40da549c5370a6a2a4a6cfca0d0a5a263a65bc6ad0b0616f217cc2f9223d0ee617c8e4d0772394217ccf2905f1145608c851487f303ac1fc497583d6083a44fc4650a3922660e08f1890e71a1c415886f8b1e00d21aec69106b921ae0f88cb690bf046428c916e905b10ec7b147158222467237fc6190b220f842fe45cf8c420b2a223c2a9044d02a602880a8885b183c2cc42f78d2615f493686b683cb183c874401780ca005c21681e5023a0eac17b83b1076e111c37f85d50b9e3dac03280630e6a019c95886e50c9239ec79f8f710b82066c2d9889e8b9f10442e746ff875622641db83b10b9f01947b5444787560edc1d88065019602e422b8f6a85ef005c1d580cb01720194031844708ae0bda223c1e5002e019403185cf1b3e066c216811d075617542238dd125621044031806500ce371439a86e50c92375c2e085af113d17562a281ac8b9f018c00b8065105a0bde8358dd0842b0b64178412588b211e202cc52908ba11e200bc44700b212ec0f280fb0756055c0d9801709ea13dc43f8f61092611dc40b81410f3a1ccc8d48215070e21bc2ea83c30076049210ac1e502ae016425d80171ec220643ee88170f3a21fc34483ab09ea124c0d98447085a032c05c806708ae217c29885790a9210bc76a83bb10e6173c1e182f7203d005e0f281570756016410a842d00ca009c00b86bd0d7e11f42a4803d0936219c27384b907221bfc23590110dca104443589750e2936ee37490d922891c0e38186ba9b7318e42e04da98a2e06226d3c1b301ca35a24bac42d076e0ec402c81e501f60eac244886b12ea3694401847d257925d6013801707220fcc01d87330e2e1f0c76646fb8f7211e210dc19b03263a2202cc3ab019602e46d3845707e610b437d83b503ca05641db811d00ce01648118975113242dc767842906b6086a6d3d16b08591cc603284b70196031c71085648df7079437d842d02b612640328867096e152423e84dd10fd1c5608e80631b4e069442046fb83ca10b408e83ab00c61bec21184291c9225d472246fb8df6018c0f2811d00ce381421683ab019602e402c8f3d12ea22647228da906b61cc410d46fb82ae079210ac063042a1bec6f58e228df7018c10a80671bf61ff46dc84111a4e3c0c713421b807e01f407d81b30f86036438c871523a61bec380821b027d36e61d58daf819602e422b4899819602e4921421580d60852435c027002e106c44c4215885a0edc1d89087075610b41db80cb01720854840840308ad085621683b703ca019c7fe8235209e08c47e380651ea603ec01d8059010610a41ad8daf0e6620240d9886b042a47726d7c0671ffa032405c80590dee4a5481b4da58376126c0a04975804e005c4b1c4030ac638841c8472f819202e4165412388ee048a216c4470e5e10b480690ac92ab009c00b853d113312241c8483d8a7a1072397c72f036610b403280671e6e08e47b2472f885a0eac06580b908ae1cbc208883c90d7474c07d880904261bea41ec063193e349c11c823520b120b606580b90756490a397c0cb01720eac22b842d03ca019c7f9872f082a3a5a397c06500ce3cdc07d80cb0172115c1f992b102c6037c01d8063193e066c3e1872f0e3211dc8e9882d1006403c24984ed08fa1afc2a586e51ea2151444c442d80c601946e681e5085a06cc07d815702821ccc1d5883d1c72111e2b88446907b018c06580b908ae21ac01f883c90d70fcc38b8063107a1f0e0cd87c2907b10546d246f78102078437b47c381b2025a2e2c6af065910b60f2849300c60eac95a8e3b09ea11f421685711c7110b62498063256a38ec27a847d0a9213bc0328dcd019602e422b854102ae152c43584650806146a1ddc0670d56170a01ec5490196031c0328063004e008c33e86730d9a1cd46c191710972126c01e895886bf074494e42f780b2037c0ae883d05ee21fa0f2c3bb0756032c05c8027002e07941af8391091a10b41d883b708ae3c8a216c0630756009c00b8391091a032c05c87c308ae36f21afc35f077617142a483ab004e005c216848d12c60e5417485a7091a19ec76a89750d7e13ca216c06303ca1714032842d093636b41db8eda885b25542e281e51b5e0edc6d783f3085e019c0328f231de63b6c201841503763c74738835b1b7210b4795864d046a3bfa6dcc0d70106019c77980c900b200943c891db231e1c5c8ee83d501320a842ee826b04c63be26d7c06307e610bc063806700ca01640118dbd1b5a36c42088403082a36ec1ad8dc30b5e20743c8918f07a6) (ReplayFast.packedGroup 6 0x2942ea53ab8bb201b463592168f3f1e7c3f453a989ce1fd29d3c6a709d245728bdc6f10d5245ea9d2c545273d4e8e27486c69e9305647a44b138a5e2c4a03bc54f00ed4e862a78551142d4cce2a793329ec33d849ce539f8c3e3b1a9cec57f0bd54e6e8899262a73314bc2938c78985314bc2938c28a72f08642da5329a65212829cac43d24ee35b29adc7cf26b54b3e2738cb0a4974b3c4024c6b8fd21e7c1e14b09961231aa897c45f0a9644bc92553938f961f829c8c11d097611ea7cbc16b1f2d4de615b927c984f4de461384c913dd4e3e2a48eeca71b02fc2b350dba1b645129c5c4df186134f634a8d3ca71314a422e82f1023a11fa9c3c0cf08ad4e1623690f4a70707544d55381887e158296dc7d910664b6a89bc527226d4dfe2368686a6fb0cbc8b2537b8f9614029bcc4c509be282a893c12d041a0bc26bcc4d11af2449a9bbc6c30d921a9c2775147889213448a380588f9f1f3c3dd8058a5b71a6c2a892daa6eb01440d553738d3230da9b8c2c125494dbe0f485c2a6db1eac692536b8f5620cc377536988760faa9b3c58325354d960b581a6a6c70adc112426383d6098a9b0c61d25954d7e0ea89fca6af14bc9ab5137a26e49323dec45d07a21344224847907fa1eb43de47db8fb645129aed35d0c26182c58b535d98aa1834582535b88ba437a9acc01d00660e429abc5310a4e313a7dac5831f69306e2988c1a9a630f4469853558a924bea915c45d24554d462e89350a6a713549a353518bb630b25b7c6970d262dba9a7c2c106ad4d3626e8bd4a69704742ea534793f6134450a500d8876159a42cc01710b13c86790900d268d3dc62978f709f2f14a47cb4c7d8a4e31f29a4c45308394d1e63b84c518614d163448d1ea68726c42648b1ca683138426384dd13e14cfe05f8560a67b15bc2bb90a0a13f427c2b890a48167021c0594a018a62149c5004263854e098a99dc3871e794ce688b93378182159299ad3350c16183458753359662184c63853338aa22ff2998c61d1d8d4cbe33b84830d814a8e95186eaa65b1544263835c98f714bc2938c7a85ef0bdc596512f8f9e1f1c897532b86ca0fba994c7c70f9d4c9e314865495732ae43088a46a48f0b0492351cb8a9e472a992c2a90ca94c8e293853118cd4c86356858f0d0d4c7e2248578a63b183458f531b8a4e29e298cd0e70d694c5e1b2931580aa0e4a8d0c68923414c4e3558686a62318243068a42a5eb182497a530f8a6614c454d530d887a195a8abc57321a6203c2b69156a61714c42998a94a6131ab44395307858243da96bc61d25ad4c162938b6a9627149c58953038a4e14cc54f511fa23e12ba825c6092096498a980c6110f5547de93191f70fd1432686486b48f2f1f543cb52db8dd24b6c2bc52ff8c1e43ea3efc7df0f0d4bf602b8394a5f718ac34c86e8a5f3117487d52f7840243a297ac60d15d94bce21e8652a5674acc3f452f18cae4bbe2e0858f19794bb62a886e8a5d714d440552e98596195a908c57d0d26484248dc5a70716246a96cc62925b1495e92b865ca4c3498432e52e78f7e4aea972c55123d14b8e3568328a5c31a9c8ae50fb8d1a43ea96fc6ab095d4b762288652a5b7110c3148652a59b4b341f552d9857a195a93bc36b24ed4b5e3788652a5ab4b2c2e08657196e4562584c60916114b3606880bf25994b4e2c0862b0bd14b4607a82caa59f1f7c4144c6b98d618443078b0c98d72ca43098c6a961318343058b08a59b0b2c95352c9a1c609fa3d7c093104e1ebc1ff52c58a5e14cc2988a90a587013c05552c1954e14e462b52bf97c614e453a52bd857a0a4295bc60b0c1231b295ac0ef01554ace3df8480a56338448ec52a7886a10f432c529d886a0faa94dc6ab0b794a6602583cca52f444c2cd526d85721962864c8110f9a4322928c6ab0b8d490e34d855923d148b67a185789e8f3d1c53d51d383a226623d8c08b09220d943d851cb8aa2321a49dc017127523ee00b88fa9273005c49c5189805e00c413480d11ad9416606680cf20b145ae1589200a26f1f346bb4d5989a6356435d511f8d0216f2879c46d006934063048d00a1571a743754d598a8a20443dc8d58a0d71efc3f4505f83f207ac2d3505984d200cc6b64d318d22134c6988fd29ebf3d7c41a50578d0219d42574189837a04440c4503790221ada6b9cfd308ba134c6b9501d8b06403a80dc22f0b69404635384e9095d403e35285bc98e7153c2a88c729e271354789500d898e13746134fd388ba49321dcc46f0d0d0be617c83b89f2f117467f913708f13e1623781491b253de62a78eec9ee3134c2404f678e1245127b1c5810c5617c27b0c7fb106e1baa7afc81323fd3d463d5881123fd3d1e0e789e49257005c4954f3789a212f45eb4f2b83e20abc1344f2189a2134c25e8c3a9e27134425e89f09b1f131c5054d1999e21baa68ac53924a1344e34e8f969a1718646c742f78b920bda388c0e30e2134262e8922c99c71a6c7c24cd38376334a4afc4bb12bd1bde02f86f682fb06e40be45038a4e140a665c61f19952076030881c8e5b058c3964815807220520f9c1f31e2520b60e0882c8f8700fc3e1497d8d4e4622414c609203520260e388288dfb14bc7a340b5822202d214ec05d1011026606b8098832f01fc0418d151a260204685920d1a12065c68c867b0ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1bc848d0906432c05c80bb017e03b432b865d0c5218e436c933b034e05ac0f6803528a2060c3438fb50d1e1aac86d9323179630141808c0c97972f2c1a086eb284220cc127877728d1027e4af861d2596014404292e9285a027c687c38706f2432c05c820728292bee87a945115f5027e76192e9285a257c2c1861d2596081ca3187411912014493a80851162347c1c890f5024e027c2a294271a1e4b5204fd2e9285a22c430e895f2596021493a8c891d86160c10394630e82347c87a812700a20e4404f86570cba190431f86e101a605fc0d34d1f86ee0be45718af716022bd45818ad30d1a134c297860b0d220cfc68f52e992be160c30e92cb00a2021425d84f70a860e1c1bc848d090650b464490cb017202ec05f80ed0cae197431486390db24cec0d3816b03da00d4a2881830d0e3ed435592e915e62b8499a8b2526462b3c19f93c6a5d301dc6dd41ed805e07b48b793c128965182863c6ad288e1a1a618c61d04164b2a57dc12705d9257e57d826b010a014464492e90b46081ca188ec328c61d0427b81fd24ea023461882bd01da0b2c86e80ad019223641bb9451006a049c17c82ed218e3c844af8330a18f51aca1d8d6b218d50eea35881110361d943c582810c1a0d5c5ef4c3195f609ac042805119124ba42d1820728623b0ca31874109ee49d432b8629250650ec056837705f2519c790895f28da2d746188c4d243a2ea2a36c6910dd620d440991ff26a3134c9a8495f85b24a04357895f21e9519ea33946b86820d145c75431991201440428543070e0de409890cb034e02e405f80ed006a195c0c1928307d250c2a34d20b17195196a328bfaa5d318742d394550b0a02e406480cb0c864ba2a33d437218f31346188c4b0a5e1a348635465969e2e7c90e8c18a8c71874133945719655186232940284f30b0413c4ba189ba2e82a2fc32928bb04543434afb80a249d4a168c8915f603b4056838728b94d6e2ed935aa8bb13dc17c8ae303aa268aa2dc3af077a387a940c6af07712beea168c89010a187432b865d0dc22bec7618365081a10f48659273250202e42d3813121ea51660c181a6a86318742c2860320be515a57dc61d285a322432e86e10db2195c0289275010a22c4a2a82070b46515c94180ad070e0ddc87a9451024e50c41768afb06614d6e2e98b2e95f7049c7c284f527ca069c17c816b03062be457b935b15f5515e301863d04c151562d386830b0e16241789453824e00d2a18d431087e07040c18564a8a30b6c16e8034a85f0de4a17544785be511a644c05119110c1e1838686a89f11aca0153e5a7ca4d1aa26c54f1649512e2af84652865512621c8456a88f0b8401a5445886e115aa16c20b2859510e3218656a88341547198235201150fe6eb849b1c7d50f615b8226a8771dcc039543989a613844f754378d22436aa1ac54f188150ce2af853f0a4206042b3843f086e195aa18c43f07ee03343214dbb8d2236eaa17c131283d50b6a16942f09ea04c42a1861d09221a042d3542fa85a453c2469410a85b0144053861d072250ae2c385a6a717154464653538a92500a9a3d35327164d1aa14c1830a41509e0399249034d509619f92a4a8470cfc3768cf10675508668c8bcaa83f493c17882db00692d365a6862b16951ef630587bca83b04c4179541ba0be09a29f3d3e927cd506682682411c49413e713904f046a3ff2a0bc6af08de0b8434354158a86434401a812909214fd69ab93f4a82715247af45c59d1215942af81c50b89504617982f105b20cc2a07c0a723d9346619f8d1906754d369a68be109a22fea9a6c4d326992e2e34c8b8aa7eb50149fa4f139eb205647174c279e26309a000c0610001502e02a940b0721503629f81810a41502e16c882aa813052c6c954058a9e30325e5d40517954fb63b88834821b04340878686a79f1a449e74e13a7da3f8c11c8e12a80f45bc0d2540586022f0aa01c53f0a3550062c2861b1b314ffe49293fd8ba224629fdd3a51d8e14fc1f453f9859e4fde10c9128a7eb2fbc6068bfb228e2f829f9c113096944de2a79136a7e314ac92153ef88e614729f6c237048237ea7afcf5f25554fae79b8bf117aa13344ef53e7a7ce2fea9f4d3e909824fa426d89e0a7d32fc426789dea7cf301426189eaa7cb4f9426b84db13454f9657b84e3134d4f8e2698c2f09c6284a9f0c34523d12c4658884c109b626a2588cb11099e269a9efd0d721554f7625a8d11095d4f6e1e69299220d49762bf925c9163005c45853d9879e17ba2f4c57f0bd146be34891aea7af14a429a8b60a7ab1ab42df537ba6f620829e9c69b243e1ba29e8c33105d54f3e34d869d16f50c0634d855908be0c0437453cd8a8612429e5c4c709c228629e4c4c718e94f1e2a7869d22a220cc8f487cd0cc2437a437c58d10dd4f1602b8393278700cc107521fa43e12829e0c6ab10e54efe3378500a35f182410091aea5ef15fc30492f6a77b1ee496d4f678d223d9a8c9d215232620d29b8c34526e14eee30491ae9a7b131c69e47f589ca1fd2351c45f0d454ee602b8ceea5ef175c97b53b78eca1e129dac54f144d41ae83580588e0b1c1435d51af8bae46ba9adc54b26b5492e345924aa65318443048b16a35f1ad487391ae8d471a8c09e854b26514ece8358828a763117c994d3290a014ebe1978f1ea75b) (ReplayFast.packedGroup 6 0x2c943de86cd2806152427b887305b20b8c597c34d20d121ce7da8873069a51943478d7b27c12c964598ae116322bcc5818b0f164a1a3419f844928061eac2a48d76905f021c01a45d59a1e02e449d8027013e1874597882f07162cc410390e5116210748b981ed89ee32a469381ed05d21752458c61d11622acca414b31a8aa0224a448eb2905f027c05c8d0f165e24ec013861d266a22cc5988d851f6e168c3de86cd280614842a481c109ee20bc1a28d1b28663b0c8ef8b8a9a37152415e8ab31a3632bc952856705f23b0c5ae482f98322fec60b8b9f25f61a341a0882e8f7b22cc9fa81d50f793edea1594849d6713dc7464b31a24a022c1b290f529092cbe5708b1915e62cc4597868d0a5e0cfc34c862b0dd620cc3dc87ab09024d2c99a4d0f817224ec68785850c3a18e42ff8ea3881e1702687c585004e1874a388d0f1d461d0482f94629d470e2c30e86cb0b0a027c04583e30806514427b85a721ea2bec09381ab105a0464088830109621a1c17c86b1061a50d485248b38a5e14c462b41eda06a41341378eb28173027c27b80b926b607b445982e924ca506484548b3813e009c0d648b18c3a22c47db948291633b042c3948c83db187496585a70d06161c2c4912709ee0bc4751812724ca22c40f680351ca2212403688b2a91b0fbc1f59481222d3b660458ed8a6b7161405c861d0b4e3c4c7608403261b195c816c629286d3a8e75185a683db4d6c0f64fb7889a4c32755c6cd29193a8e2c482671d1b3a348168eab04e23efa746ce8d04da09dc7514e8d9d1a09bc7db548f84963c12a46d44724cd1ca658d80730e521d62a45c52f15cd521e21b8566a8fb14bc2988be28173009c04f861d017251bc559872f28fa01cc6938d390352522420e8d850e5e35ac348880f21ae521c018916f280615243765487a90e5212a44c0b701860b2aa43d0f5024e06b2a42c5a70d06449c1c8547d8c3a51f4a41c377011635b4a4090f5123552060938183035551f61f585871d8151d633b85c2a7df060c9f74265854e0992933c46b24cd2ace0688ab28173009c04f861d0b0a51d4a3f82cb016e02e4229841d07c206a40d6947d0b4d51fe15382ad0bfd51f608590f4a8f3161430e92cb0c7251de82d85fea8eb1614365861d0dca192c7608cb2a8d70a9c13043bb849e0cda180c04b22f9009e18085450a861b7437080271e420eec9a3935128e90eee30e85830d5636140658687017a0eea013c0270c3a0c042a2946b28ee08342a1853f0dba1b8404f8d85019619748f080b7017202f405d80f30b060eec89293c122de13b40d282e92831009ea3b820d060215142a1853f0dba1b8404f861d28f2160c89283911b0a032c0168027017a02ec1dd916f27820694276947b85d2422aa3cc61d0dc2151418091e128d751dc2a2854328d551de18085450dc218749658ef923c151d62b78eeca8e713dc1989068a70f02ec9c351e1819642269418654a10706f40a74dd38c3a4782180c5450a8614fc29286dd0dc2374ca3a908909ee083468d861d28e644941c88d85005a009c180855f210551cea388d1b0c3a51caa03c2dd280d51d669c8dd30a7e150c2a2809f05d20694892916ea8e709cc3294dd38a861514a3886e1013e187496582731ba551c6a358ef8a8df45dc69a4273a50609ca8d3c61d0b4d2ace05f82ca8e1f469c387826f156543960f58266a1134f949a384d321122e823deca31144e28544fd87bd141142261a0868903fa0af4a3593e326ba093c8725083a11215c4841546d9b7e4e82a35c61d0b0a3b047895469837e45ba76cc36500692e862698ba09ba7151429f861d0b4e194c32a8587224a03d422b8391019e0154a034dbf9ba636fc0ae8ed8a8cf03ec0a0544d89a627326e9c15702c6374aa16c2b104d12c965878b2516325134a1647298d96466439454618bce095aa2cc033005e1b348b791b1019e512e6c18072a8930dac1f4543b86520c940e1814ea8634e147614279868a09e29c2d281270950b68a38b02a84f18a466d5421868a4d3a5c5c6ed22a22e2a99fc0bb267d13ee3bb862d09f60ce299dc2b5044d40368068520a647049ca2c52e98572190a8efc83b0f164d3a83fc49b20fd436e07692830cad414e34491de9e27161430e8cb30c0607aca2b4f0d867e482a761c2d924cd34468029053046a38ba195c32b0645343e2c3803307c2518c67b4c298a7e11cc0c1895f17974da4290495f8a7e500c28e83eb0306445a49cc1810a3907b62e88afe81971974a248654813f257c30e92cb00a2021404f826b03da343c06543bb8cf20b6493e85c281973b0c04f826b1912257c2c1861d259601440428bcb0722151410394630e820eec7908d11018e032c945892b1272005c49685670cee1834a35845b280630a487d4d1183da49d4042805112be027c1358c891d862f2c1c8854507763c8465485830c3a4b2c87a9451024e0bb46888677022a11cc2e191bd1a3f157c85293a11e263c32688c12705da3ed419843bb8b06187496583bb0d5643d4a28812708de1a1c36c94270cb92f2e76181ed013e09ac644895f0c3a4b2c0288085004e00c41bb836725aa432c31f80bb01da45dc32e80730dc20c047908567280645bc0d382e920d10c0635584b5278212bc16c8d1083db027c1358c8912be160c30e92cb00a2021425d84f70a86)) (q (ReplayFast.packedGroup 6 0x553e1a485330f55439e873859caa9b15246be4d479a8e16faaa5c7070fe51e5e3cb83a68dcf1b9ca5c5549882a335a9cdc6092735551e2708a10aa8b1ab419655438c3655062c585fea72f1a849cb553f8b4e0b8c02b82072a7b1a1c415847300695366a6c8d9b0ca954ee19f90cf06ae092c95e409d813a0a5aa9cc33f21ed4fce9f993dcaa6f015c02a9410aa6b08047cd553386d6144c6b6489999da226428d4b2586822c9267ac01d19e954c60198224aa5f0b6c17552818c4a169a895d28100693fb62328d7c9f631a5c2e88f6f225647fa7b7c219294130565778c15049e2e6a70dcf6f1c3637d27b7cf6f046a08c47e04f6f9f6208ec7f641b9836e06e47b7552d88ca53727d5c6cd1f5554ae2a792aaa43f1a6c90f86eca5f3011497c5529809e3b12a93d44b06ca01caa92c2cf066d548e22f918c8f7b162c3de55218216043c28e551f8c721e8aa8ed0670b5e3fc27c1c08100fe3e0a7e7c1e906363f3aa8dc4990e3d54661598268aa2f1dd486755158d1a14dc3d54ee19dc2399a773ce6d032a3b9a770c1951dc1481690280d29b9337240b4815d1e9d544e1158227062245b2a88c02d0725010601c80411be9543e0818140aa1b161430b947f031d542e0fb82609c6f38f427e8e36aa1310ec93f550786d20e4aa82c35b08520e92a81c03900dd540621a8f3ca9ff024c4d854fd830e53d600d94f4a9f707040c354f9810201fc73e54f79412317c09e8b66a9eb00c41c9424d81e6093299ec99703aa29f2544c54f151143f60e290fca13f4cf484f41f183e20abc11254f39e3a53c602494ef817a441a841c111210553b663f84d3194553ae2a894e9a9d207540e88990a9d32784a73c1cf14ed53961b293688f2f1e5c31b54e38866109c2bc54b58c2e52d2a70c6df0521537e3108290a9bb0f8c67654db82120542a6cc2b704554e8e35393a2a327131c8c9411f8a6e047c24054d7a1ae4852a6acae529a707544d247058b1a170a260c45b09821c12a68c0b50971533e340851d0a420db49b447ef8fde1bb2a66c6cd0a7e3b1aa65c43b07d153260988e20a98f138426989a6a98b2c6426a89b0a987162c2df52a7a54e18ec2fe48378fe220daa60c3e70a3552fe23784b4a3c70d0c3d551418d9a4502888d111095d44e602b8ed8a26744e42804ca5898252746b54c718b6616b483b43358d3a44cc8a84255994a183c638409b86b610a40308083036e05b492c833523c61c5c1e9825502e2026aa5ed16d0451450e01d80fd0326037c0bc914300dd05ce0798063038e05caa5dc089055e034aa5cc42906b60e8aa5bc0fd036205e2674c1bb19d12ef63e18bbd053952d62c285fe913f14ec44f54b38d3644cc90a54b1924a11f435394af8aa22422938c2cf24e152b629887aa88c303ec23084a0a9570f3c2fe449f88b6127aa54c6291b7525662a8854f12b1529e2a88866925b15444965113a22610b2a52c06700ca1a0c33a8328a94713a481954a1859e0bf2a4fc6090fc6467c7ab939d03fa092c14844858d0e1214178549d9022526e3dc92baa93318843258296a92f07dc134471188461c4238fc1570e3d520629f94808f7b18543de45e98c1217a29cec60927394c0e2979302a8cf1bc466553ef8c12498a4a8c53f27dd081631282048273017409c476b80ba1daa40fc07f103d200e02e89508e3f06cca33400382ba1c441d8911910060044001871ea6031a2c9804eaf84de3abaa4ac5791e861bb2a49c16b0262069aa48c52b1009523e02a9125026952360238074a90b01541c8548383fa1682930d2610ca5519638486baa86b153c8a854338bfe103c2e3542f810e02140d4542b810e022c290541982924b1a9fac14909694f8e0a48328a15f42f485783b71c9d4a06a239280a7c30c34343538b810e02140d2537f8c7e4a6a9adc6770cf2046a97cc0eb01594a2e29492f8a3bf1374270885c89c7133c271892ea28747143864d798a7e35e2826c5bb0d0d40d60e38350983714bc60d4d77886a115a04fc6ad0b85009e04f8027041635da7dbc38d285d3b468d181bf035108162c482050b4d3ace79585bf1b6b18e432082689af7153c9c54d79a21a30a401a4d778c3a0a542d3905f0b0a21ca64bc589234d2bee357937e928b3f647288231204524ae941865890e70a5414b82c704d11f3e4a28c968173083457d40b38f9e3f4a013c0270c3a02e425d88732596015c495820702621244059867725164342495c0b9268e187443992cb013e009c05c820700ae12ec790892b1aee0ddc417c1ad0352049c4174d778d561874965820700ae160c1c88d85095e4a6c2e184b50c7e19040e28565044a1b3468dc2d91f7921ce43980b9268e02e4013809f269a4d448ff88110eee346c8ff88110eee18742c28ba119b618a40d485ff02d6523a495c4d31255346e0d4816b27ca4f8c5d08d0f849e3c125c5c3130d0d2cc631e947f0cb12c96127827a963717445ee47219da2450c6da470f96361c3c390493b849605ac19d48b18c2614d498340b9817221ce0138131013e06b23dec6390bfd175633486ec83db184c3068bec817302e449d8027013e187468785d52596083410390e50f7a0ddc458841d088645cc0f6820d0b06231c58c8b0328a243d42978d7909ee2c7465483b98d560ee23dec20d0b0624ec99a88b3224a36147608391005a) (q (ReplayFast.packedGroup 6 0x229c00285e30e56219443681cd0bae21c4aa991d110fa093c424486d839a2142432c3d5114e178c0ea88448e5700141ea88a70bc645fc48e8edd108a222c44b833f09b61cac443873ba1a644d4867472ba2fe225c36682d9000a175c2ed85d1113a224445091d11f6a0df422c88c321f5178e4478edd11be1cacaa991d11246093c45743d587aa178c395c8d30009178e1ea8005122e00142eb81cd10e10f56aa983d5123a001434491d11186178c395888b112a228c442824f07a20d044108d890f9619ac926472b8e56073c424472b8e561cec0e788508e77093c0e7887c8e571cac0e788608e57022c0428089010e024c7508e7d07a205c447b43d58c3e00140458085005200644a0841d0a8204d41ea872b11f10f5604580851282187c20e854112ba0f542f1c86d039e226a1eac08b010a0eac00c80290c3e10742a081350dc2194c1f980050d66021c4b0821b1dba1cec278809b092610a41ad94b90f22463c1ea85e312f24a2c0e7886492f30d1c1a188de92c318a4002889700b21edc86b952a92bb00640148135000a1acc042802d010e477c27b83950436474444d888b110a225c1a091f525152506228894110ba073c44849418bb6001210dc21b1dcd24760108085005a00640158525123a14cc417852711352476042808722fe229c0d288f38a6614bc44b473b81160214043873b11e6066c74249178bae227247cc84509b6225a479c08b010a021c39d8ee291af02140448d069187250446194d491a7175c48b48a7a2fe0084042802d0052006401581350a7e20ba43bc08501120f5a41fc23904823ba2395c0c301820d4476f45cf865e469406180b70b9e3b1a302c61b19d5179e31390f0828319e434185bc81b705747a6403782b23c02002c00501b645ec01b408f818a03048bf84e70ac100de06180c106a6090401080c5011600a400c802b010e023c2a4814122fe179c39590d50c0a1484378853f0ace1d2409a80370bb23b7c448472b91ae2474a1288f28bcf05048bf80c301820d4c062808b0052006404385a90e561484370853f0ace1d242f381351dbd1cae0a080c5018211ac2b3408f848208e404780210182031405b80c3240a022c01580870e5620fc291851f0d021a1486a846b0dc625cc32188770b9a229c7f785ab1fcd229e06080b701860d4c042802b059621cc1748ddd006d21de2a88960907f008406080c5016e030c90282390e56021c1a98f772202030c06083530472008406280b7240a022c8018f35200213f424d83b712664e9c4ae472b818603041a99006811f008406080c5016e030c902808b010a01ec0148089010e4aa437886c30d4e488c4be81550ad2190c11c8fdf1ff63ccc7fa8e931eea3fcc7ff85ab011d094e11c8241047e3e92128c24f11f1036e12880db1302001412080c3016e022440e88f904a60b2c463824f2051094e49488f9067e036c4c0823f23a225e4304942f0a4a492a128c8a703a224a206dc0892aa625e42e687bd12fd02462d78e40800b001404880db0e564744aa9808922f6260447c88c7049e383416089288123024406dd48923a2001204dcddf1dc102468fe80052aa6022c042807b0112021c3958877107e260488088f91c5237647078da31c5638546e58251049e094c06d842906b606dc081809b069e46ec1e891ab012205e243bc0052aa6031406186050c861bc430e86548c0b030c30e85830d4a170c78e92ca8bcf22842e98890827319e477f4037810a021c0d28edf113900163958005027200dc8bd897e81b337f41198de8806f04e443b85af018603040158351044e37f2002c13910ee234c6ed85af12fe001401b897b018603041aa85e6806f16bc46b869d12ee1a2c04580890c02181430386df0dc6186434086c12856250c6e6896d11e61564295891d067e47a2002c8d7018600ac1168061018a0304045808500f6022404386290c86177401b842906aa247447990ab067e368c6ec8e0f107606540d880d905421e2c92c934f0009376e061802b045a03041aa8dfc9b9b16bc016801912c21d24273839491a719d4061802b045a03041aa85e711a625ce04580890aad234e4bd85af1bf9179e06180c50112177432188d31c1e179c71a48d3811638aa09cc139103b030c060835082fb12341ca413990ee234c4b99101027105060629336827316a4045808500f602240438da31c56376470781391b96023c718413981160314016944b018200640438dda811f06dc081835b0852126c27e8cd3103a423c3c88795238a463c88c817d02f20f4c0a0825104a6023c048813892e71a949d748d391060754494487790ee25cc3528f1f065e030c060834b1c5121de43b8e370b9a3734061802b044e37fc10c832f11a538de2e6897892e7327c06280c1011600b400c808712e6376e1fb85650a7a45fc1cb4973810e376c0458e3d1c6e15444b989651c3f11ac2914dcd9e3e0314061802b24461aa4321822d1c8216b46ff487792fe373471d89770bb224dc9d38961099221da6e6c977018200a42ec8937274e053c4b088771c3e373409e86bd275e235a48dc6231235558633c82eaaabf1884763555d8c1614e43d54a658a6614bc532555b806211c467694fb0a3555662998a74a6334c649f755578a5e2a9aaaac5330a5e2a8298dc5332635554e044808b0e81554614a80ed0155) (ReplayFast.packedGroup 6 0x25a473282a12346397a6d1c5f70d0d35ce8cb8e629ac70aac7324b8b85c204545c54d5d92d20d2a699c2ad1a6525fe06f816900dd0a8e15194609007200c1d1496992fe39ac73281c712d125fe6ae897f078e36726aec97f1b3a02ec03c497f9ce225fc692c2391cb9341e19f951699c7162c2fc85be983739a42fc8268977b012c883497f92da25fa54ec7390f320e9a4bfc0bb019a089400e81e9220e367472d823f1ce125f624d83a692f30bd41124971a20e36720aac1c302a925b673183091cc925a62b88e6e92c3019c18c868710560454868847480170d6c1d240098012002c842495d822651724acc06301e2034a4aac82b1f89254e0e2814e929b012c1d5917c82e710bc0b98e6e92871acca08476185461d824a0c43b2a6524f61848e62927308dc7384937880654020b9c429084639a4735808b02e524c611b823d1cc6397472d91bd1cc924b69a3892389ba50e248ec2eb22ca245e029813491f326b447bc613140523be30789a491d3134c5fa48e595ce134c57948dfa98e5312469d4471b21231629f8938828706cc24c8142917f03ec3b548b980ae0e5a38ec71d089522be35288a78c72530a451cd691006228600883a2912f225c7e38ffd0462389a44bc897047208cc6f348979f4e08fc6fd488f9b3607c43de43bd9c26413a047c6150de215240108443011e1b0425d83bd112e1954314888e913b0704285818a9137184c3d548978d96185401086f10dca03d420894448faf08cc11c8df6877b00841de86f10d961854372808f0d8212ec29284430a924ebc2bc87d721ae225c8a88b42912f45440ea89b8911f14bc2bc87d721ae1bba445c5652366034a41fcdb3107e370c11a8ef2907f20fc11b8db084a7386c44782531116386c44782531bc9225644a8a9d09b22a1a44ac4cd09862a121dec0210c2a1bc41de84370d82139c44a855f270e0704a96488f9c3608f411f82331bf1222e11b8de084ff184c13f45098c2a51fc31e8654811f1a9c33b8437221e159c9c381c129b9008630a86f1011e1b0401083bd9f56443a010c6f10d961854372808f0d821a9c354868f0cea19e41de86530c52197415e8549221e533429e85090c06416c0108e3905e204744308ce317ad21861a3833f14c1008669287b918362184374888b004220ea430cbd51e6e2182445cb35254a2e3a443c69b26e522163078af490c32f5c95d8bd48f830d141a38a38811f185437886530cba12ec1de86390c520af42a4808f0abe139c43087c10dd222140ea8bd48f831a646168c3d00b21f045ee8021174d221641987b900b207545ec486193ee27bc4f986990dd2201e7968058811f18543658ec7011e185437888070d96122429e84ef071e1a9c2c2953f0d850ef637886150cba1d041de8861038e221c44583b7075e38b2430c6f10c2a194c31c83bd110e222c1d783b70cba2214047863b24ae201c2ee889501a621840768e030b5e225c24986a70d86223c2b2805709f23be4847838f07c6390a44bc6f10c2a194c31d8566910f225c1de8887076e0ebc6e84887912e0ef444383b11bad225e37886150cba194c442863b038a12a42b3488b900e185437886530c7619741de8885011e221c1d88e330f26071c0769185112a36ac17a86a90d86223c02b80551df2370c1c783f31779221e40386150de2194c32e8885011e393444387932145221e37886150cba194c31c8885210e1af4403863b24ae023c05d80ed112a221c447901f00ae08c47ea48858e820be21dec3bd100e185437886530c76495c32e888505f218e44459077112a023c06980ed1c7e1af44439013111e015c1188fcc912b139c2b3488f8d96223c2c2953f147d223e1c7839506ca20f42b2408f803200b4aa9808f0729222e1de81c7212d221e36588610906544a442c6150de21d0432e43bd8c2a1bc432e83bd0e8303c403c43bd8c2a1bc4329865d0d960be41de87411d8d21f6760838e8e83122443687411d1238a21dec6150de2194c32e86cb077a1b94244887d1d12424243ec86d0e8314f41c78ef920b61d02436c4090a125422432c2071df1218636590dd1df22184116801d00660e52430c6a90d86089c0f9801d198d0e6630a8398900f018c30a86f108fa21843538807125a25646d782f90d962554372486188fa15240328017125a153c25c846b1261201e23e85490cee1a9c6be89588e5724dc1be89428bc7118c98943d58d1243da010c78b244d001600280850112021c1ea81a5114e178c01089712aa61ef44b485c912d9008600283d5003202140158021005a20bc2f18545010e0694098811d123a1a24395955323a223dc4a9887d118623141a08e788bc7178c395c3d5010a021c0d28131003200ac010802d105e151400c802d072d178e1ea8019010a00ac010802d105e151404381a50262229c08e891d000a178c47488ef0e5623922f1c3d5003202140158021005a20bc2a291d1010e069409888a7023a247400285e3117e535445c872b87a235ca2f1c3d5003202140158021005a20bc2a291d11186021c0d28131114e047448e80050d120d0439585e310c239e449e472b9ac625322f1c24f06820f5400c808500560084016882f0a8a4744461891d000a1a246ae808b01120f4404283d5003200ac010802d105e15148e888c3010e06948b485ef0af6201c2d343d587aa)))) (q (q (ReplayFast.packedGroup 6 0x73451c4fc78d0a119c23490f5090e0bc27e2c57d08593f0616c9430947b14cc51e4fb988d635f27d9c7e5272d3ebe3a489c89f5315ec33291e50bfd3e96498868129b93dbe8d08f378ada3d9a79ac4e11ad53c7e33693d88bbf131c2ef4f01838a159a77fc4bd12d13bde2a181ac9dd31d6c2ab4ee785b21a1a771c531263d3b8615c90349dbb0ba419440038846000a083c64b020d3b260b191429d5b0b8416f923a9cfb459c41987770f9a4efc19c4e799cf228dc19f8a349cf30d141a08a5e9ce70d241a18ae09adb10ec6b64e718d1a3b22737c187031a070428d4e6d803a00bc09a4e6b825a049c4374e6980aa331a733c051198d39960ea8b8e9cc710d41f44e61821e43ca72fcf6f2a964e5a2f5c5eb22a60cda72ec2d92611396e02692b49cb301340554cf399e61b0a72bc47308e243d2721d45128961a1a720c6130c1e2c7a71ec619253d38ee019826104ce0acc37f4e3789a6353271ac593126138ae017801b041d386e024917c86db0db41f74e138a824e7a707c60f0c1231923ebc7d7204e3f741188e548faf1f5c705823f1f6537be7078e131be615c46f74df39f5e08e46f94e13847e08cc70385711c05383e7078fdb0ae23f52707ce0d1c1e08c42b890249c1f15c47294e0da51a407a6fcc6152a3e4a1c3de4df78d963bda20bc63d082d379ea2882f09bcb08246f0c12d05e1377e16c82eb1b2208240a480349bb716342de4dd185b2160ca1893609adb0d946b64db3868e0cfc5344dab89c236aa13bc4d32a8d09b613b8ead1d1e09b47534dab8992135463b4d9d9ae6285425e8a1e9b1f07048eb4d7389a6363a6b1c9fd09a628226aed43d0bfd34ee06682269a67185465995070bf93496033849c99d31a4471084bb26311ebe1a486130f5d33461a48613012614e49644ccf8c5252d2662c2ff092e4542267c2cf027a133c8964c7d849e0b3c1a08336983719e40988979a9060bc24b8c543078a12424b6c37d004d25a622d853508f125661a29300929b45cc49ec1750cb924e609381a692630f8c67b48a3841204cc17848098a66555a401c52f18f91d3e313940e8e9b018c1e494148e831034995430781ca0c1a13bc277205e09c47e0427784ee09bc7dc47278dc206b232dc1bf034912ae30c87a2893b07a44aa441f85c62552004ce71126239840048e70863b0a9c94a424983e2456414a40098492367400480671a49002600282491b3a00246688239047e397472d8e6322b207a4188831c875345b4113431d860a2552124c24922e639aa183c29f23b9092673889311cc21d042bb83c91cd9087621181b302be0eb424c821d001a228a10ec15f075a06cc24c880283c7053c0a684a509560c1a0eec3c508ad063e30d829682e70edc7d44023836a41ea009c0f51a65002673381731cb2002421784291cde20b47344009801239bc0ee818f002605cc72c8e671ae6395c00d802303c6398455e8e6b0006448c6ce41e3927a24e472e41dd927a39740ee8e6480270024737801301ce03947358ddb1cc1004e6b98e57036624f472e8e650026077615582488027004c17a8d5d1cc9004e24980091cde078c0098e73087e24f472e80291b65004e0f1893d1cba002473781731cb2399c6b98e5700ba25b401185b3063a47748ed8d3b12720874730801303ba2af41d28e5b1cd60ec40ba8d9c863b002473781731cb2008c0148969010639a421d8517267e034a0f1c1e31cc202f449e8e5d003625c20f1c93d1cba399c6b98e5700ba25b415682a71ce6397c2d980812336196a0c7c023005225a406a80e701a610dc7354009805e002472e8e65056a25e40048e5d1cca0ad46b98e570376399c24d81731cb2046408b896d01f200bc6688ce90e721e640c791f30102020c0068e5f1cd20ea42d48f2b045a17ec18e8686831f00bc6ef85a9044d002600481e31cc9002649c8e611cce063c73985b31ac635cc72b81bb093625b407c8ddf001247ca0f1c9391cc2358c4b48cc4831f24e47308d731cae06ec733849b12da03e44b482ad1b56063c8f982f503c5063e01780810106306c72f417382e6063c7398d731cae06dc03f8e6712da03e4011802912d20ab46d5841f01a6256407a8d9d1cd60574211907f0ed639bc17a8808883f063c7398d731cae06dc03f8e6700ba25b420f843d087e10e40b68e691cde39ac3cc835b093625341d1417382e6399417a849d1ab905ce730849d127a39747338e650e4e05cc11a8d9c8e4f3984072818f1ce635cc72b81b700fe399c4b680f912d247cc249849b1cde10fc2b3449d9ba2063e49e8e5d031e092649c8e60831f358c0c741e3869639920c7ce651aba399c218893d1cba16cc6b9816b1cae06dc03f805d12da03e4011802912d2333c17a82e1023611646ef872702da1dac8f9874d0f32126c24e8939043a39bc730801303ba078c0c783a50e9e39ac03683af0491377e7338d731cae03e4011802912d2035407380d31cd610dc21a8e6f19a639a249ec02f1cca0ad449e8224901320247324ddb804600a467e8e6492e308d44b84dd19ce60ae47324db39b6639c26e6c5f51b6135ce6b98e649b6725a411b82391cc225646ce4db19ada0fac29e851c9b57008c014896901aa039c06984391cd525b66d58299005e08944b68daa828b051488d94b8929b0ec44a68d9c9b5f16e48264dab9cba) (q (ReplayFast.packedGroup 6 0x2aae788829d22362aaa65fc3c905ce0c84a7890990e7a30c44354aaba12e1dae211876a90d74264356804903d2018c16c9107066647ac05b8293105636bc31390d1072d1cf6356800d0792012465b95810b7a1c9437186270d02163439e4321a30215dc85342e7836600341e4917303d23c8c85c90ad02ae03ec24c82e703e24564112904320c20a6415b808101ca35a421890ba85cf45cc1d590ad079242e424c800d1e46546c39c8799297242d402482f502ea441c19980bd1d9a426455586ad04d64f84943886a801b0f248b98321026e0b9c65f800d217242b424c810b1f3e043c0249107066602f47669099032a46dc0938990997f057ca3d400d85ce0c84a7983c90756003410ec5772161003607c81b305ea04fc39c879901ce043c08582e103d2108c65f85a9074e0e9424c800d1b2e08746d790bf02ea0a7c8324cbfa1d63e0c91842e7864253cc17a83c922e60eac0f4806322720b9c3668d971b2a362c039946902be108c99d85a9197d0b9ea79804905ce441a65fc76b0f2a44640a18cbf1f451dae1d3800b093242da10ec1b3084608743b581031f450b9e0f48063016e02f4ac182e6864353cc1908f5d237a3d4a190c06306361ffc08483190642360405b849cab071ab484c42e785ce2552ac0ccb70d5a16f42c581e900921c941118175066609a4149557f89320512abec30f29e50a86243910a84af0e7c04d41e183c20a8412b557ba87e394aabcc61b0b2609742ff4037806e387291cc689247155de0338035044e08942398fb4aaeb10f4a1e927f08e636baab9c473023555c625992509e530224794556fa1a64364855556d80960e5aab5d08d18e23ff2960d2c10a6e14d454d53e1a0863b3413790609983511c9f040fd81fa06646605285834a4a148c8556989264d0426489fa9d3f020403e8e9ea56714d4959842caacf4d0450f84df18753d5624a84971ea955960e0843b22e200c46c155638cf231b634185be815302a420e4b2baac631b43098b2aaac718443078b0eaab7184430794d4aab310f493f55578b963f12aa5c6291c79451e2a7914699c31a64670554984960cea13ac27527f1452e905914b27f106260c68189023212e29cdc68b2735551e3bb87cd067219bc86f553f8382062aa99c98d0c1e2652a96cb490c1e2d02a91c4d31149544600c9510aa3f1a4c2e886b6aa2f08f49134e7d8ba22a326d3c54f1ecd339e2a78e7c8a9b0b3c869912d1022206c0ab80fb0eee1e2c867920b06ae020414d8ce70a9a369aa4ec43d07d13b4e3e987d10efe20e4a4e41619b6e05847694dad82be36b2936c351055649b2920d24123fd543e11390eb05520a3aa83c25b0c01540e0a4811aaa03092c3de54f98bae176c5ed54c5840a48ea899d1332415530e1e688fa9cfb05c42968e7c99bf512425a48d38186511c3578cdf11a552ee08d886ea96f20848f491ef0cd24ad2a4ec5d5256952562998a62a8eb435c82e546182de44c40c3545f8a5e5562a2ec2e12475515e5078609142550e65fb862b17f150c60ea8c0ea84b17ec343540f931632b60ea8a70896311ac2588f1a845b32b411682b729690c0e181834ca7f70f14963415582260552759c6830cf219fc34281f71d6539be7378520a30f045c0c6513b8a8244ea880c53b220144d63079134a0ff1a6483f44bf897e461a764c1b11d9135ce2708d7292fb10bc4be421d81ce08720a1c15f02854bb634d92eca7bb0f7caad4b258c1a2c929ecc52b2a454a9e30a92a6985300bc61453c78d0251d2837c23520dd42ce21490b2a77f189c8a04ddb8d56376a8aac28722a9470e02487248e1f470c3874d87810a361a9d7c0d72a051c163558704a70b064ca5b537b80ce52ea94fc61f253d355629d8d54a6e71854a8f534780fa53e28c8c1bd23214cde0779548a6430b649c2531f8a4e4f1a98cc2e128bd4b9e30a9456a5bb18844394f618c123d8246ac8d527f5171621f85c4a3ef18248fb52d58c1e492a964c6a50b7d30a600d8c28a28f14bc8a352b5867e0ce2933c6cd24cd2cc630a8b30a45714a491542df85be4c82952c61d25a94a7e37892dc986715446194d8f8a2e363a8adc05322b54a360db950ea46308a411382f505321daa911c05106ca10341c95205837e3f8274bc6771d2d47f6227861d0c7e4b5215ac12f025221ba115c2b50455474e8e981cf03aa29fa8e9d1d313d143062eb8c808f3f1e7c86051f58aa252528f9c6a709ce1b028f8c621083147963b882fca1bb089c86e85890b4d31ae2248c6aa33704f48cd51d78a9e5252635cc6b08594076352901d25124b2c15b8f1ca34b1a54269852f293a45128cdc2cf2965461e29792e6a2db19b417e5169859e44fa8a9c69b244e4a8437651438a5a05c49bd450188ba461c280811d26c9447e355911ea26b14d470851138d56118c2574f518d123d42880c9371aa943ce2be9396a1c715f43079112a027174c10c9012a1471b3423293b88043008493040db81b63872848c32b02994216304861115e141fe2c09230a0f706d4a3248c58aba2312140c349012614e4871828098571a2c3468c2aa09f162c2c78268a09b184caa7502f87c6226423980550269409e04091f082fb01540be44b182ee12c2803c5832625400e25a810927b93fbe1938329056a0ea27f3c525273d3f6e799815d1bf53f3619787789473) (ReplayFast.packedGroup 6 0x222e00b888a9dab005ca864d79802e35e2766c01728a93aae00b8ed89d2f005c9904e85802e3aaa417c017105d02e600b80b89cf7005c7e04e4b802e5052723c01728a136ae00b8fb69b3b005ca0f4d95802e511a48dc0171235362e00b93088f63005c3d84d53802e48ea68dc0172315340e00b8fe099fb005c6a94793802e1e4a65fc01719f92af600b8abc9947005c87a40d3802e034a01ac01700692e8600b90d095f7005c86a47c18f8229c41a48ae295570cfc1a18a70910b18444424a9d8c1e1824611497d8086147a4aec1d513e924d626d8908924b2e845d4491f8b1650ca48cc6c527224df2489c627014e0a52484d13523b123ee1a0833f15c5232e00b8143298200d243fc6870eb7005c3ad4867aad2559a431c24b199d216630c914090a7131c3ed484d8c2a1962425c017025a514a420c22127a91cc6084814e8e5f25740a745e58416189490c45dfa0b619522a9c1311aa21a14248454d8ace37ba280cff11c3a08e4836447d8a5e153c280447b8c3617fa1afc2e91b7d0d4e2e685e4854b151c37241af8f165082063cf491df9005e47d8859035e21fc063801710b206bc198887f0d5e0a942a489031c950a9600b8859035e0cc416c887f20663b5425d92671c8e3d9a0d7c47d0a92528ca5340c988460e8a033c23b045e37f2032c1af1eb5018e05380258c4e0a5a00bc8fb00c6218c429872f002e13941af8730802f23ec0318863002e21fc39788670bbe20440128777109601942a18131034e05ac786884c80cb23ec39781d11081018e47d801710fe23ec031802580ca019ca528e97004a3b0c063d19310cd018e46584d30e5e23ec0eb81cb1096434c408880f0f72435c3b68063109a0cfc2a68f6680c723ec425852f10a60eac06480c700c611ec337835322a242ac2a991291c3a0a940009066919711dc00b80c9018e124c278834b119523ee0ea872e90a7005c47d8853294a01940338e97004a018c42c8dc9091a3b0c27948fb8192031c032806310b20d4c06d48cb80ca419c7a6849920d1214e83a8858802f4a3c3978017274611f40ea94a6802f0324063835300ce005c378906d0d861a94a8e89348e5f24240fe88cb1232019c47d85c10c72247c492869110a6018c1de872f0c9a30c41e6891309764eea484c85300ce018c44b48cb8b52249435993ff10a6232c033956a919725f44658a9d10a6529403280671d2e18a449280251d864cb44844a9d8b524ff4492497d85ea0324063835310a6019c7b94925924a1bc442994b10d85250629691e2921f38f43408d7c91ff08ec702486b835e3d62429c8fb00ca23fc49291931212214c2a4854f121e11ac4a0485391f623fc492885310d6240e25d8f6691ff4e9ca57847c90a723ec22888ff0a62110c34888531206134c3ed85490aa224241e2903290a71a4447d88530fb615242a8890909ca40ca429c4e110a525066c9833090d7018ca61476b80aa4dd23b4c3410686292239ec73d19461764625473d8ba6173462347398d0619e433f86850b864de40a040b180ae02c22f4c5fd0c060acca85435581a20d522ddc44d08a6222a2b0c5cd2185144e114849d8b1207a42d3409987ea026224bd3ef1d9617a2004c19503260022205c2010ed22c921d3c3950722188c965400b8016386a1b5c07d01063a12190c51308765122173c6af096a4b1c33e8685050d051624d8144853b1a2c3468c82850f2bec895421d9b5636720d7c1af0936125c84941afa12a126485241998d9a54f20a1c47308e200d207ec36b1a3503a634094ba8017012488380bd213205d48b980e90792002c0ba94f30092441c05e80bb017e018c00282d921321ab48f5849d01fa505c343847322e60bb48de8561213d03f6a798049220e02f484c86ad02ea00148b98063093a0434074c5b90cad00360db957e801745cc0a1800b1ed645ccabe90868017050c00683c9009207a40318175053a50f415b85bb1e3a002c392826b10d60a1c16c910723d602248b289551b5e0354abe81191db63db47978e7b007e059407e400b853a0adc78e81e9287a16e42d485bb02ea0c841d5800d02860b9c211804900c60dcc1be81af01124834a2e923b282e55dc10e89611db63da47a58f2f001603a43c88717033239ec14392f8833300fc0cc900a835f06bc0dcc049016e441a0d7c373053a0adc78e81e9287a16e40ba832102860b9c024806328ba48ec0d78fcf022a01cc86341afa4760dcca1e85b90b520adc21180610756340c7b48f4b1e8a505cabb821d0106002c074829b1e5e476c8ee81af270206e214ec04903d20a7400681431e060e9c0a082ec874f4604abe8f5c864307a4024836506421ce40f882251e0603441d387252a860fac206840b05250e9e1b283a68e7307a4024829d8e7a0a721d3c37d296a0faa190c3650092018c0f48ed9011645cca1e82b70b7616e478e8737218e511c2399575272a0df4943886b0e490b9e7b2957d20ed0a76a778226843b0dcc043923b0232431a0a1c00d07920eac024806305ce0c8417a8aab241a43ac2d4873d0b72050c14e87390f3208742d4808908461dac4be83a706ca17e424c90c7128242f20a1cf271e2e108c0a1849915392aae0ba94f121320eac1e482e706421cf435685a905ea003402481e900c632fc8e1837d05b2441c8f580b712aa55d455591bd22c9))) (q (ReplayFast.packedGroup 6 0x1439b934d050e128c94c42ab92ba0a9409c81c90a1e12ec35c42a592ba04e4110822303921ab4002845108aa034c0a5855d0382071c6fc83ed00e60aac14385bd0c92191415290d526ea013c0d242ab92ba11440e484430a924b1c25d93570d221f6a09cc1c902721f2416c86ad1e020cb209cc95d000a170404f81390c8248c40698455055640d4aa242ab800a0524254929910dd07264ae86ad0d66377c27881c9089e18fc906850f0b7907263598ddf09e22574356800503920b6415582210a1e4c641e692990016441c0cc917701e2549c9a6882b221650426e6c01d25bd0aae3598ddf0556257427881c905b2027c32086810b1a0f3494c83332ada441c30f80f10cba1b8420e8dcd21064804aa242ab8d5a229c16c81c91bbe1a44359821d000a16fc32b86810b1e163415e8ce52a8a0aac900946f1b62148c96f80e9023a39ac9818689228a204440d87b90f1612048608e3906ae1eac3048bf499cb163c16c8ce51a72051c96f886e99cb053c67e8109123b38aca08450f8b720f3494c91230cad07263568df905b2257422886b31bbe13c410e86ad000a24749048221263219345e881c90a1e0d9c87080348a1f1a1c1768ce5195107264ae8ddf08a21154904891d000a088c069931917a2191432482d90d5a0c2418793790d9a1a1c0e486cd0a1e1b929bcc3ed00e611d6343836708e94c6635685bca413247404f51eba21651b248ec2d912ba1144002858f0b1a47ac5e882ed109624728f5c00512ba114422a858d253a163c34082d92632088c2dc8309061e034c5e8886f25be0b2c91d851b000a0b2c91d81c90d664de40c691eb24114de62c6858f109605fc0d69411009e21ba98ccddf0d66087481685c0a5bf0824178804d25b9377e4ae86ad000a4b7c06880cf089e4dfc31f920d06a2195c2c7858d2632377c5595375a1aa0bc296fd375044625743569379270216e411092df097640b29c0c6ad26f23e14002923325364c641878d250ef14de6342831909714d3639b8daea5bf001496f84b70cfa052c143934d01a54dd67c286b3000a027ca9b886e9bbf0c3c6ef534d88aa4a62989c5d717fd1ec694787b0a3bb1a042c68491188b04cc8ee4a9da6262a74622532d8bae29aa733ce6708394c861a38e7892bb53e42eb85db12b94386870891c953f5574a488a9ea6331a0425c5313953a182c60f53098b7246dc0a5831924ce28fa947c055092149c634885270a9e1f6a91dc6e30dc21952918c55d0b89483631f85c0a40b075450c51eb82160632140c613050147760958034a3b30b0491351d58b16533a8e1c12d1cd621040cc50d585b200140968e6b21aa462e110809ea303060cab9515b8d9a119416f838306f60dc401a8ed90b1630a28a6c5310a5e314289fc86f033144f60a18e5ca273042410d512d82120ca2895d319287544a62a884c71b7543d66ca8686a1ab3984989446d88da3c5a85dc10b02692a162978533150940ae546834915fd3d6e1a194350a9e05c4aa388329ccb0a6c8564ce78686339a452d22b03262292545c34926012a262a08df694c31b2c76b429b8536399485d8a61151213844ed4a89951215bc2eb8eec951307445454a6190c235ac7b38a611022203c3bb90b524162a240b881d117b139964968e6494c32e3c0e88a609ccb0d34a3949258a8a37da40fc3e70bf90a6e85d829b103e249473289db09c23cd4689880f0a9e42d45ec4e659eb63992619c54f18653d6e25d85432056219a732c2cf0a86434c408877729264ad2492c81f21760a6c19f88fb0262464c2338bd70976344c2a4854f17b23d6ca27481f9cca272214dd0bb0d2e249440f829b269a344c8a291930a92153c4088bd717b21ddc29f8f1ba4e23c6a14dc191125a0a6a40fc33f269a344c8c985490a9e2f5c86a8bd88537075416790d31a2655bc8968811103610cc3bb878b2a4a4ad4913829b103d24964928f67232615242a78ba3174a435629f8f1b09ee02d425b50d1814e15140d450c78d9a44f285dcb3f03aa26da19ac13d059e0cd489f50b5a1ae47bc85a9150a17304f4a5943358ede0cd43bb90b58a9242d4905413b8a9e04ea85ac16b113d42b65f081d513f5207e072881ea0eb05c429691d4a0cf07c42e0446788ce029c77b50618d3a1eac8f4876f1066152417e82ff0dd6084409b86292ae1410e19f89c8a0673d640ae8e2ea01707dc1334fe18d1645327e7c0bd08ad3f1e10092109f8314cc91c4fb780ae2e827cfc5251bed3dce16082809887174462146a382e21a8a7b5c4631e2d2aae5d08490950714cc2988a8290c321845558b8e9ed3007413044678a861244233839300a206b27b2c20317413d6e2a1922303593d2e84181a691f723ec5c7834515a505160dd80fb02893ca673682f08ac3080478a82c10fd61d542b04017802e3ca2173c01705cd16ee00b85ba8333005c0cc4143802e050a074c01701d10a1e00b82869e93005c8ad4cc1802e3302469c01711a53d1600b94c49e5f005c7e342b5802e0ad2791c01724093ba600b8ee89d5b005c7564dd1802e37426f3c0171bcd395e00b8e569bbf005c6ef4e61802e3982437c01710dd3c5e00b93c09cd7005c7354e43802e390a72ec0171cb9105e00b84169ae3005c6b84955802e255220fc017083d3bf600b91388027005c0094ed9802e431a6afc0171abd) (q (ReplayFast.packedGroup 6 0x4e430e80cb1cb6081c74480311b760df40028ead0d5e11bc0a4814505d2046c9bc8c2902fe111c22785651f094de609c8dbb0196396c1058c4306fa436e9bf8ad10d1235ac8d085d110222c6c7928beb209a2bba744c0051aa5396e00281390c3a032c1c28ecd06e60df464b8dbb1d12379c96e8e5b21b53a2609c80cb1b763a2434880050c3a0e14766837d18864dfc568934526ba3294a744e898272032c6dd80050c3a0e1476685a706fa4de464b814927f6436c30e85a727f619d40028ead088e0334067941b052a3a2231dc63b24fd4dfe2e88c52a4d71ee43d5848126b9111e22380d1044e49aa223c00526fe195c67e8446a6ff50f48fd832ca64b089ca1e9324a6f3001464b8d52888f51bc223832ca6eb0464660530d8592195a86dd0db19ad3a260668d39288536ee359813901960df40028ead07021ab49b0858323fa0e141b993211946081c0cc93571d1213c410e8ca91f6a116465b86291b753a269868cb71f0a3a24a93534d8d5a190411185bea643002c944531989a64d7237dcd6b2342204437d935c9b7735ac6dd88110df631ca96fc6af27e93c960e8933c963729143098a96819704e406586b3004e3c942ed8b1b039a503a8f5d2c3052541f699b86569f431abc23190c09e0f1a0c7834f4f82120bc2792c5d10bb627da783c6750289258665185871cf511362c48c44828b0ca40a2832686330aa4a89430588a611340694145893a4cea065c6b30272001435693610b06015c06584f5268205141bc85c30442002c6548736828b032c35981390c3a009c9b08961268213d402b85830d5a0bd443e8d85224a45f409a8ca9251232dc7da8629060a0c64839907d1c4a3c1c7a78dbb076e05124b0c0cb0d6604e49b080570b061ab40138005070e0ddc2768f210b863654110800b033200d4654855f021a3ed44b0811923d63c947d081930bb6503a065c6b302724d8402b85830d5a1874002850f26324b7c1bc84631db21b64a939177019646e40e39408a6331ab42c1850f26c20e1c27b892d261a549c65491770df14c362c180051cf54c262088deca5bf1ab41c88d8509ee1c146ed9309095d4aae0a78326a47f0d141a38a42a46318a415e923aa4132bb41a08b9898a714bc2988c52a3bb2bbc1a08b9a947f159451f84370ca547562698a0ea39f0dc4725515f8c1e52b209cc1392217175c86a85d1286144062eb84e121a939e62e88c0e95a339e4990834306922b42870c033003e083a628c53918a143562e88a289ecb118c25c4f01913e10ec46c4e1f8ba231a2462c46b1189310e2e88276923b175c2ed8c42920753f444f48d988ca14ec429ce6f02161482287c63f0b7905dea2781771c3d0db605d938c854b185431c865282730b6409c895d0d5a0014152836d026604ac4378ddf0abe143c23184e521fa46da287c2d9000a04cc095886f0d5a377c46c855f0bc64dfca93436d854a0b6409c895d0d5a0db46ef855f08c61394860436d82722574340867b054a0b6400283831b160db42af84e528310db609c82a50a92240c71042a5827225741528005026604ac437837123163112152c95d06da143c22a845102721acc16c86ad000a0f141c18f0107060f142c787db10de0a9442991dd0156473c48e436d92ba04e4287836d11b31ab416c8005026604ac4378ddf06e20dec2438c451bf24cac34382210db61b648bb865d220e23622dcc8a31ec90db61b685b90a1d3c0678090c18d0e1b7424845b985b2027c18482ec86db257409c82d90a1e16e4356858b06f60db428782d9027225741c1800522ee214c32b86411a6e48040744853a37249240e180e88b731ab444f8d551bbe06fc2c5837b22be3cf2287c13912ba0dec356813905b216e46ef850f10a637e41b683ed00e634f624186868b7304e44ae850f09ca00142dc915b232653a2672c1d113bb073c4ee4a67868e299a2dcc0050272163c2c68c450cf6257428784e50976214c16c86b319ca088c2dc865705da5044187923f070603a4107816b09121884372872729d234f42eb8aaf180e07345104ce58b16001416c86ad0d6648341968ce52619143e3568df90d5a04e416c885312ba444c2878ddf000a0dec1b683ed00e61a1c1c18f01a3162e82287c2d90272257435686b3000a162c2c7850f23ba483419686e30dc2339432e4ddf8d9a1194343485382722574227845110a618e488083ed00e6001432086451bbe462c09c86ad05b22574227845110a618e488083ed00e6001432086451bbe1a1c1c18ba09bbf0b6435686810b720cb40a383831b15214e4ae83c5000a257435681390b82088422191130d2216f43ed91dd0a4a53a42a888528e1f236438747db8d020ad44b8473797423b62322c44f08aa034a220d49b10650db631f844106da16f2251c5d7190d110631f84408557134c2eb93c8854b0ac482741c998e64aaa09cc95d0d5a07242a48139089e18fc90685bd1206143a09cc1c90a921ab435982a5043a04e434194a90b7904e635982a509e204e411081c912ba1ab400282ab0a1e157c94c819885571acc152821d0272088411181c90a922574356800508a21154069855f03822f44a5485bd0556162c43792df05950aae91d91d50b790a9616c895d027208840e486ad000a0a9415585bd0c72499c7448565094634e46e69527050d128e35685bd0442) (ReplayFast.packedGroup 6 0x128c640940f0682239257acb1502fe0a6c05786b3000a2bd49b0837327012bd65848af50d2e45149a2881119021ddc2eb93e09d5f071c0e184b69cfb4e4432b4cc58c9a4bbc2de4c8ba34a2e5255fcc8b068a0cfc55f4c8b96660d045604c2da68a1f041ea4b1585360df458a8c81281e0d046164c81868a0cfc9ff4b15815e0a6c1be845109460f5458a84d30f812bd657a934906824c425c3c5331901294e95f85370a6a29ca37dc52f0a66294a0bfc17f05361bec1c0837b15991bee0bf829b0df60df496246fb82fe1acc5c385d70df52e1e5c3817e927b1b54a2f8ab912792e1e14d85d71cf924f6297893c959b175c98546fb84ca448429c8aa084cb14dc29a8a9482ff2b4413280af0a1e0a6c1be8381159a09945c380af0a1e0a6c8fe837d06e60fac9b083810c3a4e8c2b386e10086147c37d817e970f02bc287829b26c2081c1be8381019a08942e08acd8c5250dc37dcb1127d24c64852417f8d12468437d8d6b26ba117422d8811191605fc55447c195721f048d04ab9a1a6206c3c5956f25b20d5a48bd0611d5e40c23e0c7c11596182456647c18c1a18445c34265815e1acc1988264894750648d091e70c5212ec1558549223d0f5684292f5182109962518ab904ca502434b80af0d122b44996834d0f564124167876f046e0bf2132c0af09462ae415e8ad1265a09941a683d5206229fc1278a368947245c5689061015e0d3414d941520621f0481682cf0d221a243d5882123ce468483a876f106642d42a484bb198a444c251502d86f62c223e0c7c12691245e48b8ad1205950663448691218941868728eb305d540b614d941526220b3c8308b09162a114432b84d3205941863488689268a12ec83082aaa82b0744a0747c18f82093c57a540f8bae2e6248bcd39015e245c16d82dd197a0534ab193df2059245e175891705d94ca632085c0a6231f0457a893d0c1a4ca255cd3111571502605785d714b1245e7158916a7ff175c56d4f2985b63ca29b7d36f15f54f7e25d82ab0d564b1c2e15349815e175c59d532989a6468294cc0af0bae2d8a640c53114a12c569948b150c1a3202815d02b16be14e4529502b8a6e14d45284f738d564a2273ec37b2aa93306057853314b130b62eb8aec95eb02bc2eb8aca950b4a6439c882b072d24f605785d716d91f0605785d7170d0a6e14d86b31ee6174414d85db0f8224f46608e7d26921a2457f904d102235fc4fb493d815e0a6c9a485db15ea0e1c2e88a8516b224f48158c2d0d2e134c9a25349815e1acc48e85e5866217928f5cab70a7231a25bbc6950d2e2dda596c6130c162cb27e7c689228a05fc4084f73804e247257bd1eb05212bd614d891c8f8302bc2e88b58853702bc35985db0f8230c414d495d8a8604c41bc8553092211a465147c18bb62bdc05786b30d1225740139361070e07f457a82070f824ffc7b986b3004e1a245418fcf104218a49ef4f7395862cfc5278f7316a14a9646c8e2095eb4a9457a860b16014a963068613184538a641090d70ade4542686c6271a190ece1d98e28a0fb0a2c83e50718a824d22711d45b1c460edc8385073a0e60edc71240ef81de4b0a7e7c5c1254a3f3c11253ff81a218fc11285c0a7fb2d240ea89bea7eb2abc2958a94a7c32bb46088c7d17314f561a48aeca79314b463053bb8a622eba9c0c33101714506311914095ef2574618895d0d6602bc57b850f1e412bde4ae93810d66009c348914510361e2c9dd85db17aa4d3c57b53c196d614ac5af538192ba02bc359850f1e422574359802727024eee2ed87c0a70302bc4ae850f0d221acc01391450bb6204454293810f724aec57c860d1871143e9b08207000a160c35587390a1e0d34a93868708de25529d1c655272345642e0538d867e0d1456d5381950a4d129bcc6b30535254e0848952a6eb160c00285c30442347a69ec5a31a7935768758d5ca50b043409a526d8142107289cc04f00a606b2852c2c107a9396e2e88f2483db07b4a6a860b15e1347e1bc8d1e9b77050c28d444d8b0e11326aec22705520a4268fc583071a1cda660c5d1184124f6624860d15fd05fe3d5955d0c1a53520a2c70f00e504e69fd865681972f8c3098ae6815f04e406583811b761acc09c80cb06fa18740028c43028a1b2c2c28ef91cf6083410383731aa613c4057884b017205fc68f81a5290204646609285127905fe10595292902398c78940af8d6604e40658dbb028a3be400286cb0b0a39ec27882071aa6082c1068c4306fa02bc6ae817f0ba24cf26aecd5d0272051477c86b3019636ec2c280050d9639ec2788c431df20f340ba86570c521a448a2880f21ae53ac3774d5d9aba04e40658dbb0d66051477c80050d96161473d84f10d22310c1be937f078e36fc8a288110f72174450892bb1435357609c81451df21acc0658dbb0c3a1614103865b000a1b2c73d84f105d20c8c6ae917727b5357609c861d1b7605142c28ef9040e196c19180cb04160f1c397d46f0779196e8758d5c828b36ec09c80cb0d66310c1be80051cb6083410582071d1200c40a284f126f2212c05c865b21060c4c0d381470dba168c397465b8c3a3a240188c29214a347c49e87270cb649b268fc333079924f6393893d1a3d429674480311852001422a9529220e32a42d181a526ea347a223d3a1214905fe8419138828b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246a6acc0a71ab12f2e2328bcb113d47f6306860b134947de26389a8a3cf0d1c1a28982a3bb134c4ef51d5898e26428d2c6090c16280a8c6c1d5138502c689080b094670734519514b8b06178a8a1c20727a144868e383790171447e93a92650359444e10c907ea21b0de4723510b8c3a1acc1989218a2033aac3a740b1a83a04c405850dd8d660cc4055834d20d9436e0ea89ae98ab14c462a50d3867e0d1456a50a595ca0d045c84b118cf22c42838d1d10c4a169c3418ecca0c33e74a6d81a6a0633c9c0b18e509d9b449c7664a4b868e0cfc525502f8c1a553a74bc67d1d2d397e30f9070923b0cfc8a5490989a6242239ec91d0e79000e06f800292370ddc48d4d79a38e35e24aed1c712b921062c788408aa7150c2a942a186ce0a82614c53d27b90dae0188c28862f01fc1b5429d8d120a720aac31702a925ae36d829712d60a52022c6dd008a011c0d64d598a5e3562350c6a11cbd400e29e902e8f5f14e43d74e378a5e38da3a6c04b0e993a5e3408e969f330aa486e48998a7a226246acd8311a93d1e29a91f69e6f14d496a4f2faaa63cba76ad5531da902e605c8af49bd7474c3048dab9b5607447a34dab94f607544ca4cf980aa33e2533cdeb14ce36aa78bc345067e267a780cf0115ce0d045c94f01868a0cfc56b4eb383aa274a72dce5b068e0cfc4c34e7d93120d244d04e7996660d0c5264e5b93120d0c4e34dab9bd62e52578d1c71b552b7e56f8af106822e7256fc345067e2b7a70fce1f14e60d245724e1f868a0d1c51d4a7f9c3e2e441a18a7294db29b45ce834314fd29b61a3833f14d9387e1a3833f14c531b63558c6c9b6b23641f580cf1e323c026cec21d211535b6a8c85c0998b01541cb4cc1819e240a65ec4f5211532868e389171aa131be0ac8f6c989f1b34886846b1e2d2a962998aa4985b01cc6b684b896ef0dd45974b638a5e2db2597c3891c8d2bee2938bb495ef14bc9824acd81563d42551c0ab20a52a662a18c2c950b14cc4ca47db9ee64d8c9b3470585163e6222fc45f0ab2450a35cc4e52225128e9fa853927910aae2968c4e853714bc2998aa28493092455285351531092629b853918a905fe5b1853914b105061a1907481570a6c05786b3000a050479b80ab02fe2ddc72d8ab8815702bc0bf80ab049219046608203044a0aac1a684a302ea387411c8ff0855705fc0558cc1040602bc1248641044a1acc198834d209208dc7f84249815e1acc9198657058e1a4c73e93d08157050414d800501561f6c098897107060dc433b867d0d0a11a46ce8d250b8502ae0bf829b08aa114431080af05560b1c32692330d26373405582490b811a4e342867924fa558a155c45508a2188457b81f11d6637340558297040636d42e0414182820a6c35c817f06fe0dbc05786b3000a391c9e88203150905060a0937f02fe2ddc6218ab9159a0cfc34985d71c3e182c2e88ca082830a6c05786b30556113c31f8e7d02824f42155c6b902fe30c46608209040602bc3598005055632f45978705150b0cc428742ab82fe0aac14d8c310c42197432b86d90c522a14a1b42ab82fe30c405782ab18de2cba155c17f0d720a6c22a8cc104060824618800515f6034c3208cc51cf20aaa662c455000a034c320923b0946143c6ed8cc49cf3376c1cb4cc5815e00143488567228a20443bb8cc5028614740b591932626175c5df8f0d16e933167b385d723952bee0bf8c311982080c057834d198a02bc066822509760aac9ef86ab038a2bec2574cc5815e05fc10180cd044a082435c86b3000a128c28790690e0a13c2660c0af0d661ce49e84c6f8d563312542c4bb015e0aac3558a8496ef02bc35985e48d7305fc05786b30bca1ae4597c0af0d660cc415584f1165d1ae60bf80af0d661794885817f015e1acc355873906620bb41758e6d04122bec09a9003021212ec35c84b8965f02bc5974adda3ba0d1419f8adc96df4e349044aa18a5e2fd2132c26515411a4e05793450cce1a5c3498b6f25324bfc5c247c18d262dda0bfc17f0f821874057829b0d66001462891271d9a081c74480312701314616d82dd1aa505fe0bf910a985b04c43fa4b2d88ba4632566c5d70ba22f32550cc51154124f691f93d514f51f0649e817f05361f041c091009573175c73c47c1927a0a6c1c0817f0d220a6c2eb8e79247e1f042288acd16591f0691f80af157233043e04b6596ca29141a28a7c96cb0d1c1a48aee965b46842e88c6e927b05fc6218ad1053624f4616837d258a05fc05791a103da2ae42e88b2d16c930b60bf829b08a2436a49ecad1015e1a44818893d185940c6568829b08a24b1458491a09f9f13848ea4c6f96362cb47e78c6ea05b3c6417644a38d6602bc198417f815e128c0bf829b0d66001479bc3311af304c4640c2ed122f0e0c1b88e4691bf1aac272846320061fd2251c8df26c20a6c1b9817f06fa128c00293571852328a46fcf37094614940bf80af000a0aac355873911be4d5c366846b0d0e16342c78e6b1af244e417848df85363cdc15584bb0946149405786b308a20f34640834d0c7e549c08388df06660cc448b904896bf14c42978b5e9e6f3cdc2514c81a5e24a6a58ac34113412c4634293f295eb0bac179812d1c8d239642582f08a1f212c72382ec89472c540578af52632128c28793e916220d1485244a38d66) (ReplayFast.packedGroup 6 0x52c65bd8a5d244227127a3c45b097a3d1a434c33110d152be1148f032a5d475627091d4a94f0d4ca5387e0991f092c39d4bbf91460bac1018cf894d7138426389ce8f831f04a578bbf059e29aa5dfd4b1098e2efc7d88c8ea9634514407876d05fa086460781d1156d52be5a48a5983a2296262dc6110c26316aa56c2071aa547de30b85129a9b353464e8bcf02e22aea832c4e123ed3cc68118fd9128a08bc90d90649beb3cc40ae8df4a95303d422b54a78eda4fe2a52c39f20253efe7158fbe98cb4d74309860d00b23192548d30f15224c2a94bc1331ed50d860d68361034d44be8978a8106862e7a242c86f0909095e4ca8a2904ae2862646cc8d027a289a052c2f10a8a4a5c05281aca9470e2c723549f857251caa4dc68d17e9214e42983eb26d2033c78c851c99871a2c6614edf8b220e4a422cedf1089525e3fa94f4a25f0d1c19f8a6e9a9b32746498a2d225e2e22549c5ff0c0216441f442ab821a00d2124c6891a9a1ad41248a931022204c155549386f231122f4c5850c2e554c05c82eb06ca0d9c33c85e8a9230dd46224d9d89e23672a3dc4170bfd38ee3ad8e3b006951ce90090350a3950aea158972903f37c4044875b103e00d2a36c12b026620ac01a48d991b23112a2ec7ed104150668bf9418a8b719948f345b58afa16d29e3d3c719ed515651a853715ad50ae340942aa8a73c34a0f90ce94d729ac0e88b9886c301449e441e18362040c0bc836103c151462978b92a89314cc4c15447866a2ab2993c2bd264d510e30786d6a86754b4a928b990c1e2e42a18c6392537162c94d541f849605ac7d24f358d1248e43d585c910223c9479a89e6a5f70754a0a4e41a5f618aca4f883298c33904630541d8c1e184457254198eb6377aa0ac9eb039e2a02a07c5331335310629a9538984b313461283d11881502619f87ab0dae1e143bf953aa7ff15249fac629121d2a469088a90a5ff14d497f4d6d9e5635b29f9c16902be372a9f4c37118894f862468f90a7bf3cf46aa53c7805e39ba9d1d3a31335419e9e384909b873b6c8338dc2a787111c0a88dbea0034f0c800472d98661cb29eec18502354c164aa82eea36b46d481f4f91a60a35da787c1850a391cb67878f910e5a38c2886c38d22194e462799390a7af298c0e689caa7ab42d45c84447869a111a84ad3a12129330699594e519823cf2907d20f028614729e4c1ad015a02ec8b753c386820d145cf529193d60cfc4ec525b98a618ac2cc500195c20cfc57945ad8b5a16ac80051e58d9a4a42869c80b21f61f9c92d500d8b2238ee71d900ca14b434c85250a18bf2099a60fc69d0dd6479441a4afd8afa1672442c885183e184c57e50959c6242541d890a0a783554414852f38c22183c51d8ad5158a3d6c5834cf78c3233dc77885fc963b149466492c484a3094446347cf97861f3c58e48f78c2223da94ec68b0d1a283a6d8c51d0a461b8c94e92f31b614e8e0e889eaa7233c848344cc98d9633229bfcf5b17b14a5e7238e3b26fd479e34592969cfb479c73e538d8a9e278a973c61525ce17f29c0cf2513cd111e2af844691b30f9c46c537f8d0640347234d9f9b3e14dc2948992a6df25cc143500d87c233da7a6d00d0a39074e1f281d29ce71a1425c4af59c364994178428f851e0a5c30d94968a1f2bd410182090a1d00de01b8f4c8ed31da47398a6e82832aec64e8bcf02822e229a9c379194531be7938c6f1ca14a066ee820b0d064a029a4d48505e14d16154927ca65b0804581531180ae4c4276dc16302ba3b6a98cc6cb0b160ee28f0c6e123c14c4e10c899688db185432e43b9877211b401a45e38d96162c2f1529380620e527dbd285071e544467a81310aa63edc24852858a8615141c7507982620e3a833c1571bad3fae31c90670f793eb689d8392923f18e448f434986923d42545c5391515382e262908a9bff3eb46fd4867943e156451344c5898a219a67cce4719f113169a084c48b5f37fc2d685af20f137fe7f985ab1ffd02460488dff0b56382a7dfc9751be13eb67f983b11fed3cee10d90af132215644c94ef1856609826f8c5ff0c02022c3ad48ff9ca205747b6423591fe4a4c6f882351f7d23fe7f588ff1f59380e02a92849aef01541ca40c79aee08d40634d779de2056479d4405880a35da1d7cdff075e380a048c5ad01213e9e208838e84e33e9c74982711fbd4a76202929ca6234f0c1ca53058062007c09a42638506098a97acefd06ca081c1ca42f380aa015c17952ef8d0219dc9b74e239926156464e44df9c464bba262c4df098a287a978d2651c360bca977ce27210e0ec483b508d8d0616342c78cf9988a0bb21aac1c706aa1f2254fd0791ffe16bc8464869841633e417944e39abe365493444cb89c621a4265885c952314c42938c6285571b5454f82ab1521290697785390a562902977ca3b0a5a2c1a919d23317ce14b453952d9975e14e453552d58fc64fba5e5c46517960d9429052d380c6244c1539496a57f1b4496992fb079e4d4a8eec4e123b94a660fe859ca47f4f5c9e04e79968214e45264c558a5e2b1a525ca4b1cf12a962978aa48b3314bc62a447f8fc61ee42cc866b08fd48ee0448085052940b60b7902c953f182c54f52338a7214ac53c521997c601645f3409d91ae33f404e80d2975714c45d552098406379a48dc3771946)) (q (ReplayFast.packedGroup 6 0x287247bc031024e379a40fc383103d23bea2d92388783183caab853109ba3b8c224925d0a9e15441fe908f0781084e5658fb115b505fe369821302fd237e043808b0a3d236647c88f711dd21a67558dba90a71abc0a494be8f8305247f746618c5252aa26bc04d09ad18ee2c286170c0618eca5a44e388c64b7c1c6837909c517a69528e2106ca36d20b7c4650a7605bc6ef412f8a8604bc0d645e19ce60ee219acf070b4d0926078829682df05bc7a641418282474411a86b304920b640a091d1221a21a2124c14105e21acc2f0838706fa17a46e690dd026a043c124814105e217a46e685e1070e04d479492dd06fa0cd48ff88110f72043c86e811d0d66103444c8d6126064b7c2408c731ecd17a62f0837d070e0504178811d26c2189435983350d9616141c58d6127a23ca44919265200635749b786bb2606157c40887b9090231cc7eb90210462393a2f0c14105e2189477c8dcd040a4b7426bd3c11cb212ce05e8268849312ec96f8f20846b07248d34141a6c205020e4c6830b0e1624472414182821acc0e482d9224e0bc40938027234e325c6a9948929fa357a0e4c1410d664f4486e83310cfe17a20a0d3610282135c3598335070a072425d91a7043a250c09a8109271e12ca0e4c141066a135c1be8ef9234e1a041b98ad10d121a444a1811d0d6a20443dc823510a649aa0a0c1c90282135c35986610716250c09a810f09ee4b7a11ac24918ca4d7402c8b070c162c8a0e4cad11df21acc26b833509e63c84330838b1286047473690bb026a099c08781c90a7a14747a6836d019a089c11a41c98d76203c86b88110f72157c9818f51090231cc0e490450bc2474a330c6b3291e504226bc33523fe206c3c58ef915a20de41c386b309ae3d443308db52821135e19a8ef902820e04180838d070e0b6446187c109ae1f3e9278d5e89af499c934932b09ad1f068ff880f21ae53ac8b34661a466508452044d780e651bc39441418d6609940a0837d070e0cd48ff881b0f1619843e087cf09ae2cfc59a91d915851f3e8ff881b0f161f0440887b921ba161402c8cdb0c5238f45a38ac923b22ce23e0cb43158e476459b46618d6609940a0838715a243742c2837d066a47fc40887770f724034a5186610f82135c66d86291fa238f4125952527122e923e0cad121ba161433091ff10361e2c40887b90eee016466d86291fa238f4125952515b250845cb4661a3fe206c3c588110eee437466d86291fa2092ca928b93269e2b5a251c4d700b10996aa990dc82830504885826484272c24307861115aa2b14a928fb104961ef4585417fa3fe203c348893d02fe084c91c42658cc2149425185db0bae17449bc826511be47aa251c6610a4a2b448ff8811101e206c77687770f1615240bf84a32056294ca108a411e365152251d1ff101e0d3456883311f86080452084a3216a39e43b0ca331339128e56a8539146905fe25192d904ca42d40bf46618cc21a4486e8ad10d121f047a8882121ae1bac314929b1569198686e86610bae247a330cad12ab6084e8ff881b0f16437433087cf23fe203c3b688110eee336c77684330d2217747d882cf2a4a0bf412582130f7a23643b047c195a21a243e08f510dae20842ed85d70ba21e2c86b937922ce152435c8ab928422c9a3e0d0dd15a2556c3e0891f8ba250c459388d98c2631a23e0c69121ba1a248ff8eed1022203c40d878b0cc21f043e7d52d28422b2a3e0d0d70eee181c16790b52a4a31841258fa909f519865d7861315b50cd677c80aa82831f0446c833527a21da414e8b2b2582209c3df86610d060b343428769053a2cac96088270f7e1b5c3bf8707279e050455694b12a4a482c8f490c505fe092c0b585490c5253dc28e821d0dc625a42ff87ce8cc329bc5dd8bc32442276219ac8d90f822cac3b486610d1628b45c48c93179e0cd46a64661a61e208448f8141216a19844e2c1cf1389247e53781cf13b1236646c93d1069a0cc4628939091b344349e847c1a7a20b7416d86830cf243743e092e7282238743de81f119c51f0686e8ad122161a449e882db0cf21854a0888d9123e1f049798a911e692aee6f9823f0466381a55acc432341214e2928852955b285463b916916e119864cd944714b9117e29894948283319c0a08abb156a2ab454d868b27e105069e781410d1620843b6866116f6117c5c14661859e41d464682fe828305045c48c9d1c4619840b891329c3b04d4736804704520cc41a68fc31fe208c470e487f8d9621fa814c2c12051544e6a88af12145543671593c9834e06b402793c8a9fb030405b80c3018a49bc8838252a9f320ac0ef54f383ea357c0618226a9e3021496e4a91a6162a441008a40a99f1b84a6754ef934228de0e78a36846b13c4165882304694d0e30d875b01124f02832d065268508d610e8234a9cb0ccc0ba8292a9ab20ac66254c59b5e50f29dbc34504f64edca1041df83de077aa61cbbb097a2f0a991c53f2645450e16d9142a983080c10482e3033152ee8e3813107060dc4a26d20900692c16298852f16091c160278704a56f1384a26409d8c420272890c7ab0ede4fe2578caf1224225741718d3c84ab4adc12a4cc5998a22e417850ed8d2e0b3c876422f845e0bf2633cc67156a14ac54d4c678a7214b463353e9a2fe4fa471040e98d0603a2a59c20123cd) (q (ReplayFast.packedGroup 6 0x28407b4c738d16434a177c2d9191a31cc1778e2b191f50ec8bc9099064e03340a74c8d85b21de48b2812d024e1c94a1d4c739cda319e633933b225a50ea633c327064a34ec3984c65805e006c01894170e6e13ba630c2e127c5310e50a81cf154d2d965198b6482df05bc5b2818700363b7a5e7d27707dd2f2e4d881cf14911dae2a1876a97871aa4340868522552ebe345853521c51e7e3cf9556974b0dd41c48e4a973734141c94b918a5e2fea5c3c44125d921664be885896cb14ec5994b3783ee4f0200bcd7d1c7a24c4a6e836d0382005a599c4651e99280626e852714020dec4f94a3d8a5e28f2449c52f11252cbe693841c867b1b2c19e4b0b8d9a44f2583c25d0e752b562379502959702240428292825f028c0974ac785b200a4060881d255503f6365861b01fa1e8a558c6cb01fa4dca54bc0cd019e190a1f0c74f07c2022c52a4a7f9fd61cf2534c5d70d66296e1a6833120d9295e1ca8d7727592956198850e94771a043ad818329b9232e1e2908a9127149c5f9473b8a7e2544465435f86be3722162c46b05891a4e35984e11ac5117e30894b2848b05c49154105a2ea4ffca3240a98bae1acc08290dd0c321b2c2cb80a908be1cec67586390b164dcc3de86ff2af20f3c125825b0d264de408291ff10221f8c12286d30daa13747088e39165e31144bc469388a2195c3498892848b47fc40790d710221ddc1228a3b219e295251dc4dd03a2369c52b4245a3fe203c86b88110f9a43740828a3b048a50d45cb4a3b968e293459981710a051cee34886b7101e1db486b80a90e7628ec52d93f914ab0744a1a8a6894771a4435b880f21ae296c35b880f21ae07446708a568e771cec51d8a5494b707445584a55973629f47ad8c08947733847d88b968e7729340e789b488bf1acc08290dd08be114439d86390f7a07c432b95631127416c9e8473b95a21a4435b881b0f16203c3b690d701521cec449915106ae0b0451d854f164128ee9fc8ce115b1224e0548a550e771a4435b881126364c04a77445fa1ba3fac39d86910d6e20443f1845f101e435c86e8105215618a44498f25069a23be84b85b32011224e11490eb03ea3f4239dc6910d6e20443f18a5508bf1a44a778a7f14b502a686e81050a7a50ac22f845106fe1cec08290dd0c3214f41f180a90176437408283e30a7a224a22fd0dd020a0f8c9b98a3b277e25f434886b7101e435c86e810511fa04142cb93790d221adc40790d710221f8c86e845f11de29441a6839f212d117e5a292ed08be552a53fcf1516c928ee51d90dd020a1a4435b880f21ae23f252dc6111e2a2f749128a7c9477437408283e326e61a4435b88110fc628ec52ac7610d221adc40887e31e2a29460e88a5a94772d2c78a8ac0903f514c71e877f0c52207a39dc73b1dda1a04aa6497d87c614f48d9861908d60f6c8828d7d038225f420e80a11116105ca83497d8c321924a83830491fb42ac9ff915091df074452a4893a71e25f23a9c549121d1cee49882c504ba050a2aad52b0cc2493222fc3e30d0215ec341889925320bc2162ce3d1afa18a4a094245a3fe20443bb8cdb2a4a18a41258fd0820b175c51d90dd0c3605fc0fe8ac70d2247fc408880f0eee435c08290e90cda3ea41258a7f066e117c4774105a3fe20443bb8597158e437451d8cdb0c523bb436981052a86092ca1981d10ade294439d8a62820b47fc40b875302fe2b1c51d8cdb1dda10cc13581fd0aaa04140e888fd12022d045f582190c6a090c1628244820b3bb42aa919323fe203c3b688170ea6336c219817f03fa29444498a9714e6430c10c863503aa4fdc16182fb020a35a251dc5d702fe07f45638e1f147623bc8ab8b869477165c51d8ac78bae183c0bf81fd158d2aa62a88aa89563296ca1a8ab094771844a0e8a3b039a2362563c6910d6e20443f185a0958b3d5ca3a87e0952b2fa40e88a9494db0f3c125860294bf323c3de48798c0e1b4c407881b21ae1e2c375932706ad207e41d90aa82ff05046d5881f14fe207c0bf919314cd05fe52f817f103e29b4057887889af135c4394a6d85b20bc4099924f0d9649a49a18ad094bf207c0bf80af1cb624d471c48799cb629b4270887894a7073c53a481f94a6207c6724a53903e29cc484c1d51319207e298817f0c1e15660578f50867b162c76c417f82fe29fc0bf8a4b067a43742eb91ff19b6204440b880f103218a43f187a10f3a435c3ee89091c72493c56895790c36175c1e0943510c2207c6d9433da1ba05fc56885d714961a5c35b880f0eda20443bb8a531c72297c1a182cf19b63ec453e8eed05fa18a42c585490422550c125833d02d6227c53c855924a2299a52fc17f14be073c72d4a538bae24220bfcac514a605fc8ab8ac682ff294c56285d71ea22b1c2eb91ff10361e2c40887770c0e05040bf953b27ad2b1e0e88a5094a72b142eb8b4123fe2b1c4078a5327aa48ca563cac51682175c86e814123fe3d44408941d0eee2e44a198cdb1f62092c314954317d52b16298860f0bae3d4255cc24b21990ac630a80cd056251ea23fc11d08fd1a8e26486a2956b17348794aad8a7e483a548c53b1795290600e9208946b082c8384a33807a51824b4c33f296d1a8e29986a292870cfc7b748dfa2fe456a465c8df1195248e34d91f48e9b0dc43a6491f803253f247cc4c709c2) (ReplayFast.packedGroup 6 0x2ab219cd4210f06435c3c287770fc609ac125824f171a0ce49e881fd075e05ac95a866d0cd21bac37686290a9252d44878b891656167a1d7c33927a2093c5c6824b069a0b0429f8fa5034e2d9c09882e90c262dc46b28c408673093c5c6824b28421e0c86b87850eee0d3416083410a7e236c34282cd0cf21a0c19c893102d62d9c28e85210c26152421d83e70dda390c32f876b2a7214d45b8427b840218441a082c104f50d2e19f880a85cb0d340394037869a00da12bc9b1049e276211fcd27052d0896408880f0f9a435c2aa418d8d4e1b1a0c3c6f126ed05be8e4878f093610bc4508da482c336fc0b281691b5901969f9903280333d5403240098662002435280190cf60d34039900f0b8610f415b95311b05054606c8fcb20aa08ec71940d982a2385411f8fba80330cc400486a501b21afc00c816f0d02160c2c6816100ae0e4c6868cee82df1a949778cf280330064004873905e1058627780d882b70b049db40198032036409884ee82a308f41208de88033499417480090662054401580190052030c09a82251962122c2e7825282a30ba4172833100121a9406c84ef249e04cc24240d9866232c4004c009013719fc57a8043869a18c2004c00900864e2c174891f11ae5222021c0090182030c1a5802902a200648be800500860cc4004801922fa026c17480d90916173c48f40d98662002400c917d0136384c8bf80c5016e115c17c88cf10ba24bc49988e10d46224204dc0c101860d2c0148151000a006409a80439b862112004c33100861bc4004809b274a03648f893c481b30cc404d93a500860e3a04dc00905c6010c198809b0d7a015c4158cc71c260e4a04dc00905d20b8c70d8331008603647098e2129ea33d40a8818d12aa026c88782f9069a4cdc481815b2742095c2ec90a881b34bf41c78de7185205446138895088d026e1a6872c80130cc437880430a8e00249d2813123e2150c9278cf506c2150c09881ad219601441b6886880130c042a381610662010c2a686bd0012026c2448483297a384ca7a938702a2061c1a68b330abe2aec1a680d881372614004c3310a9a1af42a381610de2010c9f0848909063b5ca5e816f0c3e2ddc32e865324ae1a1c69c86290596542c92a81531cbe0f3c2fa8a330012026c12b8999075e125a0b7c6f129ea231c7378cc102de34e423648c7869a054406c88c68a9b151c19886f1008631bc710854d1b8a240ea7a93c28a9b151c63789031c420cc437880430a9a37169978d048a9b53d467a854d02a208a41a6815b15774e8455d4c6f920626162a383310086384c2478cf51a4e08a4129490385f20582463c55f069a42520adc34d02b5151e19880430a8e4e941c7454da67e51122a3c54d066213bc41f42dda62626120b0c3310de2058476b8547118e0bc41a681f30a460b7429f855f18662aea16ec2dd02a213bc44a8dba8a47188429148c786621bc40b08ed700864a142a3854d80863e422a3c3310de2058476b85430602123c244834d18dd058602183310de20c042a68161274a4a141788df7071e069c0f982531a722acc2b393df1f9105862a6804302c2379c0a884ef069a0c04613889521263d644f8849b0a8d0586021854d069a0c0419886f1265e31bc35e94bd04a634e45598567157630cc4818fed118d056e0b0816702b6372a637ce2105e2461c396c55f0e59153602183310a9a4e9483c454d80860cc47c8848f1c2633d4114830104a634e45598d270a9920fe37882f10cf21b02063c83f18de031c0ad81671b8e08dc6e240c7818e381411b8e1898df31bc0ad81671bad3756932833300f2375417880bb0a7e501a6f3c01b2525378e93b83e895772aec8544d8d8dc21b02291c333049201e2021c331060218743788043299a4e9451a8ec70abe150c2779125184e3aa40a8835f274242bc2a340438662148c35e8d8d008613ba06cc06d01b2370a021d2810de21874244910d06f20e341c384831a7a1a1c77c8d5f1bc64b349c38153290e010c08d452386621bc430e86c11d5219d4103820b05d23b1c29185091bce51c42048cf69bcf082c1c38e2120a218ea2a3c9a3136e4dc44ed45238c3a3b1c3788ea904161b0433c86771bc624dc2088de7224a151c9c38187290e148a6f3d3531c424e1c0a9818b0235345e05e8d169bc74b5c1398e169bab0ccc0d648959b7e4fac0e68894995b073c6564dbb93b630560e8898a875f174c9c0409b80da370c1d785d304663c9460a8de28013375400483b1013536d617091309b672e841e4849096cb02bc66d48c788ca2d92128d489011224a4463902904a22602192d107001645dc1924587a2ca014c10385871cf535a68d191b90525358e16082808f83082c3bc42ef85b21aa417791650256323c3bc4009801243fc77242879b2a00d4143803d15a9161e340867b0b0e1f02554c54f15511f063578d950f8200d2630c6af18c12b561708ad49abb14f41f18e6e8bef0fc42fb90a128c512fe25f88392429138e36684e29a9b161471e465b83d2196a69dc6a9071a120c1bc90f499d704ac94b4ce58c2a105c3294ce38d16457a0b8c54f048a05c47694c9d84ba00d2642c52f1909325e35687bd081e229a633c74f079e02ca563c6a9158e139c3634ac78d522b1a5e1c22117850bbe16c82ef22ca319c1018778992743ec3358fe0991b)))) (q (q (ReplayFast.packedGroup 6 0xc86378865485570aac1f58c3b05973fac86e42ab859645ec61d822d015e10ea07ec32f0b161b2c35691652af203f47e6805305550b2e61c82d90d5a2f5c8bd8c3b015647fc348881110361f8c3c5843b186a4bdc7cd8af903fa188417889f106420b2a21dc6ad17ae160c61881410b7e2be40fe8211248d0fae352838d8de20024361432197463cac95e9226859724bc2df8e6b039a2a1a116cc3b186a175c0c2cbd723fe203c86b881122ce2e8c2a4833f1866243c6718c1c81b7051c1b280db07de0fa477c80d1017e10f431d92950cad036e30e8365028e036c32b843d24e60fac2d386390cb618740a380db0cae49cc2d3805706ca10f41f586391c2e1bc40458185045a0b2c232889f040e390c6518c450d6212b49ad42cb845a06141b2814701b6195c939843d07d618e4045861d0b4e015c1c88e170de21b8472b8e4318a2328c28e86b1095a55cc1748ff1209208dc836422d830a18740a380db0cae49cc2d3805706ca385c37886e101163a14116839109e2395c9ed80bb1e9908b630e814701b6385c32b927306ca1bc40c2822d0b4e015c0458e85113e0e041b684f50df23442116c08b0c3a051c06d865724e6169c02b83651d0a385c37884c5070208720c2c61d06ca051c06d8657087a0fac36692730b4e14641908679030a499c4168e170de208b41c08762845b18742d380571c2e1bc4103873b09e253ac2a64185828e036c32b83651c2e1bc4939882d011608b44a88185066240b2116c61d1946169a06dc365045a416c36680db0a22041ca5a83eb04162aca157c55122a508b604591a7045a0e343e7422d8c3a469c1b28ef907d6162434180db0a3220b49a48ef9017e0e144af8cd710e62aca06dc61d045a169c06d822d86ca1a042c29369299e36c206dc20b028e08b4325861d06ca10f41f582a51f563b0436681070a1a479458e82ad0c521c1402b82bd01160b2c69c80f10876390c62884a726b60ba47c38ad101b626244c7868d055d129e08482ed06260cc49d381528877022c65142af86ae43dc3c19475163508b630e836520b6051c0458653045a52d437080d1017e10ec548851d1d8211cc7a282ca845b0fac2c29476828f187449b8ef906ca10d493f82af0116129c11687b10d5a211477e81470212548437082e9264a0c8a0a3cef900ae1aa433b85851d0a3ab422a8381078a0f1c30e81470c8a51eca3f937b043a34420a3c14727b9211643289368f633be402b808b06ca161421a87b0845b022c21a89370b0a3be493f836500ae08b43d8ce571c8508b625384550c3a24dc2c28ef9086a49fc1578677045a0f1c3b5864d28ed08b68ac81e9045a3bf46e987bd0dc23c3c9bd44a78c3a24dc77c805706ca10d493f82af0b0a1b2c045887d1a2e119429d889f094e07a43d88f1d1a763a1427a44a78c3a24dc21a927f0b0a21f4365853b094e2114a5a4763913e14ec23284f50ec5129e253861d126e1b2c2c28ef9086a49fc43e8465055e227c19086a900ae022c1b28e850a76417c27a87b0894f187449b84350d96161477c927f10fa1194157889f064236e422b80f501e6129c358884d0d7a0ef2426c89f0a7611943b1c2070f61129e30e89370d96161477c843524fe21f423282af113e0c84353845701ea03cc19883bc86431a1c0f781171df90abe77c8057086a022c1b285850ec6521c19082af094e390a157c43524fe18742c282af10fa388430e8585055e21f4365886d108a022c2c2861d0bfe417ca4942af8ec63b542c2808b0c3a0f1c22a864528f60abc3b5476390da1b2c3b188458c9237b23b5d4410ed6090411c8fe48ed7385411b8dfc8ec7033477c85850c3a17fc10590508e73312c3158c4c8043187437880208e6f07545ed472d9c363752363c1cf26791afe0e88aec8d470d1498346698b1a02ac0578fea8b1b163486e859f8d5a114a1b0c5431c424f34234836088a704c422985430b2e1acca08859f0bef38ac85193c88b3f1acc098858d21ba50440fe82d9238e080c4518ba1279a12ec8ca84210d0e15ec2fb445388a61a0433d86830712471c15a8dcf0b3d17de87386ba8b3f165c6778d5088a7167c2fb845306ea471c1c48ed914d1114e228838908a601d421045f78712187c2fb859f1dce29a22fbc6d90842448c32e45f58c7e171a2e7c085011610722cfc3890b3e471c5d0459fa31629a22c6cfeb1562162c31c89730d96325c420812f0e6d153610e9021217a08dc83144ef9bf21ab47f5431d889e3392027c31d12ea013c029872709dd0c762a6831d011207ac8728d531e264c8c2b1454d83d6416c2fb86568a8f117489b431d89de1b8418e8027227225d2277c1eb04c2416c872863d0c2a195218ec54709de1bc40f5831d04c2439431e884c8a8f13bc37881eb04c2439406886cb0c2a43c422b44ef817a414224bc4c7219112161278b250ec64e7213dc52f16e108fe11f89c514b908fe59e819112da08fc13d8ace87c319b41f0446d8d1614c46718cc30dae20cc336877f07c32ae47d4423f94ba2e2449283e10d96029c30f85450ca21144229823f248a2d7437c834d03e21764a20444783fa5042217c4bd0aa214bc22d92ed27a620cc3dc815723050ebe34692ea86731f8c90b427b969e0d04a1087850f061d943bb90d70672433413d833b059a19a45c4816b27a21bb48a1820d0a92) (q (ReplayFast.packedGroup 6 0x92c8a8825f99e254920d7c0a50b320784a289421254223f2052c0a50536166457b86cd0a4a4e7c4b6827b14d22d8a052c76722f60a6c2cc81e104d6029405788c712da23843c485cd049e213464b8c84814b166414d896d0a4a46cc0f086d5035e0b240528aa111c20b047e78702814b0a6c2cc888703c209ac80682010fbe097c0528057052d097e0c0888707c6187c096884b033e3ba412f830510791f7e2cc83e303c209ac14d85251f4a441402784f1043a3f62164c1e1059232148ff852f10362fe43c591d8835f07840d788c7049e1e220d7c1e10d2247fc97b881b035e2a823c4c1e10da22e44470820102b51d9e8bd87668eeb1f7c78a47678ece200c8ff881b0f16224c0f091d90e591d9e057917b10051666a3e859911660784160876716be02bc8ff881b0f16489c43e47678b3222cca3e81e1058209ac14d86d505ea0d5c86e8787102647fca8f85d718a645343b193608b3307849ab86cd0a4a16641009331229916660f0947d05821dd42cc887d164a1d9c3c492268eeb0784a3e82c126ae0a6c29286d10daa4c8ca17877516be056c125887d04ea1ef462947758d520cbc16c877922ca014c448887f08d6323a1c5c6cd27490dae91a8f14859314bc5dc428f814e221c1f186cd0c4e38f4abc86010d021a0c33a825b29ba21b44aa828e852f38ec0f58e3483c30b241c588950eea07849ab88b30536149414b836b2366336c314925b05b237344208b0a852f51f444a861b26ae22cc14d86d523fe3bb466d881b0a9218a43c5957906ae1cec15e80a304120a5a0f0c77526ae13e4a3e82c911660e2c44a829b032243745af85dd0d2e1adc408880f0eee1db443e90ed219e3c340f094a08eeb23cc29782c912be2dc4401895717220a6c1c580a70daa52049df88c712e60b3c3ba82031265257e16488f3130a200a479c2c9071623cc534889512be2616366829b071625cc05394810a4a0b2416c942f146a3b5c4998033040629044898063243607e4693926709e20f341ca4973825a373a4afc29b0daa224c481872c92670a6c1c582c9112a00d4880865108a2192492280631c3624b427b86ff1e5624be8e68e508eeb244c031824b057a1dd419b4903a3fe204440d87770f1643441ab82bd02d6552492248f3853628d42978aa111b7075450748958536225451a88db11c314bc64148db8536225445980a710061b34002852511b63b5c16c94810b9a213435688e10412080c89f48e18d5a0b640538dcf2932470a46dc895053622cc51a80050bb23994467c36f14a9231e2978bba9143050ca148034912b02bc14d8a3514d2455c5b1438b8ada0b2444a869116262c141c5948b0dda20cc3bb889f18aa514c86e489f815e3bb244ac52f1631224619782d90d9a362c5858c4f1785221e0c1847329b921f62978baa8df7186c14b8ccd01462c1a164c6f105921bea396c52f15f50b2614d85252abe1b349ab867f0de237dc6e68809069a18c439691070592519a404c67f0ce60cbc7e683250ff91bee14d8b13218e2c121c5c52f15ad0a6e14d86fb2aaa02a41c58808903f1a7436a86eb10661ddca92941f24151bee14d86fb258a4c0ca2f838b101243742c2881f14c90e2e98186cd1fce4b1214dd3030d9a4b14292939f101202bc8ff881b0f160a6c51e8a6523b2517a14dd3030d9a4b14292939f101202bc8ff829b101e435c8b393ff16c90a6e14d9555154a4c0c36692c50a4a4e7c40480af0d22412a14dd3030d9a4b14292939f101202bc47991ff101e435c4438aa510fa0a6c2c18377040a0e2c0a18ed8910f1614498825d1a160e2c0a1487da6061b349628525273e20243158b6490e71a9436046c78d8e4e02422c67b10891c3e039870f237a1ff2436c5450e9e2af428d486ba0b245c231dc96d0c7521a60fe940890cb11946ae484d982e075451748458416469a403c52723ad1fce1c080268f9f1a7409d47c18b0a14f41f1846b278d19862a78fd30cc24db23d8c80728691d8e02787bc8e0b0df479e4019803221aa358c551245a4bb232dc5172995191e34086830235191624183948a9b020468e4511809e469a286c50b0abd12b641e911c87d7007c02182ef80ea02fc8c2952685571a7417e93ed22a108ee1058140845b08b4314823b16ca312a11dc22d0c5208ec5b28c46847708b431481850e7a08ec894850d189908ee1169283152e18a40c2869b0e7a0b640fe807905e21cc41778be1189a08ec155957b056e10fc937423b847608c483f87f30f16489c5d442ef8d6e3d7c40b943f0fe208c42da42ab952e0b6412986470c9a192c930843f05e21cc4abd422d8e7a08b40c2956909ea42fa116c1850d361cf439c86b7101e435c90a8185855630dc1f585110c520614315822d1871061615584ad069a0fac0c282ee8a230aac61b84ad069a0fac61a85cd030a336c1778c3a8a1b18ac3048ac4895b0aac61b83eb186a17340c2906c87d706141558c3707d61f04a578b5504320d347f843eb97ae0aac61b8af9068a0b041f58b5504ea2e8a1f5cbd7055630dca10878722f6204c1f5418597ae002419789f1030a07340138a86830b0aac4438009065e30ec05786b7101e435c61b905d055630dc004832f187602bc61a86290c56061461c443b865e00221f5d51f18750aae15586290c720e3461d80ab19b50e36352917b0719) (ReplayFast.packedGroup 6 0x115c1f984150319001e03480011dd63fec07b8dfb0076037c03787130f6a1c2c0708ff31fee001c749805101ae3ccc0d980d50095035e7fd80071d2601440428ff701ce035c0c28ff300263fd4214835b00d2000477580f71bf600ec06f806f0e161e3c1d2869f0e261ed407080610976020c0648d2d1a5e071402581b102aa3dd47f881111f3a1e4c18f8fff105616c401a81db0de603fc080867108c1012e04280131fea10a4030808301921c0414c830701a63f8c21f8fff0a9a3f7c025844a81ef039c0e140078002001c77540d79fe6004c7fa80011dd6124c25494b901ae3cca073c3ab00263fd47f9835b08520004775806901920f141e48ff71bf63ff4073803b00de0014385878f074a0e2c2d740e38bf20fc206bd11b0e3d03560e38ff080970fcc142401380023bac0718e930026001e0cd80068027061c00980e31d25004e1208ffb093a0004775819b0096001a008c00701e2001c0008eeb007e01a406b93af102a0fcc385870d0f1e46a406a801119f63dd2008cfe3000a00047758069002619347ff80f71fe605cc1ac8011024622e207bcfff296a24dc7fa8ff306b605ca009cfe304d6015c0008eeb00d225d413181eb0b4a168c09080011dd603e407d8eab1e6617f40de801281ab09ac02b80011dd600fc034826f1fbe25d40f585a50b460484778826701f23aac2fe4007800e01e606a8ff8800f001c06483c900f1001e7fb80011dd600fc0348dfb1bfe4ebc06b870b07e60fd41b18ff5000e15c47fd8d8f2a123dd427c938481c703242068cd701160d9428790ca800f0d94249806901ee0eac1e483c51fe637ec7fb80e3275e108c003870b0f661e3c0ca40f781ee3fdc0c3c403030d03de07b81c31bf503de06e80f71fe6108c0008eeb007e0d94249806900de1c2c389878f0f6a06561d18011032a3ccc2548788832b01a4388911908464a346d28f751ff6348432d40f788863fcc1d680f71bfd061e21a80c903b9012e0008ff9030e012c6fd418d8f863a4a025c36500960f1c4b1418780023bac2bb8ff70ac63fcc27c83b51d91059627c8562828f385c65791a681e345cc6fd40d7a75e035c6944039980217345ff400181e2061c1d5803900d201541e283c71ff237ec7f980011e6612640a38ff5032a52e47498795266e44640cf829a828f37ec7f98ff91e6612641828ffd126e0d9421a8397028e20940b28eaf043900060788ffd000a015401c80c90212000449b840306ca10d43ad8397028e0ac469b4001830e03c47f983c71bf60f147fc83ab00d23fd400081bd0796067c0c643cb837a01a499b818d9d2606542498495290e3fea000c0c9030e03c47fe80051eea06c47f98ff508520f1c6fd80df078a3fe41d580690ade3fec21b81c501a60a648d6800081e33fdc0c680f0860f03241838fff07171e4c7f840079ffa37ec03491db01c24ebc0378e93000e0ef444b88011a4616ba0c6cff7031a3ccc084925f0f1106360c38ff3079237ec001849309363fec8b18ff0830f00e40c3818d007213da0c6cff9007224b40c68ff90072309a182c069082a100c74983051fe900e62468ff900720352120c56f1ff105962ee80051fe60324069841705323ffc2d784310f2d00e601c8ffd078e37ec2478d2f0482059201cc0390192123402a93871a2e115c6b884391a663ff441285c10b5e02ac4264305876a065214dd28d1ee907661da8499032b1b9c9d74039807234bc89d4039891a3fe48b9841506f6100c6fd8e931fea00e47f983b506b610a44bf870b0f1e0e8c378956882cb349c7f1409781ba1c7404b4069819201a46fd81651e66055c4118eea82cb01a46fd80c9032a3bac0b28ff90eba497c7fd81c3079605ea0e1c0c900f106560348dfb01921ffa034c0691fb6070c03481691ff206540b18eeb1fb60a6c084814f094a1abc17581d9000a3ff20eccd2f03de25520cac0691fb606540e1c1c31fe1065616c829a82f715c47fb415583663fc40aa8f3281ef46547fc40f18aee3fe2064c0c91ff20c1406ac5771fed032639880c9060a03c4381865681931f247f987311d2637ec01c83051fee03243b380f707161c6439f87470f4a0af41828ff701aa34b42ba933f09f216641fa83fb1fea145c7ba819503620764a9c817a8b33035405d87c3012e42cc2cc47c9860a3fdc3988ff301d637ec3b380bf0f923fc23b3c4930952000c799438b871637ea398c3050f123fda064c03900d21d9c1828ff7017602dc69791db01c24ebc4bf8fdb02c60a6c7fc8eeb02121cc424986af094a03241ac8f490ef11ea627c927e8b333bac2cc8ff48f1315c47fd476787560c141808dfe8e5b0ed47f947039dc23fc22ccc191032a3dd40858da8893b20b47ba446d9bf63fcc1dbc3b71ff90e2e7ed81630952254c775430581e637ec07a906f1fc50a6e6fd8fdb02c61ea47754297893a4d8a0f0c1d1131d06be19f860f08d902960f080a505ea06bc86e85990536224c1c58b9083c30a5c0f08305049e02941608d06860b029417a81af21ba166414d8c7b07163212164c2bd28cd0a5e14d81af014a0bd486e85990e5a0e2c463427b8d964e944b641af8b3202940d7827b014a078436a88930e5a4e6434e82c11a0e218c951427b84f6029417a859914d2200c3658fe684f702942cc81af835e0f8c30c86d5103e18a448786010a92))) (q (ReplayFast.packedGroup 6 0x82c4db89a300de18a414c40fd93b6001c4fc885d031a27ec12081e513ee076c31c80fc83cb410c2e6857d031a27ec378800713f21b2c1208ed70a4a07948f3860f13da4e9470993bf131627bc4f98171139109060f2818d13f61bc400389f9134608fc1a2861113ee15f42e68f9f23cd07960fe818d13f61bc42cb868b000e27e430a86cb04823b5c7e68525136e076c4e489f7067e502413a860f057a27b420d818e831b165c2eb91ff031a203c40d81fd21ae1e2c12082850d66001c4fc861510b6215c4e48e65244e459c5b282bd057e0b0c21981b5052205b43c086370b5243ac129418da3fe203c86b88110eee1a4400389f90c2a016c4d189c9067e0f840f289ed120636ea003c3cb0bba1bc41f88629000e188431589f71962194c25d89db08860fd433d81d1131653342f3841913e606342a389ee87eb0fc431483cb0c56403c4fb400787e218a41e586f110ba0fd414d861d000d0fd64d1820113b627240b9c60d02e5001e96b86550c5627dc9688d3915661a942c1800687e3276c60a83f507e2276c4e4833f0c420a6c304868b079653344f985270a9e4daa1fac3f10482268c14d89db058212144e443f187960fc44d189db00de45ec4db43f1946a36ea1e5c3cb0bba27ec05591ff1022009c3f193ef05350f663048acc8797262c2ee89fb0156276c8ff869110361e2c1e5922713910f2e4ed83470bba02ac16089a304760a6c3048fc0878f00cc46a43bf8c3a40721ddc5870b0639ea1dbc46303de51b21d9c52b165908fe31c823e80df1a7403743ad8d9a21aa1d2d3212595037606e901486cf0d9c32243a38d2a125a1d0c5cb0f3d0e2e01488f686c714a469543598b1e462a19cc1bf1f910cd635585e0863f161476f431b85b22c42183c6ad26e90626a9f8188860b1b34a8942f380ae4bd2162c3451ece093c6878549077605ac78f851e80770d0401d42b189aa41ac21642ad8de232e48f8800901610a8e05791fe85371cdc4fa429982423be2142ce1b0a4508ae115800084fb1ee402c4271a53e114431f874f06de235211fc58b0de21854152823f0ca909be1d585d300da0c04704426399a229b43d7425fa8420d1413e8784848327d410089a2847f51fc9684225865e1aa416c83010ffa0bcc66341dda59e0e320edc6f10c2a18e4457888f0ca9076627392e0836313ac0d893a309d613940d88a1f0aa20e04516868b06f628243078531091a12240d3816b13b225a44f541c387e605fa0d8c4e5036202bc0558381038602a44ca8a19137e274c1a190d513a61ef4125825f2429070e0d880af037906c61c081b109ca286425d81b383661aea0dec4eb066235e20d8c37b036106cea6b880e836312ec35d880f21ae13940d981b110221f8c30781b9a90632820d9c80f21ae204472d8ce3036348544ff419ba13a3d747198ebd212e076485341958c56444c41b90aa831b27cc4fc83d113d9061e02b85a682f74b443294173849e056a0b7c60d1ea1055634c92a2828f051c1df83b5212d051e1d98e3282732824a7f899a82472acc95341218c2a177ca5a4113a8f2374a088c91b07290406076892a81ff08fc5c140f781561082078c69f0742127a073c45d0449038651d8e3c81bf45cc0a340d7956634e468d40d5aaa6207412840c986fe28ec16240bd9f5a4bf204ad4af000101e6057807880771604315803a80f302947a8406f868a0b0495140698c3a45ec80e405b8672204201dc60d049e0b3c2f5401380b63dcc02580130ffa161c1d5801300b63dcc03480010076554c06280c300b63dcc32140698116001484080851d6a554c044897b077a36f4326872b07ea421a02dc04b09260eac0f4805b0b521f6c17a8069010e022c002908120ee3e2ca828795223249ec7a9831b20d901a602d8583009607a43ed80130ffa39ea02dc04b00263c0c84c80c30ffa161a025c013234e4d8430e83850096016c44b8335029253ca02dc04b234e16249b0801300b6094ca1e830f0271016e9d3814126c221348d3867b0d023be4009831900b6030c06289810c8618ac3eb405ba6c2469c340867b0632012c00983850cea1a0c6af814927f60cb48dc81c71bdd012e00991a70b124d841148897274e0cc2011ced924f9004e01191a7070a0f2434192c700263d3c6af40138046187401480128093030c06295530c85008e01181b9295900ee6388a9e80470f242d185a506fa11bc02493a7220e253405d80bf0db21b84a0b918501b6008c25b84af0226129a011c3310aca0fdc0c1902c8027169c1c28bbd016e357a008c0c10382191c01a4007817a0ab46a34001800e05ec000917308d900060088f75010e012c0de80f100263fd4003842b00023bac03480c900b600ec06f806f0e161e3c3c680230532034c21c8fff1fe60d6ca5c95050a9618bc1ec404b800e000477580691e6645cc6fd803b01be01bc385816f1fe5004600380131fea000477584fd1d9203c2003cff1009603c40038ff90e5a037c0008eeb00763fec0e380c9009610dc68180071ff225fc386871700f23a4c0cd809504e200447fe40798e1a46a4385875700023bac01d81c7019210dc6818fdf00263fd4034808519124cdc3c9826b03223ffc151800f0241012e03c8007800e3fcc8ca83b71bf5001e7fd80e700023bac03480c901ee37ec01d80df00de1c3438b8007086e) (q (ReplayFast.packedGroup 6 0xb0416289b326e243dc2a880a509ce273a162d17b00b505de18f812187ea275409089cb02ee016c37886990192151416289d10a9e1ba4419835d13a64b546fb89d686bb0b144e8854f13aa04844e5817707e212ec34c86e910661ee41c3805913990b1609089cb0c3e533402d4299a99a27420bbc9d50242272c42886290c56275c0bb80a50a4e0d744e888871c7a0e243ad4177824205dc3ec87e300b62754314862b13ae0a644e986cb0242272c3788f15133e179c1fa4177939618a44ea862b13ae05dc1f884bb0af2110c02d86290de2272c30f865282ef15242a7890f13a104864ea83f10976016c29883f70c5218ac4eb8121000e112414c89d324a6555c1d083cf0fd2273c162817685331bc414c41218c2a016c37883f109764e9c6a48653139e2734221855102410fde298805b07e212ec1fb8449000e4e9c6a489cf170e27321fbc53113aa1a641f884bb00b61ac44e784e9000e0fdc2a486e91e863b8a1fbc3f100b6139c4e684e9000e451c4e8846b0a620fcc4ea86f102ee0f3c92984b913a61b0c8cb80da82ef0fc402d84e7139a13a4003914713a211ac0bb84b887e30fc41fac98703a2271a1f8c3f1133e032402d9161138e0d344d993710ade429a1f8c0c900b60fc4370853f0d8a27442a786c1069a443c85443f180b603248b0834d1b02557a1e5c30108410b163ee85491dc507760d891ce8193032402d81dd070206c44e985cd196227520eec0c900b6001c2e981dd13a9032616289cd0482274c25e80a50192275c18f89d50c562e1a18fc06900b50b1612089d300b6273c9d380070ba618748bd901d13a9090602d86f1139a17642e680071f5e27544e780a500b6154465884bb08b6048422182410c522e1a120c05b0de24a7c32989cb0c424bfc78b89c68243016c2bc86b10fb218a43dc929f1dfe272a064c05b0192274c2e689d501cf1a946fc40c980b603243548ef9139a1bc408981210d8202944ea86290976174c5c38faf139d032677c89cd00b61bc40ed812113aa029431485d31f5e273c25e8b8680b7016c4e7919313b1016e4ec805b13a6032407380ab015e0b7c31c85d113a9039e07382c5102203244e5805b13a627643448027130e413411d899e81cf0b1440b87f110221ee402d89d313b203244e588510c3a14c412089d70b0a0e04a188187139a4adc4ea837301ce11e44e8866b1d0a26cc16f8629272d0b7e659834d01b50b168ff89d881932764064824113ad032602d89d313b203241be85db000d032602d89d30b0a03244e6862313b208ec0a0820719ee0f8c8ff80e713a1032602d838713a5016e4ec82c523fe20443f182df14d20b6402d84631aa207f4120859d13ae15ec3658ec280b7276416286910796016c4cf89cd05be0c7c2a289d9058a47fc40887b91992032400384a312fa2742064c31f05be27344ec82c523fe20443dc88510192274495b805880b72764162805b23fd0c7e4ec82c523fe20443f183f1063e485c4cf43f193b21a441e5d04b13ad0c7e16f89d9058a47fc40790d71022214430d831f13660cc4855850f0c5216441b285fc863f1b2c4e582d906d627344518a99063e49a21b5c60f0fc614d423f897885bf276416291ff10221f8c428898701520b6416f89cb02fe183c54581fd133e3e6c7ab82030412275c98c89d485bf396c4c389d9058a47fc40887cd0f720b7c4e685372a2a4c04304899f13ae4adc42c88a513a10b7e4ec80a9130e0b143488fc108c61abc16c88510c1218444eb899f0d96228c934887f10b204ac0a481890c8d0b1605585c928622752161c0af0d6d093e0d884f48483093c2ee80ab0586090477642c3849e0b7c304823b132a07444f2424f85be182436985dd01560dac1278a35058a274a127c2c3049e0b7c304836b0d6625b44d6436b8c1618248fe823b14050d76299898685bf0b0c3f185dd0156498c161824f0d661a2416f89ad06ba1fcc05287ab1e2e26821aec2c3049e0b7c34494491cfa1eaa16fc2df05861a2411d8a030a621eac1ae89d285bf0b0c344823b05be265454291e313a50b7e11d89d30bba08ec16180ab0d120b7c3d5835d867e279216fc23b0daa0b1648189e485871a442ee80ab206d093e2ee90dd04d61774151880f21ae093c1209166849f0a8c2ee86890c1a0b0c1a087ab101e435c29880a50a4a467c3bb826b049e46cc23292bf06ba1194366860d0d661fcc5148a0305be2e944f284bb05890d762ee80ab026233a2161c689205e467c306826b0d22177405586b305860a8c40790d7130e093c1ae8e370f56273423292bf0fe627542cf89d28587177486e424f8c1a02ac12786890586274429387ab06bb0d144e342c38eee18343598689068231f43d580a51402149c1ae89bd0c56288c3f986ad08a62882127c6910d12153c4d589d10c1a0d0471b8a0d049e20443d58a0112864e32127c6910d120a8c35a89bd140247e2120c54f0d1239f41278993135609044e885330c1a204441082a323de31f44de424f8d2202ac81b85510a9202ac359919f058639f434892391f8202942989449130e35544c6824f079e0e1c6808a84858718248fe860d0a7a26a44d6837d070e13dc2584241932640bc4d541e58b9a0b04100836a831b0cfc89040fd8eea5082003c00701fa0a6c0138dba800f276c00389f901fa0a6c77c86f122f6) (ReplayFast.packedGroup 6 0x220c054887081d303a4008820306e23114640810b066104a635384b481d303a4085c6a71a9103a6008833109ca0c6c175401188c61abc0c482d9021600441bd84e506e203a433d86cd21820fbc03981490d5e45e476e80570d5e04a20a4c0570d5e46dc094c14907520c2c19240e98216062416c82b900221abc23181ef09ca53e48db814912aa45fc02b8371222e1ae40a585648023004408582b9050e0b640c486af08c653e4029c73d1c361082008c10b04120044124805318c20ba4085405385b205a493486af0216014c124801102920cb4094802901d206fc8fd862720fa35a2094c1291b9d09260b480530c4e150416c8f6b03bf173c6938aca80a7118c16c81691f7a0ae41c9401188c61abc085816905b23ef493480110a8214ec02986e10dc636bc176830f1b824474a22865280a707bc02982e919f2034e40e83f6802305a4357810b08c607bc15c805701a60b646d792691f7a0e4c3138011091a33ac25a84af22fe43f42e740118216015c11182d905da0c3c6e080110b764c3444540d38d5e042c23181ef0572015c16c8fbd018a445c6758f85292e373c06941698216062423181df0216386c3fe81690612549a0b4c10b03120b6415c81690062386c01986cd0cf61b6c35785c70e96546414992230b8a0b847b2416988c605a40efc6cd0cf61abc05f86f90ffa17d4184830f185905a636686af2896360c7248f851eca386c170410b82d22a640b482b509ca0dec16c818908c6092494783710ef2096493481df0216163ca7842598d5e1b6c36684d727824cac12c8073206a0c2c25c41df83120dec15c82d90d5e118c934862103bd09260b482b506f6062435784630dc61b7412442b589ca0dec15c82d903121abc23187f506e23e849e686e30dba0e0c050923b1ed6077a0b4c2d905e218840b486af08c6123425a410b88c649a46c582b5021505a691d82b9050e0b640c486af08c60524246805500ea0ea4934882b1b160e4c01a81f703ea244c14a93370e7a0be4003894502d215dc72643a98d9a0b841b291108493092426b42e18ffa467403942b985b2377416c884524d21894105923b08990a1e14382d92752139c231928f0d5e20241978fcd158e0eda143c4e70d5e36320efc59503be092600e8b36831717fca4e860280eb49d412480748313186c36586af08c60b644518ec30bc6164c2c882870312062c0a48ad5002220b415c832d2406468c30042b98d9643aca628600850f1b2c2318ec30b22164c16c85e31146186c0958c45222e02dc06080c32476207493782e9212236420c4cf850d96118c76185850b260b6445186af10fe471c16c86cb08c63b0c451861b0d5e062482b8f8510fe022443b8df10912041a0c4c6cb08c63b0c2c882d911461abc143818b15aa06242858859292d062e0c5887e850f16440958c450317506499c40d382162b540e0855b0216062c56a40a182162b5423781490d5e12e40e0828710a613945e880a107b6062a050c01b01420a1c0858ad50d5e11bc01e82e119de0bc2050c031029200a40858ad50d5e11bc25c81c10142034c429828709ca2f4427483c5057200f4170802f0c4e54fc44e8517083a504414583a920fa19040ef40a190a60a1c2728bd1078a1abc0a4810b15aa11bc25c83fb0c4e028441684ac87f70a1c0858ad5007a11bc357801b19de214c2749410875318640e0803d191a034c1d4825b065a0a4ca62840d0c010ea679187932a7e145c30042b9879252fa143c04b021600c400d8029005e168c143410b82921abc08594be82bf4bec9d1410b82be139400d8029006211bc01781490d5e0b8425c83c507520ae4196810b00962f441fd8227067a13a425d811d014a36ac6f58429225e38e405792b0885302945518e7118850fee01880cd01a2088ca25856529ba36d215cc1c7206a46e415c86568753057c1e483c50d5e11bc0a484b905c200c400d82e911a631846c887fd213236bc0e391b90cad057e01883a9025635da028c8ff02be01421d4c01b22fa11bc0a482e100621abc1fd88d318c21ff480383a887f7052435794bf065e358201fc00509ee24b401f43f7800a41b21fac57d0b9a117a1d0cba127990e260f88d9b052101460b48dd6804b0e3c1ca805100490d7636e911f195101163af804505dd0d26264892286870faca254185830a12ec05586b31ae60d0c47c93cb12ba08ec8ea90650c1a0d221a1c8f90c1235cc0559341068647fc40887e303710d0e304818501563d448ea834314d5061605284e10a621374263818506f627fa1aad2bb00b2285a18fc20b05d50a6627384eb087507860f08298858b0cbc6a484e700110a664c181d1134107860ea8a3683b7522448f41038d16526a043c1e113bd00fe8458493007e3db418590a6807f422c01f8f27010e0c24853408785d23cc201fc2f5010e3e8c93d87330206022c85b80851d9e0224823908b007e429c18490230dee0d6c8584177903a429a064c0c907e2016c09086a50d4e1aa435e89d51366273c2a88219295e40941aa906c8243032402d812102ee274c16282991cb61884a66917b13a226cc1a681db286a36044eb8833274a15fc3f1842d13950a66162862102ee274c18f89d70c12271c345805b22f626cc34e81d102760a644c3431f8242039c02d42c5938e05dc4e9899f0c221a2c1f8805b1e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x183c1ff41f98342223400186b300f616140a0823b004e081c2888d53264618ea0cbc00309c235fc35d80af1199000e0cb81a100050716933890a82473c1445540038006048c44641a5911214b447641a1839e21520cbc1d1032d067e3459442832f000c091c1d51085048678288f481c712f496d40b580fe020478240038006249c0ea88808007000c1978003016a01fc041807d1d62048c7c44003816a000c03f808300fa0b941a680e3024222ac1a28f8f1d7235d40d0808301021bc46f693a51bee23c458488e311ea15fc2988d888243000c05a80e3069a0b9403f808300fa0204782877f1f1e40ec75c8d7510760684090909b0dda14543478699034a402a090c07f01023c143bf833f0ada1b5c3038ec681c701fc04188ad11ba23341a0920b0efa1dfc3e8883b0a06454490a89110a92513c48540b5800601fc05a85490242038c45688dd119a0d049058cf122a1038e090834d01c602d44168549000601fc041807d0102065c12c8f0528461df4333869d1d021f442838289299a23420cbc07f01020a04455412181c602d441686a9032e01ec03f807d26fa049c19782d91f9a39fc93b8ca322a9038e05a882d00fe0204071832f1ef5038e03f8081069a3df205ac081016a038c0e2807d1d4a067c9be834d207902d600180b5115a075442340b5816a21d40fc88dd0d4a075409041f981c602d443a807f01020d0419d877b0ff6020c04087bd037e18342f785ed0af618a480741bf9242075443d4123833e4df205ac1c5037e048c0cf80e30d321a9c03f808126fa0d3477a80b51e82055c42a812103f234620dfc1c501c6048c03e80811d3a0d340df885f1d361c546c94123824601fc04085510d3223ac68c890a8247038c09181f9810240e42d5903e8247038c0e28123033e4df41a6412380fa020474f85b31d22289474e40e3838a000c03e9213081e038c8b5812304d2146480586a510ea07e475f8e950b663ada0fcc003033e0a1a091c1230be6000c07186f10caa10d41e3946a824717ec00186f116620984019812311a9071600181c501c6000c0e2840f047e099c0fc92c910ea09248cc807f1f2909268cc840f00fe09242d98f768493466403f8f8c847f0714001807f00fa17cc2fd82491d1608fc2fd82b90de214247b44249838a17cc001824906420a9c96842b9880e3b12124c1c50bf617cc001807f00fa15c4743823f8de219645989254838b01fc0408f81268e000c03f80810ae232247bf41a5847e21d2001c1a50492000c18b807d010602047508eb922ee3c8a0d2c249000601f404180d1062e480475c400380060c6c12481a501a2033c1a881c50606464413486cb07ba0ae20d2c1a5038b09249a3807d0102336418d81c524920d3419c924507ae1aa45e741c584920dc20d2c003063609240d286a70d520d3418191910389069618d81a523460c0c7e4885f04d21b2ca124303849201fc03e8e80834b0c6c82c86cb034a1b2c9d241a580060c6c12483e91bc600c40d2919128d20ae615c81c580fa3aec75b8e770936153c4ad41a5849201fc03e8e81060639fa001c31b049201fc03e910f075202ec06781c1038a0c5c86881a5035239d4741855f0926337c274948d080a36840018e8687530c6c12491bf221e020c03e8cdd062e45bc7e48515005e1a1c2b2832580fa020c0408ea101a210fc827832510e90dc603e80811d390c9622282271d310c6e366853f2abd092631094cd0492065c37891f1014a029c16d87b7063624fc48888ed12960cfc34688210c16183c4b7940112cd0c6e378807f0106140c2a787d110720c6c482915108ba2464466431b80fe020c28187d30efe020478281d5109d0926378824885b701fc04091ef05b62444170cf0511d90b6e3e5807f0106140a15cd1910d4e252425c8de3019e217a15acf0511c509260d08a610492557a134d059231245ba124c08300fa0204366819704d233641248cdc84d3065ca2c86cd014e0ad4a16826900e603441f642b5832e020c0408d4b245255946a74287a1ca099c16d82f0850322a434e942284b323749b888c8849346241d641ef807a065a0e1c185211500a60148031177e38aa0d9c011026213d4233414d898e06ca0a5c14b0c221acc0a681c3015e0a8c40887e30262520ca0841c3829a052c13586b3037b0cc40584189826206f41b04169928615ac8b3414d81520a8c40887e3015e485a0a5c14d04d6052c1a2834119163c020a5c14b14d10536534814b068a4774534814b015e1aec40887e304d646bc78a8adf28622b720a5c0af014a18447a84149829202a4057860f0d2214c4568923882931acc0a486bf1485052630983f3261624f40e181fd0d121b5c3d5878b1022052c1408149029a0b0447491a0829b05fc851868f0d6e02bc094414ba84229ea0a4c1d1180e339c5cc412f803e004409440eb953607445f7401f8262007c03ac543034d007e098801101d2007c03a80eb1b9e04ba075c543275203a401340758a864ea486e8331016a0dd41bc8255035a023493a8721000e282451685310d1611249488400803f150c9d48011066203a430d8a610fe6373c097801f06ca34cc3248e6509be01d437c80eb0e4d04be074812f072504a60af810b815236aa074c383070213940088463153203a401480b70182441c0a68129018200a40a683311b92) (q (ReplayFast.packedGroup 6 0xc0416c8241064e364419186a921d6558402b9099056e08fc39294b509ea372402780af0385090616c82410d520ca48bc8fcc84830b6417582d922f20ca435783010e5e08fe180831f0e7a41dc71383b519790446017801d02224d620fdc32f09ed07e61dc8583041d07be781838883bb116c2a887ee838b24a4018837906ee52b45fd8bef004e2f8434684491a2a2a020e0c1cf03a2278a0dfd3b31dfd06ce102861d283654641638654834b228c5d041a18406088412e81fa8317086417a851304dd056e30f83cb21e1051e14c92a88273100ca424123827a42e42a8866f243d045e7048e3f0b66395205ac37d1259013e0278a1502be1a340c58123016a186c06489eb2522045c51a8a09145a067c0d7860f19c61dfc1a5953910660f843f3823d0859013e027815e816b048c4f59291027202d408b81d1133504e60918a3502bd048e4f5929113620b0409c8a150d1a048c518860d031643da091c15b145a04e450a812313d626c416080c9028e25b43e0899b02e2289a0adc139142a048c4f580c9136247643c289590402184407e852902b504e609189eb019226c48ec8785009e266c09c8a2d0d16080430880fd1282056e0b9815b109a289c518824b0b1624c209cc387024727ac06489b123b21e2c3c282c1252228243098123145a067450a804f133604e429c91e304be197c12582572546333c518419d8d1a20c2091ca0913d603244d891d90f0a165c4ac81230a6a28520cbc34507e9048e516804f1336048c4d8418ba81e013c052411793d6013c052818b146a28b450a868d2522045c51886090afe4e6c87b823d1985045e05284510e9e0f3c50a83e3144e045c7e9821d0fa250c441c8ce11099062e2a28a35145a18840278a15000e447c2ec80a509ee24b465490f1022e4a4425f939b143e25f45184117944e4ed4040c27d18ce1f646ad404f910604c43f9804f16ee0dec17683310366013c1bd89eb11061fcc51680070bb22ddc6a889b101021faca9a8f1514621d8c426404f8fe628b40988a090c1e013c00385d9282207f494885312229013e44187f3194206c40418383009e532408b8e2b21c21d6c30a818a828f287c34d89eb01924a448a992a30a924fd44334083994235e4171808282470804504868b1ac627aa090c3f51099045e4d880b50682032205aca090a6228b4518857f0c1202d44d88201198502d65168a31141202d450a86090d1614c441087cb025e287c127855127b2289ca6485e8816b14c4304868b10161f9c671878508ee3cdc9f7823d13d6489c12040839146354410181dc81031e2c8ec80c880fb35ec2af90ae80f701448538147000d005e19880008007000c00b883322ce20442b78d6a802f005c3bb8745000601ec040823b038a020c2eb807d040608245d081fd0eee07143f18121000601ec05a837514d20cf457e8874816b1ddc0e287e311c601fe30785a080fb000c359924f282204840cb800300fe01f408e813102fe22244328347034a0672040c1230eca065c001807d010205040fe808304f222aa041c7770105005e3bb80170341020e05a8196802f06fc0f787cd0eee01fc0418cff03f2045c11f8017032e01fc04082e0802f048430d807b07c6080c10493bf028653746be81c112fa0db400b8567082e0c948aa8600847f1ddc0cb807f01020ad208bc07f0eee065c04082b5010601fc3e68cff0eee065c04082e1024208fc08b868520060bc208bc3e30a7a53747378899022e0bc211fc53d02421b2c30d86e500f6029ca4c828e83f307bc11d800283df1f34090807f0106048c2c2823f03fa07bc67f81f9116a22f46a68931056641420fcc1fd0eca065c03e808104f107be3b2819700fa020413c88b68247099c3b2819700fa48dc03f8122838b065c03f808104b106fe00181970d1206fc0f7853503f207140a088c1068a226a0e2c07f0eca07f40e281238eee065c040812283f301fc3bb81970006020411d825883df1d94001894f028207f40e2823b116d07160cb807d01020d1413f41bf8f4207143bb81a1832e01fc0408f0511cd0486090800321ba06840df41218006065c86e81ef00fe020415188110eee04820f7c00321ba07bc3fc8813054507be001819721ba07e443a807f010207bc12482a304c22042124c00321ba160c9b0934d000602ac0418081238241047c1920101b507be00190dd03f221d4359807b00fe020c040861f04d215ec332866b0cda0b0c40887770f9a0a044b6838726c209240f780a5030e0ddc31485051db217b43068e57000608ec45e4281832e020486688f084d3000c86e81f910ea020c04085f10c52092413388110545099e0cb807f010209863bb82599e0a23c2124c003196e43720fcc08301023d8a0e2c08300fa183c70041a18546350c6a2419780060684446807b03f207f40cb8249122a29a405782d905e235446f0811d024e0a8c48280a509821d6c40781c505b509260fe823f8282000a0cbc1f903fa000c49081971022467c6a28141122907e60d0888d00061acc03d808300fa02040fc8921015608fc48a81410476009c10390e51aa63e0c753904103061d020cbc19710a908fe7cd8ecb1a8907e600181f9122a29a40a588ad03422234001861500f601fc04182a310221f34281891123ca08fc48080a7051e0f8c32491ec847f1e84041807d0a62) (ReplayFast.packedGroup 6 0x17fc05a402b83b600ac6a88ecd09ee24b439e8f3081130b6417892651f9a1de40148007011219d435786ad0626469c39e822d1bee014424584f2811302247e68029000e23ec0458ef9114e37dc14d852500fa0484581408b80523f34003808b26c20a6c05ac07d00e5022e01482d905e249941298fcd000e09cc3eb8739028201f414d408985b20bc49328fcd0ef200a4184808917c22c0c160840f00ea2acc69c8d87236a022c039829b0c3a4d847cc408b8f7a3be439e40898052050414d800700fb052c0ea8ae280eb036482a4073a65a2f846268b0302e62ea202bccad000d00fe01480070842015401f84c5229e24b202ac4f509ee1abc231801115e24ee201fd08b05d240c201ec2d905d63f34178803f0052001c16c82f11f9a0bac00884f5098a00f201fc029000e13dc496803d9e620c3c028402b82be050401e402980560c0402a86ad005200fc1879288807f160c35682d90ffa3ed48b282d91056121c70180d3017100a602a86ad06020b641ac803f0ffa20ac03e800505d601cc9828029203100fe02a807506b21ab401582d9061e027c33d8057011200fc045901881130154015830f013e0da402b817d0cf61a04356808880af0154015830f0b82027c1b4867b06020be4326864900ae094a044c2d900f501f683b8e27076a422c0be82ec80eb1ab418082d9065e089488487fd158e120c846868680ab01d402a830100560b648bd807d0e7a10840448131198e1abc1898d9c811300ac180917b00fa4f8416c80890d5e0c4c70540899f22121c18093e105f210844158687262a100c95290fd20ae131472890af00da4e8203ec10900aa009c6b0813505f2121c1c39387029e1abc2578437288a159405b84e280eb00ac16c917b00ea009c03e82ed040e168c8bd802706020b64189830b02be02bc2108b8b12aa03048ef81e3214d01f60a0815e80eb45ec180802b05b21cf42109165062620ac03a92fd05e101d6015916506260c048bd873d08420b6403a801108c601ee9dc82f080eb420c03a90830e7a0c0427a82f91c424cdc26290fd20623cea02bc057017901ce4158c451cd100f60af802d83c2052c6d5402b805a070c197830105b200ac3568359007a1084415803f05e20c0402a83a7091a31140448085291209b40288848807f20ac61894111cd24c546228627247500f60158359005a070c197830105b2001401e8c312822015401f93e11f220be40958487266e25ac6c5403f865e504402a8c3106b21ab416c8d51071639ac6638eab007d00f6002802b0d5a00b40e1832f05b200f46a88de128220e9c7358365105600fe04f86f500e500f6002803d00aa00ac1ac802d06020b649b0803f27c23e4417c94910256121c96893170e52362a01fc223265100ae01682d9005600fc24682f0807f00ac0fd81c2805700b40e1832f06020b6417c802b103a0c34184803f00f63c8465480b502823be48d3804f126e1a040e4816100aa502c85d8ced00f902d6180873d128901ee25b8cbf04a500fe03d92af007d01ee6a8881d0d0219ec1b482f100aa04ac62281f71abe0da499b8301262a104c14a946f04a500fe6a893370602377c2b181450d0e0a84178402b805a070c19782d900560cb433a91a706021cf403d402b807a0c0417c81c305b20c4401f8227005600cc0fa8111090e377c343856300e500fe87581c3007a0c4402a830105f200b419782d90186033406882a9043e549c173882b1096311401a93371e3235dc1468f210272043ca878ced02823a342b49207215d00f610a802d83860cbc016830d0d5e0ba418084f502c201ec057804e805b0b64016803f0b46169410580b5007a1a1c36c877328de195201ec03f0b46015c16c8207016a20740cc8301038600b4197803d0b4a0ba433e8e971b0a107c2798f2102320be420884150356086c1af8991009e367c652898e816b0c040e1802d065e00fc01e85a305d20b64196909901860344a938e7b09e63c8485380af02c2013a01ec2070b46015c16c8379007a0cb484c80c301a22e84721403d840e0ba419782d9103a4d4c5d0811b0d0e1fcc01e408b802213d201fc2d9005a070c19780532032015c41583930e7a0ba4180803f0e4a33bc1b3846305f2150469384c5125d00fe16c80532032015c41583930a82022c008820309ea2aaa016c05703860ba418082d905ea16a401f80b51bce0e541c79311198e0bcc01686270db2327c39a872300e61c3c653917701f60a2c20a86590f26334c65540b5807e070c02b82e9065e0b6404581df0022080c0d280b506ca13d45cd41df80ae0d6410740b5838600fc04582e906020b6410180b529ea255436e80730e1e46c48bb81a7258502d616c81a5065e004427a8d048117015c015808b103a544410780730a82189c0ef403f83860cbc16c85a3040e082c04f85bd061200fc6ef83872ab201cc7da8d1f229634f41838f2f04a2132c0bb403f80ae070c1978221005a00141c880b5007e13d40bb42218386168c04f83090b7a081c16c822112aa0bcc03942218386168c04f830900620884039843d2895088689285a30386169419783011cf613cc3d382f883870c0416c87fd03861ab49718327044220741758d25048208fc6f385a318ca4422120c2210d5a0c043fe82d91a4a08fc6f383bb1e4213cc839908a847f0b6468f80288387))) (q (ReplayFast.packedGroup 6 0x549c1398ef91e261bc406d84091bd9031e77c80bd1e250306378861d1df20f1493040498c3a1bc432e8655087201247548cb125c21b0436486a9052e00248b98ccb018202f4061c34d01b63c4a060d2e90ed5012630e86f10cba093432a917b052e030430e86f1009219548bd865d087213a41a683431bd9012630e86f10caa45ec32e80c309d2139c3539377203a1b7430e8049082247848929359083e3be2061c61d0de219548bd82970cba0934060c3bd078a002205ec6251b321bc431285850b0606cc06091d1041608d405e90ee81831bc42c281b30cf63b5c20d90ee817b4cdc0808cd6816b286c0ea8c00813f16b447740998ade42a2034c09f17f602d404c80a500d22fdc7808b930ba23ec47a88b43019602de1be802a816b027c5fd80b703fa02d205bc0bd0aa22fc42a78bf30a92027c5fd8907018202dc0349439013e2fec5fb85c919b5030642c817f0df614fc46281d319f902f604f8bfb00d22fdc2e88eec816b02d411d8bf4816f05045fa409f813e2fd405a820115ce18844ef80b70a9e2fcca668a52816f01a45fb917b168608645c982cf0555027e0348bf70c3a45ec5a189df0316027c5ea40b580d22fdc2e6806917ee02d405e857d0da6166c3f087eb0eaa1fb405b8bf914d22fec3788df7168608649cb9231048502f605a8b4314d22fec05b8bf900d22fdc2be86cb0de202948f386110c1e2b9c5f185e714ea4efc5c98f5b17e502de7cd87e10eda02d40348bf716864fe45c940b5816a45ec5fd40b580d22fdc2be85c921ce0a8a04ccbf515ce18440348fc717ed01a604c86f11962039c25d8bf913be02d45ea806d00d22fd42bf85d918d62f8c0ad8a52816b02644ef917b1686027e9d38bf123362e4a04cc90717f602645fa861d013e1ab400680af074a10846e8409f85962fea04ccbfb14d20b6404f877901320bc204fca69013e210415188110fc60b64356814b15ce175c48381fd04123e6c5fc93730b1650c41e7819917e20e8c5f9409997f6027c1748098813f175ca13409997f64774534802b120e21042e0830f0132110c228927102fe2fcc0968127161502664ef8bfb0bae195c90d809909e2014204cc5d70d2250c48258bf881272f045bc8c03123a3252045c17b0ca9022607690ca801b0034042c381005500362c186ad015e1acc0a0802b05b2081c1c2800d05d213c410e8f2702ee365c0cc882b0abe00d485e8b8b2742055c7b6407d85b206840d24075843216a433f86790d0a52f42e6900880cf08040fe85970d162b0c59f80670cfe0b343418b35067e1884aaf852500ea092c19b877f0eee20ec36b819f0f0a41743048b51244e18a45ad85410dfe0af401240758d320a4415e92a30c5218ac23d8b5a80cf2cfc1008ac303fa16a41789265166a18c419f86f10c42557c1c481fd04022b0c17892650c62019c2928007167e1a2c87b860f16a2179c65640158b52086411590688007000c00a4073800622fa02ac0032375014e0019278807f000c0b6403d80060d3a011c00324b1004e0018632801b0dcc0068005070a3654356858306b21de499087fd00463a22006c779007a160c04f801320ee32dc006837d075616a40058e2700a610e41c083c511963cf488490812a0a1e64389803f010a25944ab8eb509864eba01fd077075616a465b8053087200f41be8f3d210254143ca9119070a0dcc2c1809f0016389c1ac8d6f0d5a354c01f8ed880a7160c04f800b007a41dc1ac8cb700a60f32006ccb70b0605041ac809f20ee0034845803d00a7002c71383c5210e014c840843d0e09014e2118013075616a4a82835b0f221e548c787172232014c18a906c80a70e046b785830d5a3ed401f8d5308ea021427c8eb507a6026404980dc807f35bc17a80f9022a04640868f531f163c240db8159027d00f62c183591ade1ab4aa98ead1aa6008e08682ec801b160c04f80130282002c111907706b235bc1be83ab0d5a0bd425d8185079a554c1b983851d5a008c6a9819901f2045408c8e631ea63e2c0069080805700a402b917b0056386c01f807322f6009c01e802b00a600ac0148e1b077a0ba40038055018e0c2c3b54073a2f6009c39e86ad007a229c0578005005200ac14d80750a7e01cc03e922e80eb00ac8bd80270e7a1ab401e88a7015e00a4029800705b2022403a823900020ba40458c251dde059c02a901681171ab4015917b004e00f402982d90115022645393950b8101d68bd80270e7a01d40028e6b0d021ab4015803d00a60b64044808b8c3e43c42a2865100aa419c7334089a2f6009c39e86ad007a229c05780290056014c612802b1c3601549e6892d1c8901d68bd80270e7a1ab401e802b00a616fc942810680a719cc33d85c300a500f60158e1b007a022c3fe403d805245ec013829b0056386c01f873d00ea00ac70d803f000a01540f48209007a04c41d0403d8056386c01f873d0d5a0b6480c402b85b200ac7e682f124ca022405a80270e7a00f205ac02900ad022e37a8630811300a40038cad005630c435682d905e235447e6892d09ee0d74734407d9cd6170a015c0291f9a00ac9b0829b00eb00a40038c97016900ae04486df05b20bc49328fcd0ef200a4003802b04220c24045807d02822f8458182c100e901f614d807d17c22c0c0f2884c811743ac36c86df0c960c647cc86810536) (q (ReplayFast.packedGroup 6 0x278a06cd16d0b6d034e2ee80ab068205ba067c0c703aa301a065d1d9180d031e2ee86910156412a05fc1491c3d02a644f8aa927420734999401785ea02a400b8b9905ea43747d88feb181d017e5ff8b99099e279200bc2f521ba005c0e880a91fd62ada029c637007f1e043ea803f00a6017c17d401785ea174405485a90d2e437435986b71dda203c86b81d10a9e2abc47e817f1e06005a05ec1f12a81026e06780bf063902567e7814b298d0206213809680eb135402b4071a82a2a64602869b1af2328417181310a8624a42a8837b17de14c40388203297608240418db309923d2c0d3918102d630342af93b102ba4ab2038c37b17de14c465081310a860e04609900115e6062471583f52792237c42640078056001a02bc54f010101161e880b2800f015c04a8007008a01a2003c543000d011604a8b3f0d3a011405e8b8f059e01d4618829b00e2031c05e857f00ce53345ec40678d1a153c0334075971e02f4571921d00e3039c5ef403785ca0fac91e8d82800f02f465c8131223e001c21d9061006d01160228b5917ba032c14d868b0d3a01d4038833f174d01d60228b59017a18243078c4918421b2c9cf93a5174e14f45468f5b187901c602280c7017a04ec0e88c3d299a2a32026c68b0c221a8a022c075008a0134038407580ea20cc315905c80eb011443080bd00320a6c3458045009a026c3d5860900e32a3c5ef81cd000d011601580c7017a533406c8b570a9e02f406380d3299a03645ab80450c5616a400c829b0b9a15f40f780750da61a643fb8e4107a201c49d28b5081b3011405e80190536035e2e68194808b02f42d480d3009a006414d85cd0afa031c0f794cd0de22d6c61f8219008a4e948f88c23185e0ac4003407580ea01345ad809b017a006414d85cd273501d606385a901a607bc0268219000201d45ef809583aa001a03ac0c70b52034c0f78219008a013404d80bd0c5610ec00f8019274a0a6c54e8c2b28ba2ad2026c04d01a601d405e86cb0de2179c01593bf14e22cfc9bf8b8e80eb02f400c829b0b9a0134365809b00562cfc1a68b8f27f201d43b78bd3017a006414d868b0de2031c30787ab06d6218420c8bd480cf11743f7404d8d96034c04d85a9018e02f401580cb053615f42e686f1069a01340fe806704322cd419f91e70c1e2d4487893bf1512293c5ab817116a5019e0158f032011013601580bd01a60d3437886cb1dae17342d480c711ae019c10c8075012a0bc421d86a7009a223c804404d8d96063c148804d034609747308da30cb1019e015834d0b9a02f40338fca81a702f400c800701360a6c069819700562b0c2e6819516021a2c06b8885031a2b4a06bc0bd0de21b2c06390f11471034e065829b15c6026c47d83f48197006405e409b8a4a02f4065809b00562b0c068c34d0de23b5c6fb867f0c623734177409b85ea149406380bd0de2026c37240cb819602f400c829b01fa00ac59f40cb817a032c00c829a81973c542b087e10eda4fe45c740c7818e02f436d86e32abd031e30a86e30db602f49cf80c705361a2c47d860701a2202c06587e701a60b0458093ef047a20a2069cae317be080441440d1817a45ec54182ad0149032e063829b0d1623ec30390f70dae2b8c5ef840b171d031e37186db266202f2060c02b21b902f601590ad21ba030405e40178432005a060d0ad004308ec0158feb004102f60158e64812702bc6ac4091935a1834515408f81fe2e32045c0a50f55009697e80248093144431d402180421b8400c80270056437434891f70092022c8a2881b0f16508401580170ec208640e88a448117050410682070056099425d808b27ca4d44920942081170de46228aaa809300ac0248b3f17ba3ec45c740498032176c8ff88110f9a009c0a0802b21ba161430e81fd0d1201245778a7d0126098c3148beb1c7a17f41c38c09079e3f4c034404980560064013814103fa176c8ff88110f72137402490dd0b0a1a2430e8ac1149a098c2998b41070e01a46528059168a1f045a34049803200ac86e91f706623422010c0910092187401085850a12022c314808f01272f742ed8cda8123012430e80210b0a14240458629012201bc66d85d10bb62bfa048c02b0032009c528808f8ba2336a024c61d00421614284808b0c5200aca6c8019109a012400c802700321da404781d11491023e160815480933be40fe858501be18740c395530d960064013802b15022bcc5f08b4f038a174ca5290130432328c7238c051a7e3824237826307621a1c7858bef0822407a010c02b21ba0064013815e80331bc4010837d22f60efc05e8019011e18740499141009100868bd83bf00321bc404880c125ae10fc01087490acd0306048917b077e00643789487086e1d240104091a2f60efc00c80bd0de2187406681c701b6031c0484093819a024654b808a80930064378861d147d008600c8021011e1bc430e84572952422200cd17b003100ee04881168033012405e8d391fd22acc378861d2a4e0efc06580191d52030401d40198196012405e8d391fd22acca9386f1003200ee98494a880331bc402480bd2912032c06880f501ae34e47f4864d296a0efc8b98749295a0f140a986c102c20fc49ad816b003202d404989a9007626ea068c20705d2524c36483c526ed032e1df8049017a2acc69c92d71fd2) (ReplayFast.packedGroup 6 0x4fe45ca40cf97ca02f45ff80b9019e039c35292a91962300c162806904023cda068d17b1689033e05e8bff016a15f401c80bd17fe2f9430794b300f301e42988be480f3033c03c8006819f0dec05240798a4a02e437880bd17fe0eac8bd838d08760d345a280b5172a359c9fc91030ede01e457440bd803202e202cc11f00b229dca66800e81733014049c90d0d6653a406782a3015e204405c8bff017a01a49f38691226a2f9404982d904fa003c03c8ae920963794053836f180628eca408c9d126101e63f182011e2a01e405a40bd817202f45ff40cf94d22ffc05cd4e90d66243402f80cf06620dcc05c40cf8d6653a406093e704762ba405780a5019e414c309860d17ca09ec60140cf8476031e5748341172903061c0805e817b53a42cb809319420dec05181fd23fe2f94408860f00f2484405a403d811a028c6028621299a00f48bd800f014630142cb806900722d14378887309761ec2051c0af14d102362ec800680f31f343f180791f360234601409380560052046c0e7180a47fc40790d70c2a162c365890d029629a457482d90d5a1a1c22c807d27ce13c42aa8d9d1fb2530400740798fc6175c60280e71052300a02fc02b002d00fe9b290de804314f4007401780420056534801521ba1acc53f803f00be005c2a191c70262186c6e781ad29ea028c911875b284e17f202fc03f00be005e00b8a5880bf1acc0de8014807f1acc00a8b49002e06f400a8b49002e007c02f4015802a1acc03c89e5067e016a00ac00709ba1acc6b5881b0f16203c3b690d7066243742ee8079137e27948a8943706ae29fc219829f20f6039401f84f7002a18da03cc00709ba1acc19892f100da13dc7124029aaa6161430b818702861b84a3940238c2e0a5c05e400f801e006404680230052001c03c844917cd01e600786f1005201e406e861f069a43c41808630811b008c603807900462d1c4f18029000e003c3788093011a2ff409e84cd01ba150c9d58aeb050a47c48308734812700a4003806d0bb2008c06e806909b20f0c3cd87e30f7244d49f79219124a302a046c00f19720372014c00f274e008c4f1802317fa003c8bd8023168e466c5cb4023801e006401181d51441008e014802300f22ce2014c00f22f6008c014800f1592080407e817316fe039c5c04029801e45ec0144079a2f6003a030c1a912760a4a014c0dd001e00a4003803d004601842a280a500f218241cc8b8080f3003c34582c92a71018606e800f0052001c01e802316d60cfc3458b61247e183c3d586f10c424e9c0718b728053008c1d5802903aa26f201ec13109d652ec23493cc8047008c31082f5007a16a40f785cd04320d34804403d81ba003c17a802300c21884378868b007a1b2c07385e718c6183c5e38869035d018631086f10a4a3c2c0688d49014900f601e81d5144500f601e800f00460bd42cb80dd00c201e49d3928480f3003c65886a525520b1425d808d0046188403c408d83aa283203cc00f0de2075450b93bd06a90186aaf803704e203b201ec03d001d008e00786f1004614940308df71646035c01e8b2080c3008c06e94210f0a1d9491b808d014a04c477b403da55232c414c80a4804701349c1400f81f6037400790dd004600f4135804916fa2f140308fb11931018607d800f21ba00f413587bd0c723a8a01ec061007a008c07d823b1789018607d800f21ba037401e802300c204245be9193190e007c7d88c791932134c52f40618046037451a8c06807b008c07d800f21ba03740248b1e804703ec534800f801e008c06380fa8047003c01180fb01ba00f40698061004e01de1c080a480c3008c13580fb00c20a8a01ec00f0046183407d80dd172e2f141a287f300f1008e011800f01f60a8c40887e3015e08ec9f780fb019e2882011cad915d6003c2ee80fb0546203c86b833f16ca459c314862b164215bc03b894326ce03da007c0fb0546206c3c5880f21ae205c3f888110eee02bc17a869101ba064401e809315d622ec56c922716ca459c0da829f01ca10cc0098023204e471400781e702f24ad2049c0fb054600f406e80930092052c0304093807a03ec151881b0f16302c5e491d91645018640d878b018100f607d82a3101e435c06e8109007a007c0309215190d018601e806106f600aa030c0dd007a007c07d82a3101e435c030921518b1018606e82a310321f7440b879d10221e843f180af0c1e0f040dc8006807b00f40848061178a037407d82a310221ee43f180af176a024c3358f710b3a04742234061807a04245e280fb015e00f416c82a310222eb41b58bb4807b042406e80fb054620443dc80af007a301c034810d0a8a029c6ab8f70807b0424015862101f60a8c40d878b101e435c40b87f110221ddc05782f50d221a2406e8191067e489c5b29167120603940da82bd0c520a7c2198657014a113c3d5801304962a4c7078c9a80270cfc866833b0cda0b5c16a81790e8646ac3ea8013007a18dc03085b6821f0cfc481410d81f6278c034893517cd042611d80fa801300ac00441019dfe3cb490a40ff897a248a024c585009103ee60680f983aa013a07bc6d107b24c72076c62122f63b1c99582e481971a2c307819f21ee3f8488a87070cda08ba060cbc501962c7a010c0210181037e6f68df701ed037606e81c103aa264a06eca79039e)))) (q (q (ReplayFast.packedGroup 6 0xb400981491529004e018817f00260a8c40790d70016081c34880a2806300b402f837d1b5500a6016823b1b55004e02f800b0d22042c0a0823b0052547c40790d7040e004a014c10b0282081c11d800b001a1a4402f837d070209dc6b590d90145004e1be80a2801b0b2c16c800d192e002a006c00b0c3600a42c586ad0d961a1c22c82a3001a00c402d80a500c6162c35686cb0d0e11cc30281a100262c2a031c80f21ae20443e6802d001e472c27f83cf25721e8a02dc6050b161ab4365807d0d0d00c60058029001a18142c586ad0d961a1c22c82a3101e435c40887cd005a017c0d0807d017a029400791cb09fe0f3c95c84aa805350c400540139bca08240bf400d8016185caa9858b0d964d843de8639030e07ac009805f18a20df400682de80274dcc9b087bd03d618e412d82830226195c20185630052036a005d0dd002608ec00586e10a4a02a4018855904762b4456f90a5018214fc0618f008063437415181ed0d2221e2005c01300be0df400580130476017c03b8ad104764374151881b0f1615640f6805b03aa47f2005d0dd05b2004c0a0820700c608ec048808925f2002c66a882f035a02ec8bb803105d20caa044c0ad285e024486e82d90026050410380630476017c05594ad08aa1084093800d2506195c04481ac815b50bc048801304760504031805f015a52b406f81270e4d0246054801280b71acc02d91d921b5004e009802d1b55004e02f8091005a02ac009837b1b9e047486e82a310221ee47b88bf5021e2eda009c0cf012200b40098eb31731004e86e82a3101e435c06888110f7218843598013194201a4a08811d1ee1004e15188110d120cfc3d582a310361e2c40790d7102e1fc4408877705ea0644055869116ca459c91381d508663de42b7907b03ae0af415f82910496469400940d1805a1b4406840cf8122038c00780cf29760dec0c18a90819f0244310820321ba039c071800f0a7e46cc104814305b21b3435980cf281a2284a01882b0d5e13c4a4383cc819f08241018efd06ca033c5e840e799aa12cca7240e381c6369a041c02d238e03a42a181310106472c2af874d1e963b6c72940e3805a12ec0c2914f1f9d024686e805f005a0a8c408880f21ae02441bd8b6f01c5024604882a3102200b434480a516de1eaa048c02d012207541ea40e3805a1a2458487ab01a314c49dd816917d1030e698800e81530df402f40a39e26036c65a8ccf0dd501fe7dc800e802f437400b837d018500360fc800c80c708340a0402d94d201fc016860f015e0a8c40887e300be06e4031948302fd00b6054807f00c600b4068801f014605345f240d180c6038c054c0a300c601fc2cb86b3005a04bc8ff881b0f160344073922719b60af4314957914d2075402f81b110ee017c03c93e90151039e031807f014647fc40887e303a2298c2c68bb10afa017c94c8ca081a3028c8ff880f21ae20443f1806300fe165c359802d025e4fbc90a8c5c80ff01fc534408185b2239203fc0d1010202bc15188110fc607f4031807f01ce074448440e780c6020405782a310221f8c0fe80d100fe038e4ee8a7281a302bc15188110fc602040fe807f1f36018c0688bed03aa281a068c08103fa00b41048203015e0a8c40887e300fe018c3498097901e435c6d3800f0e7615248b3409583aa0322040c2a3102202bc16c82f1023a02041b580a5054620443dc80630d26120202dc1d500b5020603182a3102201a404a833f010102560ea89cc8103338c9af406380be0dbc53480af054620443f193ef00be00b45348095015e0a8c40790d723a6010616c8de5019e018c89180811226029c79585451da206441d583f308a238340208427084a1bba020cebd0082025a040c063014e15140c883ab07e61d6408384511d1e3f747ea80410101033e0538545040620ba050c36f06fe0dec0508545014e1b2c88181ad017f143c174884b293255e2050c0a1026a513204ac09514d102f61bf8198812b0a8c40790d7015e2d948b38f790c5202f2045c51b001d00b604585970059022e067809501a202fc34480e3210a022a071c14b019e025406880bf0d1202943d5860921b5033e0638669012a29a405780d10fc6165c584814b27de0bda04ac095019e034405f814b19c6534a069c543060a3544098950c812b29a4069837b0b2e02bc04a80dd820a369c00740d3805629a2068c811054629a2067c0bf14d2052c1518ae519c62042063c37b00bd02fe06382a3102202bc05f86d50da61acc78080cf09b63842067c05b1e2e2c52063c0c7157d02fe369859700be0dec53480af054620443f180bf194204c460d85430bed031e17a8a688187030c77c40bd8ea6003a02cc05918250276a70825b013901e60988553279a0d847db89170b7101660ea8a2c807b080c79440398072299c05c917b00322ffc02c86210de2479401e834d0abe4ccc8544059818e00e605c80d1007201e405e8bff0d1602e434e8059016a039c1c68c03253e182431490c480b301e405e8bff0afa173402c845f15d1016610c80bd17fe17342d482f50072187c05c86f103de27846a090f129cd00e60678ae90c4202f45ff8be50c1e01e434580b922f62d14405819f100a1fc438387bb01a6300c01c86a5255232c425d82c513c201640344039816a00e488940d3817245ec5a280e7016a) (q (ReplayFast.packedGroup 6 0x1d3c05f83cf02723e5c0d5402f8046002c304805900b600bc1a6943101d21a64228860703de0124010807f023e173c021812119fa18f412d82ba8093056c0748049059e03dc04840498046002c2be860900b201240338088808704e403f926d0085016e01780230016182402c943101d21a642be861100ee016c024c2cf0d9e1b4c10c93f905561dbc2a484fb00fd00be011800b0c2200bc018c0f700f900be011800b0c120164a1884510c0e05642e780a08047043c011837d0056179408c802f006202ec0248f5b012100c604b94210f0a046c3e6808900620914031411b8a9e4dc204bc08300ee05c404b41198bca016430680e6805f1614017410f86fa043a011c02300b218344b6837d00561794073402386fa13b4790802b1fd6008c1a680e9200a424c10c813f017900be089802e81c705ac08d813b023200d2058c1170dc902be3138021083902160348039037e028a03dc08d2735007e925805880230764042801f00f60044094408583b201ec0088331016204a203dc07b03b2054a03dc1d901c50046042802b1532118c00886af00f604cc05780ec81c72a6407640af901233bc7e6409b81262b5203dc6af0022118c16c802b0fea1b7403d40798166151408b86e100f2183c04d800a80f3151403c80a30a8602bc059815f022e1b8404d800b01c605649b987bd079e092c1b187d30fa21dfc41c85d52199026e51a802701a23be404d87a91e2502ce08b8543016603dc096c069025a4a2a0afc54f022d02ce059815b81ee02ea059c0dd016628d400540b38a8a0cfc051854300d2045c0ac804f09aa02cc1e783d126e601620acc0e901da173408b8545029f051c67088330fc63f120a3c0f70145012e0258026825b1354027411b823604b409d413d8a4e04f402b4043823e0484445403d807a135a002c00500861a940a3915c800b010c0ac83c5070603b400291cf1942053c1ac92ee82b30564046800a82b30e040a9c02701d905260a980e88087010c07481490702054e2e6800a8293050407440438de24cbc0218149029e173436341498de24cbc0218019029227940e88995029f04c44b8414982921bc48f980470247075401c40478992048a021c149008e1bc48f9801905ea050404680b50aa2010c60781d126e22adc8f88b26829345ec00c8149029e07542e689be829f17345a4414d8b9a2dd20a4c14902972d2c0ea89c082934584275802a801b003408a8490805f04e40108cf70276022c01794fa828b20843e586611fa61a641e7937301d1001e1cd800682870e74003406b80d6001a036c06d000d05062e98006827f0e7c003413d89a2001a007c51d001d04ee290800e82730f8c007413587ca003a097c181001d04b61f3800e82570f7c00741218ab6003a08fc55d001d046e238800e823311cc00741178a7e003a08ac53b001d044e235800e82231b3400740c5867e09d204dc0c50135041625e81048047008c8fb410f8032009a06ad1d101a9006e00d838a821b21bc19a410b8ae638a2001c05d0005042630f8b2e820f295c1c741058a5e2e1a069c54901a615447dc8038807f00fc0e880ba81fb1a345938c0f18d20d1445840f3a14e12647ae404781e6441c1268cd5008e20fa07dc82927260eca07cc449000d024e0c1800e80b303dc049400b8016016207bc00b01f101c60058070811f002c047404f8016013a075c00b01d503b6005815e81ab002c06a40e980162132073c00b1795038e005825481c3002ca6140df801644ba06ec00b2001036e0058b2a81a7002ca0240d180164cd2067c00b128d031e00589568187002c49440c1801631da05ec00b16f502ee0058b9e815f002c62b40ad80162d9a055c00b161d02a60058c5e8147002c5f7409d80162a6a04bc00b1491024e0058c188123002c5a7408980162dc2041c00b163101f60058af280f3002c5d9407780162b82031c00b1679017e0058bba80b7002c567404980162a0201fc00b14dd00c60058a5c805b002c55340298a62135463940159f2642a427e909c80272544007400d88ca003a005c015047600343708013002a002c01686b3285e01247e780311ad620443dc803f001e016c0149411023a1bf4902809280b700b40248fcf1ad6004c00a800b0412080c04b403f9ad620443e687b9001a1b8400995230a9e117408e803e80930034370805f002600543598ca1153204c46bc94bb04063d2c19882e3230202bc0414031805a236c034400d8062004c00a800b0c361b2c20c800d005a1acca8f94ed1ad500c600980150016186c8f2800f0a9e1c22014c61b23ca14fc0e988c5002f33f404e40158092005c018802d002a2cec014881b0f1647645a44015809200c400b801500260034005802d0d66016c4bb8bcd0682464c05a8a9929da029468991a1286e153c3098629001e31a41bf80e080b7012400b802d2a3e3ec440d878b28422e62024c017006200340168213164d005e00b80318026002c35986150062554c2c291a7009225b428885570bfe036c29f8e57293d00c6018802d00163f3c02d80af01b9016e0168b6f00620a8c4088689014a1eac46c805b0c260754576405b805a07545f4403180620e0c02f4031818e002c00986b30fe618542a186cb00be0b6465091c7016201e406987251f7e0c3408383c90ed500a6006802d2a3e2e12009c0290062) (ReplayFast.packedGroup 6 0x5941a6801b2106005200fc0ef07f20f3200cc0190015006e028819a8017013c0ea801b0146002c00880390a62007c40680f91245007e038800a803703b4005837b0022471c0988b7700120bb200bd2150071004e0669148801f4fbc11e8f368017056c076804f001e009c009829d004602940058123002e01a403a81010145005e19f924280170294076804f004602cc007802700260a7400b82bd00360cfc00580692862135403a8059008a028a00dc0a500461eac41088270f0a1f2c3df92270035005e076804f001e009c0098017014a008c059829d0016208441387cb0f7e075400dc06909aa11f2005c0e9014a002c19f8069029201d40a74017802e03b4027800f004e004c005943100b20d646b6924529be07f400d833f0a9e01a407d80a28037008c0ea812c802f009c0078013053a002c07b8069012211742a782cf0d3a1fbc2bf801b00b1003e01380130016003c07b80688027179405b802c801f003c3468027014a188401185970026177400b801f0f5620843b787d9106647bc01290f7057a0394565802b015a072c085915121564fe415f94e300a500ae2ee8021011e04e4a048f0d040608240714025814602440699150803f009c06f833f0146012401240178026003c01380230056005c06f833f016650bc05180a10085005e0158013001e1a3401380a500461eac40587e7002e028c22881390e9e03b200bc01702724dcc1a980e8802f20cc06781d1242a027405480b3002e37da009c059001e1a3401380a5004600bc00987ab003e4e6c3b787850069004e02c857f0d1a044406f833f016650bc05180910d3a0b3c06b81dd01d202e408986ab25a607f4101820910521f8486b876d22a2004c17f402f8b2e003c01380a5004600ac01780df067e02cca1780a3009e114405384d50e9e04ac0188e1110660102018c50f0c42044437282d902921ab4018820312aa0ba404981aa80630204a4c8840805f0b6434680a50046209c00f87bf03fa00c2007c0270c42008c1f98535001e045c06f819d0f161c1c016800b005e016400f939b03fa00d416c803d05e100d6119823d244e024434e94a0805f009c00783f3005a002c0ac80230a6a045c06f83af0f5a1b849b983cf07fa110c152402d84163be4016400f804e003c02c802f2802002a017c00f00b214d43468023005e0cfc1d7819d0f56209c3f3877f10661efc1a980e90f7a092c01a90cf242a50c405e40358b16044416c94310d5a1a1c10e8124805f165c0078059004e188408886e50046030c00d803501d205241a98baf0fd2037c3df8eff0172005e0178016806b4dcc3de86ad250d006e0118091294e3fac074400f8a6a0fcc01381110bba00b4005803f0186003c0fe8203041220a479b80850fc21fa406f90d70eda1efc00d80910d3a0b3c06b915105fe03a4009c549026e004c086401b8226044416c86af009e1354240811d013600d46c5927701d24d54045400f804e00fc06183f30bba00b4005811100ae052400788291e6e02143f080df0226435c3b6801b00960b646e68e5c80af0fcc2ee802d001615fc9f78f470fc202e486b876d00960b64178804f023a1354959404b81224f4434e82cf01ae0bf437580e9042218a4636400f804e00fc1f985dd005a0524119804b0122040416782ab01721524355811329a2003a025c02d02220b6435694d4807f009c1f985dd005a002c011833f075e06743f3878b1e6e545c9f7403185e2013c08e84d5090100b6310803e804f03dc013802300d200b400580a50d1a037441091ef0f561dbc1be802b00620242016c0dd005a01f41008023014a007a016c0690d1a01f401380dd0c3e008c05283f501d24dcc2c581450271009e076802301660374016804b0c3a03540138c511d9a52b449c805b02d64c7a025c29d0016008c016869d01ba02943d586d70ede1e143bf8031284243dc0558077294208dc065403181ba02ec03e93f918fa5494074950100b100b6016868d053a031c041805f00d2022430e82d900c23b3402c81fd02e500b606e80310016012c052802c8097020c03480a5009900c606e861d01aa009c03080a518a23b3402c802d03fa020c02f817300d100b60ad8023104e1f443df87ab0f8a1e1401891d90122013c06180a3004602cc01684d508fa044402d804b001600a6100802880972584025402d809e00e49f3869b08b6460c0ab85510941008e011802d01b6230c06880570c26039c030c585004e469c03094ad00f2016a02bc023005a036c068805701d601862c28511234e3c4ca5a843d0f51015e011802d01a2036c2c288c300ae045c01391a7295a016e049893880af008c075403f840a082c51a84d7250100be357811305b2082443f81270126540a00bc113005e048408f8016805f045c045800f026a04bc00b402d8046051c307860b0016500402c40238046002c3048059005a00bc53f8a5a805f00b401540258d96151409e85e7014e04e405781090c921bfc012402d805a008c0058611006100b601780230016182402c802d007e017c228874f01c2319c09c40498a8a50bc467402d88a200bc01680c101da008c005860900b21b443a78139043a015a016c6070da601240349215055e074441982bd005a1ddc2a280a700c1012601780230016182402c804388a21b2c10e80ed0a8a179c053942f06de))) (q (ReplayFast.packedGroup 6 0xc011803b020a009c01b8024807700640118a19137600de2e68016803b006400380450012007405a802b820a00a6011800e803b0064011800f003a00860828a18803b13bc02b80190046003c02a81051376287434e860900410026003801900ae01140048027007a00a4277869b0aa200ac028857f0046003c01286e90d621fdc037883308860f3c01f87cd0e9e002c9ec803a8037003c217400d9c5e0124021834c800f006c0118019003a001c4f289e7019200344da4007805a0c043188019009a001a00ec023006e006400e804d80b6013200ec05709de006400389e513d2396c03d401b80ba017c01184ef0c3e00dc02780190036007402b80071cb636ac6f5808d1925017e016830100ba017c318861f009e0184003c019000e02346d5406183a2265a003c02d0602001a02fc141003200b41808023002e017c00389be80bf187c2be8141002e000c34c802d0602008c31886eb009e20cc41a8a4b0fc61f940aa901b0b390036001800c80bb0064026402181920cfc8624005800a008200dc005003501660028cc480af00140524035806a3c2a02ac005253901460029456809f00d4878404d800a0e3a023c00516d101060028068807f00144d3403d800a284201dc00513f900ae0028a12805300145054027800a283a012c0051371007e0028b6c803b001425d8c270082012200bc003043242ac60f88350cda3eca005c111001500560028253045200740198396802300145b6804718e900362e6857d0d4100260438005804600ac002803d00220d3438d800d29b6005c00a802b000a00f4008836d0011005e015803d0022001438d800d29b600d4027836d0a920dec1c0834d003e1bb441980170072032450c89ff067e338a00bc03d177a0192002c02b007a0d3484f80050132429a00ac03d000a03cc84b4009a7b60022007c0250006003c00a861f0c42005c51480fd18fe004402380b4802f0054371800f004a000c3458017005e00a4013805f0cee124409886c68053000c05a80a50c42181c34e800315ba4b92010c6210c3e012433c8cc521c20f343278150802f188400b40158c52000c0078014802f00241a683010022023400b8e3304624c447e54015802a029401a834d004200bc32980b5088603fc1a48a108043005401a83010c621b947d38652802b00d400a80271e160122007c035004a1a74314804b1fd612ec013834d014a00a4345803b001e195432982bd088645cc31886e503aa074440380c9022e0084a999538801f0294303861f0c42025434586a3067e54e440581d50fce269c4d7800f134900ee0148629004a012c0138069014a00d434e803b0c0e187c310803f007201441c7403f8d16154408090a523d100ee0258027014a0d3425d803f006a1954329844322e6248c40386310072044c0289345241a52a401080588053012c01380a50c520d3425d8feb006a009434e802913ca2e640818c11233647e401c8aed00a2188401b86530dca110c6d58807022d00a6314869d005200ec19f8094807707540528035253a1a8c3e789ad1b56044408b8ed6805300d43038653088645cc0ea81d1100e18c40588994804b4ff4314800302963fac0258027014a1a2c01a80250caa0af401481d5138603243049538805300d40258027004a194c22180a5097626d449181cf007229340288ddb020d009605286070c3e188455f8025136a01a45a080291581009602681d51339000e011803b0c56000c8c6802480770d3401a85a90c2a536404f4025800616a43148023169a26d430a80350ca653642219173004a014402b8039168213242988922804b01b401d40038b520bd4001834d060208640a08017a012366c7818150800f01b47194003800618ac00c800718221a2c2be8219173a0b3c00b400785ea0154033400380c218ac31a86290d324dc4a10856104320b0406287870ea21dc43f293f705f6198c16882d300ba06ec03190c3048e03640ff849b004a01b403580070005009601780570049018ea1087870ee24fdc331878321ae0b040628561006a05040288057242a009600c90f91922316c01285250d450186315806300c22b7c033c2f50c2a00d42d4862900e1018e03182f50c5616a401a80670c42536410c85cd005a402202ac0350c420152033c62900cd01c6a6c86550ca603d469a809e80cf0bd42d482190b9a019c30f8615161a26bc0e68baf148e2c5c098802706c1019e01a94d90caa194c80480f51a69018e00c862b0c5200d40308b290c2a195415e80c515b5018601a862105ea01562d494d9069a027a00bc69905fa1dbc383862d1076116400b80550a920aaa000c1f30001002e08b955f0015017e6a4800a80b74e940054059a73e002a02bd29f00150156808800a80a7519c00540518e92002a027ccbb0015012e658800a80934574005404589d2002a021c6a900150106353800a807f1a94005403d89d6002a01ac6f1001500c61748000805f4e9c005402d80460d32001c0550286000a015c0110011009e005801109d600260048000804b3bec00540158016000414c8014804745ec005401f8d321a6c05a4001801645ec1a6800120da084411982370a023f0c0ba904880030004a5792a90015006e03481d5010d005600585430022045438d86e10d821aa433c86c90a821b8c247800905e2253400f83cd000a) (q (ReplayFast.packedGroup 4 0x64514400b805e001a004c0070032008c0048027005e0042004c00b009601042d481d509760024020400b801a00f42e6800a800300540ea8000802b001c000802f008200dc01c40018002012c25d801c8027001c00c8023005e0044003802f000b00dc0914001800e0004002802f016a00dc006400f803200a2006c1d50081001600c8007000200bc05a803d097a041400e800f00860122000c00700060004002800b005e041401d4005800e006400080030b9a00bc01080268003001c00c8023001a00bc00085cd029a00dc00f4001800e0014000802f0046004c01694db02c63c42009c005002608c46e180311be9004e003802f0026057479f40138046536c0b18ef2801b001410c8003215620d43b8815d05f500060038019004600046cd822900a600cc02c4005800e006400684bb0096008c002802d00a60054781876a8017008c01e801700490016011834d000e003425d804b0046366c6fe802f000a132426a80b50432011a002c019000e003425d80490096001471980231b3637f41198de9006a00c46db802f0ade15dc7188e2d0a1a004c38d92d11bb2002c0c982dc801b0064003800d008a00ac01f8041003600e201fc1d5005500de00c801b8046006a015c00d003b001c00c8045003a01040158038803b001c00c8045003a) (ReplayFast.packedGroup 3 0x4800b0046004400080030d32001401b855108b64bb49e98833106a17343dc87c70fca1bf40788ab50b6a26d410b81cb03ae01ca002c007000216a4017812300190006003802f00120014003802f0012000401c800f020900060038001005e008c005800f0666004c27780151376287434e806f1ec226a4125862129ca0a5200ac00f020a0022009c00700020ccc0178009016a040479c8a0526961b1a008c007001212ec26a84bd009600bc006c03b0169002e00980190016002402b800d009612ec50c84412429003600c800b001200340018020801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38919 : (runProg 6 (evenMask 217) (s38919,get4 s38919 0) p38919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R (R Z7598 u31 31) u99 99),(R u1 Z4 1)⟩,⟨(R u20 Z877 20),(R Z4851 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1950 u34 34),(R Z5620 u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2769,Z6812,Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4043 u76 76),(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R Z4989 u96 96),Z1102,Z1102⟩,⟨(R Z2162 u34 34),Z5775,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u121 Z2961 121),(R Z6923 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4427 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5254,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2318 u61 61),Z6224,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,(R (R Z7128 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨Z629,Z4716,Z629,Z629⟩,⟨(R u98 Z1752 98),Z5484,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u57 Z2518 57),(R (R Z6596 u31 31) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7340,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,Z7627,(R u65 Z24 65)⟩,⟨Z958,(R Z4877 u76 76),Z958,Z958⟩,⟨(R u7 Z1981 7),Z5658,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6842 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z289,Z4104,(R Z7788 u31 31),Z289⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5853,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4455 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1387,Z5287,Z1387,Z1387⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3384,Z7163,Z3384,Z3384⟩⟩,⟨⟨Z687,(R (R Z4771 u76 76) u96 96),Z687,Z687⟩,⟨Z1782,(R Z5522 u93 93),Z1782,Z1782⟩,⟨(R Z2586 u34 34),Z6715,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3661,Z7392,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),(R Z7676 u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z989 20),Z4929,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2024 u99 99),Z5685,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u120 Z2858 120),(R Z6868 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R Z5209 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,(R Z6004 u99 99),Z2245,Z2245⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7016 u99 99),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z515,Z4532,Z515,Z515⟩,⟨(R u62 Z1509 62),(R Z5432 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),(R Z6444 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z7229 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R Z4808 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u34 34),(R Z5555 u93 93),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6745,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3715,(R Z7520 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u76 76),(R Z7725 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4967 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),Z5726,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2936 57),Z6890,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4376 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5233 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2261 48),Z6104,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u126 Z3202 126),(R Z7061 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z555,Z4604,Z555,Z555⟩,⟨(R u1 Z1677 1),Z5456,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2449 u112 112),(R Z6528 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3525,(R Z7274 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4829 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z5596 u96 96),Z1903,Z1903⟩,⟨Z2723,Z6793,Z2723,Z2723⟩,⟨Z3775,Z7572,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R (R Z7603 u31 31) u116 116),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),(R Z4857 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u98 Z1955 98),(R Z5627 u96 96),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 Z2777 62),(R Z6816 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u93 93),(R Z7763 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z4994,Z1112,Z1112⟩,⟨(R u98 Z2173 98),Z5791,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6928,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5262,Z1372,Z1372⟩,⟨Z2323,Z6244,Z2323,Z2323⟩,⟨Z3341,(R (R Z7135 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z647,(R (R Z4738 u76 76) u96 96),Z647,Z647⟩,⟨(R u98 Z1756 98),Z5497,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u121 Z2542 121),(R Z6644 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R Z7356 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7634 u31 31),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4889 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R (R Z6849 u31 31) u99 99),Z2825,Z2825⟩⟩,⟨⟨Z294,Z4195,(R (R Z7794 u31 31) u116 116),Z294⟩,⟨(R u71 Z1161 71),Z5021,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,Z5890,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z6986,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4464 u96 96),Z473,Z473⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6404,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z7170 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4775 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1791,(R Z5530 u93 93),Z1791,Z1791⟩,⟨Z2613,Z6727,Z2613,Z2613⟩,⟨Z3670,Z7495,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u76 76),(R (R Z7688 u28 28) u31 31),(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4935,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u48 Z2041 48),Z5698,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2912 120),Z6874,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4315 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5214,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2249 48),Z6020,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7025 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨(R u62 Z1520 62),(R Z5437 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,(R Z6460 u31 31),Z2401,Z2401⟩,⟨Z3501,Z7244,Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4814 u76 76) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u98 Z1859 98),(R Z5562 u93 93),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3722,(R Z7533 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u76 76),(R (R Z7737 u28 28) u31 31),Z141⟩,⟨(R Z1075 u93 93),(R Z4971 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),Z5738,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4384 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),(R Z5238 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2276,(R Z6136 u31 31),Z2276,Z2276⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7096,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z564 16),Z4628,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5464,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2453 u127 127),(R (R Z6544 u28 28) u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3534,(R Z7281 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4834 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5602 u96 96),Z1919,Z1919⟩,⟨(R Z2740 u61 61),(R Z6797 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,Z7582,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7615 u99 99),(R u1 Z16 1)⟩,⟨Z917,(R Z4863 u76 76),Z917,Z917⟩,⟨(R u98 Z1961 98),(R Z5639 u96 96),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u62 Z2790 62),Z6823,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z265,Z4076,(R (R Z7777 u31 31) u99 99),Z265⟩,⟨(R Z1124 u94 94),Z5002,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),Z5803,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6959,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4439 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5268,Z1376,Z1376⟩,⟨Z2330,(R Z6260 u31 31),Z2330,Z2330⟩,⟨Z3355,(R (R Z7143 u31 31) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4742 u76 76),Z652,Z652⟩,⟨(R u98 Z1760 98),(R (R Z5510 u93 93) u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2550 121),Z6672,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,(R Z7367 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R (R Z7643 u28 28) u31 31),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z4899 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),(R Z6853 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4206,(R (R Z7828 u99 99) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5031,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u99 99),Z5964,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3069 u127 127),(R Z6995 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4482,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5308,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6416 u31 31),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3422,(R Z7213 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4782 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1825,(R Z5537 u93 93),Z1825,Z1825⟩,⟨Z2625,Z6735,Z2625,Z2625⟩,⟨Z3689,(R Z7499 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z3996 u76 76) u93 93),(R Z7699 u31 31),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1038,Z4955,Z1038,Z1038⟩,⟨(R u120 Z2068 120),Z5711,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2924 120),(R Z6879 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4339,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R (R Z5222 u93 93) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2253 48),Z6032,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u62 Z3191 62),(R Z7043 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z543 u76 76),Z4570,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5443,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6488 u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3510,(R Z7254 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R (R Z4818 u76 76) u93 93),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1879,(R Z5577 u93 93),Z1879,Z1879⟩,⟨(R u20 Z2675 20),Z6759,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3739,(R Z7555 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4028 u76 76),(R (R Z7749 u28 28) u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R Z4979 u96 96),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6899 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4399 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5243 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6180,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7103,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z609,Z4636,Z609,Z609⟩,⟨(R u98 Z1740 98),Z5471,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z6568 u28 28),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3575,(R Z7292 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z4840 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z5608 u96 96),Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z6802,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3789,(R (R Z7588 u28 28) u31 31),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7621 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z4870 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1966,(R Z5648 u96 96),Z1966,Z1966⟩,⟨(R u126 Z2806 126),Z6835,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,Z4090,(R Z7782 u31 31),Z270⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨Z2198,Z5823,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6965,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4450 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5275,Z1381,Z1381⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4747 u76 76),Z657,Z657⟩,⟨(R u98 Z1764 98),(R (R Z5515 u93 93) u96 96),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2581 u34 34),(R Z6704 u116 116),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3651,Z7385,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R (R Z7653 u31 31) u99 99),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),Z4925,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2013 71),Z5676,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2852 120),(R Z6864 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,(R Z7844 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5043,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u99 99),Z5984,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7003 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z496,Z4498,Z496,Z496⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5423 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2368 62),Z6432,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3430,Z7221,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z4803 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1835,(R Z5547 u93 93),Z1835,Z1835⟩,⟨Z2652,(R Z6741 u99 99),Z2652,Z2652⟩,⟨Z3708,(R Z7510 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u76 76),(R (R Z7716 u99 99) u116 116),Z88⟩,⟨Z1050,Z4960,Z1050,Z1050⟩,⟨Z2083,Z5717,Z2083,Z2083⟩,⟨(R u120 Z2928 120),Z6885,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4362,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5227 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2257,Z6056,Z2257,Z2257⟩,⟨(R u126 Z3195 126),Z7049,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,Z4590,Z548,Z548⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u63 Z2413 63),(R Z6508 u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,(R Z7261 u31 31),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4824 u76 76) u93 93),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1897,(R Z5590 u96 96),Z1897,Z1897⟩,⟨(R u20 Z2682 20),(R Z6770 u31 31),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3759,(R Z7562 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4034 u76 76),(R (R Z7753 u28 28) u99 99),(R (R Z193 u76 76) u84 84)⟩,⟨Z1097,(R Z4983 u96 96),Z1097,Z1097⟩,⟨(R Z2157 u34 34),Z5762,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u121 Z2957 121),Z6911,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨Z1361,Z5249,Z1361,Z1361⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3320,(R Z7116 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R u98 Z1746 98),Z5477,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6584 u31 31),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3593,Z7326,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4845 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1934,(R Z5613 u96 96),Z1934,Z1934⟩,⟨Z2761,Z6807,Z2761,Z2761⟩,⟨Z3805,(R Z7593 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7599 u31 31),(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R Z4853 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u98 Z1951 98),(R Z5621 u96 96),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2770,Z6813,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4044 u76 76),(R Z7759 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R u98 Z2164 98),Z5777,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z2962 121),(R Z6925 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5256,Z1368,Z1368⟩,⟨(R Z2319 u61 61),(R Z6228 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,(R (R Z7130 u28 28) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4734 u76 76),Z632,Z632⟩,⟨(R u98 Z1753 98),Z5486,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u121 Z2535 121),(R Z6600 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7341 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7628 u116 116),(R u65 Z25 65)⟩,⟨Z961,(R Z4878 u76 76),Z961,Z961⟩,⟨(R u7 Z1984 7),Z5659,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R Z6843 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4108,(R (R Z7789 u31 31) u116 116),Z290⟩,⟨(R u7 Z1145 7),Z5016,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z5855,Z2216,Z2216⟩,⟨(R u57 Z3034 57),Z6978,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z462,(R Z4456 u96 96),Z462,Z462⟩,⟨Z1388,Z5288,Z1388,Z1388⟩,⟨Z2347,Z6392,Z2347,Z2347⟩,⟨Z3385,(R Z7165 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4772 u76 76),Z696,Z696⟩,⟨Z1787,(R Z5523 u93 93),Z1787,Z1787⟩,⟨(R u98 Z2596 98),(R Z6722 u31 31),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3663,(R Z7393 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3975 u76 76),(R Z7680 u116 116),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z4931,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2030,Z5693,Z2030,Z2030⟩,⟨(R Z2877 u127 127),Z6869,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1199 20),Z5210,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2246,Z6008,Z2246,Z2246⟩,⟨(R (R Z3119 u116 116) u122 122),Z7022,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨(R u62 Z1510 62),(R Z5433 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R Z4809 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u34 34),(R Z5557 u93 93),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6746 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3716,(R (R Z7522 u28 28) u31 31),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u76 76),Z7727,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R Z4968 u93 93),Z1072,Z1072⟩,⟨(R u121 Z2112 121),Z5727,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2937 57),(R Z6891 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4379 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1316 90),(R Z5235 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2262,Z6108,Z2262,Z2262⟩,⟨(R u126 Z3207 126),Z7062,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4614,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1678 1),Z5458,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6532,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3527,(R Z7275 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4830 u76 76) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1905,(R Z5598 u96 96),Z1905,Z1905⟩,⟨Z2729,Z6794,Z2729,Z2729⟩,⟨Z3776,(R Z7578 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R Z7612 u99 99),(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R Z4859 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u98 Z1956 98),(R Z5628 u96 96),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 Z2780 62),Z6817,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4068 u93 93),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨Z2175,Z5792,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6929,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5263,Z1373,Z1373⟩,⟨Z2325,Z6248,Z2325,Z2325⟩,⟨Z3351,(R Z7139 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R Z649 u93 93),(R Z4739 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u98 Z1757 98),Z5501,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u121 Z2544 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R (R Z7360 u28 28) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7637,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4890 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z5666,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),(R Z6850 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,(R Z4199 u93 93),(R Z7823 u99 99),Z295⟩,⟨(R u71 Z1163 71),Z5025,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,(R Z5918 u31 31),Z2225,Z2225⟩,⟨(R u121 Z3058 121),Z6988,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4474,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨(R u62 Z2356 62),Z6408,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,(R Z7172 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z703 u94 94),(R Z4776 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1818,(R Z5532 u93 93),Z1818,Z1818⟩,⟨Z2619,(R Z6729 u116 116),Z2619,Z2619⟩,⟨Z3672,Z7496,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z3990 u76 76),(R Z7691 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1023,(R Z4952 u93 93),Z1023,Z1023⟩,⟨(R Z2053 u56 56),Z5700,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2913 120),Z6875,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4318 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5216,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2250,(R Z6024 u116 116),Z2250,Z2250⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7026,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z538,Z4559,Z538,Z538⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5438 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u48 Z2402 48),Z6472,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,(R Z7246 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u16 Z768 16) 48),(R (R Z4815 u76 76) u93 93),(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨Z1862,(R Z5564 u93 93),Z1862,Z1862⟩,⟨Z2669,(R Z6755 u31 31),Z2669,Z2669⟩,⟨Z3733,(R (R Z7537 u31 31) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4018 u76 76),(R (R Z7738 u28 28) u31 31),(R u20 Z160 20)⟩,⟨Z1076,(R Z4973 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5739,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6896,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4387 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5239 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2282,Z6152,Z2282,Z2282⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7097 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2455 48),(R Z6552 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3550,(R Z7285 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4836 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R Z5603 u96 96),Z1920,Z1920⟩,⟨(R Z2741 u61 61),(R Z6799 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3783,Z7584,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R (R Z7616 u99 99) u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z919 20),(R Z4864 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u98 Z1962 98),(R Z5641 u96 96),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 Z2792 62),(R Z6829 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z267,Z4079,(R (R Z7778 u31 31) u99 99),Z267⟩,⟨(R Z1126 u94 94),Z5004,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4446 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5269,Z1377,Z1377⟩,⟨Z2332,(R Z6268 u99 99),Z2332,Z2332⟩,⟨Z3359,(R Z7153 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z653 16),(R Z4743 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u98 Z1761 98),(R (R Z5511 u93 93) u96 96),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2551 121),Z6680,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R (R Z7368 u31 31) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z7646 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z974 20),Z4922,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1997 7),Z5672,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2842 63),(R (R Z6854 u31 31) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4208,(R (R Z7830 u99 99) u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5032,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,Z5968,Z2238,Z2238⟩,⟨Z3071,(R Z6997 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),Z4484,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1455,(R (R Z5418 u93 93) u96 96),Z1455,Z1455⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6424 u99 99),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4799 u76 76) u93 93),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1826,(R Z5540 u93 93),Z1826,Z1826⟩,⟨Z2632,Z6737,Z2632,Z2632⟩,⟨Z3691,Z7500,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3998 u76 76) u96 96),(R Z7701 u31 31),(R u65 Z69 65)⟩,⟨Z1041,Z4956,Z1041,Z1041⟩,⟨(R u120 Z2072 120),Z5712,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6881 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4348,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),(R Z5223 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2254 48),Z6036,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u62 Z3192 62),(R Z7044 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z544 u76 76),Z4576,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5444,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6492,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3512,(R (R Z7255 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4820 u76 76) u93 93),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1893,(R Z5587 u96 96),Z1893,Z1893⟩,⟨(R u20 Z2676 20),Z6760,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3741,Z7557,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4030 u76 76),(R (R Z7750 u28 28) u99 99),(R Z189 u76 76)⟩,⟨Z1084,(R Z4980 u96 96),Z1084,Z1084⟩,⟨(R u121 Z2128 121),Z5753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),Z6900,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4404 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5245 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2292 u76 76),Z6184,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3317,(R Z7105 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u98 Z1741 98),Z5473,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R (R Z6576 u31 31) u99 99),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3579,Z7314,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z4841 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z5609 u96 96),Z1924,Z1924⟩,⟨Z2755,Z6803,Z2755,Z2755⟩,⟨Z3792,(R (R Z7590 u28 28) u99 99),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7622,(R u65 Z21 65)⟩,⟨Z928,(R Z4871 u76 76),Z928,Z928⟩,⟨(R u98 Z1968 98),Z5653,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u126 Z2807 126),(R Z6837 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z271,Z4092,(R Z7784 u31 31),Z271⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5824,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z436,(R Z4451 u96 96),Z436,Z436⟩,⟨Z1384,Z5277,Z1384,Z1384⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3378,Z7160,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z663 16),(R Z4749 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1768,(R (R Z5516 u93 93) u96 96),Z1768,Z1768⟩,⟨Z2582,Z6708,Z2582,Z2582⟩,⟨Z3653,(R Z7386 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7654 u31 31),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),Z4926,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2018 71),Z5678,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2854 120),(R Z6865 u99 99),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R Z7848 u116 116),(R u71 Z320 71)⟩,⟨Z1177,Z5045,Z1177,Z1177⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7006 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z499,Z4506,Z499,Z499⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5425 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2380 126),Z6436,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7223,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4804 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R Z5549 u93 93),Z1836,Z1836⟩,⟨Z2657,Z6742,Z2657,Z2657⟩,⟨Z3710,(R Z7513 u31 31),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u76 76),Z7719,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z4961,Z1053,Z1053⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6887,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5229 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,(R Z6068 u31 31),Z2258,Z2258⟩,⟨(R u126 Z3197 126),(R Z7051 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,Z4591,Z550,Z550⟩,⟨(R u1 Z1672 1),Z5450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,Z6512,Z2438,Z2438⟩,⟨Z3521,(R Z7262 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R Z4826 u76 76) u96 96),Z811,Z811⟩,⟨Z1899,(R Z5592 u96 96),Z1899,Z1899⟩,⟨(R u20 Z2686 20),(R Z6772 u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3760,(R Z7564 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R Z4035 u76 76),(R Z7754 u28 28),Z194⟩,⟨Z1098,(R Z4985 u96 96),Z1098,Z1098⟩,⟨Z2159,Z5764,Z2159,Z2159⟩,⟨(R u121 Z2958 121),(R Z6915 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4422 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5250,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2308,(R Z6200 u31 31),Z2308,Z2308⟩,⟨Z3321,Z7122,Z3321,Z3321⟩⟩,⟨⟨Z623,Z4696,Z623,Z623⟩,⟨(R u98 Z1749 98),Z5479,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2507,(R Z6585 u31 31),Z2507,Z2507⟩,⟨Z3594,(R Z7333 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z4847 u76 76),Z859,Z859⟩,⟨Z1940,(R Z5615 u96 96),Z1940,Z1940⟩,⟨Z2764,(R Z6808 u28 28),Z2764,Z2764⟩,⟨Z3806,(R Z7594 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7601 u31 31),(R u1 Z6 1)⟩,⟨Z897,(R Z4854 u76 76),Z897,Z897⟩,⟨Z1952,(R Z5623 u96 96),Z1952,Z1952⟩,⟨Z2771,Z6814,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4056,(R Z7760 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨Z2166,Z5784,Z2166,Z2166⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4431 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R Z2320 u61 61),Z6232,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,(R Z7131 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z638,(R Z4736 u76 76),Z638,Z638⟩,⟨(R u98 Z1754 98),Z5494,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z2538 121),(R Z6632 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7630 u116 116),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4879 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),Z5661,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R Z6844 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4114,(R Z7791 u31 31),Z291⟩,⟨(R u7 Z1148 7),Z5017,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z5858,Z2219,Z2219⟩,⟨(R u121 Z3046 121),Z6979,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4462 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨Z2348,(R Z6396 u116 116),Z2348,Z2348⟩,⟨Z3386,Z7167,Z3386,Z3386⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4773 u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1788,(R Z5524 u93 93),Z1788,Z1788⟩,⟨(R u98 Z2605 98),(R Z6724 u99 99),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3665,Z7490,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u76 76),Z7682,(R u65 Z62 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4932,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u48 Z2032 48),Z5694,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 Z2907 120),Z6870,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4240,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z5211,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2247 48),Z6012,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3120 u122 122),Z7023,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z519,Z4540,Z519,Z519⟩,⟨(R u62 Z1515 62),(R Z5434 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2394 126),Z6452,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7236 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R Z4811 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1855 98),(R Z5560 u93 93),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6751,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3718,(R Z7525 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),(R Z7728 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4969 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2115 121),Z5728,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),(R Z6892 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4380 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u90 Z1317 90),(R Z5236 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2270,Z6120,Z2270,Z2270⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7063,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4616,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5459,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z6533 u28 28) u31 31),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3528,(R (R Z7276 u99 99) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4832 u76 76) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1911,(R Z5599 u96 96),Z1911,Z1911⟩,⟨Z2731,Z6795,Z2731,Z2731⟩,⟨Z3778,(R Z7579 u31 31),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7613 u99 99),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R Z4860 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u98 Z1957 98),(R Z5630 u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 Z2781 62),Z6818,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z247,(R Z4071 u96 96),(R (R Z7768 u28 28) u116 116),Z247⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨(R u98 Z2177 98),Z5794,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4436 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,Z5264,Z1374,Z1374⟩,⟨Z2326,Z6252,Z2326,Z2326⟩,⟨Z3352,(R Z7141 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R Z650 u93 93),(R Z4740 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u98 Z1758 98),Z5504,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u121 Z2547 121),(R Z6652 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R (R Z7363 u31 31) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7639,(R u65 Z30 65)⟩,⟨Z969,(R Z4892 u76 76),Z969,Z969⟩,⟨(R u7 Z1993 7),Z5667,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,(R Z6851 u31 31),Z2837,Z2837⟩⟩,⟨⟨Z296,(R Z4203 u96 96),(R (R Z7825 u99 99) u116 116),Z296⟩,⟨(R u71 Z1165 71),Z5027,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2234,Z5956,Z2234,Z2234⟩,⟨(R u121 Z3059 121),(R Z6990 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4478,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R Z6409 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4778 u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1823,(R Z5534 u93 93),Z1823,Z1823⟩,⟨Z2620,Z6731,Z2620,Z2620⟩,⟨Z3675,Z7497,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3994 u76 76) u93 93),(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨Z1025,(R Z4953 u96 96),Z1025,Z1025⟩,⟨(R u120 Z2059 120),Z5703,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2914 120),(R Z6876 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨Z2251,Z6028,Z2251,Z2251⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7029 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4560,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5439 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u48 Z2403 48),Z6476,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,(R (R Z7248 u28 28) u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4816 u76 76) u93 93),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5572 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u20 Z2670 20),(R Z6757 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,(R (R Z7550 u99 99) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4020 u76 76),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u20 Z161 20)⟩,⟨Z1077,(R Z4975 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5241 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2289 u112 112),Z6168,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7100 u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,Z4632,Z605,Z605⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 (R u16 Z2458 16) 48),(R Z6560 u28 28),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3572,(R Z7288 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z4838 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R Z5604 u96 96),Z1921,Z1921⟩,⟨(R Z2743 u61 61),Z6800,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3784,(R Z7586 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7618,(R u1 Z18 1)⟩,⟨(R u20 Z922 20),(R Z4866 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u98 Z1963 98),(R Z5643 u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6830 u31 31),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z268,Z4080,(R (R Z7779 u31 31) u99 99),Z268⟩,⟨(R Z1127 u94 94),Z5006,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,Z5807,Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R Z6962 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4447 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨Z2334,Z6272,Z2334,Z2334⟩,⟨Z3372,(R Z7154 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z654 16),(R Z4745 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u98 Z1762 98),(R (R Z5512 u93 93) u96 96),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2556,(R Z6684 u116 116),Z2556,Z2556⟩,⟨Z3647,(R Z7369 u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z7648 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z4923 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z5674,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2843 63),(R Z6855 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4211,(R Z7835 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2239 u99 99),Z5976,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3092 u64 64),(R (R Z6999 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4494,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1464,(R Z5419 u93 93),Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6425,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7218 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4800 u76 76) u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1827,(R Z5543 u93 93),Z1827,Z1827⟩,⟨Z2635,(R Z6738 u28 28),Z2635,Z2635⟩,⟨Z3696,Z7506,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3999 u76 76) u96 96),(R (R Z7703 u31 31) u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1044,Z4957,Z1044,Z1044⟩,⟨(R u120 Z2075 120),Z5713,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6883 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u57 Z1253 57),(R Z5224 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2255 48),Z6040,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u62 Z3193 62),(R Z7046 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨(R (R Z1605 u93 93) u127 127),Z5445,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6496 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3515,(R (R Z7258 u31 31) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R Z4821 u76 76) u93 93),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1894,(R Z5588 u96 96),Z1894,Z1894⟩,⟨Z2680,Z6761,Z2680,Z2680⟩,⟨Z3756,(R Z7559 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4031 u76 76),(R (R Z7751 u28 28) u99 99),(R Z190 u84 84)⟩,⟨Z1086,(R Z4981 u96 96),Z1086,Z1086⟩,⟨Z2131,Z5755,Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z6901,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4407 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u112 112),Z6188,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3318,(R Z7109 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨(R u98 Z1743 98),Z5475,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u48 (R u16 Z2469 16) 48),(R Z6577 u31 31),(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z4843 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5611 u96 96),Z1928,Z1928⟩,⟨Z2757,(R Z6804 u116 116),Z2757,Z2757⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7623,(R u65 Z22 65)⟩,⟨Z943,(R Z4872 u76 76),Z943,Z943⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6839 u28 28) u31 31),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z287,Z4100,(R (R Z7785 u31 31) u116 116),Z287⟩,⟨(R u7 Z1135 7),Z5012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z5826,Z2209,Z2209⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6973 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,(R Z4452 u96 96),Z440,Z440⟩,⟨Z1385,Z5283,Z1385,Z1385⟩,⟨Z2344,Z6360,Z2344,Z2344⟩,⟨Z3380,(R Z7161 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z677,(R Z4769 u76 76),Z677,Z677⟩,⟨Z1770,(R (R Z5517 u93 93) u96 96),Z1770,Z1770⟩,⟨(R Z2584 u34 34),Z6713,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3656,Z7387,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u76 76),(R Z7657 u31 31),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),Z4927,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2019 71),Z5682,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2855 120),(R Z6866 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4223,(R Z7849 u116 116),(R u71 Z321 71)⟩,⟨Z1182,Z5047,Z1182,Z1182⟩,⟨(R u48 Z2243 48),(R Z5992 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,(R (R Z7007 u31 31) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z503,Z4516,Z503,Z503⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5429 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2382 126),Z6440,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R Z4805 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,(R Z5551 u93 93),Z1837,Z1837⟩,⟨(R (R Z2660 u99 99) u116 116),Z6743,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u76 76),Z7720,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z4964,Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z5721,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6888,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4371 u93 93) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5230 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u48 Z2259 48),Z6080,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 Z3198 126),Z7056,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4592,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1674 1),Z5452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2440,Z6516,Z2440,Z2440⟩,⟨Z3522,(R (R Z7263 u31 31) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4827 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,(R Z5593 u96 96),Z1900,Z1900⟩,⟨Z2719,Z6773,Z2719,Z2719⟩,⟨Z3762,(R Z7566 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4036 u76 76),(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R Z4986 u96 96),Z1100,Z1100⟩,⟨(R Z2160 u34 34),Z5766,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u121 Z2959 121),Z6920,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4425 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5252,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3322,Z7124,Z3322,Z3322⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨(R u98 Z1750 98),Z5482,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u57 Z2509 57),(R Z6588 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7334 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z4849 u76 76),Z864,Z864⟩,⟨(R Z1945 u34 34),(R Z5617 u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2766,(R Z6809 u31 31),Z2766,Z2766⟩,⟨Z3823,(R (R Z7595 u28 28) u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7602 u31 31),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R Z4855 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,(R Z5626 u96 96),Z1954,Z1954⟩,⟨Z2772,Z6815,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R (R Z7761 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨(R u98 Z2171 98),Z5790,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6927,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4432 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1370,Z5260,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6240,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z7133 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4737 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u98 Z1755 98),Z5495,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u121 Z2541 121),(R Z6636 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R (R Z7353 u28 28) u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7632 u116 116),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4881 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),Z5663,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4116,(R (R Z7792 u31 31) u116 116),Z293⟩,⟨(R u71 Z1158 71),Z5019,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,Z5886,Z2221,Z2221⟩,⟨(R u121 Z3047 121),(R Z6980 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4463 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6400,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3388,(R Z7168 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4774 u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1790,(R Z5527 u93 93),Z1790,Z1790⟩,⟨(R (R Z2608 u116 116) u122 122),Z6725,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3668,(R Z7491 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u76 76),(R Z7683 u116 116),(R u65 Z63 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z4933,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u48 Z2035 48),Z5696,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u120 Z2908 120),(R Z6872 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),Z5212,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2248 48),Z6016,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7024,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z531,Z4548,Z531,Z531⟩,⟨(R u62 Z1516 62),(R Z5435 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2396 u112 112),(R Z6456 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3471,Z7242,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1857 98),(R Z5561 u93 93),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2665 u99 99),Z6753,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,(R (R Z7529 u28 28) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4970 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z5730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),(R Z6894 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4383 u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u90 Z1322 90),(R Z5237 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2271,(R Z6132 u28 28),Z2271,Z2271⟩,⟨(R u63 Z3228 63),Z7064,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z561,Z4627,Z561,Z561⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5462,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z6536 u28 28) u31 31),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3531,Z7278,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4833 u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1914,(R Z5600 u96 96),Z1914,Z1914⟩,⟨Z2735,(R Z6796 u28 28),Z2735,Z2735⟩,⟨Z3780,(R Z7581 u99 99),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7614 u99 99),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4862 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1960,(R Z5638 u96 96),Z1960,Z1960⟩,⟨(R u62 Z2789 62),(R Z6820 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z262,(R Z4072 u96 96),(R (R Z7776 u31 31) u99 99),Z262⟩,⟨(R Z1123 u94 94),Z4998,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u98 Z2180 98),Z5802,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3018,(R Z6957 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4438 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2328,(R Z6256 u28 28),Z2328,Z2328⟩,⟨Z3353,(R Z7142 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u93 93),(R Z4741 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u98 Z1759 98),(R (R Z5509 u93 93) u96 96),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7364 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7641 u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z4896 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1995 7),Z5668,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,(R Z6852 u31 31),Z2838,Z2838⟩⟩,⟨⟨Z298,(R Z4204 u96 96),(R Z7827 u99 99),Z298⟩,⟨(R u71 Z1167 71),Z5030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2236 u99 99),Z5960,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3060 121),(R (R Z6992 u28 28) u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,Z4480,Z484,Z484⟩,⟨(R u90 Z1424 90),Z5305,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6412 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3415,(R Z7186 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z705,(R Z4780 u76 76),Z705,Z705⟩,⟨Z1824,(R Z5536 u93 93),Z1824,Z1824⟩,⟨Z2623,Z6732,Z2623,Z2623⟩,⟨Z3677,Z7498,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3995 u76 76) u93 93),(R (R Z7695 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1032,Z4954,Z1032,Z1032⟩,⟨(R u120 Z2062 120),Z5709,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2920 120),Z6878,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4324,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z6029,Z2252,Z2252⟩,⟨(R u62 Z3188 62),(R Z7032 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4567,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5441 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6484,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3508,(R Z7253 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R (R Z4817 u76 76) u93 93),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨Z2674,Z6758,Z2674,Z2674⟩,⟨Z3737,Z7553,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,(R Z4026 u76 76),(R (R Z7748 u28 28) u99 99),Z163⟩,⟨Z1079,(R Z4977 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2125 121),Z5743,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4392 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5242 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6172,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7101,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z4635,Z606,Z606⟩,⟨(R u98 Z1739 98),Z5468,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R (R Z6564 u28 28) u116 116),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3574,(R Z7290 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z4839 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,(R Z5606 u96 96),Z1922,Z1922⟩,⟨(R Z2744 u61 61),Z6801,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,Z7587,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7619,(R u65 Z19 65)⟩,⟨(R u20 Z924 20),(R Z4868 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1965,(R Z5645 u96 96),Z1965,Z1965⟩,⟨(R u126 Z2803 126),Z6833,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,Z4084,(R (R (R Z7780 u31 31) u99 99) u116 116),Z269⟩,⟨(R Z1128 u94 94),Z5007,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z5812,Z2196,Z2196⟩,⟨(R u57 Z3022 57),(R Z6964 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4448 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5273,Z1379,Z1379⟩,⟨Z2336,(R Z6288 u116 116),Z2336,Z2336⟩,⟨Z3373,(R (R Z7156 u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z656 16),(R Z4746 u76 76),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u98 Z1763 98),(R (R Z5513 u93 93) u96 96),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2560,(R Z6696 u116 116),Z2560,Z2560⟩,⟨Z3649,Z7383,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R (R Z7650 u28 28) u116 116),Z35⟩,⟨(R u20 Z977 20),(R Z4924 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2012 71),Z5675,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2848 u56 56),(R Z6863 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4215,(R Z7838 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2240 u99 99),Z5980,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7002 u31 31) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5421 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2367 62),Z6428,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z7220 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4801 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5545 u93 93),Z1828,Z1828⟩,⟨Z2637,(R Z6739 u31 31),Z2637,Z2637⟩,⟨Z3707,Z7508,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4001 u76 76),(R Z7714 u99 99),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1046,Z4958,Z1046,Z1046⟩,⟨(R Z2078 u112 112),Z5715,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6884,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4352,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R Z5225 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,Z6052,Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7047,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z547 16),Z4584,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5446,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2412,(R Z6500 u31 31),Z2412,Z2412⟩,⟨Z3517,(R Z7259 u31 31),Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R Z4822 u76 76) u93 93),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1895,(R Z5589 u96 96),Z1895,Z1895⟩,⟨(R u20 Z2681 20),(R Z6762 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3758,Z7561,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4032 u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,(R Z4982 u96 96),Z1088,Z1088⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6908 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4408 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u112 112),Z6192,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨Z620,Z4676,Z620,Z620⟩,⟨(R u98 Z1744 98),Z5476,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z6580 u31 31),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3591,(R Z7323 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4844 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1933,(R Z5612 u96 96),Z1933,Z1933⟩,⟨Z2758,Z6805,Z2758,Z2758⟩,⟨Z3803,(R Z7592 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7625 u116 116),(R u65 Z23 65)⟩,⟨Z954,(R Z4874 u76 76),Z954,Z954⟩,⟨Z1977,Z5657,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z288,Z4102,(R Z7787 u31 31),Z288⟩,⟨(R u7 Z1139 7),Z5013,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5828,Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R Z6975 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,(R Z4454 u96 96),Z453,Z453⟩,⟨Z1386,Z5286,Z1386,Z1386⟩,⟨Z2345,(R Z6368 u31 31),Z2345,Z2345⟩,⟨Z3382,Z7162,Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R Z4770 u76 76) u93 93),Z683,Z683⟩,⟨Z1773,(R (R Z5519 u93 93) u96 96),Z1773,Z1773⟩,⟨(R Z2585 u34 34),Z6714,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3658,(R Z7390 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3966,(R (R Z7658 u31 31) u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),Z4928,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2023 71),Z5683,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2857 120),(R (R Z6867 u99 99) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R Z7851 u116 116),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R Z5208 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2244,(R Z5996 u31 31),Z2244,Z2244⟩,⟨Z3116,(R Z7008 u31 31),Z3116,Z3116⟩⟩,⟨⟨Z514,Z4523,Z514,Z514⟩,⟨(R u62 Z1504 62),(R Z5431 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),(R Z6441 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z7225 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R Z4807 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,(R Z5553 u93 93),Z1838,Z1838⟩,⟨(R Z2661 u116 116),Z6744,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,Z7518,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u76 76),(R Z7721 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,(R (R Z4966 u93 93) u96 96),Z1062,Z1062⟩,⟨(R u57 Z2095 57),Z5723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2933 57),Z6889,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4372 u93 93) u96 96),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1276 121),(R Z5231 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2260 48),Z6100,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u126 Z3201 126),(R Z7059 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z553 16),Z4602,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1675 1),Z5454,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6524,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3524,(R Z7273 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4828 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z5594 u96 96),Z1902,Z1902⟩,⟨Z2722,(R Z6777 u116 116),Z2722,Z2722⟩,⟨Z3763,(R Z7568 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4042 u76 76),(R Z7756 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,(R Z4987 u96 96),Z1101,Z1101⟩,⟨(R Z2161 u34 34),Z5774,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u121 Z2960 121),(R Z6922 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4426 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5253,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2316 u61 61),Z6216,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,(R Z7126 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z626,Z4704,Z626,Z626⟩,⟨(R u98 Z1751 98),Z5483,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u57 Z2512 57),(R Z6592 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7338,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z876 20),(R Z4850 u76 76),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1949 u34 34),(R Z5619 u96 96),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2767,(R Z6811 u99 99),Z2767,Z2767⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38919 ok38919)
