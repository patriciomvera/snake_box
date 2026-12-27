import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116556688949259) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 900819989488533558) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 137999044263944) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 6272559594774731063308) (lf 16712130745) (lf 16712130745))) (node (node (lf 647185) (lf 10469720092) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 126450683035706) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 1130494776270176282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 7674584206371291693076) (lf 3178785) (lf 3178785))) (node (node (lf 5972959253) (lf 954868679756480552) (lf 5972959253) (lf 5972959253)) (node (lf 175926223028272) (lf 8486457146985404858440) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 138001058758704) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 936849888569327652) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 864785692495446060) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 116556688965716) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324303) (lf 101165002031112) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441021) (lf 972891881070067792) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597603) (lf 136347495776267) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 1008906378532306998) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 134703462531080) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 7231817308207136849932) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 1026906483659030556) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 136347898544186) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 16443179040) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 7969930269934786052116) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769747) (lf 737320) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 1008916276150272072) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 134704671424600) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 855785095410728998) (lf 3490135) (lf 3490135))) (node (node (lf 3020234789) (lf 11543429164) (lf 3020234789) (lf 3020234789)) (node (lf 58829979607107) (lf 125351037190230) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007735) (lf 90162369658888) (lf 1007735) (lf 1007735)) (node (lf 94560953106439) (lf 8191327255104513048646) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 105561572507706) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 1130496974353940492) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 1116978477951549468) (lf 3422773267) (lf 3422773267)) (node (lf 12886417590) (lf 954868679890862144) (lf 12886417590) (lf 12886417590)) (node (lf 123160269275294) (lf 1130512369127571492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 7969849208440028119066) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 136347495612456) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 737366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 1130534361507938372) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 7305703380186586021930) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 94566456410156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 1026943867054456922) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 882796790993436680) (lf 2023603) (lf 2023603)) (lf 94563771711499))) (node (node (node (lf 1155211) (lf 1035913683047759900) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 868410) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120901705) (lf 1130493676355878932) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 7305604288900155785236) (lf 3326221) (lf 3326221))) (node (node (lf 5704491029) (lf 100061598367784) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 1026926275271098432) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179345) (lf 1103496269055787046) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408193) (lf 999906875724562464) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 136347898544168) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 136354475212896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 1130525566756962392) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 8781541988576371720240) (lf 3359091) (lf 3359091))) (node (node (lf 25841543503907) (lf 94566456573996) (lf 25841543503907) (lf 25841543503907)) (node (lf 12396644407632502259728) (lf 1035951068054077536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 891817184522125320) (lf 8523800679) (lf 8523800679)) (lf 7114014727)))) (node (node (node (node (lf 548883) (lf 8456421387) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731860) (lf 137999715434504) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590002182) (lf 10469851164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1026943867054456890) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1130507970409906202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 153937533632520) (lf 1026926274868150312) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691421873) (lf 109957203279944) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603340847750594628) (lf 1130514568956166192) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3211601) (lf 7969849213937586257956) (lf 3211601) (lf 3211601))) (node (node (lf 3422904355) (lf 864785693569187884) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614661) (lf 116555346821204) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 972858889278226440) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 7969885257028256448574) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 85765799608348) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 8486511180285328752694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 138002668584968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7969687071156861091852) (lf 1810621) (lf 1810621))) (node (node (lf 2214731785) (lf 1008892084881145884) (lf 2214731785) (lf 2214731785)) (node (lf 12819308727) (lf 8265042170506912530496) (lf 12819308727) (lf 12819308727)) (node (lf 53332690034775) (lf 138001997414432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 101165404782618) (lf 3375405) (lf 3375405))) (node (node (lf 85772310036618) (lf 868392) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161584323) (lf 9150620998433449492552) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1130511271360757822) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 936849888703545382) (lf 3490139) (lf 3490139))) (node (node (lf 6778298373) (lf 126455380754476) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385788735498) (lf 8456454230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 108856349032456) (lf 1007715) (lf 1007715)) (node (lf 327691) (lf 8781623067663315697738) (lf 327691) (lf 327691)))) (node (node (node (lf 581639) (lf 8486276978811053899804) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 109957203165242) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 1103489670241091596) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 11543085096) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1008911876090413120) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690051161) (lf 1103500666968145956) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424567) (lf 792724797103849504) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 7114276904) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 868438) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1103500669249847366) (lf 1892581) (lf 1892581)) (node (lf 3359079) (lf 972878685991010346) (lf 3359079) (lf 3359079))) (node (node (lf 100067236438178) (lf 94566456442924) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448523) (lf 123153758814298) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 972870983906312200) (lf 1859795) (lf 1859795)) (lf 1008900880973791243))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 116554273030202) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 134702523645972) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 738671705165398036) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 100064014286888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 1116998269160849472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958095056) (lf 1130525563401519142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 999917870841004064) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 14966579355) (lf 14966579355)) (node (lf 126457260597442) (lf 136354743648356) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609034) (lf 666609712007053320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 972881985465417790) (lf 3375481) (lf 3375481))) (node (node (lf 90067113590792198824411146) (lf 100061329965110) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206729) (lf 1035953267077333092) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 972885277557686280) (lf 7986798647) (lf 7986798647)) (lf 105558888153099)))) (node (node (node (node (lf 1204357) (lf 9329000538) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 954863182332723254) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 134701985955848) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007725) (lf 7969660049559096819724) (lf 1007725) (lf 1007725))) (node (node (lf 1302667) (lf 954848888949997596) (lf 1302667) (lf 1302667)) (node (lf 169328146415636) (lf 123153758814266) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584825607806998102042) (lf 1130517866014703642) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 855785094202769428) (lf 3227943) (lf 3227943))) (node (node (lf 50029725442067) (lf 13422362664) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624304824) (lf 1117002666804428872) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603340847750348836) (lf 1130525564072607792) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3375445) (lf 7969903257133114802212) (lf 3375445) (lf 3375445))) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 9150593983432754987092) (lf 14027399367) (lf 14027399367)) (node (lf 1958097) (lf 765696601867108360) (lf 1958097) (lf 1958097)) (node (lf 3473791) (lf 8781623061066245931070) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 954848888546983964) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 900825483422728250) (lf 1433647) (lf 1433647)) (node (lf 65427317907527) (lf 138003608223752) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902529086) (lf 747674506507845644) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436088337) (lf 1116978477548650524) (lf 5436088337) (lf 5436088337)) (node (lf 12819292339) (lf 12885606464) (lf 12819292339) (lf 12819292339)) (node (lf 69825364451415) (lf 138003608223776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 936833390257373210) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 116554273030184) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 14227783764) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 1103500668712976446) (lf 16040911075) (lf 16040911075)) (node (lf 3375457) (lf 7969849215037097885734) (lf 3375457) (lf 3375457))) (node (node (lf 94569074278532) (lf 954857684774584364) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 123153758814294) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 792723697592205320) (lf 811059) (lf 811059)) (lf 125351036780555))) (node (node (node (lf 40134926016521) (lf 7379517370382741323804) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 1117002666804314170) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103496267310956556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7969885229540465754124) (lf 3178761) (lf 3178761))) (node (node (lf 1728659) (lf 1035922479140667432) (lf 1728659) (lf 1728659)) (node (lf 11585104751532957843482) (lf 1008911876090445888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018337) (lf 1130500274633703462) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 104465953177632) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651873428) (lf 123153758814248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 15301640282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999689) (lf 1130525565817438282) (lf 16711999689) (lf 16711999689)) (node (lf 3359083) (lf 8781623050071129653290) (lf 3359083) (lf 3359083))) (node (node (lf 26940786663461) (lf 1008900882987483180) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 126452293746778) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 104465953177608) (lf 2040053) (lf 2040053)) (lf 109955995090955))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 1117009263874179130) (lf 12953460909) (lf 12953460909)) (node (lf 136354006204616) (lf 1130512368053829652) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490073) (lf 882786895388737556) (lf 3490073) (lf 3490073))) (node (node (lf 116558702747780) (lf 6040272936) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691372719) (lf 123158724870216) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 828755800930730020) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 11543199788) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 15436071014) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 747674506507681800) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 972885284000301124) (lf 3473785) (lf 3473785))) (node (node (lf 783720904639398026) (lf 7379562420672666271798) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1117019159881777254) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 972891874627551240) (lf 16577781943) (lf 16577781943)) (lf 105561572507659)))) (node (node (node (node (lf 1335435) (lf 123153758814219) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1008906378532274230) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 134702925594632) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 6125012663782550487052) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 9150539909450900865052) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 1117019159478976570) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869853) (lf 137999715434528) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 972878684514615316) (lf 3408169) (lf 3408169))) (node (node (lf 85231410240267290920763402) (lf 1117002666804314152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 109958277054536) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 138001998348358) (lf 15906676901) (lf 15906676901)) (node (lf 3490133) (lf 828755801064947750) (lf 3490133) (lf 3490133))) (node (node (lf 12013887651) (lf 8486403088396713525292) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 1035944470984310868) (lf 14564270277) (lf 14564270277)) (node (lf 1941681) (lf 909811792090447880) (lf 1941681) (lf 1941681)) (node (lf 10469212171) (lf 8191327254005001420868) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 10000375941) (lf 1026906483658653724) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 1026926274868150330) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1130488178260787212) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 891789696731185164) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 1008892086894460956) (lf 14027202705) (lf 14027202705)) (node (lf 16577454263) (lf 126456722931776) (lf 16577454263) (lf 16577454263)) (node (lf 105785658228184424664121374) (lf 1130500274499485732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 882806692369694746) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875818004) (lf 6040502312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1103496271069052996) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 7969885243834116915238) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642884) (lf 1008900880974135340) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 1117019159478976598) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 936838887815544840) (lf 2007267) (lf 2007267)) (lf 94561892663307))) (node (node (node (lf 106507) (lf 8264961085922410414108) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 737338) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 693635714730115092) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 6493947549655459119124) (lf 3178765) (lf 3178765))) (node (node (lf 1946329107) (lf 100059450884136) (lf 1946329107) (lf 1946329107)) (node (lf 12684992669) (lf 105561572720704) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517664) (lf 1130507971215212582) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244351) (lf 118759604551712) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 125352782102568) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 1032282) (lf 56629748359235) (lf 56629748359235)) (node (lf 136354878750920) (lf 1130525566220091472) (lf 136354878750920) (lf 136354878750920)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 1333091880732508196) (lf 1026915281496997932) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 114361557975048) (lf 8523817079) (lf 8523817079)) (lf 6040272907))) (node (node (node (lf 774698310208405636) (lf 9150485866255372320796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 136347495612474) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 1130525562193559572) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389))) (node (node (lf 1491090) (lf 136347495383080) (lf 1491090) (lf 1491090)) (node (lf 105565935485086) (lf 136352864600136) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 1130517867088445482) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7969786163542802956324) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 1116987273641410604) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453641) (lf 116554273046612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 81366008102920) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 972886383511928902) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 900819987072614454) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 137998104625160) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 5682263784414951669772) (lf 25233924214) (lf 25233924214)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 123151745466379) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 16441933832) (lf 51132995624981) (lf 51132995624981)) (node (lf 16711884985) (lf 6493920523659648335884) (lf 16711884985) (lf 16711884985))) (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (node (lf 3959840803) (lf 7114276922) (lf 3959840803) (lf 3959840803)) (node (lf 52232909905947) (lf 1130496975293464602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 7969732111551181389844) (lf 3211553) (lf 3211553))) (node (node (lf 5972860937) (lf 105558888153128) (lf 5972860937) (lf 5972860937)) (node (lf 175926223028256) (lf 954873079279550536) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 972878685588357156) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1008922871206723668) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 891794094777597960) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473789) (lf 999913478834339920) (lf 3473789) (lf 3473789)))) (node (node (node (lf 873787397950750852) (lf 136347898544139) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130303739076749) (lf 1026920777310224438) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 138001997414408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 7305604284502109274124) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 85769021210652) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 109964048269376) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 16845832224) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 8191327227616722354196) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 15033172008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 8486529204579442917448) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 138003608961118) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067))) (node (node (lf 55528357437477) (lf 11543461932) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 126450683035734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 91262015504392) (lf 974947) (lf 974947)) (node (lf 94560953106443) (lf 8781623065464292442182) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 13422362682) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 1130500272888872972) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 828753600296828940) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 819749693805658152) (lf 5570256915) (lf 5570256915)) (node (lf 16644513974) (lf 8265096213702441074752) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 1130514568150859812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 7969885237237047148570) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186389) (lf 123151745499176) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 15033172054) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1130514570432561222) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 7969786166841337839658) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952419553286) (lf 1008900880974168108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 1035951066443415642) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 891803990382395400) (lf 2056419) (lf 2056419)) (lf 94564040146951))) (node (node (node (lf 1269899) (lf 85769020981276) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 16643981370) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622493385) (lf 1130494775867523092) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 7674539170375017906196) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 1026920777309929512) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 1026926276613275712) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961617) (lf 1130517866820010022) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 909835981346619424) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 7379517379178834346028) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 15033417824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801067) (lf 1103512765085892696) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 8191327243009885143088) (lf 3391859) (lf 3391859))) (node (node (lf 32438747504683) (lf 1116987274044571692) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513254010252492816) (lf 1117015860944126048) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800663) (lf 972881979022753800) (lf 8523800663) (lf 8523800663)) (lf 136347495383051)))) (node (node (node (node (lf 548899) (lf 123151745499143) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 125356540198966) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 137999849668616) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007723) (lf 7305577262904345001996) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 100067571941522) (lf 1035951066443415610) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961242) (lf 1130511268944838682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309861) (lf 8191102047635353419796) (lf 3309861) (lf 3309861))) (node (node (lf 1261056276323008520) (lf 1035933474257109032) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691389105) (lf 1008916274136924232) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603340847750594596) (lf 1103496269726875696) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3244369) (lf 7969876235535350530084) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1117009263874228308) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 999880487445102600) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 7969903271426765963326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 864776894657396764) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 8486529194683838267446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 134704670638088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1126034063100707004) (lf 8191048000041778364428) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3288473609) (lf 1026906483659063324) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 9150485886046581620800) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 138002265882656) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 855768595756744730) (lf 3391789) (lf 3391789))) (node (node (lf 86871821664394) (lf 16643981352) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 1117002666804592712) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 1130512370872401982) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 972878685722574886) (lf 3539291) (lf 3539291))) (node (node (lf 88255274378863047984037892) (lf 11543593004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113263322349706) (lf 1026943867054456918) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 114354578259976) (lf 1007699) (lf 1007699)) (node (lf 116553870016523) (lf 8191327260602071187536) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 2751537157) (lf 774704904928591900) (lf 2751537157) (lf 2751537157)) (node (lf 12819243183) (lf 1008916274136809530) (lf 12819243183) (lf 12819243183)) (node (lf 5973401673) (lf 1130511268005314572) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 7969786150348663422988) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 94563771711528) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1026926274868330560) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690051153) (lf 1130525563267301412) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522871) (lf 101166210138144) (lf 3522871) (lf 3522871))) (node (node (lf 121506572181645) (lf 8456454184) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 16643981398) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711999717) (lf 1130525565549002822) (lf 16711999717) (lf 16711999717)) (node (lf 3408231) (lf 7969849217236121141290) (lf 3408231) (lf 3408231))) (node (node (lf 126455515504802) (lf 8412724198492798189612) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 125352782102618) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 101166881308680) (lf 1859763) (lf 1859763)) (lf 94566456066059))) (node (node (node (lf 80999653353768227677749252) (lf 864776896133988380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1008922871206674490) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454554312) (lf 138001058529300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 747678904554356756) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747794) (lf 105557411708968) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251527134608856825886) (lf 116561655005256) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958062288) (lf 1130534359494672422) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 1564831) (lf 8486322023603420708908) (lf 1564831) (lf 1564831)) (node (lf 126457663258823) (lf 15301853284) (lf 126457663258823) (lf 126457663258823)) (node (lf 109412288176133265261609002) (lf 693631310173929480) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 891820490707484740) (lf 3408249) (lf 3408249))) (node (node (lf 90068884478223274941366282) (lf 100061598400566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206673) (lf 1117018059967381604) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 936857579513495560) (lf 7986667575) (lf 7986667575)) (lf 105559156588555)))) (node (node (node (node (lf 1335429) (lf 136347495645195) (lf 1335429) (lf 1335429)) (node (lf 103915728511147) (lf 954863182601158710) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530389) (lf 138000520839176) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007709) (lf 8191020978444014092300) (lf 1007709) (lf 1007709))) (node (node (lf 1433739) (lf 8412670146501176623132) (lf 1433739) (lf 1433739)) (node (lf 20669825044) (lf 1035953265466703930) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 1130525562596212762) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 882806691967041556) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 109957203165224) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624304816) (lf 109959619199048) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789637) (lf 1130534360165761072) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 7969930278730879074340) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 900814489246040108) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1008922873220038740) (lf 14564270279) (lf 14564270279)) (node (lf 1958065) (lf 101165404733448) (lf 1958065) (lf 1958065)) (node (lf 3506559) (lf 7674737355146901635140) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483200005) (lf 85767678656540) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 12885426234) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 138004682096648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902398014) (lf 101164465258508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 85770363420700) (lf 5436219409) (lf 5436219409)) (node (lf 12282388647) (lf 12885639232) (lf 12282388647) (lf 12282388647)) (node (lf 69825364451359) (lf 138004682096672) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 972862187813208090) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 1026937269984591912) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 14227816532) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 1130525565012131902) (lf 15504007367) (lf 15504007367)) (node (lf 3408225) (lf 7305793449980110340134) (lf 3408225) (lf 3408225))) (node (node (lf 125355869642914) (lf 954857685043019820) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 1035953265466703958) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 101166075904008) (lf 679987) (lf 679987)) (lf 126450682626059))) (node (node (node (lf 4899282953) (lf 100066027552796) (lf 4899282953) (lf 4899282953)) (node (lf 16040452267) (lf 109959619084346) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 1130517865075179532) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 6051225691885624573972) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 94565113888808) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1026926274868363328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 134702523793446) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 107764488110112) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651873420) (lf 1035953265466703912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 15435874394) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040037) (lf 1130534361910591562) (lf 2040037) (lf 2040037)) (node (lf 3391851) (lf 855785096081817648) (lf 3391851) (lf 3391851))) (node (node (lf 22542605918217) (lf 8486529189186280128556) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 136347495776346) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 107764488110088) (lf 2007269) (lf 2007269)) (lf 475147))) (node (node (node (lf 95118293049477) (lf 900805693153017884) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 6040502330) (lf 11879686289) (lf 11879686289)) (node (lf 136354476007624) (lf 1130514567077117972) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 891794094777696276) (lf 3195163) (lf 3195163))) (node (node (lf 12282224787) (lf 125351036928040) (lf 12282224787) (lf 12282224787)) (node (lf 106115691372703) (lf 125357748158536) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 1130511270018580522) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7969759141945038684196) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 94564040261676) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 16643981418) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 792710503452475400) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 999906881764573252) (lf 3506553) (lf 3506553))) (node (node (lf 95669055742090) (lf 864791190053584950) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 136347898544234) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 999913472794427400) (lf 136356019617974) (lf 136356019617974)) (lf 1117002668079775816)))) (node (node (node (node (lf 1597579) (lf 1117018059967332363) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1026920777310191670) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 138001460477960) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 6272586616372495335436) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 954848891365916700) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 126452293746746) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 137999849668640) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 999900282278887444) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 109959619084328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1117002666804461640) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 138002266783818) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 828759099599880230) (lf 3539285) (lf 3539285))) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 1117009263874359380) (lf 14564335817) (lf 14564335817)) (node (lf 15906513073) (lf 936833390257324040) (lf 15906513073) (lf 15906513073)) (node (lf 954848888546885643) (lf 7969903275824812474438) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 11074117765) (lf 85769020833820) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1035933474257109050) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 137998104789004) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 936825693675978764) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 1026906485403975708) (lf 1204243) (lf 1204243)) (node (lf 16577388711) (lf 12885770304) (lf 16577388711) (lf 16577388711)) (node (lf 105785658223678075989245982) (lf 134702523777060) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 891813891624452122) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875817996) (lf 123151745466408) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55531042054213) (lf 14227947604) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 1130517868833275972) (lf 16040911015) (lf 16040911015)) (node (lf 3539297) (lf 7969930279830390702118) (lf 3539297) (lf 3539297))) (node (node (lf 1368103) (lf 1026915279752052780) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 136347495776342) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 972867685371379720) (lf 2056439) (lf 2056439)) (lf 864785690750451723))) (node (node (node (lf 221195) (lf 10469457948) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 15033172026) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1130488178797658132) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 828747003763834900) (lf 3195149) (lf 3195149))) (node (node (lf 237589) (lf 864791188308672552) (lf 237589) (lf 237589)) (node (lf 105565801250972) (lf 8412724209487914467392) (lf 105565801250972) (lf 105565801250972)) (node (lf 12986944727638820388896) (lf 1130511269750145062) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 122058139484192) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 126452293746728) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 125359358771296) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084387) (lf 1103512764549021776) (lf 61030211084387) (lf 61030211084387)) (node (lf 3309935) (lf 1071957878195994672) (lf 3309935) (lf 3309935))) (node (node (lf 1333088032240467976) (lf 9150620983040286703660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040845519) (lf 1026943868799320160) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 118759604551688) (lf 8121147495) (lf 8121147495)) (lf 9328869434))) (node (node (node (lf 774704907479523466) (lf 900805695837372444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 450611) (lf 8456421434) (lf 450611) (lf 450611)) (node (lf 51133398278219) (lf 1130534358286712852) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440925) (lf 828752501322055700) (lf 3440925) (lf 3440925))) (node (node (lf 1491102) (lf 8456192040) (lf 1491102) (lf 1491102)) (node (lf 105015575691422) (lf 13422805064) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130522265135022122) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 855785095276511268) (lf 3457353) (lf 3457353))) (node (node (lf 6510092321) (lf 94566456180780) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 1008922871206690900) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 738671705165299720) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 999907981276201030) (lf 3375485) (lf 3375485))) (node (node (lf 26941055131685) (lf 8412616117599299239990) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 134700106678280) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 666609712812425228) (lf 206716307161176) (lf 206716307161176)) (lf 15435874315))))) (node (node (node (node (node (lf 548869) (lf 125351037157387) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 12214517814) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076869) (lf 16844587016) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 828743704692031500) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (node (lf 3959840787) (lf 136347495645242) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 8191093040436098662420) (lf 3244321) (lf 3244321))) (node (node (lf 5972959241) (lf 105559156588584) (lf 5972959241) (lf 5972959241)) (node (lf 175926222913568) (lf 9150539933640156676168) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 1103489672657010736) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342667) (lf 999900283352629284) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 1026937269984641108) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503516619794991923246) (lf 909808493555515400) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 999917876880851032) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1089541) (lf 774704900767809564) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 100064014581814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 138002265882632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 7453178237092054122508) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1116978477548617756) (lf 3288473613) (lf 3288473613)) (node (lf 12416639155) (lf 7822320312737077985344) (lf 12416639155) (lf 12416639155)) (node (lf 14832803997) (lf 138001460477984) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 738675003700281370) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 15301640232) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 134706147819630) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835))) (node (node (lf 6778331173) (lf 123156845821996) (lf 6778331173) (lf 6778331173)) (node (lf 12175328513094792527882) (lf 7114276950) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974931) (lf 96760244731912) (lf 974931) (lf 974931)) (node (lf 3892641803) (lf 8781650087062056714310) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 73735) (lf 8264916049926136627228) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 954873077803057210) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 134702523580428) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 1220755) (lf 94561892663336) (lf 1220755) (lf 1220755)) (node (lf 16644571321) (lf 9150539929242110165056) (lf 16644571321) (lf 16644571321)) (node (lf 14966964382) (lf 1103496268921569316) (lf 14966964382) (lf 14966964382)) (node (lf 3522869) (lf 747687700647411744) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186381) (lf 125351037190184) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377215173) (lf 15301640278) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1103496271203270726) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 855785095679164458) (lf 3506533) (lf 3506533))) (node (node (lf 88859811120685952352403462) (lf 1026915279752085548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 123152416637018) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 936839987327189000) (lf 2056403) (lf 2056403)) (lf 94564040146955))) (node (node (node (lf 1400971) (lf 1116978477548388380) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 1032250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 1130496974890811412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 7969687075554907602964) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 1035927976698888232) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 9150620994035402981440) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764496) (lf 1103500667102363686) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506497) (lf 972886377069330464) (lf 3506497) (lf 3506497))) (node (node (lf 1302683) (lf 100067101294636) (lf 1302683) (lf 1302683)) (node (lf 113263121064130) (lf 126459138850916) (lf 113263121064130) (lf 113263121064130)) (node (lf 61030076604459) (lf 1130534362850115672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 891817192172601406) (lf 3506547) (lf 3506547))) (node (node (lf 58827831877675) (lf 900819985864540214) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 123153758896224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 891820483057057800) (lf 8523800631) (lf 8523800631)) (lf 8456192011)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745499147) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200348022960848916) (lf 134701583253512) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007707) (lf 7453151215494289850380) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 10470015004) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 123152416636986) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357895706) (lf 1130512368456482842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162407) (lf 7969759133148945661972) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 105560230330408) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1026930672914841672) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 1130517867491098672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 7674737337554715590692) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 864785694911365164) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 116556688998484) (lf 13490512069) (lf 13490512069)) (node (lf 131407076245678) (lf 84664543035400) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 7969930293024530235454) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 900805692213231644) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1026920779055136822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 138003205521416) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 8781343810401557757964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957257) (lf 1035913683048022044) (lf 5435957257) (lf 5435957257)) (node (lf 12416639143) (lf 900825487046672448) (lf 12416639143) (lf 12416639143)) (node (lf 69825498701911) (lf 138002668584992) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 882790193923620890) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 1032232) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 109959619362888) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1130514569895690302) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151))) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 13826089098) (lf 123152416637014) (lf 13826089098) (lf 13826089098)) (node (lf 1007667) (lf 118753161641992) (lf 1007667) (lf 1007667)) (lf 5771689995))) (node (node (node (lf 4899020805) (lf 9150359765465805717532) (lf 4899020805) (lf 4899020805)) (node (lf 16040468655) (lf 1035937872303685690) (lf 16040468655) (lf 16040468655)) (node (lf 8120901719) (lf 1130512367516958732) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 891813890684928012) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 94564040146984) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957909034) (lf 1116998268757917760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690051105) (lf 1130534359360454692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359035) (lf 101166478606368) (lf 3359035) (lf 3359035))) (node (node (lf 846763051944411276) (lf 1026943867054456872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 1032278) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2040039) (lf 1130534361642156102) (lf 2040039) (lf 2040039)) (node (lf 3424615) (lf 8781541985277836836906) (lf 3424615) (lf 3424615))) (node (node (lf 126456052375714) (lf 8486511174787770613804) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966989007) (lf 126450951569498) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 891809487940616200) (lf 1728691) (lf 1728691)) (lf 100059450884107))) (node (node (node (lf 9887580933094851559428) (lf 8486367050803601473564) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460911) (lf 1026937269984591930) (lf 12953460911) (lf 12953460911)) (node (lf 123159866671304) (lf 1130507970007253012) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326223) (lf 101165002129428) (lf 3326223) (lf 3326223))) (node (node (lf 116558232961156) (lf 109955995090984) (lf 116558232961156) (lf 116558232961156)) (node (lf 96114251527134608588390430) (lf 13422477384) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709823844560) (lf 1130500274902138922) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973))) (node (node (lf 1826975) (lf 864785690750566444) (lf 1826975) (lf 1826975)) (node (lf 126457663250626) (lf 15435907174) (lf 126457663250626) (lf 126457663250626)) (node (lf 109412288167125515646877738) (lf 76967961526280) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424633) (lf 909834889216999492) (lf 3424633) (lf 3424633))) (node (node (lf 90068884532267570048622602) (lf 1026920777309962294) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322158224) (lf 125352782151780) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 972886377069330440) (lf 16712130791) (lf 16712130791)) (lf 105562445135936)))) (node (node (node (node (lf 1597573) (lf 8456454155) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 8486457137089800208438) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 16443179016) (lf 121510330785989) (lf 121510330785989)) (node (lf 893021) (lf 8781316788803793485836) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 8486457122796149047324) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 125352782102586) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 1130534358689366042) (lf 6510321755) (lf 6510321755)) (node (lf 3309863) (lf 891813891221798932) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 1035937872303685672) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 1008916274136957000) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789605) (lf 138001461477438) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 8191327236412815376420) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 900814489514475564) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 9150611997831264501844) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040730801) (lf 855768595756695560) (lf 16040730801) (lf 16040730801)) (node (lf 3539327) (lf 7969885260326791331908) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 85767947091996) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 105559156588602) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856315822162) (lf 1103463281961631756) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 14093884496544365527102) (lf 855760899175350284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456909) (lf 8486511165991677591580) (lf 11879456909) (lf 11879456909)) (node (lf 12819292327) (lf 123158187999296) (lf 12819292327) (lf 12819292327)) (node (lf 69825364418639) (lf 1130494776941264932) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 7969732114849716273178) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 1117009263874179112) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 123159530176596) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 1130534361105285182) (lf 15504007335) (lf 15504007335)) (node (lf 3440993) (lf 7674728331454972461094) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 125351439925334) (lf 5436465227) (lf 5436465227)) (node (lf 13651140118577370775602) (lf 855774093314916360) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 136348770959400))) (node (node (node (lf 79791760605864921497911300) (lf 819740899860201500) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 14227767354) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1130525561656688652) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 6125012668180596998164) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 1116987273641295912) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1035933474257322048) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 101166210834470) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 108863999754272) (lf 3522875) (lf 3522875))) (node (node (lf 990895282651824268) (lf 125351439925288) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 868442) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 1103500669920936016) (lf 1876169) (lf 1876169)) (node (lf 3441003) (lf 882806693846089776) (lf 3441003) (lf 3441003))) (node (node (lf 26940786663433) (lf 1026915280154820652) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 8456585306) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 108863999754248) (lf 2007253) (lf 2007253)) (lf 116553870163979))) (node (node (node (lf 6346382602072256233604) (lf 900805693421453340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 123151745466426) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554312) (lf 1130517865612050452) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 936830091722489876) (lf 3277083) (lf 3277083))) (node (node (lf 12215107730) (lf 126450682773544) (lf 12215107730) (lf 12215107730)) (node (lf 105565935550638) (lf 126457259802696) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 1130512369530224682) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 828759099465662500) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777233) (lf 1035922479140782124) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 1032298) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 972854491231649800) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 909835988728627270) (lf 3539321) (lf 3539321))) (node (node (lf 94569476931722) (lf 8412580088802280210486) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 134704670924888) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 999917870841004040) (lf 2039929) (lf 2039929)) (lf 704523)))) (node (node (node (node (lf 1335443) (lf 1117019160754192486) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1035927976699150390) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 134703328296968) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056381) (lf 828747003226963980) (lf 2056381) (lf 2056381))) (node (node (lf 927837191354318986) (lf 85767947468828) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1396180759832092722) (lf 136347495776314) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6510321693) (lf 138000118136864) (lf 6510321693) (lf 6510321693)) (node (lf 3162411) (lf 7969849205141493235732) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 14227767336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 109959619231816) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 134704134553680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 7305703377987562766374) (lf 3359063) (lf 3359063))) (node (node (lf 1351717) (lf 900814491930394668) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 1117009264277127252) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712305) (lf 972862187813158920) (lf 1712305) (lf 1712305)) (node (lf 85769020735495) (lf 7969930297422576746566) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 13221601413) (lf 1116978477548240924) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 105560230330426) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 1130493675819008012) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 972854491231813644) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 1035913684658733084) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212558) (lf 101166076616740) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 936849887898239002) (lf 3391797) (lf 3391797))) (node (node (lf 10478164980977407000588) (lf 125351037157416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953868501719538221060) (lf 136353669906516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 1103500669115629636) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 8191327237512327004198) (lf 3375461) (lf 3375461))) (node (node (lf 56628540153895) (lf 1035922479141011500) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 8456585302) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 101166210138120) (lf 2023651) (lf 2023651)) (lf 11543085067))) (node (node (node (lf 352267) (lf 85767947239452) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 15301640250) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 137998641659924) (lf 6510288969) (lf 6510288969)) (node (lf 3244301) (lf 7010456383720266088468) (lf 3244301) (lf 3244301))) (node (node (lf 5704491029) (lf 900819985864507432) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 1130512369261789222) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 972881979022753824) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 136347495776296) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 126458870415456) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 1130534362313244752) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 7969849220534656024624) (lf 3342703) (lf 3342703))) (node (node (lf 1333091880732491784) (lf 1035922480751755308) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8781650092566125297862) (lf 1035951066711900256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 122058139484168) (lf 8121147479) (lf 8121147479)) (lf 125351036928011))) (node (node (node (lf 774704907278172292) (lf 116558702215196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 483379) (lf 123151745499194) (lf 483379) (lf 483379)) (node (lf 51133398278171) (lf 137999044313114) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077))) (node (node (lf 12215107730) (lf 900825483422728232) (lf 12215107730) (lf 12215107730)) (node (lf 1581121) (lf 954873077937373256) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 882806693040783396) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293649) (lf 105564659515436) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852101) (lf 116555346788436) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 747678904554258440) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 936859785516154954) (lf 3391869) (lf 3391869))) (node (node (lf 26941055131661) (lf 8486403093894271664182) (lf 26941055131661) (lf 26941055131661)) (node (lf 116562394103954) (lf 137998641561608) (lf 116562394103954) (lf 116562394103954)) (node (lf 25233924184) (lf 6051198665889813790732) (lf 25233924184) (lf 25233924184)) (lf 868363))))) (node (node (node (node (node (lf 286739) (lf 136348770959446) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 12214550582) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544200349672429731908) (lf 134701180551176) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056315) (lf 7010429357724455305228) (lf 2056315) (lf 2056315))) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8456454202) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 138001058578458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 8781388850795878055956) (lf 3277089) (lf 3277089))) (node (node (lf 153937533730836) (lf 1008911876090232872) (lf 153937533730836) (lf 153937533730836)) (node (lf 106115691421881) (lf 954873080621727816) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162274341) (lf 1130512369932877872) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178833) (lf 1071957877390688292) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095304) (lf 1035944469373599828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13503584176538181550126) (lf 936830091722391560) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539325) (lf 1071975470918910040) (lf 3539325) (lf 3539325)))) (node (node (node (lf 872488965) (lf 819740897712603164) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 8412724203990356328502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 134704133701640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 7674539165976971395084) (lf 1941693) (lf 1941693))) (node (node (lf 5435957261) (lf 85770363387932) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 900825484362317888) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 138001863180320) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 747682203089240090) (lf 3326251) (lf 3326251))) (node (node (lf 86871888846986) (lf 15435874344) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624713411) (lf 1035937872572366920) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 138004682702958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))) (node (node (lf 6778363941) (lf 125355869110316) (lf 6778363941) (lf 6778363941)) (node (lf 12175328519692063694858) (lf 136347495645270) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974899) (lf 12348293128) (lf 974899) (lf 974899)) (node (lf 105557411561483) (lf 8191327257303536304202) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 319495) (lf 8412490002516081475612) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 109956934729786) (lf 11879702699) (lf 11879702699)) (node (lf 6510288983) (lf 1130507969470382092) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 864785690750451752) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 105559156768832) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1130517866685792292) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 792723697592205344) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230797) (lf 126450683035688) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 15435874390) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 1130517868967493702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 891813892698193962) (lf 3539301) (lf 3539301))) (node (node (lf 127005875298467) (lf 1035922479141044268) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1117015860944044122) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 972868784883023880) (lf 2056371) (lf 2056371)) (lf 94567328858156))) (node (node (node (lf 1663115) (lf 85770363158556) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 116554004594746) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136903762026697) (lf 1130500273425743892) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 8191048004439824875540) (lf 3244303) (lf 3244303))) (node (node (lf 85771907383428) (lf 100062672109608) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705583) (lf 1116998268758081600) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958095064) (lf 1130522264866586662) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 999913472794427424) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 819749695953223724) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278210) (lf 15301689444) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 58830516477995) (lf 1130534363252768862) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 909831590682116158) (lf 3252619) (lf 3252619))) (node (node (lf 58827831894059) (lf 12214288438) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206735) (lf 1117015861346893920) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 936856480001851400) (lf 7986798679) (lf 7986798679)) (lf 12885426187)))) (node (node (node (node (lf 1138821) (lf 123154631229530) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 136351656640566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429617172) (lf 138000118136840) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 954848888681562140) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 1117015860944044090) (lf 20669939732) (lf 20669939732)) (node (lf 104576584816600607743361050) (lf 1130514567479771162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211559) (lf 828759098391920660) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 105561572507688) (lf 50029859676187) (lf 50029859676187)) (node (lf 869299194305118384) (lf 109958277021768) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 1103500667773452336) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277139) (lf 7969885242734605287460) (lf 3277139) (lf 3277139))) (node (node (lf 12013838499) (lf 109962706092076) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013063) (lf 8412724220483030745172) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960209) (lf 747682203089190920) (lf 16040960209) (lf 16040960209)) (node (lf 3441023) (lf 8191327250706466537534) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 10469310492) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1035927978309894198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 134705073340424) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529118) (lf 738667307118886924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288604689) (lf 85769021243420) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 134704670638112) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 891797393312579610) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 116554004594728) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1117002667207360584) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 1130517868430622782) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624688778) (lf 1117015860944044118) (lf 13624688778) (lf 13624688778)) (node (lf 811091) (lf 122052099178504) (lf 811091) (lf 811091)) (lf 123151745089547))) (node (node (node (lf 2751602697) (lf 774704906270769180) (lf 2751602697) (lf 2751602697)) (node (lf 11745452199) (lf 109958276907066) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 1466515) (lf 1008900880973791272) (lf 1466515) (lf 1466515)) (node (lf 11585104751532957909018) (lf 105561572687936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018385) (lf 1130496976098770982) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 972870983906312224) (lf 3391803) (lf 3391803))) (node (node (lf 990878240020267148) (lf 123152416636968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 15033172058) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 1130517869235929162) (lf 1892553) (lf 1892553)) (node (lf 3457383) (lf 8191327239711350259754) (lf 3457383) (lf 3457383))) (node (node (lf 126456052433063) (lf 9150593961442522431532) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040730831) (lf 1117019159478976602) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 972874282441244680) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105557411708939))) (node (node (node (lf 9887652990688889487364) (lf 9150449837458353291292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 116555346772026) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 1130511268542185492) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408153) (lf 855765297221861396) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 475176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251522628260181950494) (lf 13422510152) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 138001058709546) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7969741127546529169444) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 900814488306401324) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 738667307118723080) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 90068884532267569981440010) (lf 1035927976698921014) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1117019159479009382) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 999907975236206600) (lf 16712130743) (lf 16712130743)) (lf 1008911876090232843)))) (node (node (node (node (lf 1204363) (lf 9329164378) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 100061598629942) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330785941) (lf 16845832200) (lf 121510330785941) (lf 121510330785941)) (node (lf 208915397443676) (lf 6051225687487578062860) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1433759) (lf 954848890023739420) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 126450951569466) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 134701180551200) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 936849887495585812) (lf 3326247) (lf 3326247))) (node (node (lf 50031738707987) (lf 109958276907048) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115490054320) (lf 1035937872303833160) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676933) (lf 134703463465030) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 8781623046772594769956) (lf 3473749) (lf 3473749))) (node (node (lf 15235080355) (lf 8265042159511796252716) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 9150621005030519259220) (lf 14027399365) (lf 14027399365)) (node (lf 1941713) (lf 891797393312530440) (lf 1941713) (lf 1941713)) (node (lf 85765799510027) (lf 7969930296323065118788) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 4630814725) (lf 1008892084880736284) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 1008911876090232890) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419557713788998) (lf 1130484879725854732) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3187075) (lf 882782497342226444) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 9150593952646429409308) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 125357211287616) (lf 135802505322663) (lf 135802505322663)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 828753601236353050) (lf 3260721) (lf 3260721))) (node (node (lf 51129505521677) (lf 116556688949288) (lf 51129505521677) (lf 51129505521677)) (node (lf 8338874188302428700867) (lf 125358553464916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 1103490773510832196) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 7969876236634862157862) (lf 3490145) (lf 3490145))) (node (node (lf 125355399856260) (lf 94564040491052) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 125352782102614) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 891802890870751240) (lf 2023669) (lf 2023669)) (lf 8456044555))) (node (node (node (lf 1138699) (lf 819740900128636956) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 704570) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 1130534357749841932) (lf 5973385289) (lf 5973385289)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217))) (node (node (lf 172051) (lf 94566456066088) (lf 172051) (lf 172051)) (node (lf 12953559197) (lf 1116998268757950528) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 138001058676774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211583) (lf 114361557975072) (lf 3211583) (lf 3211583))) (node (node (lf 1302559) (lf 1117018059967332392) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 16643981402) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040009) (lf 1130522267685158992) (lf 2040009) (lf 2040009)) (node (lf 3539307) (lf 891813893100847152) (lf 3539307) (lf 3539307))) (node (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 136347898544218) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 111063023042568) (lf 2023543) (lf 2023543)) (lf 5771837451))) (node (node (node (lf 702640716170477700) (lf 8486403079600620503068) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 7114244154) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189259) (lf 1103500665894404116) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293467) (lf 972858889278324756) (lf 3293467) (lf 3293467))) (node (node (lf 1294482) (lf 7114014760) (lf 1294482) (lf 1294482)) (node (lf 105565935550622) (lf 13422641224) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7305703376888051138596) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 94565114003500) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 16644030584) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 693635708220506120) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 95668988559498) (lf 900819986804178998) (lf 95668988559498) (lf 95668988559498)) (node (lf 102157552558725185994768402) (lf 134699569741832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 206716307161176) (lf 1071975465952673800) (lf 206716307161176) (lf 206716307161176)) (lf 737291)))) (node (node (node (node (lf 1597587) (lf 126452293746699) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 100062672371766) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 138001863180296) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 1008892084881113116) (lf 1187857) (lf 1187857)) (node (lf 1396180759362289702) (lf 8456585274) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6241820701) (lf 138000520839200) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 7969876226739257507860) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 704552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 9150593976835685220424) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 138002669437008) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 7969786164642314584102) (lf 3424599) (lf 3424599))) (node (node (lf 6778298403) (lf 116559775957036) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 123151745499222) (lf 1663051) (lf 1663051)) (node (lf 130857723101360) (lf 999883785980035080) (lf 130857723101360) (lf 130857723101360)) (node (lf 85770362912779) (lf 8191291226307494019142) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 11074183301) (lf 85770363011100) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1116998268757737530) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1130494775330652172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 828752500785184780) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 1116978477548781596) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 12885934144) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212510) (lf 1130507971080994852) (lf 15034212510) (lf 15034212510)) (node (lf 3424565) (lf 972878684917268506) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875768844) (lf 7114244136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940559313576148996) (lf 14228111444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1130525565414785092) (lf 15503777959) (lf 15503777959)) (node (lf 3391845) (lf 828759099868315690) (lf 3391845) (lf 3391845))) (node (node (lf 88858040197222780681601030) (lf 1116987273641639980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 136347898544214) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 855775192826560520) (lf 2023635) (lf 2023635)) (lf 954857684640038923))) (node (node (node (lf 614411) (lf 1026906483658801180) (lf 614411) (lf 614411)) (node (lf 26941055115281) (lf 15435874362) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120967257) (lf 1103472078591655956) (lf 8120967257) (lf 8120967257)) (node (lf 3293453) (lf 7231817312605183361044) (lf 3293453) (lf 3293453))) (node (node (lf 696341) (lf 12214255656) (lf 696341) (lf 696341)) (node (lf 35738356244535) (lf 8486529200181396406336) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 1130514568285077542) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8456585256) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 15033253984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 1103503968992739416) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 7969885249331675054128) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 1116987273641803820) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 130854232637448) (lf 8121147447) (lf 8121147447)) (lf 126453166161978))) (node (node (node (lf 253969) (lf 10469687324) (lf 253969) (lf 253969)) (node (lf 417811) (lf 125351037190202) (lf 417811) (lf 417811)) (node (lf 51133398212635) (lf 1130493676758532122) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 7305649324896429572116) (lf 3522845) (lf 3522845))) (node (node (lf 2214764553) (lf 12885426216) (lf 2214764553) (lf 2214764553)) (node (lf 35738356162593) (lf 8265096218100487585864) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 891813892295540772) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919820304) (lf 7822284272944942678060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 1117009263874195540) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 765693303332175880) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 972888582535184458) (lf 3416479) (lf 3416479))) (node (node (lf 59926672416811) (lf 900819988146356278) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 134700509380616) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 6124985642184786214924) (lf 16712130777) (lf 16712130777)) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p29785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f481050f7822a432c82350f59906159464750f384b642248518cd703aa305a25fc4bf180140c60b582592146187412d9030896704542598c92a1e30f3c04e50ef846608d466750ed8642003286ac3c3077e4352875c0c720b943a604580912081439e87390e9186e04bc61c50e9826a04c462d50e798ba31f40998c3aa0a305ac8285093a1261632868c3c90b3d3f5e13e90d08d27151c7ee8fd68b07011c33486930112160c0e2506583d60224832869ea1b31864807463f99ee3f7467a4637808e08e404486670c7e1a4433186370d66436283cc06504a207cc0fb81f9030241e286cd0d9209943960c385270389438e023904d0386149c67a50e1a11e413286fc7670d21437605580a517f141fe2a6907ea1a707440ea8c08a14705ac15480fa8cab1d9c32a479d984a3f746114057a0b608e484490d300ae05ac15482f505f60bf4049809b04a2333c07a904b1902326c0ac90d70c3a186c00f80c50762318c0a88cdf025e15943ce88af011212143318ce90c6e130434084c702fd015e02b805b00ba320466781672145436e2b28cdea1b30a5417a82fd04cd435e1e083c521ab337c7ee8cdca1a702ac60550d1851a400c16746cd8f161b32867c09905f5433603383aca19702bc0558c04a1930a34863d0150bf143160308078a1231a7c8488262a187337c2938d42a1831de432d5047a08e098a85fc295209942f66408c8f0a4e3f746464fc78b6a185c7e387608d3b198c34e8089022a07ba327c64f0c6542ee6a390251ab1415e28585b520ae1cf285cc03b00e918ee0b5902519fa12140b0805f008e18ec04480ab181d18ee02f80470cca199c31d863f0dfe1a440e0800b074542de34790b58ef21a7a847d08f0d213f5e66f8c25214e02ac7eb50a58cc61ddc32c46f1804e191402a81c10ca2002c31b86f106c142361e490a48def0f041e28d428d1b1be4323c0890c8e19b2322c68d0d2a18dc32286510dee4232859c667011142c604486630cce18dc31f86510dea42368468054a15f1d9c37a50ad843207ca855c04700923372854c18103ed429e0c381c0a14b01841d650a3a04e0944850c01d03ed427e02381bf209a0604676825103ed42761e083c5213734247ee8d06a133159419084850751425e7ee8d4aa12b32347ee8c8ea1270ecc35c50918ef21ad2847c7670ccd1ae6044866b04ca191435c508d800a0d82845c05b00ba320a844c2550c3a05ac17c82fb054e0c5a843c255054e0722842c7590ce9420e30e808b206142060f288fb0afe23d283fc8d311ae15fc468507d86160a9c17a507b852a0bf483a5079846a011c04490490cce0bf431f82f50d220a540df507780c201da83ac2611faa06fa839c7790ce541c630e861920df08ac117806504a241aa836c22f20d706340fb506987a61312833c67320cb1de4332505ba0b6349a822c089208a1a02093c063024d410e821813100c2315a831c08b04ed416e82d906182d6417e15482faa0bb059c813505b812e0aa46598c3301fe31ec82cc0c501e9415e3c58760837301940dc4fcd80ce3f3282ac6450d29414e24290528ea71dfc3a95053875a354a828c2a901e9413e34a80890c8a19aa0dcc25103e506ce0d980130371412e031904aa09b061c0df504b819a04aa824c261208f022435990458eee198a821c12d025e04c463d8c57208300e403a503f87860efc81ecd4d1fba354a81dc08b011a0bea81cc18b039140de20f80eca06b0954819c18b039540c618b82f8a05f17643188fbb9f7617da816c32506d140ae00a8021036140a62f086310c9f1e24327877b8ef6185a813c063025540961eb84c4a04711244e04fbd8bb23ef217bc3d709c90bd617b809705e91b2e12c858d01320be2326c64d0d95408616786cd0c9e1da42fc5003a0061b320cbc195032e173a80fc4090e3217ec325c64b0ee5407624e817309b1406e2ed85f6a03317648034ff99ff21b3280bc28f202b1dac35ec77f0d7919263b686490dc60c02809c6370e0e0f8a808c5e706b610ca807c3df0b3d40362f785d1057e18120c7c18f0045402e2f28632a01305ec18146c78f161b1a803c6090c651afe35f83030c921b8a802c78920071e2c35d4191851e185c0c886bea00306f414d47238cf61c563b787148cf31c8c3c586789fff1b0c08586718c9619c27fec7290e721b4a7fdc78b0e453fe63c587688d931924364829c9fef10cc388871d8f161c727fac67b1fe71dbc35f4ff184ea09b404e4501803a007c2804fef8bd6111c21a4fed85ae18aa7f5c24f03e13fa62fb8fe789ae1cd63b6876f0e693f962f282e305353f8e1f884069fc3004400f834c9fbf03240734fdd80ce0f4419683b09fb703140734fd981ce00740db4fd784c63f5634687770d653f4e16a862a8a7b14cc29e85ce9fa3185c3a081918ede1e020c7c18f0322173a7e7c3d106c93f361e983b09f971ddc38344df89be18aa25fcc25090a30c21d5c067064e0eaa1c4c3cb07120c941b344bd897e026425e43ab87920eaa7e4c61706021df43bf86e09f8f1e2c3bd4fc584a607ca7e1c5f90a163f063b5873f8efe1cfa069c0cb01a605427dfc5d90c12151c2be8fbd8bf218c47ddc7691f731e2c3c4412581a604927dbc5df0bf53ed61fc83fb00453ece2fd8fb18b4e0a327d7c60f05020b7c1664fad892a183425483f50911) (ReplayFast.packedGroup 6 0x12148d7c565074d46b6303862d05922a1c1778a9f090a120c23c85630abe337c14cc299052e3f1a8d3d1a7194946ae2b28a82a35305ac0b69031012e02a405580a1015a31f46528cb11966327c61d8cad22b6423464e91a799560b242b284851505413e82781c0a34b0f041e29134a217442c04451a39faa070a8d0c56519e1467e12180450156319a8cec2350132025c2c6851f03823f567ea8266a33707dc64e519986ce0dbc02a51978efe1d8e3b185b4a32b0b8446c519383f207a2512ca2523230b7c1718a86a31f27cc56c82e51469463601f80e6a31709c418951898132025c2a6858ca1fb025c0488181030e43f28c3c4e1097931b6097813118da311c8c2c03900ed46060139180a307147c2c65181826201aa8bfccff228a33328bec23d0466340a8bdc099012e0ef41e08d4b1ace15162a2858ca2f315946a85177877e0f1c1e1903f0b1a15141d68d42a2eb091467f517385fe099a81cc097207145c61ba8360a2df147c0e5516d89a60f928b5c099012e45a629d858ca2cf02a48658c9ea2cb025c048904d037e42a464e5163878e40fa847d08f0385289651282e113d544d66558fdd1951442e33491098eb21b6a835cc9d228a326265cc3ad1a59319e0448c5d8cc61ddc35982668dbb0bf40fc82768097012c2e3c5c719451a9639786a48b8f171c2dd80ff18d6031407b80f902d60af2025c04b03a6075436e8231048208ec62d8c5d228a31846784c5b997233b4032906a8dbb012c0ea85f50c3a1b7464f80ff18ce076488546dd8bea012c0e986dd18b631766308cbe98b7316c07f8c5d18c30aa48844c5da062187430d913518d9316e652830b05891b7602581d30c3a186c36e80d501fe3264818914502a231f464e90b90592439c42d46dd8bea0b1463086dd22c6317236ecc610bea012c027804505860bf48a2861d0c360a5481886dd22c2458c62d815118f20b2485c915f21ce02ec8ab5163a062187430d9134a2c3319467e915d818a457a36ed031228a422c0ad82fd0c3a186c8ae86dd18ca44d601f80c522691b760c386dd05d20bb4164862d0b26325236ec6d90dba1d9c39786910cd60714044851f078e40fc126858ca2bb451417e815b0766422c04486690eb21b6c17482ed0c5a164c8ae8c94a28b06348a24c618bea012c0e9804f008a318464c815b2062031463f915f199603e414a82c505fa016c8b086dd0e5e19ac04483c70b2640fa8b0c2ed0c5a164c666515f82da03da8aec2c919fd455e0af805b22ad1bb63b386ec8097012c6738105193545660c6822aa29b091c667404ba2b2335c0ec8cd90096091411b8ceb2043164c66841d9818a4142025d021187e45648188c8119ae012c02785f5008a187466c8c9b03b2457c885c3130589076609880c500b2442c04486630cd21ddc3ac86590db601ac0fc80f701f2024404b829503e6333c10081fd0592076417746f98dbe1be2885d10b19b2057c8a6510ba1d645846405021a2b2335c8108c8122ba442c8b0c159193545768ae8cd1046e428c66c515d8462456c667823f22b9456e030821503e5447e1cc8470a21745648108c8100b600e40308cd70096013c02985f5008a0b1416182a92216031407683ff083e336c88f81a522b61bac3bc86650112457e86b915d8b2633aa8adc34106320c741d78cdea23f02d4030911f1969456663180ff1935455e17481190dba1cbc33b5155a20e40548795153a14a02228a8c03b043206340d8514f8cca0222833c2c90112419c08c4fcb81120f947e58662a29b40c4640514b99da0b24681514980ca44a28a3c0b504ed4516032821103e9421e0c59086a2870b240f4514189522f6a89fc05d03d1076688381d90d361dc289ec25d060944ee1708300a27340c431951258b2632ca367c77f0d9d1a8e3ac86a2927f15240db4633927e18cc8928c851802075464382ad190144de13e9016a24b4494600513384fa0a3c36286e90eea441a892d12518b60314319861d0c3644cc64081d318fe00fc89ac0e702a6018405a911ea26724fc1568c86a2630f2c897c32506c9197e352872f0cbd44b61c8836aa173018405a821d217144ae3b686e28c8f191c3865125a24a3002894c193049e07da893c76b220d449607f8c7c927f24fc818911118b603fc6005123898e12f2890c72f0c85447e10e8078a23b09240e4511b8bf2446630b876b0efe1df288bc6c10d371d7c34d5045a08a05fa88ac7590cd1444e30182c2a223031407c510f82da03ea325c64b0e31443639a84d8a2171874189510986160bd2883c5d90bf1015e02b8cd0a20714fc0e747258efe1c923b6c76f0ed9253e335808891cf40c4644463391ee257c30e861b0c660b7417082e5121a239c18882bf12ba176413e9103051e1b1437487750bf610e422f8461129e245c882c3e909d9440e30e861b01aa036c41d9101a062054249fd03118f923168188c868c6723dc4a4895f0c0e24fc2f184b10c661e343bf86cf11891c4e3bf8712a1ff09f414750fd83ee33c24f0c97713c20b844c450fb8616321a87cd04d05c6099a87bc5e3095a18ca879c27d051941fe69683c11a69412e03181f503e6007404b9026a0630594825502180c6031c0a08128918b09f416747a38f161e2480c47a185ba181c818905b047243cc46b88c5119a234c3d187a120fe160446a85d921ee)) (q (ReplayFast.packedGroup 6 0x151468383bd075a3422810c56507490e8611e82c90012002c08f83a103dd290681886472292422c3198ced047a055c02280890cd21d6436d90310c66321432381570132025c048916b1a2629040b68d1094834524676823d059218b454382ef090a0a5468483b100420722319c64722d618ca4f0d0cd1a8525b602290b08c6725b43239089194a18cc3239149211232244b690312116055c022861d19664694044866718fa327418987670592290451e86f50aca4082319c96d19660114818864712da42248a48c89194a422c0ab8633193a15948d280890cce1d9c37a902113c231f2810d1a501320244022857f19563f741d88ca906320c9c1b08375194d2786164896d2062191c8a4908b02ae011404486690eb21b6c17782952292187430c90391932089c0fd897a8c67422c3198c9d02ae0b244f0869f0ef219948d28088946f3f746a849e183da097447b496da062191c8a4908b02ae025c022861d0c3228dc86a90890b3e0c4c644896d03f2089c115818b211a072c29f86f70d720bfc4c646f78dee35341de8d5292db40c432391492116055c02280ff131a45844b681fb204126360b68d3292db0bfc4b689e10d7226342c08c94a07f198c04450218c8e05b466590211a4532de8468d2c92db0bfc164896c946f191c04c8097012245dc81886472292422c0ab8097008a43548448c89011219a43ac86db146e075c81f82ff0d7207e487e8ccd18fe32dc31682c905d543f60c581cb0a9206ca81fd03f197d28de04486630eee1acc8a48a3722e6062c0e482ad1a2943568b58646a07f3454810c2ad207132268be823719e128de04490470cc61ddc359917319e207ec65f4647a062055c04b8091008a187430d816d02d6322481086471902326c66c8ce921aa016c054903f0626334417f86b903f207cc2c88ccf09d2338c16484d3146d40fe2c98c888c8f025c644816d0122011481f8647196202a489285931a220bfc8ce8181030e43f2892c647191205b40ea85931a2143f60fb8cfc8c8f408404c80971912163428f903102ae024402290fd0c8e31f40548c5d212a07dc01081810762413c02f8c8ea12b422c6418187209d31761df83c32129191e87e90210132025c644858d0a3e055c022805b0c8e3174892904f077e0f0c89a5125815602b464f85951959317604b80910302061c8cd46478152016c87e903f204232240ab80450b264494323808905fe3172892c099012e163404883bf0786444c17f919d0302061c0fb863ea22714e468350fd991215f40ea91130b2602a42c8864707723432323d0311912449402d857d222640840ab80450c8e43f2892c5931909444e8928c9ea1fb026404b8c890b1a164c29c85911a0e3434269837907c9414e1648a7ca07f408404c80971912163428f816b02da055c02288e7194a43f4699805b0152414c82781d5207d414e1df83c31a5a3f746955021991205ac8108241046a40fe2c98d02a04332240b58cd9046e4082644c16b1912349e6938243048a3362693cceb048234d2644d1a902d605b48188157012e02440228c8919d632546598d351ace40fc02d80890cce1d9c348905319fe07dc0c0818d199a074c0df8105052a349c8898d64a0a740c464a805b02ae011481f80890cca1de434f86730132022c04882c9030e07a40fc904320a60472644d1a902d605b48188c8919d234cc649916519fa0b248b883c1078a425e84b8d50a2e3459467e81872062324c02d81570132024402280890cca199c3bc87670d3e1bd40f785651aa23f741d88d4b06320c9c29391711a7d45968188c9300b6055c04c8097012201140fb8021030206341d88ccb1aa2074c01483c1209e022428f85270cc6352c3bb9180991346a40b58157008a18741e3916506264664644805b0112199c3b386f52366467c64d8cd919be33448d8c62d236146d617f8ad8a33f025c8da919f03aa074c62d51b58c3a05ac1898097012206040c190fd03ee316c3168c9d19ee46c617f848515b1467e1e38157008a016c04486670ece1a4430e816b0626413c0df8527052a46d431691b1233e32ac2428a24a36b147c04c8097012234ac67881f700420db28d8c62d233e0bfc8d88a24a33f016c1e38ad9233e46c62428d08991318740b58313078e40c40ab8c81191231f4642862d03aa0bfc3f8919ea33305ac8b283c72062055c02e91b11902322463e8c8503aa0bfc8cf5165878e46a48188157013202440229165227232048cc908b190643d404485651fba0ec433390bd191a0c64193876719161bd48b85199a062055c04c8097012201140fb915b228a00840c08c3918fe016401381d30112413c331851f0a4e1ddc64691818ca246628b2c3c72352055c04b8091008a016c04486670ece1a448d891811936327483581f703a600748b2829501f146061e391a902ae011402d80890cce1d9c37a91b1236619a43ac872d0cc61ddc32c816b012e02448dc862d236a121467b81f322b607e48c08c4ea373016c04b809119e207cc8ad81f92302311a8dac1570972134c8da91b78b3a33e28dad031012e187430d915b02a605cc45951b38132025c0488045073e0ec40108319064e07dc6798ccf236618fa8d8c3c72352055c022805b011219a43ac86db0cca1de437f816b013202441d691b0a367149c8b851b180b60f1c0ab91ad1a5a) (ReplayFast.packedGroup 6 0x31cc8208c4ea1db12140b0805b21da45c4873d0e70c7d43b66a78cf70772019489481f7217206040c690fca1d307ec3d04117822e045487490ed1a6609648bcd0611a4543b602d80770c3a18641648cfd00ca44a412981f322e207dc6748d51030206341208ccb03a600a48768d59079e45e2876c045015a0ed482780890a3e19942c6877907b218e48768d4aa1d3121487490d522f734b412c90611a3543a6242811500b601dc30e8619059243a449f80652252094c0f981f7030206348b88d4321fa0f2c8bcc09d0b2a45d605b822ea2e3019412981f700420f541d850fd808a350c6a78cdf19860f6405683b90482074c2c6851f209d43a616481150b22439e1e1848500b6435485cc04519ee353c032912904a602b485c50d580ce0f541d650b983ee0de466f818d0482330c858c08903a600a40f6c6670caa015203bd03100ee02ac05080ad03da321461c8c91211a16548b850998a7e0daa6abc5451a0e16546a34cfb98aa42346ac4cb798ae42346ae4c799a6634bc6238485196d191e67e8c4119f212148468cf683db01dc05580a90c8e327c0f6907d194507b603b80a9014230ec0568cad211a32ac3239149193a43546598565194a0b2453040778c8e40c404c809700ee07b46468fdd0a8a45c2636d1af1a5907b60b681ec8c67433437b41ed8c8e45240f690d5012e026403b8d3b20b608fc31982eba0fa33ba0f6d0d50c8e18cc03b8c7903da40c48a4908b02ae0114044816b05d513468a48cee85d719a43ac872d0cca1de437f869f0ce6422c0ab809901160bac08e811b001213441648d2b1a6a3f748b08d2c89a319a43ac872d19e233d464e8cfd19fe18b425c84c709a6134467c8cfb071e0fb2175c157011602440968d5720420bac6368ca485d70b241758a8715063f74821c62d22f140866598d3520860b240fc811f000e07a26abccf1193a33f467f862d02e612e2336c66d011107b60b681ec9a7734ec11e823f1a56151469a4d3ba29233c467a85452245329e1b78364993318fc1e08cfe931b448c4c64c7187424082175c12d195204bc0988c71189a42e48748ca7198107b6323863300ee31e48a4893f2062422c0ab804502d631bc164823d011207b433287790ce61a7c86a8119000e07a40f781f905d6352c6b38fdd22f10bae81886472292422c0ab8045011219a43ac86db00ee18cc0458097090a40f4316917505d531e604c809718f2458c6a5917b146d31e62a285951a960ee46a341ed825a191c8a48077127e05ac637823d059240c48458157008a022433286690ef21d6434f86db21aa32646a58d6719623f7409781311aa231e462a856521d207e40f64c9998de08f41648485207a18b4175817119523f748d34c6f9a5634cc7ee84851a5924fe31f848519f901de81886472292422c0ab804521aa42c403b8c95190624fc11f8088931b33c411f8d3480ef01dc85890d52062191c8a4908b02ae01140b5898d19e234d411f80890cca1de437f8c6f213234b2637d0310c8e452484590b102ae011403b90d51a6a33c411f80890132025c0488c65876243f41938d2880ef42c486a90310c8e45248458157008a448c0448077127f42c486a86472062026404b809122e20ec487e8327191501de8cd90310c8e452484590b102ae011486a9123011219a43ac872d00ee33fc67c8c9d127e05b467e862d09a612e203bc077233640c43239149211642c40ab804521aa448c04486690eb21b6c33287790d3e19cc319808b012e186c16486dd0232002400381e903f246641b7837b06f2355c69d82e902da15342748c65017a31d2632c41f08e924fe3239149013202440b68cfd090a0eb467b4077a062191c8a4908b2162055c02290d52246022433287790d3e19cc319808b012e02440968077127e439c62582c90dba047c00380bd03d231bc0fc803d00e9312e64e812f18c924fe03b812d233640c43239149211642c40ab804521aa448c04486650ef21a7c3398633011602448c282c9127e047c64c8009000e312c0f481f900ea46641bc8c52a30b04b432391490116024464e8131230a310203bd19b0c3601dc0b684e880ef12f403b4ca7830a464a64cc131193a32640c2820103d101de86a919b022604b4653812f026246746258076a33b31d463d8c7909a618b454840778132022c04883ad00ee313c2428c549897191c8a490d5224642c431990312116055c0458097008200e462086dd1895329e323914921aa448c16e90b10c6640c484581570132022c04b80911966327465886dd234e329c19383b0927f04b43239031012e062c85c81cb21ce00fc49f519b8b3a18ca8ccd0310c8e452484590b102ae011486a9123011219a43ac86db0cce1d9c37a86330116025c1b091778a3e0ba60e78277052a0bf417446dd808a022433487590db6199c3b386f50cca1de434f837506360d8428f81cb039e060414a81e90dba0ba28bac2fd04ed45c63239149206245ae89c90f5192945966278c57090a45862b283a8a26b022c0488076a24b18b424288b2a24708f48ba50fd8cce1d9c37a8319004201141ba916f06c142c686a83c5078605b46b3470d8e161c343b386df0dea19b41b0808906320c8411e83b119ed3f2e2698fcaa073448c1f24a41a0fa348a319c6470c6629048448d029483191c3198099012e0244520909d1a26))) (q (q (ReplayFast.packedGroup 6 0x3f742e185470532058402d82c9047a47143168a9b238629ec05691bc94f718b48b180450112198c33487770eb21c1c36d8a7b05dd470e1e490cc94f7019c1d6862d0b763f742e185471536458c1e491c30a4e29ec67151c3a386337253dc37914f60f928e2d1c5014202b465b51c599d608f42dd8fdd0b86151c0339163008a022433186670cd21ddc3b387590ca21bd436d91c5225a472619383aea38b3f746a6806722c601dc8e291c11aba471e1e480b90139470602283792381471654d82ef238706f447d51c180ce12c48ddc35f08f30c641d7429980ee11e414c914919e2461612a91a48533043c23c8d35022e019c8b1816100b646ec14c809b0462094412383b118de336468183270a4e02ac0ea91851a510a668dd8299022d46fe1858cd68533019c14c51bd99c6149c6a34d35a0b634d28ddc47919e246e408b91b380ce46ca8dcd06119dd11e608b806708f246ce04d83aca35302ac0568c43988642346864a7b895229ea8c0c6190b3d44b60228ceb1a9a344c6a081d500560dd402a4479822e043c32390e708f107fe529854f03fd439e8a4916300b605840229123011219ac397875b19fe18b42c386d98a3e07fe03381ff0395191e0338077013e02ac05080ad0c8e02741e48d0d22b6314a23cc10f022e019c23c82990db124fe013806e8db318b4087916300b6058416e8d27008a0224335872f0eb624fc66784838a4e161a23cc06719fe0a660fb81ff80420eba08bc485021e458c0b0805b1aa6045c0ff8cf7053234b412a824b21ce46a214cc48503fe33dc08b8231021e354c8b1816100b601dc02282c90c5a0a641248d090156022433487590db6460214cc10f090a354c31681ff19ee0b2408b823122c6058402d8077008a337c0c38299011232e402282ef0db21d9c348804f037d0a662428cdf0c5a0b2454f85630abe11e424181610c0e19a43ac86db05320bba0ffc10f22c6016c0b081170462011424282471a1202ac04991291aa60944696862d013607fc8d6851f225a430a8d6c0890cd61cbc3ad8586a1cf02a46554117821e12146a9811719ee08fc0ff916302c2016c02290e7011202ac2ce8d08a1cf043c2428d53022e33dc11f80770cce1d9c348919f21ce34b28cfc6690eb21b6c6a9823f02c20b24316918185de32e614a80fa989f354c2e185bb233d045e08784851aa6458c0b0805b189e045c8814c4f81560284684915b189d07fe08784851aa6458c0b0805b008a353c0568cb90462022433487590db6460467b81ff1a5a095412591a999be34248d3c1d50c6d07fe30c81ff0492167a0ffc48503fe354a8cfc54721862a6a8c0c619048e167a65cc4851a9e02b40878d5308f2120c8b1816100b601dc0228cb9220633dc11f80890cca199c33487790ece1d6434f86910db646048cf8d2d234b0ad417d519f9aa60b243168d4f0c3613a4655919d89a62a428c0c23f00ee337c8c08d2d05f60be414a90b0a303337c0c3823f02c2016c30382c90c5a07a40f782ef0ae6158c14c5103808a019489481f719be00840c0818d0486330c04481d30052198c82787770a3e46048614cb9890a353c056810f1aa6458c0b0805b00ee01141ee8355022e33dc11f80890cce19a43b387590d221b6c65c8c6f21cf0bec17c82952162337c1538d1aa163011482681d51a360c2c6844cb9890a354c11f8161059218b41778295220607fe0b0823f2359045e04a810f090a354c8b1816100b601dc022912903ee337c00e8181031a090c661808903a6199c3b38691037e03d614a80f4821f43542c88cb91aa211fc243811700b601143038d59015a0ed40878231049a095c12c82531a2233a46998cfd03aa061c0af80890cca199c3bc87670d3e1a4482381ef209a07fc2b38298821f32e46a88d59076a42c40878cfd21ce32c60ac8cb0a33307547ea50e78b1a147c65c8d5100ee466c69982fb21ce46648bcc3b5008a0c848bc519b8b1a147c1da80ad00b6011411e80890cca199c3bc87670ce61a7c37a83a12326466629c8d4aa32701148bcc37906c1043e65c8d59015a045c02d8077008a187430c8065225207cc0fb8ce903f2063404e8ccb04e6074c688822f046a411c038810f105142c665c8d511ab242c48bc8d329fab3f5482651758616348a873cd51076a02b402d80450dea1d9c333808904760ad467450b199720f646a58379012a0ed4056805b008a057c8208cfd047a404e04490130cc54106022912903ee33a40c682412162332a65cc5911971310e05580a1188532e682082590136024c2428cb92082095c12682310136024c23c8483090a058408b805b21ce0eb48ba41ed83da02228c2c37512d945ee0ea904ea2eb01143038d4f1a12337c05683b9030e0754044904f0cc6199433387770ef21d9c359869f0d22098c0f781bf0ae613d414c50e7a082094c242816121cd41068ba90cd208212148bd5175a08212141ea917aa083164482050ed8c3a186403281f303ee02740c69174a083045c876823d21aa12140b0805b008a353c05683b90112198c33387770ece1c1c37a90410b1a147c8b785391a8545be1dc80ad008a0de41f284a906c5410602d84851a9e02b40b080450772022433187770e0e0f646a18379208143f602281810016061c1b0916f19bd41066a783b914ca12ac1f04c73825a023c04a812f0262) (ReplayFast.packedGroup 6 0x1c1c0e1914918f233ee8a48cfb1a7f01dc2624cfb879a33e465ac3792071070e54d824502be01446378111038632d266dd0251a8532d6028815f00b632d4665c077204a337265ac245008a022403b8cb500ca01dc0f981f9204a198c3bb86b3048a341c0ea82628387091402d815f008a022433387670d2201dc1aa8ccb19be430c68481d51972070a665c05b008a022403b8321187a33446318cb581361312631c0650cca1de431c86630eee194402d804503ee004c00e8181031a32d401481d7001a015405e837b06ea318c673903719b530f603280450112199c3b386f500ee149c8bc84c501360f340fb8d0d030245ea088c06500b60114044805100ee091c8a2848303e607dc0fc81810222409433187770cb2016c49f8c4c8223016c02280890cca1de431c86630eee196461e80291962337c61f8321022132c6022852703a6413a61ec6650ef218e433187770cb2016c0228cc3187a0c840138111822201aa637c24500b6057c02280890cce1d9c37a807719ee333c6378c79a04a33d2637c0770a4e45e467c8c55879a131254dc05108fe01dc54d8c43a04a1bda54dccff00ca44a467582dd1a4e057c02d8077008a022433187770ca2290468981d5153640946a64a9b80ee2a6c1bd83791aca35741e684e109812a6e0328077008a01540138029098a315c666809b2159290633387670d2233fc032912919d60b746938077008a45fc12381d3030607dc0df801d01e9257e3238d43076a16446a34647877a0edc2c88d4e8c6f08dc1208cd08a4b094c29c858c8967011466e8cf51a0e019412981f703aa06040e0447f80ee043a08bc5912171043e1ed84c480a3043c02881171fba352c292863708f234cc6588d67096608fc1e2805b008a061c23f852712be413a23cc63700b6057c16484788c6f02840568cfa88f3019c23c90d923ae356223ccfdd1ace352c1e2823f008a022433387670dea1a4431b86690eb21b6c33287790d3e01dc12491c71ab211e48c9851f0396073c0c0829503de15fc177447980ce11e231bcd67047e352c03b804519d2061c2938cb90389149608780511ace045c7ee8d4b078a019c02d8cfd225233a412185270c6e0a64699815f0a4918de0288cfd022e02ac32382471a211496033912919d218dc7ee8d4b0a4a25b44afc1d51a2118de7ee8d4b06ea0de469f83ab1ab114967ee8d4b00ce01dc1239041238e0de46ac411780a2045c0558d11015a16746ac45218a4e2a5a241c24722b5045e08780511ace35441e081171a660a6467e8565090612ce6748a412111120e08780511ace0a6467e805b021a11fc68881d512be18dc25988f688ff01dc125917505f10a6602d8077008a0194894825119d207dc17d82430302063414a8ccb03a606fc34a872f0cd632c40444117821e01446b383c100b601140af8245011219943bc86730d3e1bfc08b914918e233f208bc10f00a2359c1e0805b02be011412280890cca1de434f8ce9022e33f42b282c9030e07ba08bc05119d2043c6b383c100b6057c0228245011211fc24381171a22075403282450112199c3b386910c0e411c0fc81f50302063482781bf199614942908297040a3f1a08bc0650cc61ddc32c805100b6091c8ad81f318aa07e449f411182220032028c10f00ee045c14c848300a22a6c05480a1015a31e412a8a7b21112a6e14c810f022e120c0288d35047e019c8b1816100b6011404486630cce1ddc3b387070dea2a6c8448c6f0db2475c6974a9b821e458c02d81610532045c24180511a6a08fc02280890cce1d9c37a86630eee1c1c03b8249238e2a6c6218077238e3f7430d91d3233a1b6603380450db132de033916e953701dc12491c700b6058411f81131536310e697907d1a3d2a6e12480450112198c3bb86811fba01dc8de80450112198c3bb87070cce1d9c37a80670db30de41f284a9237501460b0805b0592014412491a900ce014404d83b10042092411e9163008a022480786690cd618b43ac872f0db61d6c1778587052a147c0e64051988602840568cb70c5a1b6454d88fb00a2153c5294c43847a310c8e19180a2df11e48c9500f8c32403c03391d71ab9310e8b18045011219ac397875b0cd21d6436d8c430c5a0bbc14a916f0b0d310e03b91c722c6011404486690eb21b6c33387670dea3f746a68d5d23820bbc14a8c4322df147c0e74c43808a022433387670dea198c3bb870722dd120e08b91b3022e01dc24180a9015602b46218a7ba38e32b2241c299021e29ec69a823f022e3f74033916302c2016c02280890cce1d9c3488483234e473c8e291d787920eb28e7d16300b6058469a823f008a022433387670dea198c3bb8707239e149c8b751cf99b2015e02b8cd6a34f34d46958cdd234e341a241c10f22c6016c0b0829914f634d411f80450112199c3b386910dea198c3bb87070b76045c7ee85c30a8e01dc30d91c7239e474c2418a9b23ae467665484e92339475e1bc852723ab45b464d448380b6058411f80450112044c24191cca3a73f7403b91c123a334ac17c830b1a31473e8e28d468907198c3bb868100ee120c8ded1bd09a632a28e6c077237f33648df82f8890719ac397875b047e120a8e5c29505f5471e03391c6a38b08fc03b804519c634bc0c3852705f60a540e251bd9a560be417e817f195129ee08785bb022e)) (q (ReplayFast.packedGroup 6 0x1bfc1d18319194e32aa64dc3b9076a425a63cc15f153e070c028805b00ee01142c98d27011219a43ac872d1aa6326c7ee805b02be01140448c791a3633040af805b00a219943bc86730592047c05d903980ee03da660c6650ef21bfc028805b1982290268dc36f06320d9263ccfdd0cca1de437f805100b631e481c82c9150e2f0c8b08d1aa07319943bc86ff00a2016c03b8c4b074618fa63cc6650ef219cc33187770e0e19440af805100b60114002800900aa047c08d81d3059231e26a9cd4b1a9a18b454382c919ea312e1238c4a9a3f011404486630eee194402a8003209d312e03281f304e709cc04e4a9f8386014402d8045012a026c1d98c4b1a6634ac0b08fdd07b234b46938d350112198c33287770ef2196437f83a3000a2a7c8d78cf0953f120c0f98a9f188d32ae7ee8d2d008a0c64002831d00aa34a40e98cbf071a146c021834e98970ecc0e1805100b601140af8c4b1a4e022433287790dfe31347ee8ca91956330268dc62d1aa13306660862d16b133061d18d509957070c022805118960ecc02d815f1a4e02246548c4d0cca1de433986690eb21cb46608cab06de19ac397875b0cce1d9c34883190012002c08f83690a3e07141728586995319943bc869f0ce6057c02d903d14820e846544cc182be0ecc64dcce919d618b425c84d3193532ae33187770e0e0ecc1f14ca98cca1de437f83b300a2016c1d1903c897718b425d4c79a0d605cc1f24c4d80a2352c66e8d4d0c5a2a1c1648cf5228a33040e9894a9897057c1d9809b012a016c1ea83d91a86337412080890cc619943bb87790cb219cc34f86ff074600141d08c3b99ea120c0f98c4d153f07e4037435d82be016c02280050742015467a81d3228a33020e1c05100b601142e185bb06aa0edc1bc81c30b26349c2a3835d1a66336469a81610a4e02245e886630cce1ddc3b387070dea0f942568a9e86bb070c2c98d27076e016c022815f011201141db837906aa164c33387670dea2a7c33287790ce6198c3bb870702be16ec2e18547178643341ef861b09d20de41db835d2326149c8ea8ce897870f7c30d84e900a2359c6598a4109a6414a1aec05100b60024190835d023632ac0b98bc2953f0d541af836306320c8408a90c31aa5070e1aa83df00ee164c1ee809501ee007c1d7411781ee057c04d809500b6007405d80c503ee047c08d82c9189504460af805100b60024190811f0592045a028c07700a2070c088809f015202ac05080ad194a327c61d824b00c232b454bc3cd013929ee2c88d348f1301dc022825905f20bec2c682fd052a147c29c911319ba07548d1411180a201dc08884c48d3b05648d28ca48a47092c53d411580ce0ec2088c0510c320f341ed859f00ee026c0e1805107ae474402883db079a18642cf80770136070c02883cd022234bc17c830b1a3d044602883db079a18642cf81c300a20f4c63c81111a5a41f468d4111822a31e40e1805107b634d4088823f06f20ecc04d84a700b601141908565153e293c6548a970a46155c0e58a9d030240640f7869d0f121a843bb878b0ece1c1c3b486f507ca17dc222835e99530de42a78a4e822b0ecc02d81c300a20f6c69a8111047e011408a80890cc61ddc3838cb498f3070c028811107a6026c03b8c79195234b417c830b1a3532a602883db0b760f5c2e18547038634d404d80770aca2a5c29391be98f3070c02883db1a6a044411f83d30766026c02d8077008a045404486670ece1bd434891cd030e149c8bc81c5239634b2088c05107b60f3430c81110b3d0bae11c824319a104460e1811122920bac6784111838601441ed8d3507ae170c2dd8547022230fe5308a650cb715fc52f4111838601441d9809b00b601dc08a81130cb604442418cf105f20c2c6774111838601441ed8d3507a60ecc6208c3f0486044232dc02700da196c3bc87091969070e0288077038602a463c9025195140de1e683d71a8d31e60e180a9014230ec03080ab193e40dc164809f00ee31e482083ad20714106124809c98f301441e98c78a0730d542e185bb0b26151c6558cb3193615942905037993a120c61d500f98a6120c67c4c79838602b405080ab00a20f3454d8d4f1a1a314c2418cf90592159402788f698e319cc34f86ff18e1070e028807720d2070a3efc37f07c1070e028807703860ecc262454584ae15120e1c1c3047a057c028805b00ee011404486650ef219cc34f86ff0fbe31e46388cda98f31f7c0288077189e1312639c0450a3e413c0ea9112989f0f5c1ed8d4c8fbf014403b84c5038608f402d815f008a022433287790ce61a7c37f8c7918e21f7c2be86670ece1bd4164805101360f346a7837921fa07a40fc90d9011e026c02d815f008a022433487590db6199c3b386f50cca1de43398c4f22ee464a627c05b001204646398caa8fbf31e42be8355038608f402d815f008a022433387670d221bd433287790dfe1a7c33982c900ee170c2dd854718e2337c62790c3030e413c0e287df03d2075417181f91a1228ec2ce8ff11a9e32ac8c98c7300120462638c15f00b631c26b2c25722d131e60e1823d00b6057c02280890cc61ddc3838051196a01dc2628a9b879a0f6c6ae41c380a22a6c0e14c4380ce0f4c1d64a9b80ee41a20e1c05100ee11fc6218a9b048a057c028805b00ee011404486630eee) (ReplayFast.packedGroup 6 0x19943bc86ff0f8e203c02d8045000a452412481e70d3a164c4c6808900a201dc36d86dd85922a1c3ed862d013a02e46ae469d83ce00148a4805b008a1a7436e898d0112319469783cd1a65319633287790dfe079c36e80052292014402d8ca308f20f341e98a9b194e353a36ec3db079e356234ec1e7000a09248a4805100b601dc022869d131a022433287790dfe1b743e3ccf11a5e34d48e38ca71a591b7602d8045011219943bc86ff0ce6023c0f380050492014403b86db05922a1c36e811f0c5a35040048d5d07560e8c8cf46db8cca1de437f81e7000a09248a4805100b601dc67c91c70db633da34ec05b07aa0f3c6a78d2f19f20c8411e808909a319943bc86ff0745079e002824900ee079c174c15f0d390b9e2628a4083cf079c00282e905ce41f469f8d2285cf079c268800500ee092417c82e907be014430d84a709d231e47f88271102207943e341e785d2001403b81e705ce35945e18d33204a34aa626c3a11a592f0e8a4805100ee13141d6cd4b19fa359c7ee82c923563542173c05b008a0ba4002824903ce34ec04486650ef21bfc8a480510b260b9c63641e785d200148a4805100b601140f383ad131a022433287790dfe203c6788d35194e4334696480f8cca1de437f8005229201dc386c4c508f3014402d8d6719fa11e46538d50875b001412491491a7e34cc0288cfd23360b241d68d5083cf0ba400282492292014402d804503ce263404486650ef21bfc1738cf11a6a329c696806718c90b9e33487590e5a129c002914900a231345e141e786f200148a4805100b601141738ca5094e079c7e542e7800a0924174858d0a3e4524253837907be014402d80450c3613a438682e7193a02241648111075b1f6c1d6470d89a645b4407870c85d300141248077234a0ba2654c3d91a31329e190916089a3001483e84d0978b2f545e284ad174931e65438a7d095a29ca174c2e918f2057c52083d71a5531e617480052292164c4c6805100b6011404486650ef21bfc63c8c6d99e234ac69a8fdd18d931e600291490b26263402d8045011219a43ac872d05d201446548c79194e0b245418a870aca15fc540853f1a960f4c6a14ca799fa0f5c67a4c79a29231363168a8709720b242698c9c85d3001403b82e902be3132174c0052292164c4c6805100b601140448c790cca1de437f82e91a660f4c69686db86420e8a174c0052292164c4c6805b008a022433487590db6199c3b386f50cca1de434f867318f2023c124805119460b2408f8009000e464c0f4851f03f20ba2651d14919fa198c3bb870719f531e62c9800500ee31e4626cc4d1a2931e602d83df06aa129c1ee808f012a0014124805118f20b2454386dd0c5a47246a04c79800a09248734c4d855a447400e80fc9483057c0b08d3283cf0f7c30d84d309d2079a173cca5047a32720f3ca7d17922f140f382e719e1044633387670dea19943bc867322f2464c0888d2c85330a6467e45c780ee092c17c830b1945001603b800504960be418585c6946f423c044496d847641321d0c06523422042002c0050742167469743a180a201dc1d083b3098a25b2319c3b30c6525b61d9859322c6359c1e283c1146e354a1d0c3a1000a34fc02885c30b76025404d83cd07ae0f6c1e98a9b206e338c6a785470a4e2f345408bd10aca0b846378ad504e207ca1d0c00500a201dc1d0859312da33a46718ceb0c5a02e45438817013a0b248a6496d82be016c02280050742164c693808900a225b41aa8fdd148231341648a8320862a1a626cfdd06aa057c02d807718f2313431f8247220531e66ac8cfd06bb02e41ae4c4d80a201dc3168817189a027412391b6989b043430e861b017202d48078cad02a630ee09891249483057c02d8045011219943bc86ff0d3e19cc0288a41038640f24b6cd27000a014403b85c30b76151c6a9896d0a4e2a045e882c90c5a312c67e496d8cca1de434f867302be014402d8d5d148202e4164902102390e860af800500a2016c02280950136164c69380890cc61ddc32c83a1189a0f2c6ac8d5d0c5a2a1c1648cf9201e07dc0f98027002600740fc806b01b604b40738c748743057c02d8045011219a43ac872d00a2170c2dd83550a8e0e846748ce319d610b631684bb17a210b41ad8ce707362c721d0c15f00b6011404486670ece1a4404d809500a20e842938a8117a20b24172862d19fa42a40e243a182be016c02280890cca1de437f869f0ce6014403b8d671aba29041e4919f03870e841d14005838600141d98d3e800b001466c81c300ee1314028805b07ae0f6c1e98d2b1a6a34b4293832122f20e8c37983a78ef21bfa002c005076e0eec1da8593207900160e18077000a13121aec065048e0272002c15f0386016c02283d707b6349c04486630eee1c1c0028cb519b9001602d815f008a022433287790dfe198c3bb865907a60f5c04d809500a20d741bc8c4f1a860e9c1d18565000a30ea1aec05b02be011404486650ef21bfc34f86730cc61ddc32883db07ae0f4c028896d1a860d741d1496d80b6057c02280890cca1de4339805100ee25b41648a9f823e02ec07b496d80b6057c02280890cce1d9c37a8a4118de149c8a2896d22f2074c66141c380a2016c02281c3153e326c63c8d3319b234ac0b08fdd1a5a164c69380890cc619943bb87790ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x1402b91810b76170c1aa85470386016c0228d27011219a43ac872d01860ba46758ccf096634fc2168ce88967026c1e48c630642337a174c05100ae16ec2e183550a8e070c02d80451a4e022433387670d22198c3bb86b3018607541748065208e099c0fc8a2503ea0a540c081be85d30d5467f90e30a4e2a041728bd080f307dc03c81f283cf011404486670ece1a4433187770d66075487c41c382be0564652405783861644061804b00a2338c02b8d2e83871644061804b19c633e4697824100ca094c0fb81f302be01e60c081f900f1030e025800500a201dc68680c30386344c0f38d0721360f2c1738ced0aca25241c8805316310b9e12890ec83cf42246688d130c3a170c2dd861906aa149c2a38bcd1502251c0e981e703be15940f28d09138e423411541e799da094462d40c380960014686805b008a340c0af81c31a260914044866b0e5e1d6c0618d070796340c68982451a7e344408bc62d0b0e0e4428f836a81870014681815f0386012c02880c31a1a045c1e68d3e8187452406141c3800a012c2c88d0c8187079c676404b80960edc1dd83b5193611fc81e405783aa0ba2025c3df000a1864025859e8007075402b400180b6011404486650ef219cc02880250002000c013811b00f2315c09681f900f901e602d80450112199c3b3869100a207548249191037d012e025807700f2096417d80c31aca0a9c65440c3800a030c0e1878921de08d42928cdc838701dc12c82fb052a016c02283db07b233746a581d5046a058483c808921c233d2061cd0707b214942a28789102e33b203cc04b000a014402d80450ec601e48a48d6519120f6c1ea83d91482350c6958cf5011219943bc86730d3e1bfc0e1407980961d8c03b880f05ce012c3b1880f000a016c02280c31a56336429281d5046a33c40c38c730b1a024c046904703f207f40fd8c47197e00ec03c40c380961d8c2be800500a2016c0228607046e022433287790ce612cc1648a83150e047c00380c301821b7454084f50bc214a43a5d1970e951b7629c8c7319b912ce002805b008a012c3b182370112199c3b38691101e12cc67a86dd0a720dbc1bf8367064a33ca259c2530a4a163428f84b2901f014402d8045012a026c1ed83d914823374695824103aa022433186670eee1d9c3598691208e099c0fc8a2503e60a548268cf48ec715f4002805100b601143038d031a0e057c7ee83d90a4a34242a28ced2296334431b818715062a1c63980890ace2a0433285e10ef214a4339874b023e1dfc06180c10ec5012e1ef80050c32012c2cf411786aa16ec2e185471a0633446898d11022318b42938bd08097045c1bc80510c0e15f402582dd04b216342a7854d163a3ef458d404b822e359403b82e706f2001402d8077008a04448be80890cc6199433387770ef21d9c32886730d22079c02582c919b2075465c904c8097014402d80451492047c00080550aae012c54241e780b60114002917d011219943bc867303be014403b914b153d044600281e7022218dc11a8cd88223079c08b837900b6011404486dd22e2094c8c181108dbb016c02280890cce1d9c34886650ef219cc33187770d6619440288ccf19e2075402a80010006047c0df82df04cd079e0028d0319da45c436e411787be001430c859f022e026c03b83db03ce469452041e7822e026c03b91a506f2001402d804503ce0f5408b9149000a014402d804519e233b467b823709a1045e1ef80050c32045c2cf42eb9a4e0bac82d41178136001403b804507b6045c0418161148233a468882f905f6075417e829507523f5467e43a9813602540fb81f3030207e483a411787b6026c002805b00ee011408b82fb052a0ea46748d1103aa08d404490e110210ea6002880f03be0ea48778817847633421d4c80f00ee026c08b82fb052a0be417e83d5000a016c02280890cce1d9c3488817075242c466f43a980b6011404486670ece1bd433287790dfe198c3bb870706f2014419091790752147c84981e507ca131c63c481781364184680480f813601dc08b82f905fa0254002805b101e07dc00e90389023026c04a807705f20bf440781f303f20f5402280890cce1d9c37a86911022424c824851f03aa45e466f481180ee026c17d8295012a334462d81d3213d203e0228ced199e08d40ea8c6685d30b24478411787aa026c04a8379000a016c02282e9022e07dc0c686dd19b2340c65f823503aa00a40f646dd87be0014028805b008a18dc85c84d181120c8426842e986f2001402d804503cf45f48094117800a014402d8077008a33b46788237011219943bc8673022d0016028807704b600148a4824903ce0ecc17486dd1aae203c69a83c10d3a02e404e88170b022042407d16300a201dc1d687c7a04a18ca36ec2e9076609241aa83bd0d3a471c2ca86f68d3b43346a742e987660edc1dd83b5207a15144f041e7800a092403b82e9000a092403b91a50d3a079c00282492292096c02880770db6355c4078bc30dba1f1a407cd2f1a6a02e48e38c4d01391f1e67f8cf119f218b405c881701391b6e81b86db0f8e203c6368c65075931b669783cb1a553196164862d150d203e36d8d5d079635323e3ccf9079633d236dc3cf07b2351a34ec69d000a01dc12491a48d3b079c00282492292014402d8077008a1a742c9898d0112) (ReplayFast.packedGroup 6 0x7a604d8095000244e403b83cd15360f4c6488d4f0256159400e81f719f1070e028809b000201dc0e191c7206232420e1c0010096164c69390310766026c04a8001227232546408c8f21ea017c8a2848303ee31fc61c8181014232c2028c5930002070c028804b03fe452489181e883ff00040e180510096164c69381e880a3026c04a8001227201dc627902507a601442b28d4283d340c405683b3013602540009139008a323464a8fdd21ea323c8a2848303e6017c63f8c3903f2022401490a500dd070e2c9903106f202b41d9809b000244e40228607192a09140e191492116320c87a85630abe0f4c0258c93011218b433186670cd21ddc3b387590e0e1bd439686d903fe12e425d82c7099610c42178fc68387000464a824506f202b41d991391902149c0f490f507a6070a0f4c001008a45142418c7f1872074c37841c380023254640852706aa16ec2e18547048a02b41ef83b3008a012c1ee8c930c5a207c04486670ece1bd465b405780c6049c09580c700ae0272043c0a9015a32b202bc0b502a901460008077191a33d4850812a8097058c8188c92800b017c1bc80452025000e022805f0d1a45e2000c001015202ac64f8003000202a42e34003800202ac0548c9f00a2000405580a1015a000c2ce8d0d1a5e357480782c918ca2a0c6ac85651a9e0f4c34e400380960f3c2ca8001015601dc02880ad00060014681404b800202b405080ab00a23434697900f000b0b24478804f0003014403b800500020ecc04380570096416c84480c303d20f1486b82e7193207540e1405780020014028861d00ae012c061826705922a0c5438581062632cc14cc2ff1469099e000804b20fe3f74319404b8b220004025807704ce351c7ee8d4f077e42ea133c00100960ef41e18d4f1886356202bc001000a014403b805722c6030c13383c507821f1c84b42678c3a34d467f8065225233ac1898cb303aa0bfc48241e98002012c6ae83c10c663f746a740c3a13a344a02bc0010016015c31f83bf08fe33f202bc3c30c8e310c67e400b876645c4292895e80073434676825321d9000600280510186000402b905b21120bac0058003038701142e185bb11e2252c4a4857f03ca1594349894680170014000805721120bac82d80c30096014403b85c30b76002c0e182e7199e07544a589490afe251c2a383550c7618fa0e1c04b01860004005800500ae4224175905b00b601141e681c30112058414c41c380ee000404d82fb052a0be417e804b0186002c1e5800500ae422417591b9022e12cc66e4117808a07541d4400b99f2094400540578002012c03b825905f6015c2c882b519c5015e0618057046601dc000807984b20bec14a82f905fa01d6022919880af000412c80c300961644005c07705f60a5417c82fd008a33e40329129037207dc67181f90302075411a90748003030c025800500a2016c03b8045038600048a48c89011219943bc86730d3e1bfc02b807900ea045c6978d351a563f7469683a10aca4584004800b023607ac09681f903fa311c05b807a822f1b6c64481c300b60b2454187db023e04748c08007017a04b40f481f903fa07ec866811718ca159466d83ac80eb01e402b804b0386016c02280c3000a00048a48c89011219943bc86ff00a201d46978d35194e470c696407580f2015c0e1805b008a030c00280012292322404486650ef21bfc34f867300a201dc16487db023e04740048007017a04b40f481f903fa07ec8c08075022e3194386411798f6315c666803f0a8901d602882c90fb62a1c02d808f079a0f2423c91650c5a01d463d803f199901e6000914900f233ba07ac391213101e6000914919e20014028861d055a2894189918e80af012c0e1805b008a030c00280012292322404486650ef21a7c339825700f203d402b8d2e81eb012c028805b05921f6c08f811d000e02f409681e903f207f40fd859118ea314c6638d65007e023c03a407984ae452467c8057879e45a2000c04b0386030c028805b008a015c69380890cca199c3bc87670ce61bfc34882e9000201e46978d2b19b234d47ee81d51a5a429c8b0851f063a0e24694407980a2012c0ef86db1a4e0b2454190cd00f2436c67540798386016c02882c9023e02ec03b804503aa03d4826400185d2012c0e1805b008a015c69380890cc61ddc32880c3000234bc6958c6d19b233c40ea8079071234a4015876280f3019428f842c80030ba402581c300b6011402b8d27011219ac397875b000233ac66e8ccb19c60f2c08b8ce880030ba40e1805b008a015c69380890cc61ddc35980c300a2075436e806500f2161c04d851f0002252c2bf8a8305c2099a000c0c303aa016c02280890cc61ddc3288d4d00021d8e02a836f06d51b76174805701860014028861d19fe18fc1cf8c6f075a18b418991b51939161e03280890cc61ddc3598a37209e0a540c08a2503ea07e4130407980ca01e406142e98386016c02280571a4e022433387670d2219943bc869f0ce6198c3bb8651018600141aa918105d2161c1648cd91a6a075429390a68b0f16ec2e18547000a014402d8a83150e1f6c08f811d1502001c05e812d0afe07a463d912d03f207f40208c570a8b02dc03a42e980ae349c0e180c300b601141748cd919e234d40ea80650a4e10b6827818103ea07e482342e980a2)) (q (ReplayFast.packedGroup 6 0x18f400644cb8c72003225dc04712d903d61e580f48967182487b44af80ca3faa241c03f1fbd01f6030807c875f019c1d741f780ca07da0f8c06503e107ce03281f283eb01940fa44258baa109203dc06100f512062e9851c8857175421544278baa109a211c5d5084510a62ea842888ff1744302412580c60492091c063024504a603181288097057c025447980021e72218c32d1f9d10b60008c308763000461643ad800230a21d4c00118450e860008c1e87130004605435d800230221aac00118090bae0008bfc85d300045fc42e784b243c2163c6c10ebe1aba15ac1d522e5053e16a8226829b053c314814c84c308dc05782ff04c10a5e02e815f05920a5c08c4299896212bc88582ee852f07bc351867484cf12b44db42638dbe1c120ffc08918c2002a0bcc00d22421a52044c001182d002e818800b010901e612b80568017000460d800b00f2187418980888257022c061c08f098902268a48001181e304c0958c0480f3020c088859300164524845815f229226340008c33181e0f042b282c90fc231c43bc86650112167403c40b980ca3f12005c0850016020a03fc0011865002e08880b902da187403f8313001607fc6688c9f0186344c688804702f102e603f800b038607fc2628619017107fe30e807f0626002c0008c33180a12fc61882ff0c5a2b620f4c0650c3a186483681f282f318dc0af805b090a18b456c817b02f212e404491150e5902e61e6859e801701fc05c806504a607cc0fb818d03f2002c31b815f00b6070c0008c0b180a432c869804705fe4122088c001184902e605c816d0221070e0008c1282570b2417f8a32817302e41e784c50221045e33480888223187403f83130002303c6098c05097e0b2414c40b98002303c164810f017101fe0008c010002306c0008c250b2601fc0b680010c3a186c61984bf186230146328c0f0906054c61d8bf88173186c2748001097e30c46148c0509a629f203fc07f010b0004600407f80fe020e0008c1a80ff016c2c9807f00ca091c0f981f9090645140af8085017200040418c24817302e41e5809c8107000461983c11816011c041408580fe01941239145090607cc0fc859300b6057c37b90ab01060214043c0b9152d02162dd85c30a8e00046058c33184612fc0888c30810700046058c2918122fe4120802f014e01be8a9806e80ff01dc2c9916b0002170c2dd8c0b1836309461982c90aca2a0c25f90250a8e14846114079800230140588c2880ef00046074051813a001600b80f6800301dc0029185206204ac0338051010e01fc0418005000201dc6408c8500f2320c12882f905f607dc17e82950042045c1d8407980a200046428c8103aa04ac7ee8c8d073e021c042807f0106001489c80450b8616ec03c905b0a8e42f484088d1214e41c4322908d06f2324203cc08700fe020c002807700f104ae8188051010e01fc0418005000201dc0228c81190a07540958065037209440fb81f905f20bec0c0907a82570004043807f0106001403b81c300f2320a043d03100ee04ac00281ff03d2021a0ffc00500ee02a4056852322cd021e818812b00a23f740028001008a170c2dd8c81191a32140ea8235010e416c2a383c50a4e42543d99078825740c4002812b00ee07a612a82fb054e0004643412b825640c4054800118f904ae0959031000a01dc11882f90002320411a90fb190904ae8188051000a0b740008c85191e320409583c1076a29ec648412b83aa0004647805f000a01dc022808920f2199c0e18c830ece096434890bf05f50146002800100ee092c17c830b1189001600088e700a2001486a80770256079e08a801f01ed04ae30c90d0810f3f740008077008a0f548b88115003e0c9c8138c8b190a3234640908b00560dd405581d500aa19443bb866301120edc2c88c90800b00140958087000a01446939031000201dc64a81c3190a323c6468c8100be0f040f390250095079e05580450112198c3bb86b303aa02ac0329039003a07d40fc8262810f0014043812ba29240c40e1408780a20014693903106aa16ec2e185470dee000464a81c3191e3204043815b18f9021e293805f000232140ea80ab187a324c316895a800b00146b28051000a021c8188637000201dc6478c81098a000464685251906061c89c85610ace017c64281d501560114303804b19263174827808903ce199c3b38691208e41340f285e9052e2a1c24084771f8d021e81880050002323c0288001190a01dc2628001077a017c11b80ab008a012c04486630eee1c1c2c88c9106f20f8a002c0512062001202bc53b0395001600083db00960f3c04383d9076632146478c91191a08dc00240518002239c2c9807700a204ac8a4824900ae43340e1412b80a2000403b81e903fe019c7ee83b1191a007c09541ff8b26014481880771896070a0f4c05100ee13142dd85930b860d542a38d2700a2000403b8045009607a41cf80670762007c18c8327204e322c64a8c93217a0dd41e2862d06c2207c37a87670cce02240508087211a30e20f4c59300a207a4818800100ee32441ae81c283d3164c000804b1a4e40c405683550dee000464a8c81191e149c00140578c3a186c02b41c3800245aa028c0510386026c2c991492062000489c8077192232548e390f48387000402881e9038640c464883cb1919) (ReplayFast.packedGroup 6 0x31fc2c24cb5869200fc2404cb382f6203c2fe48938c6e1aea33cc0db01be224a09dc67902752a0619d8a81081616bc2d9850f19120a3a540c7170e3618e43328a8099630cec636c4f30a1116962d285a718d932b625184e88ebb189c31281530eba0542655c49509561222654c03d00f9329e6de8f2306ea3c9221ac71d0869037624f80dd18dd32961018e449947155c23647df8bba1f7a64fc0db21fd32763b585f8993739b472d81311c0932661478c938cca1dd42fd4c9188c6108a645c50b191318e43604c8784f6036c1474c8584f60a3a63cc2d700c2018c63c4c7f8b8e253a63ece69026237f263dc6bd21e531e6251815298eb114c639c3f3081131c62f5829c98df0fc4220840898db1024633c28f18cb199438d476f80c2005c00780630ede0532298c5310b9d318e2a286390a1131760078019036d31363078560989731346258e6f026638d2364c6c90f1d31366268eaa8c9b19343ba4c5b84fa064262bc4ab0915314e09a812f1c4d313e3148316989b397409a8e1e989704bc0988e06988f04cc71e468d8d1a0d7a61ec24f0326072a61dc249206530e635e856104120a4a619c6090ae615fc814419b8ae607943bd86cd059906660cc819b0b9d30c637a82d920ed30b602f83bf0ce5135601c8c2c899f30c426784d51dc130c67cc84d31dbd30b605a8215218930a62f08630984b3dc41bf8f8098473a5c1bf8e92983f0f641b546e386061b8437186bd0eda3eca3d1c7a30ed1306e7e085f8982f0b0423f4c13804e01b2607c485074501be0fe806e981700fc0764c098086008a602c4fd0be2173a600c165019a03f254bc3d1152d2ff605a90c497f33fcc3714bcd979a0c5a5e8cfb90c5d2f363a784ec978713c42854b1987e210ec2044ad989e2415a54fc6470f252a6e250862a81e3128421140eb81e200440754a97865a0d9a33fc67f0ea92a0614885b10a1d29f62bb862a94f717441a9c2d90af218aa1a5c34b002a0d4a520c04306a528de01e83270699158e3208562944b12ac24a84d893c315c43ce4491896212424e3c2e105a10d161a2842a8d5318dc35446d1928e1b447f990fe931b1c9c4b6c76d0bf1257e2d9828e92b710fc80f494780b601743d9493f8672108a473c279051d1236255848c85a716cc16948c58bb217ea40fc25105f1205e2c08708902313ec27c802284e709ac1394789892e1e22407d12b06051f861fa8490827b038409e47df887e1e2a3edc5670b4217ea3e3c2710b3d1ece13e82d28f3b017c02e856c8f1744642fd456d89e615b23c4c3f3091d1e1e00881b087170c941c583648e971d2c2954785807a41da177c2c905dd02962e981b680df0294018806e8f07128c0aa478182ca049a3bfc03d2189150e0b580f689870f3426145418a82150c2e7477d894a18aa198c331065e173a3bcc05d047a419a2dac5b500191dde1e583668edf03b425281528ecf009c3a14765858e08323b1c01d01cd1d86186862a8ebf154c162475d807243123adc4950a75166e2cd862a8eb3026c1f6474d816a00ec3a6475185b215e4116474f849605bc043474d843a431233ac18503d619d40d5474986360d7a173c16b05cd1d0e03690c10d051d061eb836c8e730f5c1b5473782d61ba2397cfa9078e3e9a350c02701421a82396c27d05991ca61e583648e430f2c1f642238b2e18aa110c223044218aa38fc021069d1c662e8862a8e1f0c941b6470d807641da114c5230d750896114862704491c167e8850e8a4b190c29246ff82d603ea37ec03b0df702dc83b46f78a3606ca37ac0b721891bc619283508d4301ac32f81ea865708cc350432986560ca42e746ef85361b1c35d46eb846607ec350c185212207aa33ac6750d411ba606280f68dcf14ec7f990f28dbf0e4c1b5406f80b201ba36ec047209d1b6e0238a368c9f182432745838486160a001c3bd000501d611a8074852f08f414b46d980ba450a36ac0ad0fbd1b1611b91728d63017c65346af80924392355c6091f791a8e01f8fd88d3f0edc8c9469d80b224fa25fc60f1fad000600084be8d2b00fc0d846938c1240ba348c60920151a2e046908280ab011402a456d8c1615b22b5c60b0ad515a6305856889231834248448d8c1a1232244c60d0911046602d8118837f011c0df41eb80ba07aa08dc05b0235047e02d811e86c301241b0406b80b201aa1d2c05f07490d7e024835e86c701241b1411d80b604720e2c0470389070602381c08747017c1d1406d80b201b20f7c05d03dd18be304862e859b183c166448f8c1a123a245c60d09150b4e30782d285a3183c16842cf8c1e0b3a318c6090c6118d630486348d131dbc3a646878ede1c7a33fc76f0e8115863bf85608cfb1dfc355451d8ece147233ac7670d1119ce3bb903e8cd71ddc37e46698dd21b9a333c6e90da9199637486c48cc71ba435846518dd219fa323c7390e6d191639c87288c871ce439046418e721c6231fc7390cf918f63af874e8c771d7c37d46398ebe1d0a291c78b0a4518de3c587508c671e2c3a446178dbe1d72302c6df0ddd171e397875a8b6b1cbc34543f78eb20fda2cac7590e59161e3ac868689971de426545818ef21baa2b3c7870c2d158e3c286168ac31df430b45458f06185a29dc7810c2d14963b285b48a471d842da43f78e1e0fda006c64300191486320800c8a3b))) (q (q (ReplayFast.packedGroup 6 0x125c24d8b4e9793125c24d8bc89d0f037c2d24e799cf23a1c2938e7e881f319c207509d895a18ba7e7c4f50afe3f3a84dc43f08aa2c2a684cd091f6d42666338c6ea12f10e43c5509584f6424e84986c10519424e27986390a1542461ef857d0b3d423e0d38c7f84f60a32199c33318fd422e0d386091acf359c2b350818ae2420219ac021002a0cd2841c4f50afe15a25b3cb670aea26aa840c573134d41fe06a85a4866b0cd41938e34a0fb12042aa834ca0f703842d2502fa05e21f424e8b34a05f126c24f8882a017322414845a58b4a40ba436d00b10d941e60e88300a0eb15c45ad506d8ae22da2835c5db0bf141a607085a52099419e31683009fb30f247ec505b834a2f0a82bc3c90229414e36186650c82159c2d5840c92bf257c2064cf5895a33d458c50519fa2142a684c27b1a11413e12c859ea09b32ac2fd4fa58afe3e92824d0150bf9410e2568ba0927f10e449f47b382261eca64ac5dd1929410600e801f03ee026c08a47fd812e02643fe503f803e0054076503d81aa0a3a81cc27b052140de06f828e8adb15c42b64cbb858a32ea2f2c5e505c618c264ec60b09ea176c8cb8c9ca007400c3964c5b8c1e316a7fcc2e1220e3fe43964ffd9ffa1e223fec7fd03ed3ef67de878e961f10fc22a8b0ea00b4014318502f8bf61dac667c6bd0e26333a814c5b308113eee68485fc92db18247dd47558bb225b43aa4d3f8ac214ec3b58ff31a7e17e2812c4b1175940860bb813e8ac7158c206501b8c06369a7d2c4b106b63e92611cc231b01403e7f98292a01706f414f4ff1895612b45bc4cab9a361daa4c6c3f3195617644c648af81c222ba5f8cbd717e22cbc5df835b09523e827f5c4ab1a95256e1f8895a984b30946ed4fdf802a06da7ecc3d50b3d3f5e137822e8e6b1cd42fe4fd58f66400c87947a38f4617ea7e7c35b0a51256e07085dd12b53f1e332828e9f8b06bc2404fbd8eda441a7ddc561224d12fe17084be9f67113c2288b2a9f5f103c751cc6505253a86227845108762c42545ca8b0afe2a426bdce771d42134c7514ccf92be1022659c6090bb21e2a658d1190bf93256222878a8e070f04381425f8466097a648c45f19651de60af877885df08f41774003815a000a03ac0ab00e9323e24d8cce991b011c6bd4c75892e31d208fc161023d320e2b88cb089230fd4248448d892a123236cc23d0db11b1605786c48d630ef435846af847e1aba151c4a1192106560ca82a287470ed41d14c8182d64612348c2e30d212c6624d8b18986302dc618469d81421a72345c0b50d151fe602d805f191e3f74646805d190645246409171192a170c2dd87f882cf04a400f8127013204540b3800a8e1714d43854fa982d204923fec02102291fe629385470ff51ef61eb838a8f3b10a406a82928d5315dc3fc85790ade016402e87bd034e1ff410786a90f3931be06f8c6e9f4f119423f4f99834615d45e14f6f8492073a78ec01d002206da151c2a303993bb60c581cc9dc31dcc80d4eb3816e01ea757c3db02de1302353c1870d4d03be01f80ee9c4f125c24f8880988f389c6238eb29d57128421245e78bce17742f18bf09c8b0cec48841bf830609040df44ff89fe008a6c6c5d91c890e8e18e83a299d314e465f44af832612ba666cce903aa3632423c0cd20a1205e40b81a1034a211a40bc825034e20e21a9c4a306a51c2e2de85b90b8617240cb824903950f861be8031014e0edc18d8817199a1bcc85785810e160cf422983e0902f0df401880a70882111c19e881707c139be2208447089a2e420e0c5270381101e24b83f3080d39167dd862e85430aac15085ce89c7138c3154e3583621202714c5d50ba211aa713c135025e38a2711c0890c55373e1708d4a9b1b074c77b4d7b80ba061c2654d798b9210a26b6c7710bf935ae0f28fae9acf19941494d659b023a541bc8e969abb35746ea83811ed535761bd83731ba535662ee85fa9aaf405c2fc4d53894e139a6a8c3791f01353e1c18f769a9b167427646dd830e1b72288c575034e0a4c64485109a971e8c8834d47a18e32126a1d0e900ed350624b8c729927324c87f4d3f8b4e0a3a69dc6bd190934ce28d8d7a9a5f17dc29187689a5b1b0434d81da852f061c14b4d2989e615c42854d2789e21422691cd2303a6075c79d859d1e3d348e7778f1303aa167477c4d1b8d7a0a4a68cc3751edd345668a8eaf026638e268ac135025e388a53ec5d314f9344e2ec862e9a230b8480c4d0d86420e8a684c76b1a0f1af41464d03834a43ca680d1370bf933fe67f8d791ad204c46bb4cff99fe35b40998d8c99ff04d40978d6a99fb069c2ba851099f733bc6ea4cf98d7e43fa67ac7130e6633ce24d84d899e30b54138831699df0de41bf8f6a99db15ec3154ceb81be103a674ceed03ae3c72114c2290519339e0e881d31b9d338e644828c97a32f443984cdf8cd21e5266ec6bd051d336e63290fe99b307540e98ef499a307547ab45258bce14948084ccf81be2c62666c31b06e60d7a665c1830383090c0e04cc781da039c661c4a50845330600a801b00423ed42134cbf87b20d9a10bc193042e12ba65bc32702291c0e1d285850b8e1c0a08fc485023d31fe19a85ce8d4f08ec0e2461781a203f212fc0490a4e017c2b2818704be070430b869684bf097c0f586a70c2f185c2c2425f84be) (ReplayFast.packedGroup 6 0x6844ae81e511f1373e0d088fe97fb2fcc0f28aa093a300f47b48bfd13a12776170864892eb25d46c64289850e0a22365c6cb0c5527467b4899d0aee47642cf499d807a1bd24c3c99b139e113c4da4975930e373c4ba857f12ed26264ce89e292f725ec4e88987239a277c2bf89da930f261c4c449d19b1a26b24bdc97b13a2278c4ee91370c1e2e3485451d99ed200f486291bf811a023c2c649c984fa32724c8c9911d7d27064e889c909522702596cb2d237d3da628d8f6885130a2401151d7879a0fb28eac2e305ca23aa54cc25703951b2e365800a8c6b18bc31a85e115320b845724f699ed20c9c1d751b3a34e458e16280889ed33da425282d90aee174c1628e229ed30b642bb85d31ed2458c8bfc1ff0c55458e01e834d00420b6411381f7012e3f8407b4ff1a1b22f8c2568ba697073fc45c14f69894646ca75fd16322fe2e42001cf811efe3cac7b48f791bb63e1c75f82430a4e057c00151d3844e167c3ac81f6a3a309f451d51cf82d60be28e6cd8d1a962a36170865a947b0fb42cf4a3b947a15fc51d4a8b95162a3232dc65b14c1472e54e857f15312cb60eb81d11b792b065608b2ca3930fd42589010a13712947da802301c610925f8d1cb2392426a5efcbf117cd2f3e31a8c29179e12ac5ef4ac394ca2ddc13e8fba95532aa45558ac5089e2b72554cac308aa114455451cb965e2e742278be6a39311542288b20a38f115452351c585c20b325c1cb7b09622e0a8c1c4532305470625684ab127146fe78d8cd91b950a2e1458328a37b010407651b78bde46da8ddc4a30e31032606480cb0b9d46e606f8cf4a36f0a2415e51b5a04e0532801d0f305c2400a35fc6bf21e546ce0a5846b1d420b1476c51af8be6173a8d5c4ab16ad46a617086aa9db3376c76c80ff1d31469e251862a9f7b3ef46894995936e112c4ca4441a34e115c22051a79702112c58350ada15a2cfa596cb2d15892b0622c8ac0888311045894acf955a11245675023834e322a560c44d15812c16582845708822c42596c44115992676811899c961f2cb42248bbc8453177c11449919322115421f8992932326c4224899096072c3c581844916f92a96552844915812c165bf844b160943ee0d390fa977317845dc4f119de63c442b28f168ad313cc2b451a5892e2cea8d1c3f307e22b1a8d0c3e709d9122e245877aa33f0e9c384519d96ae125c59e5157894a109287bc44d1755424e25584d89a5f02f48ab49b98ae2424a27fd0f70a1513f627e84fe927f12c44dc47a38bb21e8a287cd2f0a1510d621a87688453069c2ba822907de069c2ef827b051a1b0433286390eea143c49f85fa9adb014c6d9467d8cfa1b82335c5750ae2277a32cc66b0cb134be31c8d6c9793177c69744b7822e165425b422984f608a25c9cbc9172540de13d9036a1ab069486a4b8d893612545c64ba9975212a463a8b8097532ea46478b8ca33704340a8519988a6037c814c53b03221c548144bd197a21362133c4ab04cd44962559124930f15fc4c346ad834e1ab41075095834a42527e8c60b1fa1464e8048bf997f20a3a8c8c29321031af43374b67a1022d9a633c0df18cd463e0a88153230b00e4076518388ba111c57e518188ae1104585517f88ba2c128bec09907d9446606880f8a1fb43f47d64755a2321d52245cffb09153fbe1fa84a91fdd426606f909898eb037c63a517ba22a32c28bcd16d196545de22c8e86a2eb1c9462b509f82f60c123e3d09f0f8d45ce2ef911aa2df2cec2b9899ea287004c010834ca22b182c88a47db8fb619948a1828ca2db2d542b989a298af0fcc62b516b96be15cc4d2516989562602770c6411dc1459e306860b171128562ef85db1429458e2299162a1372e4c22d8b06853709ec2ef829a9587426c561516584ba0c0284dc45b15492f8e58f8be717c62ebc5ef835b0afe3e8a750d09b1d42117c7378b7ea137459484d9162a2cb2dec5c8844915fd458e58f843d175d45862ec85df0bb628ba71ac021002a13e471a515b88e6108a8a6c44d08c22c2a7c6cedd1f1a134c7c7514b8c1a182c5e947db8eea1f6a8a1c5ad0b4e1e2a89cc5dd0bbe286289bcb750ae626ba896c44508b62c4a894cb730ae626b2893c4390855403e1f785b3201d44962568ac6a247068414651218962344a88cd10712da1da47dc847788ee429a81ec4ad088a3632807d03d08511ab680786aca22b18243068bd4a227068463f50ed8dc20c1209fc17721da04fa67ac43b19e9442e256901ca207080c14950fd8d0e1c9a87dd10721f33f0c3b585b11a0d43de2d38ce2a1eb32ac2fe50f182e604e2877c445169143b633d86511fe6159c2d6828ea1d332245e1448987ea1222821c4ab2085439e0d389aea1cb069c0d288cea1c7155423950e18956429a86dc1a7034a235286cc4b109562eba86bc053021543560d388cc9f833f042fb50d180820d3a3aac7552105430e06a8c8492a327440d0895096e317642ed8b70932f265c22489b8a17b06844a64c8b99160a4a3e3d0bd16650cd62bb90cd075e0f241ea87c7066942fe2bc87c68c9319242fc4c1b8ae2306c63650bd892a2cd285dc6391f31231e0d381a5118d42e624b8b509fa33f4463650b181be10227d8c6651f6142b624b8b58a153176c3c550a78afe17843174d2f84f634ba852c4b1175542867ec90cca13f)) (q (ReplayFast.packedGroup 6 0x7d405e8ea1061607d417d859f016e0fb404d809920bd0bee18582dd05fa2a643bb825901320bec23582950d26192c5b146938afa1a4c4e840bd85fa0c4c2c9870b05860a5405e825f97e2264412f8ebe817b11d405e897b0dc644543bd913719621aba3bdc6b512ba26b235ad1150c6a441c3b587250bb208f43c5916f22da16943bd8c568c6b45ac65940bd9de63bbc7888e831d6a02f478440758aee0b5c2e9862b0b8602242408a37001601d4150c1d902a106c60dc8d4280eb28dc0058fe120b900d600180750946146c01a80c5181501d628d800305ae15dc2e98075029618ac23a8ea1076101d62a4800305ae174c03a80350c3606c41388cf10626145415082c284cb09f480041b18aee18d201ad15100760b5c17e85770ba618ac1d0808900ee0bac01a8ac3036207e413883350386002c0888233210e0c741c481512196417413280bb191a1ad2561c2d702a225d6010801d204e417404c82f1822a002a03ac54900060b5c2bb863500e233c48a885770a9218d4138831305ba174c2e2862b09260fbc17e8061058611d414a82f105e6421c4ba8bf116c6192c85f91d70e4201d2325cbf108ea163475783d900eb01d45ef85fd0c962ea24bac47504e2152417e89751d7e02744e890bf23ae1c847f8807493a30f6c33a807492eb441c6a5876b0e263a848588b828c6b00ec31a4543885216fc2e683fb1f6a062c110c5430579000e4ba8003094a27442bb85d3158610a411085c909012b0e0a491b2844300ec2e98975000612944e884290b8a088437a84e902564312547c4a522b528fe7da915a92eb174c4e880030aee25d423984a5084628ee2e2862a92eb000c25289d1029211cc2154675a1b22e9c2568bc6804b09f40cd4003804a000c21c83f3094613b42f3c3e702da13121f9c4a309cd000e012800313a215242bb867509020fcc5bb9137215a45ea1f9d11509de28ec4ba91290bce2a3c56b8aab147e2b945628acd07e609f42924a8fa33a47843274a3b8946129c23884e68bcf179c5dc4975a22a17648838d4b1f7a25d43b5865b05c228ec8e881a1232e468c4804a8b847a1dea4c1c30103f63fe24bdcdc91d1a03fc767477b859234ba3bbc2590b190d9e1eb83668dc73b7474e80ff1bc51b2e7a8862d1e9d048609081508d5f2ff44f14025804a19d601d80030a9215dc31ac6f5218a0a5e05a8f68804b000c2a486af004a034e55491e701a6373c4bd40d3a3be06848b48982804b152400182970d5e034c3e385030aee27442a48003052e120427d80250d5d034e12d80b50b2609dc1258ea101360d9c04b84c108d618d45f191ab01a518d688391cd0eea19a483390031f2100961d781f50d96167c05b86f507da475c012809b01320be40e58ea10c6a19d423581ea8ceb18b41628f671e8a2cb47a98efb0aca08fc33a46cb8afa3a8431ad1150d9644a43bd8fb90c6a2f3c1708a8e8d97473480186928d5f000c2afcbf1171a0ff688a913719622dda1eec2e106050aae8f69164852f000c4e885771c6901d66fa8f4f1ec601d479e425f960615cc4b641eb9dd23e3c17f8f6281a7298c1708f8e817b02f414b400393a215242bb85d303f20b6437180030946469c2e18481075e086410e86cb0222002c03b859f038601fc17a908904661ddc2b2829507120ea40c386af216e07aa001cea101a6145437180d3075e13ec03882d90a9201842bb85d304be089c135859d0b2645fc385814708d60da425e83dd013a0b140b5800284bf01c416c821503ee094c8e940d39d4215dc4e88481035a1b8c2a485d315160da410e8219033a0ebc3e382ab07fa157c76082d904be034a155c7c708d60ec41d785cf05563b042af42ab8be62b0c8f3846b07620b648e68fbb20061aac12f82230555097e038814704bd2a2e2bb89d109020674371854906d209e47a546e385b215dc2e991b31d4215dc27c89d10902086410e819d003e0b642a48f310dc631cc76085b30f8e17f43b587131586479c8e6836b17060264204902701aa0542371c57713a2152427c8481033a086410e8f888557129c13e86e31516134c7c682ab1f013e26798801f05b23d2c76085b30f8e17f4561876b23ce1c4c8e68b83081203540a88f5d82ca409a7a5c7c70abd3cc60388493028e42848f180210abe097c760c27d14c52f7e25e8bde84bf11ac56191e7239a400c355857d078e167c1f6809b0132072c17c8f891eba3cc47608f8b1e963b740ac825ea0070b8452b84ad14b5157e23591151586479c7dd828d0d7619947dc856723d215f48e58be305c2400c259855f177528ee2fe8d8d0ed61af48798a3aa3c7307c390859e98e71f1c88a8ac323ce478c8f5810d02a203547dd91cb21e6400c0c886c30abe19045cd8c7317a51afe17086bea3db31ec37051eb9f7612fc8e551e994c643cc17086bb1f722f3a8f3cabd23cb441c3b586bd21e628ca8f1cfbb051a1aec7dc8bcf23c30b8453151df920e12ac48249d18a9227428eec5f10512173a8eac2e113c92a3e54784ad14f135b60d08d6c91d323a447d82df121d46560d08fd491b747548ca88da9ea73d1477d81fb1ea52cb65968db319b23baa8edd0f32395453622f914c9f6724b40d08ac29867113c7d98c331651476622d8a44972706848794b8d971a2e4a854c0d10b9d252e49b840712953da68df859e92bb) (ReplayFast.packedGroup 6 0x2c62376c5dd19250cfe376833e946f0a5416146c98bc61b242594a0f99be0f724efc2df059d27760598304859f09f416749db88be1e0a21ac4351ab127462528fec9323183c13e852293131af4307827d0a461584249900e930f36f42938dd4930715ec0dfcd79090105e60c18179037d0bbe0af82ee8ad315c42b4497b8ae231b24bac975040f18441038c3921d925d62b0853b0dc23fcc881830484df135c54f900684d309bc134809c92bb31bc13e8c6681d301047f080e891ab11c4690489388c6139a407c0e121fd1e567fa90fe8f1f203c2fc478d84fa1e0e06d8c988ecb092c82746a197f20f7226cc177093a1362345c0711fad018e031806102a5192e2428d0c83372ef45f284a917a9012e16b8782804b0f241f64003804a0b6402585770ba60b140018089234d000e012800305b21a2c32581ad03361dbc0d784a5147d0ebe1d7800a8d17009416c819b000612941a185770ba6146c117862b075e07fa0cdc54900960b1401282d90aee174c0cd8e22818f05540a980c71815066e02582c5004a0b640fc80030aee04b42518765035a1a2c1088c3b0f1a096c23a85930d422aa45f88ebf033617644ee478d875e433400f8c0b0f191d9616c85770ec91e3604c91b48d433d247bf8f2b1c9e376c7c3823b030e1594350476589b6052e27d814a8d1708ac0fb808d0136094c51e464b8aee08b4117848104d613ec0fb44db845a08bc13581f6804b1524012439f85c24014879402580960094894864b0d15009602584db0eca2b3c0128439073e2c3c4c484ed09ce0f9c162878d03ca131404b827702de07cc79f8f4505fe3b323c6c46114a51d96025802509b610e41cf87650f1908360f2820c8f1b25f447f81a123c91d966a98d4b151a3ef2357caa5087e1154553439f89b61abc5bb912d17c20e7c35ac5db218d1abe025864b229a136e2a484db0f191a2e57489e312c22a84357825d03421d945c944db8096136c325456b83ca2e4c449856a89b7012c00184db118a1dd4334876b0d7a1a2c3c788c50eea19a43b8869b0bb2235435a44db918a1dac367897109b625f2325c7950c950a860e182a105d1254613e847891ab09740d0913d03ba03fc82644dba26609f426d84788f430d6c5df438586b6014c1c24795957a298c170892b05570684155478f85c2260c87946e78c1e1b9a1cfc39f15211e367d989ae8f0f18343078a868eff0d0c1fc84288d971b2c52d477b8ae62982365c49514b11ae60ce90f28d6b23dc47a88f10ae61d5234ac57315751a4e3168efa8d1723143b58a330d7a373c879468983be1cb2327c2e10555192e4bc898b11aa276c4ef82e10bc213d42bf86310f1a1e3c3ca86bd0d1219a487990790a5518d61709164829715dc0a5455f80ea167a26dc10d01aa0532033cf3f194a3bc2011c067004513062608f431c96080477c44c1898207ec1018e46898339040fe8ef288f30b8416741b18386002c0d8835c87fb126c26d439f92a243ca14bc03f02a9097e12381f280eb026c03a4025894a128c75084a30096129424985490049034e045917c804b157c069802505c2298c8e6862d04bd09de04b906280eb023c13b404b800615dc16b804b0946054c0aa829721d6462a025c2d705fa000c2bb85d300ea129431583fd03f209c405e9071045606b4005914903ee45c4820839f1fba1ff47ec90ab046201fc81381c3010611e426083c50ff2437402586b887fb15dc2528296854306e43d081fd00ed0a5e2e982d70c56170c150848105ae054c0aa89750d29097e12f829680eb01d416b80030aee0ff413881ad0c9608aa27cc08d013628f21fec075069a302c03a834d00063d740a6434d803a1e1a03ac2d7000615dc2e980bd00ea18ac23a83b105d20d744c882030402070c03b826d03e50a860a9815500c625d406390eb0082002c011c32700450a5e8b5896c84bf3634255916d12d9066e0cd8a4b08aa29aa0cdc45123b105061d784f9064e120203ac4930aee000c16b80bd0a92050418882dd222a066c5f882a104be261c03a8c331715066e1fe80258336445414b8025135905067508140854345ac4b68b6084bf11448b7896c8283000c0a0857705ae02f424983fc828315dc00182d7017a152417e8141052a11d412f859306260b743bb81b9054e1a4a12fc1410aee000c16b80bd09261524096819b08ea182412f9129135a24ac0d0853b1e2e3fcc8ed425f852a0a5c16e8313097a097a14bcd4b095645e212fc2fd04da0c2c2ce81f31f1a1ad436542598eee0964867414b8026008483e41418aee000c16b80bd092615240cd84930282052c659810d22de41fc0a6419b8c6a2d820a5c141220e32cc3b5916f22ea45b20a0c609135a0504012c075150a00945e9414194c60b9450740bd84e208ba01ac2c319e1000e00182d70aee174c01a84a50c56170c05e8481007a0cd4005814106ba0b5c18581c30362089c1289060828333c434590c4817b000c2e9857705ae00d4252862b011202f415085c5094a050428d8428817b174c2bb82d7094a18ac19a800a80eb44a44d684ab14c6193c2d385e103362fba01ac00305ae15dc09680350a9201d4251814b028e02f401e834d00421b8c2bb899d052e1dfa05ec4930aee152424084f909f61b8c05e846b04be3b62371c271044e192e18982fb84a207da05ec3af0926))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3146414cfd8b3a3472641ccfd04e217446414b258ba6174459281a51231341e2e882c518d133f61388bb899bb0f641b64c3b987a30ec1164cab869634e2652c6f108e234f2624c34b18911bc601e86f09933174c2ea834a991b17540758c83858a328407f8c68912b037c44a4907920e05ec0b9882a920f241c0b8883698fb0b8c8ea4c47802600841a84435988e10d2231c463220931ce250846306891d4603080650ea11a8613e86a098db31f47294c679c5e3a940998e6898b304cc7184c57a22e43ca625c6bd18fd0bb668a82ec987306946da4c339a5a0a42616c1a51956441a609c5790e312ff62b8909497f325ec60d87470b4e3f1a5f8c6150c992fbe2bd83491f892f961168be3816a41da06cc27f01b20a3a5f0c49d0ac108762e9821c97bf17442ea847097ab0de46a44bcf9a0e16c42864bc7815a02ac6854bbd8bbe431c63f49cba1ca42f44e5421d843a06ca146c5b105192ee62e882c518292b3e2ba8ace97530e041c18d38972315c47e84b8d82de139a3c7c5df0f1d2e2e45b80e117211bc62e985d50de12c3e06f8898960706948aa4ae980e208ba3bec5d505b21df2572c5d515af0af40b590a901ed2b3e0d384fe958b36e41bd8f0c8e3f004c38f464d834a13fa132c2e50bbe099432691068c33187430c822703612b0e312862702a528de2ec857521f525be2558d1292d317742548fe890eb1894314822a8f7b00ec37a47678bb2306a3a1cc8308aa3f02342c04108450b367f183f11fed085e17282810599078634281e1042d1bb625284288d0b04d410b4683826a04bc70c468184a607da325c3cb06d5161e24f85608a3b1474099812f1c6d147671081351d590bb61768e0a8a2f0ae46ff44359c2239940988e7685db39cc0988e60857339540988e6a842f38cc0978e1c83c304cc754417f834a06844b4413782fe161c35b4119839e072c157819681af0324073402d894200b420f80a3a2ba139a016c4a1005a13b428b84e6805b04640518137005a131c17e821700b2035c27087bd2062443c0f08d971b26366c02483b705520ab46ca8d8f02b6090482240d788c6128427491310232028c09b802d098e0bf41d580d703c3056432540d7814640c408c8217005a04dc02c82fd098e367c6cb8d9902ba0124190817f0d0a1a0c34090c1185a01ac11881f901ae14740c081e103e2364210bc0ff0231078e22485dd0bee40548914119814604dc17e84a1098e085c27484ed08c611943de82b90232009c325815905d904662508137042e13b42318465057213a42638d870f7a360c1db80490146016417e903122be2b1400e8011003e02ec0ac817f0d061a0483990c10ce604640f1806b005e34cc1a741e3846207e40f18ac2857313a42768439094e01a4025887310f2177443a83f50869085e28b821702b205748188e66842f028c09b80690096085c15c802705fa131c325c74302fd0ae628b84a109ce362c23190311aee0eac3768874842f40c41b79131014604dc17e84c70baa085c0ac817f0d06430415c8c131b050ae617e80a3026e131c2ea821702b205fc34183a70572145c6c583ab0786192c6c242b985fa028c09b84c70baa0ae410b46ed890a361228bc4a109c205b421283fb01ed0ae60ac876702fd085e1b7913105d6028c02c82fd098e35dc7308045004e0dec73284e11cce05741e1817f0d061a04860867300d607e410b8e5d048208f472a84af1cad04de28b836f026e04b409881670baa085e0b586ff01ee0ac415c8011003e42a4289834e826f04dc10b859d0629085e25086ed09ce175409b8517083e0dbc8989031025a04c40b38135014601a402c8e671aee312c730815d0786011402982170ce61acc4b786c51cb1085e11b8241047a396472a8e57042e1d82376c51706de04dc09a8131025a128427086ed084a44c47d48e611aee0dec732496f861a166a0b3c1670109145e28b86ed808204b47ed45178a2e3aac21c846308ca04d45768af90dda290a28bc135026204b4250841109ce3ea46bb81051cc904de25084ed08c6119409b8af9094213b427487bd083e04c409a82eda0622b1209bc135094213b420f82eb08ca13a43de85d512de04dc31582ed025a0c1e0b4812685db04d409880a300d2016417e8e611cc6396c02483b7061a0c1c72c8c4b046e056c08b9109146e0bb209bc96f094213b420f8135026e04c4567856f06722b5c2d185a70bba0a3c36086390a2e14245db4ad78ade128484b84ec90b3004442c4acfa0623162562ce611cc60de46bb496f894213b421c81370c1217644b7856f0f1525be4b78135094213b420f843909d21ef425385d505d636342be859f0ec235924b7c135094213b420f82eb08c610e409b85d5196615bc7e988c50ed618248998c3912dd2b0e0f88d7e916b017402d8e1a90b3007c1a7428b8042007c1454661a01633f2302c6050cc1093e42c8837037a22d20c9c193049e0722554ca3f039e034404b80fc954b073c04b80fa953f0f44196836c90d705ec0b9886a8e171c2c61d84809533011c14f414f8af2053a548c0df19b913fe54885a309fd2a4687c85f8951b038424f85a491271284449462f8bb615fc31744b5896a045a543c62908492a1617983148f2318f43c84a6b8cca43ca525c2d5231507b602281ec947f065c0e6452f837a14ba51ed0ff18ca) (ReplayFast.packedGroup 6 0x13e0408017019a37e402d80d1019e015c61b8c35010e380c124809f009e02b429e8e0a815b37fc02383c5229e02b4622404f813e1a3c00b80871c0609246ff8047019a37e41238e01030e020402d8057036a453c05d8e0b0382013c6b440bb802e026c00f836c813f03346fc8017010e380c1258e07048e380416482491bfe061c04d8057003e42d40f785650389021e0438dff1c0a0ab4118408784c2007c04383bb078a383c1c58e0a810f320c6b48081019a37e402d8057002e026c00f8157010e382c2938cb90db5021e1b683650a3e0dbc68f4081819a05646fc401781a2033c00f8c37186a021c00b8e0b0a7a0db200bc1751c2a02ec00b8157010e027404f80811c0e07246ff80cd1bf2015c29383c5023d05d604380811c0e0344067801f186e30d43bb851f0a82382c0ba81c5822a38320bac0bb002e055c043809d013e020470381c91bfe03346fc8057077a047e08f815982b237ea08fc05b0db60a5437f4087810e02ee0e48dff0102381c6b481d51c0a31847014087873238040668df9010e382c1eb83d107b2384c7068e15090a15944a44087823e383c0e48dff01760e6470083b3008e03346fc805b00ae021c70a83db07aa384c7068161090a1342043c187076603346fc80570382149c34b85370df205840438e1306420f4c706411f81760e6470083b3011e020470381c91bfe03346fc8057002e0f2c17383cd1c163854709852702c214da05dc0ad1c1e26bc6b440878d3e35a2040c0cd1bf202ec00e8081010e42140ba83db07aa047c7094175810203440678c37186a14c42c68080823f383408f82c902e9068e66e8e0a810f02040d180cd1bf2057c0e48dff008e016c06880cf00ae30dc61a8117010e0edc1da8e0b1c1a150454f4087803e033c0688081019a37e40af805b00ae07246ff80470346045c00b8157038a384c35b8e0f010e37ec70182b51ad1071661b8c3507720f0c7058541164a32fa0d1c01702ae027c056809d079e383a040c0cd1bf2057c05d8017003a055c70a81a3013e02b404e8e0f07960f341e48e0b1c263834316848501021c04358817583ee3802040c0ad1c1e0f3470983c91c1a121404090850b2a046c25c81751bf5068e70a81a3019a37e402d805702be07246ff8047036a19b4131894f20aa007c0e28e130476149c7058a9f06d20e2c706838d1c1e12141d18e08847707246ff801d02ae07dc7008cb90d4d07160da801f0e82382c88781c91bfe149c02380cd1bf2016c02b815f129e415414a86a7038a1b6c700818304c237f48a28e02836b0f141e08bd48347055c0d185f101f5068e28f8e15019a37e40af81c91bfe011c06880cf00ae007c008801d186e30d42e784f703ee38040c382c904761b640f781f90aca38341538537036a37f47e681a31c2618b454a42a7803e0ecc08a423b80b6015c85a914f078a0f047058fdd1c19072636e81c88463055c07d41c9803a072202bc23b046200740e4823b00ae385412282a680af08ec118801d00ad08ee6ff823b1c0208c41ccc01d03ed0e2e1c88728846b03dc0abcd6902ae32ac7078bb91c1602641c1837f071638420abccab1c1e055c5dc89f482af35a40ab805b02ca37e20abcc3b1bfe0e6470a8235073238546558e0f015a1b7c61d8dff02ae347c0ea8c0a815b02b46b446df9ad2147c5dc8e0b1956383c61d8dff008e055c65d86df152e383402f9012997730ec6ff824119751b7e36f8bb90726382a5dcccab1c1e30ec6ff804702ae05ac0b2816d1c0e37e47098dfb0482016c0588d6906f22ee2655ccab1ad132ee0b58e0699570e642c88e14935f02ac4d7438b8716382264dc38f0c95320e0558d689877025c61d8e04854f0a9c70349af8b3a380a1ccc3990dbf38440828dfa873337ec04b8e05073230ec6ff43998132320c70286031936382c0548157008a05ac703824502ca37e402d81170b2a42cc857816d1c2618b436f8cab06de0e644d783609957384c6fc8157013211cc26384b9090a43347064c9b87260e2c1b2847308e20cbc646c4a108511b7e28f85270dbe382a641c3c702da384a61dc2ad187531162ce8e0e9877072400e80f8846b08d4605c5931c05302606790a897ab383454f8e0a97730ee47e54b258722383a0adc15b046e19ca51cc05d047a42ca4fac3b50776382c7068e150a722a7a4f6c329181126be18d8e088dbb0ab470242a7854e381229bc05d0db909860ea8d68826f098417f815b026d14c629b853091ab0e346744843908637a41bc8f9690870dc41ba8df08dd715d44d7469d88b2117c5c741e183c2326a32eca2d15c60b7c54a46558caa27d41728a388cab0b8c17089ec87c7036c06f8842874f02bc375402984e22ee42e88271058a00a21b1cbd51aa900a60148c830baa09c48c28ca101fe341a014c69d015a0f8c2bc8623181600a42e885d504e207e416283a7188a01ac32e90af0caa01540e98cd30b2630ec29f8d250a3e153c68b83bb164a0d8c22688d4988b17440968c8c8d3b174413882c519f90f8e60585d30ba217540fc836f0b3a164c2ac851f07c631446ad869d19c214fc384cd4506ea32aa34ec1d319961a3c860869c87c717441b785d504e20e0c16288d4874f17441628c44874b0f8c38483a70749302e1388d0b190609c42e88cbb0baa03fc6058d069a1717441628ca09907)) (q (ReplayFast.packedGroup 6 0xa860ff82a0978b40945e24a47889a11845234b1f844e2c7c1154c6d98da2bca342c6850849332e2ec849509563fa265dc44d08be2ec21e5c3cb066132e61b68a88996b05bc04e4c8b8962344263ec49f092e22aa63cc6090c162fb261dc0c508691026179809c85230fc4070829108111a5e2568696960f322c4384aeb92b62be2518c2dd149527c65758b0692b72bec5218af3160624421f9c6db095612c4585436d88b230ea0d1cc7903460fca0fac1f513e207d41b68a3083eb256c16f8c7d140106660cc81f493a317544e84b1581b62c5209dc13b091d08a6279822884c705cc223826299570ce406a9126991712645774af190e212745784c83889a2bb24b4c49512d1265e4cb8445132527d62e485cd13e902d605a807a962315d45884c719d4631ba588c1a7162129ae535874698db15c457b4c6782e2036c67c4b1385aa0c5a57ec349196a10a2575c43f16252a6e57e8a9a8cbf2bac0708870830b183c521402f805e08040c2806b0cbe1b62604cc0901ed319625084708b5716842d5901e98c30b5c18b4c4585aa14e261dc0df192530de78a8df503a63cf2269cda71bba134c6ec4c3588b241ea614c0db1aad303e234900c981709ec84c4beb85b2089a34bc4450d2d2f5e27881ee97ab107c8de4bcd979a3bfa5e8c5ed08fd2f362938f069773075c6e344638942118a5d1c5db0bbe23922b1d053051e16b42d9856296ff18547d74b7b894a10aa33fc67f0ad104d609a8c6c82672dec09981311ce92dee00b812f1c7522e6454889f096222e209acc67026a04bc70b4b25a112002a0fdc1fb1c7d08ce1198f61047e3d02119c23304723d32058c05900be3892053c0a7016238f236bc4a108550bbe7da842882bf057c17782c90dae41cc08e47df90fa222c43f8e270fbd2c7e01d81b6962b113468042af855e173a588c49f01c2359a587c4f1034a1432584d0a517b52c1625584a916252bfe0b5831104ed2bf68a68447163d2ab605480a11c712a6e8a68b1108ba2eba1e9c16907a6409c00f81148cd719ac4eb857317d52a5e0d290e91a052a3616c888a93eb0cc42a3452588860fd42548524935f117486b495b98fa294a3cac2e10f291976255865c8ecb07541d942f98eca0be217bc62907960bda3cac3032256441a09cc4990226036c3ca81389293336c6a048d581b62c3a3d1c0db0f4522d652d849d10b522560bb83dc90eb3ee4614484384fa06944dc47a382e21a82228ca5508a2296a3c1c57116e90906546885a847b090411e8f188eef04bc1ee429198ca0a4232ec2e10f45195632a865c88670fd425884328ebb19d45eb44d18bc213423a0c5e3213908362b9820c8d170b5c345413d893e04f22cac4a10b2916f62dc85bc854341c4150414f84e2053a05ec57901791cd602c88b48e4302dc3c247019a563f7400545438942150a371c5790dc51bee24f90688d5b15d435640bd85aa02f236fc4bb16091b76192832f08511b6e5848b1d095a2c5236ac1b3036e063443a418f807e063a1d1c3bf09a60e8c8cf86d4864f00f4193834e86130c2431546c982c618b48d6417582ea210c1bd837706e6379a0bac1750d920e041be8dea8d933e4c1c18de482eb05d47ca46b799f63dda358c4a108ca13922dec5bd0b96170c13046a781ca038c27e41cf84aa073a34fc45f0e6a40721dbc3b7045d09be256826e8d3315e43be460585be181234bd10d1ab11a3e2bc8271076e02f2336c2e505021b2230bc17b08a633ca2f5c3f5202114be2f5835b0a5d18161408c708b53178c170913b19be401a2cac4650849151630b90590849068e25182d7179a068a245c4990226122a2a0c0d5233514e62e98cec8a6f180c6784531893e256a285c5d5153505d60ba8f9c832f0b540cb44d189ea15fc29544cd88de0fa423844bb88c212e6226845915f9126e8c1918115fe112c5bd43d980ba4192077c34d01dd0f5613e829087a30a4c6448d28879f1a640ed433d834a0a32018c031067a1814036428d8a8a159c31c866505190f162ba81a70e7e1af4146c28d0a150f061708cb3118a1e8c3ba84cd0cd20f721dec49b23310eee17084b2876f06cc0db857922b10ece1d9892483fb01a40fe806686630cc41b243b39c8a24721ccc0db11290db616f82e515590c861c8872085cf0efc60742b58a7616a428442a780721bea131c0db020e4204642426186620da212bc1a51915094e2558bd0849b19d45f341ef834a07bc1494247848e09346d281d31d9109360eb81d11b45091e7638da103aa3b1211dc5790eb908d60d2827d219108c62b88b54842f16a47e141c98bba176c5d181c90a922e820e4c5dd039219342b88ba483df322428641c98bba24e20e2c01f002a039a0e0c0df01b622420dace6f036a116422f8b7a836b39bc5d78e6f08a62dfa0d1c2d70621065e138830e830f37d46fb862d1bc505d6421837f1bd9056613d878282af15ec240411f83ca085a066d0c5029902ee2e585bd0579015e0578056815b0b5c189409f8dea005482b40878a72307a040c1970395015e11c90b2809f0c9446a4017846a007c0278e15010e068c00b804f1c2a095c6ff805704a638041268e0304c212ec14a823080af005c0278e1504ae37fc02380cd1bf209347018c830102026c02d8057003e437c85983bd0389021e0278e1501a2033c61b8c350a61) (ReplayFast.packedGroup 6 0x36746f18df11aea37246dd8dad014e04c4017451d85da33fc1ba851d002e260c0988e5e930739c41ba8e7286a3007c1a844f789ee1c324bfc4a506950e2e1c585469143434c1c445178aee13ec2404135826a074c28b47538ea62282449c8931b791dde54d914d0eed25a62508fd2911f12f444746559aba19524a8cdc306e63702486c90d1b8a0e0479a490d87060df46e048a19ef235446ed48939e4a0de4794488f87e63e12439c87319ce36ec0ea8ef890e73c7c5dc8eee90db36ec78983791e1d20ae69181d306fe3c2a414cdc71e6e0dfc79d46db8db6371a3c7cf571eaa0dd46e546db9e6e0dd479c43f387e61b6c5828b208cff19fc69446b7875a0e841b883a88d371adc34d8d191bb11dde22e844b175d1d4e3a98dd906ee37523a9c37b1a9d195632a8f708ea3014c084469b99de0dc46e946559bb60dd47bc46498826173a309d01b1b5916d6583850f0c2613f42da8fcf0932223227ec4fd1681184e66f88868c0b295c2548a5a8b6b2d645778fcf16a516be5588aa31f9e2ae22b6cc5910f915a62268b448a47210424c89a28a43296424c885a8a1f17740e484fd893221fa224c4991105111660284fd23b910364a8877721fd0a8e1518982856b17e43b5876d0e7e0ad216fc5af08190a8e0d782ee845b0194030822c853f15cc658429d9f0216747ac429b8ea209cc574809c8503185430941bf8c52189c0df423f948a112453341ab8b6a06aa0fac60b12d10036006845f08b211340fa8439175a34b45be42298aaa27da0fac00d03ea113450241f583ea08a4006823f08b211342ef85f90ed61b3c4d8423f801a116411481f50bbe25fc2fc876b0d7a0a8a114c00d047e0a045238555045108fe114800d08be11842268ac90bbe2a9c63980d51a8d08a614d84a1001a118422681f50c1608fc4c98229161908fe006829b089a2d142ef827b047d0a6e222800c83eb07d4006829d089a11642ef829b111d0a7614e800d08c211340fa85df087217e43b586bd053e15546438872853f12842ef85f90ed61af44508c1b0672430c215429d801a117c0fa85df0bf21dac35e8c8711050a6e13d8c2883eb003414d81f5053d0a062ef85f90ed21b1c14082df05390a7e22c844d0bbe17e43ba86690ed21b1c3b586bd04f631fc6428101053e0c140e8892e83eb003423085df053617e43b586bd094a143c290852303ea1e3c0808c848a47430c639452188be11842268b0b0872430c1a2450f801a11842fa84450a1e2baa222c45f089a177c2fc876b0d7a1cfc30584391756321406a8b80853700342fa8ac1001a117c22685f505362b242878002853709ec0068461089a177c2fa8aeb05361112287c5d506a6224c17a8c4300151116006845f089a2b2214dcacb047f17e43b5860b09e6306c8cb8339047d00360068a0d05360034222429b8bea02fc287800d0bbe17dc3b586bd0ed21b1c494829b08f60b8c5f6450f801a17d428780bf15c1143e006890d0bbe17dc3b5847d8d7a11ee0d28c7e83bb17f43ba86690ee21a6c12e913d0342077407f90f4801b003423d885301b634044f3447b833e003446f8a0b09e615c40d2850e8537177c63f864903a20a6a151d113120108fe1f782a2801b08fc006847b0bbe17dc3b486c70ed6152423e86bd04f6177c643829d053e0b7c0de886088fb1af464388290c0a20ca23dc5df0bee1da43b586bd08f61524363827b190e21b223dcc8710550fde0448352863f03940718810847f00340cfc5f5017f1554001400d817e00342ef85f704f61da4363829d05be297201bc49d1961003605f85df0bee1dac39f8d2912f61d4c2b887690d8e1b3c35e860b0f1606948478037001a181447740bf8bbe17dc3b486c7017e09ec32a829c817f17dc3b5873f1a52069447f40378ae23edc3b4860b0bbe09ec291878a801b00dc4f084f30c16177c13d8c85033e2f2454c831f017e003429086a507ee11ec23e85690ada277c11f913e96130cec20549b1936235ac53340cd81f63004888808b019925a62b98be09143321c450412181f2048407d46e396122202222cd4111110cbe19784228867178c21942178b42085a0bcc44512d102c602d80b0808f011c0bc4253892a094a308c2d50dc5085e30882169a83177c0ac41fd84b607f20adc0af02b504de0578136970315c44bd8d410672124c21545ab996216ac8b3452389e6306c200852293e327c422484551701350e444849916a93506658911b08be44e2699c45f21ed34be2268b309a5b03e488883fb1d55122e1fa84b10915184e713861318b312645994b09892a220a309c6130fbd1a0e8218b0884570b542bc822b029d145e28b868318b23a9a47bc60f0c1623da695d0b9166d349663e8b369a3f15dc2e98fec9a3b214c24e8a089a2f223424f8b3e9a2b248c24e882e8d930f1c364411f823e20a253ac44d14e9344e501849f10a5343648e849f105d342e2b989289a1308ac1134d07893e0384207498f931e15cc57b4cfd825613a267dc6bb0d8e3f9267cc1a11a1133ce2b9888892ef183c3058976852f00ec14b4ced812e3022674c4a31fd91c3606280f7012e05ac3864cdf89322d4a61dd03118751c3627d81cb017508ae386822a9973092408c4b8f99722e3a584cb091781337608a802103e10e56212839508511a3e16a868e99b717542e7861b0849))) (q (q (ReplayFast.packedGroup 6 0x52c28582c50a71060e2bb814b090105e60bc85af0306064c1dd840d1105064e52d8c3f0e8105e655d888916be2254530414b96e20ce42fb87750cd21da438e8fb90ee218f431d876b0d9e1af42aa80a702f2052c0c181930afe3f3c8908aee8327297c6458b528307295c206887e8297052c57b4179870a23fa0a5cb6d16aa47245a441418d2a25f2093c1271662295459983f51676272459c41278bea0a04093843f14ae05043328775159217e20a0c80f10fd049e093857b048217f43b587690e2605042ee83f11fc60ce424084ef1321050683d887e824f17d40ab85f50502049c30a8e8722dd049e2d58cb10c1a182c457916681d30d6c05dcccd0cfa36da05cc5c9063e1bb2053c55502b2029a05ac45b22d5029e0d5854903c609c40f185770ba602d405c849301120c2405340b9817645ea053c1e30066029c05a825b0bea064c23980b8817744dc2ec8140817340b405d40b58aee174c185830d066a4454005862b092602d42ec8b9a816b05043c540a7814e12840f18577016a174c05c83090b860ba41aa802d090102e601981e3014e12840748d4d16e202d40c98983029602e4093859d02d213a20a5cb7102822314291876b0ee21af431e83228173078422a8867114e20fc05c887a828341240bc40e986160c340a040bb9ef2376c29783790539029e0f1827103c602d42fa80a708ea03ac3c0843516e207a2053c03303c603a405380eb016a174c2fa8577029609b424081cb0b3a170c05d83090f02060a0f4c5f70ed61af488a902f1082101c3c541938622189c240870b0175029e2fa80e91362078c18585c30ba6172465c8781016a03ac0c98475086a097c2ce80a70a5e20a4415882e832717d407489b103c6170c3c080eb061a02d453e859d0307124c23884eb086a2df439c8cb302ea21ea0bcc40703d103a67f0914301d2078c13681cb067202d4094911502f2345c0c98ee10305078e2a482288333128467e40b984fa078a04dc5f1095e07cc05c8199013627d2114c5f5017e08a42bd82d5045e1844009851720ee1c847b445238a4607a4659453993621c340df452f931e2eba22ad1150a4607a488d422996e217dc3b8863d0ed61af4114840706472dc488a911b0a4216d419144078ef615cc191cb93125108a65b891150a4615840f4c8410f1a1dea0a0c5770a16050400541ab8bea000a0c9c3990b4a2e620c1c94b026a2f220bcc5d9118a1dac389840682b3118464141578aaa1b7a08fc0db10b5036606f8a688067067c019811f1406155406c803309750366019811f0296055c0ac8549001a036441841598a9200cc08f8a1502b1036613881cd0bea03620abc033023e247467c899e823f055c21f8455023e08a20abc033023e344c2d280e110a5047e2ef827b0bf21dac35e8d5701c21524019814b039a00342fa882f2226210413880d8806f155475040338aaa00dc00685f50066053c138819301b30b0c596403391be15245d185f90ed21b1c13d8a990ed61af401b800d023e07e42818c8518fe00cc4178927124203640ab90bf07be05e448f41578f5217e43b8863d0afa24a427a8c9d0a5614a419181830355047e08f8922806f047c0ab85490a5e00dc29c81e90b42176c2ef8d1d179507a62fc876b0d7a444c8918d1d0b5a446a01bc52f03d2156c4208977006d156e08f89a483d314bc0ab811f0bfa40540f4452f8a92055c08f852f0ab611844cb455b8ab6116e22d898e8ab728245ae86b5222514be4c781570bfa1dac35e87db0ee218f42a489a912ca176c0de89a10a5e0d6c296855b13551f6e8898b9313cd14e64d2845b030a2bc48b9896283d306848898d1d0fb5055e08f8549174634540ab88f72235055e68588c8823f1284006811f05aa15ec29c85c50b86050457e815700162a6c81d82510f0a07fc0f4411f823e12842ce910f09d1047e2a4811f094217d4161808914fa145c0df89b1039a458406a85c9165a108c21c85f719261dac69d88d8823f047c69648259e06376c0eb8f58823f144c2fa82c3011215dc2e98439164245842fb876b0d7a1b3c5f28b2d0ada09e414780db104a20fc413811f10752f962f98a3e979745cc514845b13f92f26675889a977318a41174baf830a2bc46584a458aaa45322b6c411235d101e2b68a4522de101c4d14b9ba26e32c21c2cab915620e145514b9788aa101a5cac57511911a7e255869e8ef71dec4b84b81888e442a260c59909812df66798840964317242408411223d19f66668dc303a23732105c67d04150a6e2bc829a95d32ba44914a75911612645ab445f88be29d2586c825093a233a585c6ff14952c1622f844d12752ba624a8920948b45bc2b9840716a91c8e2268bac82ab0554522815081bb1c8c06e47a18f422cba302c60514b115b63c58e270ad92b262ed8b468dd71bac5b54a45807a2b22437ca4510de05ec45b4adda0da2dca437ca4510dd0bde17b836a9597112c7bc4ac995920552506cda7141a3b4a564d0c50116409a560cb9b172e15fc5ce4aa7a3962a8254dcbe5044d291e5238b9506762da2523c33b167929160b9817115b928361ba8ed4941712745a749f7a2822f2a3aec4591a5d19d604485ce849b19d4126875d09522efa4efc44d08be2d0a4d8c5770901264e0298920921b0cec59a4829921a20a24c1c41f01d104d609a8cfe814f) (ReplayFast.packedGroup 6 0x8360d0820d058e2e4a13cc86d158a0e0c1bb8db6846336c477b837b1df108a66b78d7303a235c20e3c6690cca199c20641b7a1e6294a0aacaab16362cbc43c8a51022612fa0a7c2c10bde0b12072cb29165e15fc595406383e617c403140a1808600f426d409d894a455c5bd83fb02a9018e28180a100c601cc021830d0a9e0d3a031c0710bea0b1403185d507ed018e0318071013a028419c85fd0ed61cfc4bd87730c8e16bc14e823115762d7c5ba817b2125028603882d90af2018c25285d5147610a204ec2d90af2175421c915716f6171419c91a719761d9c11440718a062d9c0a74063894a140c09680e300c6187416c82d7028605245b384ff0baa07cc2fa82c50a9e026c28188c700e2272c0bd8c911c66369c7548ecd014200ba038c1f30bea0b1406a90e7220e1dac35e88e70baa0cac29a8649014d018e03184190baa07cc2fa850300e20b1404480e5083e0ce406a84a50a9e088c1a783250ea631b43268bf9122d01c607180e50baa06dc2c5858900e1018e0f984a50a0617d404e84230b8a018c03986990365018e252842307f2171407285d5058a0e6c0e380632135027604e84a500c5027607281f3013a17d42818413036e0b1404480e30baa111413c843901aa405c2fe41b781ca01cc62e81b3061a06dc35390bf038e0e2a04ec5d503e6039407184130a0617d42c5858900e20b142c4858b08260bc404e808b0dd1027600d85890b161754044809d0a9e2a3a04ec09d234e163c11d816919590bc620984a500c603942ea86a723ba473c178407180e631740d9831f061a1a3c1788071081107ce0f9800c8b5f2fc457445ab9bae37742428d928b4b16943418bb6842308440d945a58d0627da2d1c8db11d1163607c91190022007c1ca455f9dbe3b941ba8dac86670ccc82b455b8e72192c275435180220d4222dc45b1211023604687588a8305d43008260889f113c1b44539808a01246ea439b8b7e0e6a298cf2507863cb20cbc2dd032d14be325836b183e157a292c467201904ce0998eb10266314c731428189560a0227dc57b09f606b424045238b922fbc7da4521838a330203ac27700ea1312287c5ef1f4d141e0d0823e8a03178c85387911f9d02e628980b889df05c444f432b8be20caa257c9b501c2213223ac5752115116e480833b11f911560d2845488b30884819809701ed11560d388d2889f071436e444981b62132203cc090a0203da1f1c627062d0e6e2e485cd15ad0e561a78426870b15d40d39050859b113c2f0835b095a0b321b6c11314a10d565a5835b16dd0cae06282208647025c04c858c86430e4c2a3431f861a063a0d5c1ab1a910c360108fde859f43fc2a082ce86130764423815083e717d4184827103e600d2184c50305e706cc03942b58ae22f8201ac50300690a06256889c82730cec5cb4035801a047c2fa80350365047e019811f110a2d1458a8a5c823f047c09c864d0502183c179826d84da0ad2179d11b0bba247a15aca0b0dc50a0645a8a6114b6182c64a8a56827315c45ba85750ae2047c03982b5220e1dac35e87750cd21b3c2ec8139081a09f44ed8ab4827318545198a5b02ee1a5c52b411f850212840398139222a0bcc290850f023d04e62b88abb11122984118817102710bce658829d19560a6a140c5f5050217d417988890c1615c43ef42f385e6193414d80e112390bce2b88b3b0a622d22174c0e10526141c4af42b5a20e1dd4334876b0d7a21a442d913b07ba3fe458190f3015e0caa08fcd430bf2306c279811e853b0ad42d185a118c50a6e69f85a10b5a355a148c27d047d09be06f8c7084db1254224413b893204ea12fc60d0a49090612286c8840f1854103422b84e208aa11fc49f052107a62f1826e83c704b40e041ab86ea34f20a7c64d159e2322039c073125a00cc5b587830c99047e3b5876906722622039c11f035600cc2fa857904e2053c05e81e30d1601cc0f484a50d3217142dd85c32292428400582dd05f61aac00e857d0b3e0c847df8559072a0e6c1cb8cc683d3097c0d5811f006607a411f892483d306ac08f857903c609c488387691f7200cc34e824103d2176453f836d170909466158d0f03ae3322120c5d9171d047e12091070ed61b3c0d58033029e077c13682511606047c616426da20e1dac367826d10be28c4396426da20e1dac35e8c9f15121a7c53f425191de20bc3d98920848306ac16a857904a2097c285824102ce23bc4908113105d097e2ec825f08b2037c1b6904d034a23ba12fca5516062472128c1ab0af20b5401982510a1609040b388f3128a044c41c42519a4a19e4899885f186a29b211fc271029e08fc34c424185aa15e4138814f0a1608fe8a488a1038508a6877872283e70b0c63041e992de424466541e3829e09c416a81e3015a0b7412882f31a960a6c25383e71959078e2fa8034835700cc0d581e30dd62b3c32688d683c706ac51b88c9160625c20d5c03303562daa0ccceb3033201ea0d5c033134e441c3b586bd006624945c98a5c832724345ad41838cf2069c1f14179972a24920a5cb510aea268a093c23f087e471a019c5490aaa06ac01940a7a2be139a019c0330aaa0562019c03316e217dc3b586bd14ca327c446403396e217dc3ba86690ed23ee43b8863d0ed61b3c35e8555014e05e40c185c3024e15dc05380330bea)) (q (ReplayFast.packedGroup 6 0x129c7de911516e244dc88d407b988617d405f812b00f60a8453e82db0aaa15242fa812b017e01ec18d80ef065a0256191810e80eb01d400dc0950122131200cc0930032072c00d809506ca00cc40e88070f6a03a43f940758a92155439c8273066a049c0b7821b0aa62dbc62184a701ca2d2c1ad807502d6128426e8ac1087a3de20b5c25b14fa084c7a38f750aca05aa139c75f0437154c19a81270aee15245b785d302de33a4138835e82df15f42aa8c430aee002c3a7816f0aa60be42a48b6f00062a9c85f8340824f15546218033024e1d341504127806615dc2e9832104360d4c315850b09be152428d816d09ba09c4019874d033a096c13983d702ea2dc42fc877510e219a41958aa306020c1c093843486570354195432180ea1524077c03320560d9c2e9857719d21d342ce851b064205b4019902b06ce13740ba898f094203bc249834d024621c44b689f108690c86019851b0b3a174c2bb8ce90ec20c821afcaa7068344a45bb91150afe2f4c5dd848b117d0cd62be832d8aee179c2cf41278d5e27c417081268657432413e812720990c8634d898f160e25b457d431b866a0a8218cca511656266c48c84f5058d059e12d84a702ce05ac5a5850116ed05ae0b58bba82cf2bb40b38b2e85ff1a4c78242c99eb63c1c0eb8dde857b21848aa88bc856313ac63284e885331284274423d907a057c05d423b8d7200ca10ccb6f12820d6c48c421583a62f320f8c17f1186069c471418fa1ce25640d089d8831b0adc0404121a22204820bec17d13ba0ff20c0c033169505ae5f98ae70b522a720b3caab0b5229420afc8a506b621e20adc15b06b605c4555415b82e22b320a9ce851d16074c6c5414981fe37d209bca7d02ce0ea4098c35b169504766ef81d51eb504364c38dde81a31ba407b80d1084d042e1c6902c81db128c08f40cb9cf63a3c0eb8d8081831b140ad86b281530fb4250834a80db04c4036406b84761c6202ac27b19f63212004c0091d9500c607580e70196108a017c0c517a9009e337810a801336f407f81051d123cac062840d1e5a009c00480f901ee40c419580991d6e1c3c54f836b1e463c9c1c7848507463ca2004c027020a3cac20680ff1d1203140548f2520623adc204800901d60ffc20f8f23194e0c6c07380391c8604c4018400982d604b404c8eb71e5a03140548bd51e46329c01580f9052a0af42eb8009207e4614721806d022a3c9a004cf25005604b40b58f210132025c75b85311e5a05740548045083a0024721815302be01b416c811d19ba3c9a004c3ff025a05ac79080971e4a0574054804502920024217811d026e0c6c015816b1e42026402d815d015201140c6802f06c201ac3298055165a085457f406b831a3bac0c0802106363c8402d8cd50b02132c1a080c10a0a045426a874b1e4e3c6c18a91b0805f42bc859823709aa3c6a004c3ff1e4a0c6c0158f2102ba02a4022874900121bcc37c81370b02195c0c6834100aa06947754027820a3cac2068f2d01fe3a2406280a919a6335c2e685c10b9603b4721802705320a5415882871e422f5479182c9005e3c942988ced088a3cb40ae80a90262043479080271e5a011410c806b023b3c6411e811c80d701640f8868103f23cbc035824522a500be0628cd319ae03dc81880911d6e04c40368f27065a2a7c218818f06423bac340802f1e310b260628bd51e46009c1b78ca706fe10c4794872920623c9c0e28eb7025a01b214cc0ff22223a2210cc48702bf3adc790802700b23cb4022806d0e923c9c8578a3921663c6412291711e5d03b60828f2b081a03fc74480a9008a12fc076911080133c9402d8f19047a1de451c894f0012001c85786a50db20d7c0fc8893133a329a076c1651d6e016c0b58f21012e00e40308f2d02ba031414a82870512039c0768319025a107c09b8f19047a0b2408e8a73090a3c9c1968f250a62329c346411d8592016c14c82c900b604740af9085096904de79081f103f2085410c8f1b062a2cb417f8137120a12a448144bf819e03da206cecb081a36f2243cbd51e4511168188eb6881b03fc8ae8e88881303fc3748e8887f3068432743f7834e29ac5e143cd82da130a1b6c0db10610a86150800a85f71ff481342df8c820b7a14bc4a305ae02f414b868e85eb129c1df872e85cf347c2ac42cb81be2dfc540426588964042036c31d05ce1964036425981320d4c1f6422b879a32d20ffc36f03a30da400f80f8838715e45f5411380261d8a042d0db12ae06844eb408380e624aa03fc02100fe020c00581ff05ea40ec17d8619061a40ac2a980030455020e00a801f00423f7401191c30d6d01fe0898607003e00840b38aeb0a9a07341c48265010627ec46e89ff140227f42b8857f0bc201fc2c991890d02070c813807703a202141658ad90cfe121c4fc4083804207341c48083164624545fe8b26810709940de8917123615fc1728d3504b2020a132c9e511da06f452641678aa62c6c001887906da059a089c5f512b6000c0b3895b0226294c1fb819d0065044e2fa895b00060fe40898851105a21ec132854910ed0fe64ad89f9163a244c1328549162d0fde88391550ed6312c4f2438b8ace3ec488d432584f60b8c8c9431f82f646e2178ca0f07750ba638986bd0b0e127c17442c78ae615aa106c25d04190a763b5819d18f5) (ReplayFast.packedGroup 6 0x55c00c856882af11345a4815708be09f44dc81a51609055e2b8875d02b210e45c8833902ae1b5a0acc159035e10e40cd8615089a2d2427981bf0672306c2ec8b4c837f2dec06a8257123d05660ac81af0872124c2b48033068a067406a82930cca1dd40dbd1070bf217745a641af835e277c00c8d2a835f06bc8d28ba5087e2e220d7cd2f080a125c0e48c1a8337113427e419984da066c462876b033206bc6598573178906be49f89c2833744544e0829f033506b625488b283330a0425684ab04ce07d45d2419580a6250a0c0c33b059505be06f856282d715e40d94167a1e6296a0afc27b0dde32120adc4f10709055e06a829a806300c42154155857e022209bc1a5052607bc16f86c282633f24373856704b606743338689044d04ae39f81a5179d049e06f836c81cf036c43e40c98082071407390d10a260322092c465094217142ca86851fb5043e2a6892d0aae249c4908911123e0fd425882650c861e4c853892881df155c48840e9923a1f1c651900d0a9a155c07780e9063e24b2077c95d14b503a6488890108b6242c166890e81cb05ec17840cf8bba1d0a065c0cf01c9030624e8203040a04fa05dc0db093a43c205cc1ff1ef102762a9893280ff01fc1d74093839e368c6e3810103b235f2041c41b069501ee0ce811e80eb2cd43e3826e806b235401a867880df43f47f7406d85164342026c2d7013900b637f83128037071c2b34019805a0134019819d0032169c7dd4019809a17dc3b586bd0066067400c801b0df6015e8798a5480a3154c05f401b8aa602fc00d85490aaa21c40878886809b006c2a485530aaa0d5457c402d8aa600640ab401b803600b4026859d0aaa154c158404d809a15542a485770c96167a026c555010d00b600c85530aaa006c281802d09d6139c8e185910b3a128c03780330a361bf403a8051155a015c230804d0abe3e547288fa100da1e04761405780a2017c02284b91f2a3e847728fa31ebe00ac18e815d05ea0cfc02b4075897637b2037c06f0dbe37b2037caf900a624aa028cee3020a3e6a016c5550aa611c400cc5490aa6155400d85770ba6128427484e70c960f7c8e185910b3a10e401683a9003201bc0288075191a0fbc81882c505ce25a40cc82ed00f62dbc43c88bf116223047d288a480f72dc42fb88710ee21da431d871d070e10dc029883280eb146c01980bb125501be0048f750a723b546ea8f7b1eae017c1df81d501823d9407f87371d29014600c85490036128427485550c9600b42ce855301d202ec04182c48033152400d84a109d21554325802d0752139c2ce85912386154c2e98c3d046602fc00c8413083e0a9c5f282ad1c9a3dd429c8ed51ef63d1c7ab8f6b077e057403740198aa6006c2a484a1017e15dc27485550c9600b41d4850b09ce167402880190066146c77680b919190066250877f0c960ea42e98075003206fc2898349082203bc15d8be480eb146c81986fd191a025c09282ed111501462a9803b855a0b0a016c01b0942139c21c84e90b3a470c2a485550c96154c2bb802d007606ec592850b017e01440df8c8d033a40cc0c586fd07f6024c04b82a3204e01d45b885f70ed61dc435e863d00f6147415e835b1146134445340518aa6006c250855500a2152401d80bf09d2167461e80e9054e00cc1128b6f06be04c418c405180361524250803b005a139c21c805116e200cc0ce8eed0bee1dac35e879d017316fc2e683fb08b101462a9801b0a92128401d80bf0aee13a48e1859d164a142c01684e70aaa192c5b7815f00a206fc81886fd03c101460af85770ba6104c5f284f70902067481a831502aa056c506403b805a006c25084e709d216742a485530aaa00ec16180510172104c2a485530a2a0b0c2e980bf0be6120c33a40b9a2323232028c033165a086201dc02d00361284274859d0a92155432585530aee0144007803b006612045b782190b9202e411e824708520a9c0ad80bd06be0c641ad818080770144008802d00361284273843909d215242aa864b0aa606740d7803f0076049a028c01b094213a41f583e70196024404980508197032c28a819d005a006c25084e7087213a42ce8591238615242aa864b0aa615dc2e9812b0112150c004839b01aa0cdc1448ae50bae02fc073834d12d241345b7821902aa04340ea878e82570674016801b0942139c21c854909d21554325855301d2323417783fb035a1bd4093c0bf025201d45b885f70ed61af403d851d057a043e1ad887e80eb2dbc0af851d00e903a600d84a109d2470c2a985770ba60b1405f918d054e0d341508968819700b400d84a109d216742a485530aaa15dc00c85170902204406282ee805b006c25084e709d216742a485550c96154c28d8349083e00cc5b78219026e30c40658247017e222c0ad802d002e03fc11440cb8692006c25084e90a92155432585530a3600cc5b781371862187410c859d0032139c20f84110686144c2c885d3187a089407480cb01de1704164856d0aa6146c2a48219056e02fc3d082ff03421122077c5cf051228fa074c2c3032a0aba072c2a501f101ee583898f12da06da03ac0e50631006e0b6810f00ea315485f85490aee01ec00d81270aa62dbc2aa816680f7043c62a859e80eb154c03d854916de01d44958b7309ea298c16389ac80f7152403d849300ea)))) (q (q (q (ReplayFast.packedGroup 6 0x16c3c487270e2a31d2090c80d1006016c02f8a5b128e1b4c3228491103103ee29b801681df05ec51240cd86ae1c0a05cc3c109923442049d159045d01f610a810c809b159c0c8866504fa0a4c47c81a112f100b66348c6b0c55005e2a68553005a07fc0af900d002e03ec2ab80d2802f057c01687c701de013405c900d0ba2155c24d83b11802444406580f9019a2c2c2a0801d0022007c0cb807d0cbe07341b48016805b00b480682d7094a0482016c553201a00b42ab86a30b1900b6016900d03364464213402d82be068c077804d201a00b40ec854d035e0d1c5f18c01222204d404988b9095a06b2049cc3702a6111c081824f012506be80680b90c0206ba0eccf6f223a152c2a8871e805b403488c9111150e00b20d7d1192222032c2c6851319b5068e25e815f81724034851910f02be13ac314859d0625065e075839902fe2c0460589fc82ff014c2258d8882bf443c27340ef81de01340af844b1222111c231892282bf068c16a819702fe057a0d1c19701de05fc806819b223203e461d8ca9084d066e8069110832f05fc41740ef809a40340bf80ef032e3434637871b0cca049c64288de82bf403407c815f1875065e41880f901f630ec008913481df013422580ee82ff0b5c026900d223244440909157092623bc4ae891c819b03e4585801101990136026891e82d73224693404d8a9a155c026415f81f200b40088be2824b06940d089a682031b541174017802e06cc0808e831d0239f41f08e7e8203205c0bf81bd057101fe28c816a80db0da48168cc0809b2bb45a3804d201a014c036807f037a403455280939b8e04046d1407f81b62152036caed00a62d1c02680b9201a01b403f81c506d2044c0e68093037a215450c845d02e636b2049caed0ba2080c1c48601019101fe02985d11b120bac22e8601143206f45548d7c80db2bb40298b47009a403403680eb1b12115c50885e9037a057c22082e514cd01b65a3900d00da01fc4b381a10526006436090bb143501fe250804d201a287c04982930d8218e4694807e81271284026900d034a01fe50d8125188901b680680b909422bb40298b47037a024c036807f03dd01b613d8aed00a606f4619801900d905e60b989ae809b01342a68b4680db06940cd404d8aae147c0d1804d0346403428f8021039a2bb4816864b105206f4502404d817240340bc8aed05ae17440d78d1f14f6065c1a5804d0c0201b20d7d00d0042073425284a3093606bc0e3c553069506be0ba85530b3a0c3443941a38aa6147c576817906d2068c16b900d12fe05d42ce802c83470b5c2e88d1f14f6065c1a590d10099065e111817482f30b5c806861b024102e60bc847f0b7e2f4480685570aa607c405c81c70936109c2118cc30d46071431484bd06d2084c59681d90b3a1d4c1f940b9817207c40d285530aae05e40d7847f0b7e2f440cb81a301e233c407581b31d05065e0cb888e83e3155c0bc847f0b7e2f44488819708ae112c22e892f01e224ea0cbc6550c96309205cc5530aae065c5e8900d15e607c449e835b089602e20f8c5530aae2bcc0bc8197035e11fc2df8bd1040a068c0788cf101d607c43258c22840b154c2ab8af3032e2f448068205143628b4513835b095a112c7bc87391f0908162ab8179032e11fc2df8bd1201a06f410280090936084c314842282f3154c0bc855715e62f44816819719e207c60d981f1127a35b44dd41f186b62b2a0bcccf117a2155c816900d02f2065c2788503067206bc23f85d7036607c4286873d0e8e18cc33283d513ca23644f4827906b616742968cd91b6d07be16a8c1282f309ec0cb84f1067206bc14781ef0d8218e4284850319e205e2101c6db12a20e041bd8f32832f154c23f85bf038e080c10c81af17a240340cb81f90366086c5178be9031e09ec2ba8cbd0321086e23a8b648433124c21187c6832f2f440cb8cf111a1065e0e381af17a2403410c8a1d145e28ac514896b034a27bc1ea86bb1f72065c2594219838e06bc5e88219034a40e436086391a522f7410c81a50436111c5e88b4684373c0c78e81af1d3200fc101847f0b7e331a10cc1c717a22f645d98be9095a086425e8f8484332ecc5ec84430aae2bca101c1c7035e2f44806833919e2155c2a982190366080c4e989bd133223440d284431e05080e2a98339035e2f44806820319e2154c0d9900d17a206bc0e383390432155c0d0851115e63c0c2218bb2840723941018952843328a45ec89cd040709ec0d3866083ff155c1a541d980123c140e98ddc838f40340df859d221e13aa0dfc6ff062906be0e381af17a2037c59c41af835e2f4480680df037e071c101892e838f154c2ab847f01aa16fc80681c6837f11fc06a85bf201a076421385570aa606fa0ecc1d9025a037c0d78bd1201a07fc00481bd06d907665e8900d03fe08640ec81af001206f441741d981be11fc06a85bf201a068c8ab8b35095a111c0ec421981be06bc23f80d50b7e08640d19157166a24dc22382048433037c0d7847f01aa16fc5e8900d113620fc21281bd0c520024109c1cf1ede0c3a102cbd1201a06f40048eed1ede2092101c1bd001207fe0e78f6f062907668878f84835f154c2ab80d508fe16fc80681af038f109c0dfc85901f106be80680df1405066e0d089ba82b341d45af415782ae05645228d3282b3) (ReplayFast.packedGroup 6 0x301c042803b0a8e092417991468077174c0fc85d5000a1bc460e8125076500d600281850ba6175401a8c5106fe312201ac0050ba617442ac85d5006a331401d853f0de2338469c81d3076500ee00281850ba617543844035800a06142e885d506f20dfc1c1803508e2352201ac0050ba21754652402d8b3a00b40fc80050c42174c2e885d509da1f1c7508bf5199208246588084805b2f7c002c02d01220012016c02d007600d402d8c07192e03cc10d405b805a17442e982270076174401a8073058900ee31086230baa0874063403580b608a2016c02d0baa03ac2e985d1006a305414a82c505fa0c2c8188bfb180630645ff812f151630341088c070052205a01ac5d10586082a016c0a50baa03ac31086230ba2187c01a803b005900d62e985d10baa00d407f82ad194102962ea80eb0ba2029423781b5195e03fc63b40a58c421754075859d09da0e4c27485d30ba205b48af8229003a004405282c502ca0f6c134807311aa08520b2c5d501d6174c2dc85b70ba2151c01480730431016e60a8ca10c42188c2ea861f01fe059401680c500b508a665086210c46187c60a80ff0dd200b2079cc970ba20b0c31086230baa03fc62f816501e6016a113c0290109086e07f86e918bd07ce2e985d1049a07cc2d2420b8c42174c31185d10baa187c075820a8423174c108421996de021446a8e78842b021462f420b806a00b2101c60301110616101854d15ea080c2a98af31222082c0c28c6d0679084e1ae89d084172bec30a82030aa62bcc105891120b61cf47dc86370c2a293c52484772105082e101855315e609f4488861520b6069467142058c063bf2101caf912b62be40db876b0d7a00cc35c8a4283f70b8416740679946005a02ec06700ba07ec72441f79fce17f205ec9cb02cd000e05e81b70ed61af4001819d21e600640ab85550a9206dc3b4871d148629643028a5f0bd6295a05ec5530aaa15245b78b7300322d8453184f504fa2be45ab825f1695024e043859e811f220c140888c800715542a980030aa600cc5bb80190aa600cc5b085530066023400c886f157a2d2c1788a62811b15ec16a827100a202342cf808f0af609c4046859f0a9246fa047cd090d02004c83b8092811b1554028827105aa00642bd80bd09f60234101808f03ee3422101c55504e20b5400c857b07da292c05b906e817b014428d87210179076e62b81da840318343ad419b834e066a0ffc25d046104d609a82ed19fe10d41bd891083fb06dc3b5856112da1e1a0f8c38b0b4216b4864405980b209020f7c059096d011e02c804683db01640f6411780b2045a0ecc059229d073602c8672837b01642c141af80b2411a0d6cb73135a079453141a3803215620cdc5750519065e4c0817b138506460b9817115a1057e5e18b5282a711ec4984147802e305a0a2c6031bd904f622b81808277119400b4121889611745cf411185261854360863920b503762ab8b5681af09f40ab8fba817717e43b586bd21e62962058cb41140e302c5994077837a11f40d283ce80df037c667405d80ce07f41008ef480b7463c075405980de016403b876b0bf2177402d805d0fae1eb405d880480df01bc0588058817706947ea40b18a9241ac3fd40778d9e0372037c7d302421daa02fc0eb0baa035a02cc0b100ee1e7c03787f1102a016c02f805910120fd40b8813a816301bc3f387d305c201dc633879880ef1ffc0378077022202c402d805d027a02ec4e382e10d9e1b8418083dd028a09740bd87c8828b40243d740bb80b6017405d87ca827b02c452d87b900b201743d2817b04ba0684105913c822302c43dd87cf00b6017408841218d9e251a088cfd503421e9a05dd1950f6d02c605d8111206202c2088c0bb022240c439a4111a2e21ff440f815f097a02ec02d80591c5638b470f862d02222064254881482231fa440482e10fad03764a387d2817702ec3fc869900b6017c06e87e5102a20043c4872b0cce251a06ec0bb0ff21a643e3811101ba1cc43fb805b00be123439586670242251c3e7412180b6017c246872b0cce12ac02e89c70c2e1f52088c05b00be01743f7880d14b62cd47fe89c681bb016c02e86cd01ba1fac40a89c70fb103763668ffb00b6017c02e848d091e0b4c3f240bb828e02ea03bc4a300ee02ee53d90310ff101de02f805900ba01dc3fc904b188233dc84683d3195901de2ab807702a6128c08880bb01ba1f5c22587d08223016c02f87c10f72251c36986450f8a354c3f040dd817615343e887d700b601643fd82f706b639440a28ec28177016c02e8fd5034e068400c87b080ef119405d80df0da21ee400c80768177016c02e87bf0faa3f540d087aa80ef016402e80df0d5a1b443ee406f80de02ec06e82d70242017c02e813d0ff201dc088815fa0820bea09ec4a314f503760af805b00b21e643fa80dd0279057e03780bb002e11943cd80db0da21f52090c12102a71aa48dd412180ba1fe48258076817701bc090882113c202ec3ab41218032206a037c12100de204c02d805f1046123439580bb8cce251c3f1406f8fee054c354805f00b601bc7d6848d101101be02d87270e561a1c32886670176251c03787fb02be1f5c1fa84a904ca1f420afc01708ce1f52037c15f0aa201bc576415f86de1f5c037c01700be01bc23687cd0f2e05544e8415380be)) (q (ReplayFast.packedGroup 6 0x55c0ee8944807700ec01889a305b229640038b57036e1dac2b886cf0d7a00c4626849303f60162003cb57036e1dd433487691f721dc431e876b0d9e0a542ec8035006204b402d806713021f0c4b98795227646a4688815d047202bc1e3804903b20f6483980070312046c23c406796ae06dc02d8031017e28dc3b586bd006a27145698a7f172643cc13e804480b729645ab81b70eea19a43b48fb90ee218f43b586cf0d7a0a542ec8031025a01643ca913b23523444057815d04b608e41e3804903be1ae40e1404985c2471416885b1050a0a0c08d8677210a171c0de81170b0a01242964059956600d65ab8035036e1dac39f8073033a34a45aa4035806a02fc018403596ae00d4179404f86760612022c7750cd21dac36783dd22760e9c8e24031910200c40db876b0d7a036c03d8292806300c406e8184806300c45ab84610392013c06d8045036e324c3b98671020e05c451a404f906a013c01888b1039211842fd876b0d7a15244558d0310b9013e018836f03460162018c05b00622274225805906de15342ad88ad06b63de441a8053028900c602d805900ce1284018859507f6029a018c031012605c449080530c2500c6225806700b20dbc02d84a101b624e4029854d168e113c0278031007e154c5d081a517ae0dcc6db404f81b60ce45eb804e8127019c0228093014a112c56340a5822601143f680590942016c1b7890500a6376c0a780a501e200c401f8dbb034a068456985231301029600283b10191024e06d805b008a2b1c0bf890480cf03ac06d805b00ce014c6c484571665019e2a980eb01b6016c1b78931128a115c19d834b1d3d016e02c80450872119402d806702e22abc4828091812a154c569406780b2119421c883511220254048405b80b2119407581c10c0639b202cc881008a06445ac806701b61a8452d805b008a06440338b5900b2024c0c2892101b606948c881788127155c02d405981b61a8402c408f8aae0612043c55301d224e202dc05b00cf0114559405b969e2d5c02d888116aa140c0db876b03ea00ea02dc1b70ed6016c42e911515060ad453f405b80ce067406b805a80cf047c02dc8b116b205dc1788ba6808b01145ab8b590bb201ec05d40598aa629fa022c04500b6019a022c05b00b20afc00b85250aa6153404384bd16b2061406d808f0b4a011402981a51b021a8c6d9408f830a3a6c20e841f089e3dcc6ee83751ef5021e25e8185011e20d40298ddc80b701646078185002e119415f805b01d6014c0e08d8080b7343449c893112ba23c202cc05b00b22d5a02dc11f033a2ef45034059802e016c2328059030a10e40438a17113a2de413d85531a0e0cec5d040878126005c02c81850872021c2a98a2311c202560d28180810f154c0434093802e016c2328059030a10e44488a1303c6321c36180931261021e06f83f1206e302c3618c7d0c822c2202dc08700b62d62049c6710ea102462a988aa810f01640c28a17173e2274643817301b61b0c33889af1271016e02d808701b62202043c059030a005c21c808710ae321436186710212014c41a408784c62e0439986bd21fe27aa02dc059030a005c21c88a91442036c64386c30ce206540844059802e119c23487c70161013e2a98ba0808b47044a1403b934600d60018b50805b2dac6948b7480570ed418e83a480530df40c24005805600b401480050c3e167c015854f012900b61f484bd005100ae01a802b030a00b41c08044806b00ac0c2802d0076001430f859f009e2ea2016c02b030a174c2e885d5193230740ab8a46805700b461580290baa174401a8c21030a326460e83710056309a01ac029000a187c71484e1012500b60168029000a17442ea8059006a00ac6874035805a00d402cc0050c3e024a01ac029005a461c01a402d830a00a425385d30ba217541a5802d008a0dfc1ba8a471a8a13843e381f7032501160c285d30baa0d2c01680290ba2031c015c4e108d500a62e985d5010e00ac0c2809100520d2c016c1ab07020dec69b4029805a02440158087005200ec01ac5d30baa0d2c69e80f50eca3392016c0910056061400285d30baa343c1a58034805700a42e885d5099a00a41f485d10baa06d401485911abe033c6a483c300b634c40b180051a1e08dc04380ab06de01140148d630a9e01640798527005633940f68c3d005a02ca02dc02907d2029402d8d5f055207ca079c3971a79033e1c88028814b00a401d80290ba217542668d20812300a42e885d50999021e01485d10baa00ec2668c2a807717442ea81b507d21b7a014c00500522f1c02280910c42174c2e880871a1e34842728d551abe428c16182ad077234c46728163046e09342d281d50075021e31085d10baa13a42374029800a00a41b780910ba217546088c27185e30ac05283b907263084024846f206230542638bff21460f940b08c190e0e08dc0e640298122001430f859f0ba217540438029030a17442ea847106c5031e69b8d3906f23072059c00504a102960028bc701663042048c6210872139402dc5d10baa06d201dcacf035d00b600285d30c46187c0c5802c806b001460883811a0900b658f81b2805311c46154005805200b400281850ba617442ea899f135a269c4d580cf134100b62e981f9036607e4016859d006a00142e985d10b2615642dc85b717ee) (ReplayFast.packedGroup 6 0x1c26c802d10fd01ce028802a80e317d401580bf00c600ac019819d04da07c2031c019005501164258b9310c500b63b48fb90ed61c9402280cc805701c4015802d023d011625884890aba4482016c19d220e00b43b5402b8056297403180450056018c02b807305b206dc3b586cf0d7a128c5b581fb156d01ce0158007036e1dd433487691f721dac35e80b900e6322c31a89ba81732fb44ec8a95041a2b8a039c02b17262612038c02b16d5018e03182d9005606dc3b586bd0d9e02e45ed8a5b02ce06740388073092607ec56d40b9836e1dac05c819d005b1cfc01640b9805601cc52e802b156e00ac5b582e11fd6001a038c02b17b6176463c8159223500b6015802d22aa2972031c2f3036e1dac35e80bd0ed23ee40158c7916ce15845b58a5d01722ada02bc02b124a06dc3b586bd047623ba022c06705e500ae022802b00e2015c03180d9157e2ac455c91070ed23ee455d8007096218ba06cc0d90d31015e08f819d036e1dac39f8d2900ae2982022c0dd008a299206ec045169a177411a892c80af047c14e81b6808b441c3b48fb90ed61cfc015804500ae15c4279897b1a520ce40ce811f00c6037452b865b207a296a06ec5d91311015e5a48b5f07762982022c0f3220e1dac35e873f005601c42b8897b1a520ce40ce811f0126018c00385c50dda1d5406a90ff14bd00ae0228057036e1dac39f802b033a34a4074807101ba0b6425180f081bb06dc3b5819d042e1af417490f310b5015e02287c722ed0116015819d036e1dac35e8056805703a40db876b0e2600ac0c2800702722abc0228461166a2cfc32e8a54808b03a40db876b0e2600ac0c2800702722abc038811f05b21b3c35e80ed167e07ec52a402b80e2047c07485f50056458c049402b86de06dc3b586bd0a06001c06e8571005624b46818a64805706dc07487750cd21dcc323876b008a29544778a5b146611444c6812b02fa00aa022c0e9036e1dac35e90f3160609f402288fe81e729845ba8b03125103c60db876b0d9e1af45308abb03f62dd2074c073036e1dac35e819d00ae06740db876b01be346a066c7690e3a3ee43b58725224212c40668245203103361fa843320220334244402b8056332a06ec00703fa34ac24b8bf11239036616b82710112428c1894067811a019a056c469002d019e25182d7052e019c13883090159019e2518c610112087c03340c1818225d409f40c18c2a081c810867b0c7e3fcc372829301820c1206bcf731eda121475c40cf82ea0e740c240c98c4a2ee2002c0050191031e002818c8177001412c40b3800a0f2a058c005066502be002840681030014040409b800a026a055c00504c10296002853c812b00146044093800a0d4a048c0050661023e00289ec810f001465c407b800a046203bc005155101d600284e280cf00147e94049800a166a01dc005044500d6002832880630014315400d8dd203dc1fd8428800f001c2a98035001a2b4c0068035120a003401a8049030a014c01889f3000e01dc2a68ad4806b001c00b8439006200d42328a07166609ec06f8a910cde00ec08440558d36061201ac031140e29645a78b410cda2d62018c0070aa629645a88921000e00c4024803502aa01540c281a521e61b0431c8bc3161e15bc0a5833b0efa2cca02ac0070a9a2d4a01dc0491326061201ac00d00920614003890500aa2b4422e803501222aba01ac049030a003402a8ad108ba00ec01a8031094a00344828049030a014c56a8007158e0d6c3018ded00b30da4085832e80ab00344828049030a014c01a8ad5000e01542328ac708960d6c6f687390c961ac202ac007001a24140248185155e115c048403b801a2414024818500a600d456a800700762b442878aaf158e037c1ad8d81207e0da46ea403b801a2414024818500a62d642639125097a377201ac54d000d003601a803b02f600345ac81a70d7e23c489e83c50dc100ee01a803b000e153400681a7000e015402c8067027a023a033cb871f3224c202cc7470cca43cc06c829280ab001c00681a70a0607e4232854d0aae06cc0c280550e8e199414980d500da09e42ce81ff021d0156003854d034e15d40af403b801a2d6452d82e10556250a006cb41001a00ec5ac8055097a00c402c84ad009211b42528031000e10b453d400d807601545cf800d00aa2f0403381a51285019e02a8075000e00c42528059040629ea01dc05500b2003401d8bc1173e250c0d2807500621294003855714f6061409083b080772d6402a84bd00b2019c01d8b410062129416c8007088e12b46b08c1280772d6401d8a13063e285a033cb5900aa12f4003803500ce155c04381852306014c04a8b831be9019e0188059000e129416c8c130aae0ec402dc45d0309016602a8b5905fa270c0cb89b705e225ca02ac00d00aa001c4e2855703660614466805321aa001c4ca80951b7611944d94055809200d40c2800700620b642518c130112180c1d8844b174a24e44218a728093155c003403b80760b8c00383252012037c37086bd0aa6054c5c2403b85c61f1c4058b35181640dc06f86bb0d7a01547dc86e10bca1a441808303048605741e380af03dd00d65a8800d8aa6001e5ac8b57006a00345ab803b146e00c405f803b000e01240f28b57006a3fe4569404996ae001c01d857303fa00d4365801915a6))) (q (q (ReplayFast.packedGroup 6 0x330c30d85cb00bd00e62ab8002801f000c2ab80030d0a00540078427007215341b4400f80061534342800f007d01067cf8fab032237ca01fd02d094a013201cc041007e00e4067859d01910136009801900860134008868501ee189431480d30142033a026c04d1fb61092026c047019e034c06840478006186c1a7885901f217bc08382a508fd010e2a980028027000c2a98012807b00f4021813300c605f40268873106d004e00c8047002617242e285bf00be0254028871f0855018e00184bd002e2ac402b805b086a07ac25588a680af296c44f87a31761014620a80d3019d011e00185bf003211fc00384bd028e0fec2e685c90b8a04a402382ad012a022c06980cf0f0a023c09a887f02fa220c026c4a91af605247744047883200ce06780d30dd1006600c801b80061284232855310b2029a00cc00309421194051842a80070064001815e8033006c08f815f003203b40928033008e006c090811b02a6045c0bb873b0cd244f403940478aaa057a019c05102bd006e00d804b02b20064042815707a200ca022cddb1ee206547bc401b808a153c02b815900ce018c0d980850066055c0268047008a34a43a3866302aa083c034801b06ba026a00dc01b08e61ddc260821280cf05140ac80570336055a031c05702b202140d9816280af1524022404d82b201142a4813e808f05640924045800e011c0228019097a04bc2aa80730eee014c6fa4047808a0064871404582b204fc0ab815902e6052a00dc01b008a056402387c7009a018c05e404d81be011c0a087c700360564022804c808f00640ab801b00660564042804b07a100de5c680e6805709fc023401b808a006c01587c702de04aa015c12b008a00ac33280bf0c1e159c24b8006805700ac06f90fe8057006c02280e9003218240ab8033000e13cc24b80b50e09006e08f812b003601140288157009e153c0b2401b808a051400d812b00ae00ac0388067006e359c06081a1023100de30485ad006e0424046843b0a0d019e02280670c120ef2038c0f1029e03cc67a807080af006c00c8085028a04f402281411acd00de30480dc80570364304811301ea0514022802b162240a401b81568037051402281410172033405e801b00ad02e60a08145008a030c29d871501c202e458c812c81c301140a28c5b028215e40a2804501c1030e0a08579028a01140d580c301c3019c07082e1027204c20d5c141028a011405c8a5b0a7600647f98157052602d60d280b4808b011409f8051008a04fc00c811b025604f40d580be808b000c022406380c61b9a0d5ca3d0241069e0d9903103c2205c0d341a381aa035c0c685aa833f184c6d581971b51067606a81998b56064c0c1cf7b1d7612147ba416982d2374c0c98f6a82d306640c68dd482b7027c749406780ce03320a8c17f1ba904ce21a8cff02fe04ca087c669213d041e01a852081f721d435d40b98172038405e40e789ce468426240d5833a3df2061c14518b502b6278810f02b5027e6c081951d29019e070808c8097012c0cf806701f6012c0cf8019027a005c0c181b30cf204f41a58205009e039a033c0ad0279018e08381a100c5012e25182d701aa054404f8169204e027c06a84a305ae0544025806702d2004406190c4813f128c06a82d702a2019c02584e90dea027c00881a30092417400541a3894613a406a804b00ce1ef404f82d7036200ea0cfc0d50346067a0d3ceff1b66064c78041a389420b5c880419f81b604ec08b419d9f06121475e400187560002097c12f01b212a406e419b824a03b4304819a82ef12b40bb84d8830b0d640c2419986e206120cbc377030906561ba818483270de40c2419186f606120c6c37f0309062e1c0818480a7014c0c2418988ae06120c0c373030905fe1c1818482fb112c0c2417986b606120bbc443030905b60b6809481f703ec0ac40a180260282063c1cf04aa031a05dc08b0175043e30a902281e7043c0bb80f282eb2d1c465815b127905ce05f83f70249059e08f8553156d05960a580bf152e01ca032ced50c063b92030c06100ca3174112412781d6049c7494163858611cc3bb8f0282c315242a6815f82ae00cc0398843017d05762bc83b682b309c45258b1305520b0a060c177018100ae0158b8a82af00ac5b44155805606b2026c02b0099054e015886e829f00ac257414b80562dba042c02b010905160158a74828300ac8a5413f805619aa09ec02b11a904e60158a8c825f00ac86c412d805629e2095c02b1679049601589ac824300ac5a5411f80562af208dc02b16c10466015883c822f00ac4454113805622da087c02b109904260158960820f00ac4da40f58056273a079c02b131503c601589e281db00ac5bb40e980562a8206ec02b177d03660158be6819b00ac5ce40bf8056298a05ec02b14e102e60158864816b00ac47c408d80562302039c02b125501c601589be80c700ac49a405780562262022c02b15b900ce0158b72805b2dac52e89a707f22ada015c02b0a9200ac0cf8007008a126401680330055011600381b70ed23ee4031805700e601c40db876b0d7a1db40228573040206840b34073805a02340154033811a06dc3b586bd0066067487991150ef61582038c84b109e21148708848805b00ac001807300e206dc03181410aaa061405a913722d618543b986470332) (ReplayFast.packedGroup 6 0x3ac81f84e10b2e0f9c03a8143022a0142004c011008a02840218003016e00841a580088043004402280a102c202240104009808a004400180090142010c05b805f076603fc6e940098006004402280a102c2022404e90310046002415980ab00aa138405880508013002401180030022011405081610112010c05b8b2d00fe0c340d9836900f2024c2c880c70731008e0088003008a028405b80348013004400180450142058402180b70b3a166400480a5017a030c07b4009800600442ce8045014205840448043016e0274049826b0732002415981cb015600fa004c0110b3a018c2c9804501420584044800902d200861b585bd004100260018009002201140508161008602dc0858a4100f90086001809d003b026404a401182c2004200ac069014e13ba008c0390022034c01780150a06216407b4015808a004464d9031079a001c01983c903ce01140088c9b079a40c4003803301160092008c003008a11b404e8089002a004400e8021050e0da411080550822020200ac089000600bc281809d012e02ba008c00303960044033903101ee457c04c800706d60154011819c802302240318003013a004400a822106d2172c02a903101ee05b40038199013232da017c043007200bc0398b6302f624b40298da6805f00bc03b808f00d2021c0298179095a377439c8dd480ef12f4022843900ee020c49e8bab010b014c0bd80be8107019400340779db605ec4a680531bb900be5a38bd9010a2fa40728a92800700e400181610086444437f80f9154a3c742ce8b2d0171000e0b081d1008a02240318c01221e05840218169005e027c03b800900060314060832703c2020c27480b5049e014c26940c580c605a40a68007064e0672061c35100a902e605c8dd11d2203fc76840c1833a001a054c17b191e09bc013871b03ae043a03cc055197e167a022c039018a011403c910e808b03040b0864b00860f9c1f580450152139a060c16100c600e406140458182011203cc09d00f1031e004811d021a149c66840c5818a010c0b0807901860274031864b0182034c42c80fc818b058401c80c300c6192c0228079013a00d4069800f0a89030e06280c3021605447bc40c5818a00a40bf8dd2818b3dc40c68dda8187065c0c98dda818303046ea818b1ed503060c081911ba5000e060817f0326000a020c041018637bc0cb8df4818705fc0c98fa080cb12a42588b62802f005c0b3400380ca000a060c19f000500b600b802c817f184c00140bd802e14ba05cc0170b4502de2878002816b005c48340a7802e21aa052c01704ed028e00b82da814311a4001409f8bfe000a04ec5ef0005026e00b8ae0811f005c484408d802e2aba043c01715b5021600b8ade80f7180c001407988fe000a039c01715c501c6232800280db005c475406b8006155c02d4069802e2ac2033c003002e00740e591cf236d018e76b80391bb2041407f8f811d2e00bc062805522be10c481880d5000d017e00184390c06019430981951da5016601c8052809b06246f1404b801e0162024c0170581011e48e80030aa62cdc00b80030aae2abc0b88b3101b606940be80531ffe0a4a00fc09d0005005e00180170c06000c00f8017008e012c65140478006007c02480eb02c2005c01c804d1b023a5c023810b19363a4c0c68e9680bb013c09b404d8006154c67881b30b3a0c540268c8116590136001859d062a0b740268cf10a9a154c1ef8049003e192c02e804b01d6027c093405d800623dc02480170872007c3e3817500ba07a459a8a5b13960a4441b405d809220fc47d827d0006005c21c801f031e08fc49b40518066001a024c0390092000c2a9801f069633c40d98efd00a236ca024c0030aa6007c01c834b0a9a0b5c678818f06220c5c3b7824b04ea0224003805f00ba12ac4e584a3009232b202fc7390456015202ec34b1ee63774028c05307650136001801f038d011e6c081931d2900f60018ac3016e01aa00fc003002e180c00f8047007a32a4001803d002e007c20d82d501121c6410f8316807b00f4001801f05aa154c2bc82710142057201ec1610006007c00b804d01120f7c2088047027610e42a981b30b3a0c5416e80c703722cb402e8b0d00790136001854d003e042c00b8467083e011c2a981a6803f000c003854d002e180c0238467027612f4026805508620dac1b48099003e048c0d1404d8006013400b86030b3a2a14627800c809b000c00b86030b3a06fa019c03301ad011e00184a505ae005c02382030e31011e00180170c0616641f1402781be01bc013403f988e015201ec8cb11ae07a44674035838e000a019c5ab032a060a007c0030aae000c2a9800f094a1484019803506ca02640684033800612940078521094215341b48032806b003c21384a100a20342007c03f0196000c21084150c3600fc3008035072a003c25280170e3e216425080070a9a12f40239031214603dc13b80d30079011e250861b0c4a01ec043807909f100fe001885908fe17bc07c400f801e000c01f8417009a011c3148625045a00fc2528012809b00fc2528c5d0026000c20b80478a9a01b2007c415001e1294023403f8846109c661800f007e010c15386290c4a1674080403f800600e42138cc3007e17b406781c506d100fe01c84230c36033c01f80a5015500fe2138423001e)) (q (ReplayFast.packedGroup 5 0x1a006c00d00021f1c037873316b603bc00340058002010c002800f0012004433c88bb0006217c17080fb21fd00460008093004a0ec40068b36800b0004023800b001a000402380590009002e004800b001a037c0218007129223ca007c009001e010c492400f80860024016400b8002007c004c0010012023400580030bc2003c0d2839f14a9003e00080091239002e0048001167d002606f8009001600e402e400b834a0442004c0df001a002c30a8039009e349c3a28641001216cc205400d80720622005c92d005200e406f80030bc213c4027818919d61c5c38886390c7a3ee428685290a5606a40c2840f005618c2004c04f081600bc2074005893e05c401340018072001c0068025001e40c40098423084a1a140028fdb0756003c16c800901ce130c00080228013003c05d80d3006e002a002c025001e004c211800d084a0eac004859d0dee06c400280e30021001604e80048027002404e800d0b8a17340598025001e0054021859d0076028c0308012802b17141fd80250d3200468af80430366003c003801b09ce00444e5817d00ca3c52006c00d000d004600d8b42801b006c00c800d0022019402b8068802300640068015097a3b9c6d7802502fe3ba2006c009013a129400e80250846033c00885cd01220264006401d8032002400d8b4300ca12f404e8025004210b40258533003a44ba00ac015097a0094007802102c2113a00dc0250035008e01e80308037006c1ef805b000e131c25e8023125a014c6d68df502f601940344023892a12ac26b8df51dd21ccc07f805302f61af487f806c8037016c004809d00460264019801b000d00ce49680070762131c25e84ab0082012c29980948047131c00384bd003624b425580411bea3eac897818d099d006e0b084c7097a012c010808500d10066250807109d9000e0048039004615fc01286090006006402181b3003625544698455015a36d40818f08803706cc0298c3900a606cc01289d503422ed40be8dba800715fc4948019004615fc0018032803315fc4948053003600640dd81790086014c2bf803505c2076c0d2809a806b15fc53b401b804a15fc00c852702f2371c02d8181006a370400d8bac8033008c012851f0afa00640c387391bd900662bf805b02fa00d400c8bac806b06242bf808d05c229ba019c053004a00fc01a87010066378c24d8093008e225a01fc51f0096378401ac5271b7d00ce029804c805f1854201840102d60a3a014c2950011000e1568002804b01ec00140238552000a010c29900ca0102008c3b1075a00a41d040098092000e00180450022028405b808900420024011815b00aa) (q (ReplayFast.packedGroup 1 0x62406f800712922a4a000c0011671000e00480170002002c0048043000a1f1c0018b3717b6114c0548bb6800700042f08003001a2cd40bd806b04a6) (ReplayFast.packedGroup 0 0xe402181610006000400380df0312001400184971292017447a40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29785 : (runProg 6 (evenMask 217) (s29785,get4 s29785 0) p29785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h68 h75 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4587 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5453 u127 127),Z1082,Z1082⟩,⟨Z2141,(R Z5968 u68 68),Z2141,Z2141⟩,⟨(R u116 Z3106 116),Z6889,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5004 u38 38) u102 102) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5561 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z6244,Z2306,Z2306⟩,⟨Z3469,Z7090,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z559 12),(R Z5117 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5667,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6496 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,(R Z7526 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z811,(R Z5239 u109 109),Z811,Z811⟩,⟨Z1833,(R (R Z5760 u107 107) u127 127),Z1833,Z1833⟩,⟨Z2839,(R (R Z6738 u28 28) u68 68),Z2839,Z2839⟩,⟨Z3876,(R Z7759 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4715 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R Z5481 u109 109),Z1119,Z1119⟩,⟨Z2180,(R Z6002 u68 68),Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6924,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5023 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R (R Z5586 u93 93) u127 127),Z1368,Z1368⟩,⟨(R u126 Z2386 126),(R (R Z6310 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z7163,Z3521,Z3521⟩⟩,⟨⟨Z626,(R (R (R (R Z5140 u38 38) u84 84) u102 102) u109 109),Z626,Z626⟩,⟨(R u1 Z1672 1),(R Z5692 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z6554 u28 28),Z2626,Z2626⟩,⟨Z3722,(R Z7588 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1888,(R (R Z5790 u107 107) u109 109),Z1888,Z1888⟩,⟨(R u57 Z2938 57),(R (R Z6779 u68 68) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4121 u84 84),Z7827,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4926 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2246 12),Z6056,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z404 1),(R Z5056 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5608 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6376,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3568,Z7366,Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z5163 u84 84) u107 107),Z683,Z683⟩,⟨Z1736,(R (R (R (R Z5717 u38 38) u102 102) u107 107) u109 109),Z1736,Z1736⟩,⟨Z2651,Z6628,Z2651,Z2651⟩,⟨Z3778,Z7636,Z3778,Z3778⟩⟩,⟨⟨Z940,(R (R Z5284 u107 107) u127 127),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z5817 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6810 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4974 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1203,Z1203⟩,⟨(R u12 Z2262 12),Z6116,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3380,Z7061,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5094 u84 84) u109 109),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1557,(R Z5639 u117 117),Z1557,Z1557⟩,⟨Z2485,Z6430,Z2485,Z2485⟩,⟨Z3615,(R Z7465 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5192 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z5736 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2729,Z6692,Z2729,Z2729⟩,⟨Z3833,Z7717,Z3833,Z3833⟩⟩,⟨⟨Z1024,(R (R Z5309 u117 117) u127 127),Z1024,Z1024⟩,⟨(R Z2052 u38 38),(R Z5846 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3029 57),(R Z6849 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4619 u107 107) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R (R Z5457 u38 38) u102 102),Z1095,Z1095⟩,⟨(R Z2159 u58 58),(R Z5976 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6893,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5566 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z6260,Z2316,Z2316⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R Z5121 u84 84),(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨Z1634,(R (R Z5672 u107 107) u109 109),Z1634,Z1634⟩,⟨(R (R Z2581 u52 52) u58 58),Z6512,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3690,Z7535,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z828 1),(R Z5243 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1845,(R (R Z5764 u109 109) u117 117),Z1845,Z1845⟩,⟨(R u120 Z2857 120),(R Z6744 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3880,Z7778,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4907 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5489,Z1125,Z1125⟩,⟨Z2187,(R Z6012 u68 68),Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z6928,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5029 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u75 Z1373 75),Z5591,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2402,(R Z6324 u80 80),Z2402,Z2402⟩,⟨Z3527,(R (R Z7297 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z5700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6572,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z7592 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5263 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1897,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2942 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R (R Z4147 u38 38) u84 84) u102 102),Z7839,(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5524 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,Z6070,Z2250,Z2250⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5618 u107 107),Z1461,Z1461⟩,⟨Z2455,Z6386,Z2455,Z2455⟩,⟨Z3575,(R Z7412 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z695,(R (R (R Z5168 u84 84) u109 109) u117 117),Z695,Z695⟩,⟨Z1758,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6638,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3784,(R Z7648 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5291 u109 109) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5822 u109 109) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6825 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4227⟩⟩,⟨⟨⟨Z247,(R (R Z4980 u38 38) u102 102),Z247,Z247⟩,⟨Z1210,(R (R Z5543 u93 93) u109 109),Z1210,Z1210⟩,⟨Z2285,(R Z6130 u28 28),Z2285,Z2285⟩,⟨Z3386,(R Z7068 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5101 u84 84) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1574,(R Z5652 u127 127),Z1574,Z1574⟩,⟨(R (R Z2504 u80 80) u128 128),Z6440,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3620,(R Z7483 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5741 u38 38) u102 102),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2740,(R Z6713 u68 68),Z2740,Z2740⟩,⟨Z3858,(R Z7737 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z1044,(R (R Z5422 u93 93) u107 107),Z1044,Z1044⟩,⟨(R u120 Z2073 120),(R Z5856 u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3033 57),(R Z6859 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4636 u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5464 u107 107),Z1103,Z1103⟩,⟨Z2164,(R Z5986 u68 68),Z2164,Z2164⟩,⟨(R u62 Z3181 62),Z6897,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5013 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5571 u93 93) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2321,Z6276,Z2321,Z2321⟩,⟨Z3501,(R Z7128 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z606,(R (R (R Z5127 u38 38) u84 84) u102 102),Z606,Z606⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5678 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6524,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3707,Z7553,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1850 116),Z5772,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6767 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3884,Z7793,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4911 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5509 u93 93),Z1129,Z1129⟩,⟨Z2206,(R Z6020 u68 68),Z2206,Z2206⟩,⟨(R Z3233 u64 64),(R Z6933 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5034 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u75 Z1379 75),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2413,(R Z6340 u80 80),Z2413,Z2413⟩,⟨Z3534,(R Z7302 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z654,(R (R Z5149 u84 84) u109 109),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6586,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3758,Z7601,Z3758,Z3758⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5268 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5801 u107 107) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6795 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z160,Z4954,Z160,Z160⟩,⟨(R u71 Z1169 71),(R Z5530 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨Z3351,Z7018,Z3351,Z3351⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5068 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1471 u30 30),(R Z5625 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2461,Z6408,Z2461,Z2461⟩,⟨Z3593,(R (R Z7444 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5177 u84 84) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1762,(R (R (R Z5726 u38 38) u102 102) u109 109),Z1762,Z1762⟩,⟨(R u116 Z2700 116),Z6664,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3801,Z7684,Z3801,Z3801⟩⟩,⟨⟨Z971,(R Z5297 u127 127),Z971,Z971⟩,⟨(R u71 Z2016 71),(R (R Z5831 u109 109) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6839 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨Z287,(R (R Z4991 u38 38) u102 102),Z287,Z287⟩,⟨(R u120 Z1223 120),(R Z5549 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6144,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3437,(R Z7074 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1584,(R (R Z5656 u38 38) u102 102),Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7502 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,(R (R (R Z5746 u38 38) u102 102) u127 127),Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R Z6718 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,(R Z7744 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z1072 u117 117),Z5431,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R Z5868 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6874 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4671 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z5474 u107 107),Z1108,Z1108⟩,⟨Z2171,(R Z5994 u68 68),Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6919,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),Z5019,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R Z5579 u93 93),Z1359,Z1359⟩,⟨(R u62 Z2358 62),(R Z6296 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R Z7133 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z620,(R Z5136 u84 84),Z620,Z620⟩,⟨Z1659,(R (R Z5683 u109 109) u117 117),Z1659,Z1659⟩,⟨(R u116 Z2599 116),(R Z6544 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3713,(R Z7568 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z854 65),Z5253,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1858 116),(R Z5782 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6773 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4079 u38 38) u102 102),Z7812,(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4915 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5515 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨Z3319,(R Z6939 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R Z5041 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u75 Z1386 75),(R (R Z5603 u38 38) u102 102),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2425,Z6360,Z2425,Z2425⟩,⟨Z3550,(R Z7354 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,(R (R Z5712 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z6610,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3763,Z7614,Z3763,Z3763⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5278 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5809 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6801 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4959,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2258 12),Z6107,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3372,Z7057,Z3372,Z3372⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5088 u84 84) u93 93),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1546 126),(R (R Z5631 u109 109) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2477 u64 64),Z6416,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3609,(R (R Z7449 u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5182 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R (R (R (R Z5731 u38 38) u102 102) u109 109) u127 127),Z1768,Z1768⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6680,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3823,(R Z7693 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5302 u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R (R Z6843 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5000,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,(R (R Z5557 u93 93) u107 107),Z1235,Z1235⟩,⟨Z2299,Z6160,Z2299,Z2299⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107),(R (R Z5113 u84 84) u93 93),(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5661 u38 38) u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6476,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7518,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z775 12),(R Z5233 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1825,(R (R Z5753 u107 107) u109 109),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6733 u68 68) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3868,(R Z7750 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z1076,(R Z5446 u109 109),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5956 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6885,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4531 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4595 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R (R Z5454 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2143,(R (R Z5970 u68 68) u80 80),Z2143,Z2143⟩,⟨(R u116 Z3117 116),Z6890,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5005 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2308,Z6248,Z2308,Z2308⟩,⟨Z3470,Z7091,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5118 u84 84) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5668 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,⟨Z3668,(R Z7527 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5761 u109 109),Z1836,Z1836⟩,⟨Z2842,(R Z6741 u68 68),Z2842,Z2842⟩,⟨Z3877,(R Z7760 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4731 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1121,(R Z5482 u109 109),Z1121,Z1121⟩,⟨Z2183,(R Z6004 u68 68),Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z6925,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5025 u107 107) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R (R Z5587 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u126 Z2390 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),Z5693,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R Z6560 u28 28),Z2630,Z2630⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z877,(R (R (R Z5260 u38 38) u102 102) u109 109),Z877,Z877⟩,⟨(R Z1893 u38 38),(R (R Z5791 u107 107) u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2939 57),(R (R Z6780 u68 68) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4123 u84 84),Z7829,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,Z6060,Z2247,Z2247⟩,⟨Z3325,(R Z6961 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z405 1),(R Z5058 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5610,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6380,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3569,Z7379,Z3569,Z3569⟩⟩,⟨⟨Z684,(R (R Z5165 u84 84) u109 109),Z684,Z684⟩,⟨Z1746,(R (R (R Z5718 u38 38) u102 102) u107 107),Z1746,Z1746⟩,⟨Z2656,Z6632,Z2656,Z2656⟩,⟨Z3780,Z7639,Z3780,Z3780⟩⟩,⟨⟨Z942,(R Z5285 u109 109),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z5818 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z6811 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2279,Z6120,Z2279,Z2279⟩,⟨Z3382,Z7063,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z5096 u84 84),Z473,Z473⟩,⟨Z1560,(R Z5642 u127 127),Z1560,Z1560⟩,⟨Z2491,Z6432,Z2491,Z2491⟩,⟨Z3616,(R Z7468 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),Z5210,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R (R (R Z5737 u38 38) u102 102) u127 127),Z1790,Z1790⟩,⟨Z2732,Z6698,Z2732,Z2732⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩,⟨⟨Z1025,(R Z5312 u127 127),Z1025,Z1025⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5848 u117 117),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3030 57),(R Z6852 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4621 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z5458 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2160 u58 58),(R Z5980 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6894,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5010 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5567 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨Z3495,Z7104,Z3495,Z3495⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5122 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1637,(R Z5673 u107 107),Z1637,Z1637⟩,⟨(R (R Z2582 u52 52) u58 58),Z6514,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3691,Z7542,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z5766 u109 109),Z1846,Z1846⟩,⟨(R u120 Z2858 120),(R Z6745 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,Z7783,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4908 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z5494,Z1126,Z1126⟩,⟨Z2188,(R Z6014 u68 68),Z2188,Z2188⟩,⟨(R (R u126 Z3210 126) u128 128),Z6929,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5030 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5596,Z1374,Z1374⟩,⟨Z2404,(R Z6328 u80 80),Z2404,Z2404⟩,⟨Z3528,(R Z7298 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5146 u38 38) u84 84) u102 102),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5703 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6576,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R Z7593 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z887,(R (R (R Z5264 u38 38) u102 102) u117 117),Z887,Z887⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5796 u107 107),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2943 57),(R (R Z6788 u68 68) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4151 u84 84),Z7843,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4933 u117 117),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1163 71),(R Z5525 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2251 12),Z6072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3337,Z6988,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5064 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5619 u107 107),Z1464,Z1464⟩,⟨Z2456,Z6392,Z2456,Z2456⟩,⟨Z3579,(R (R Z7413 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z696,(R (R (R Z5171 u84 84) u109 109) u127 127),Z696,Z696⟩,⟨(R Z1759 u102 102),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2694 116),Z6644,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3786,Z7656,Z3786,Z3786⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5292,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z5827 u109 109) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4982 u107 107),Z268,Z268⟩,⟨(R u120 Z1212 120),(R Z5544 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2289 u107 107),(R Z6132 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3388,(R Z7069 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5102 u84 84) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1577,(R (R Z5653 u38 38) u102 102),Z1577,Z1577⟩,⟨(R (R Z2505 u80 80) u128 128),Z6448,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5217,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R (R Z5742 u38 38) u102 102) u127 127),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2741,(R Z6715 u68 68),Z2741,Z2741⟩,⟨Z3859,(R Z7741 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z1046,(R (R Z5423 u93 93) u109 109),Z1046,Z1046⟩,⟨(R u120 Z2076 120),(R Z5858 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3034 57),(R Z6864 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4643 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R Z5465 u109 109),Z1104,Z1104⟩,⟨Z2166,(R Z5988 u68 68),Z2166,Z2166⟩,⟨(R u62 Z3182 62),Z6898,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z325 71),Z5015,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5572 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨Z3503,(R Z7129 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R Z5130 u84 84) u109 109),Z609,Z609⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5679 u107 107) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2589 116),Z6532,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3708,Z7557,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R Z5249 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),(R Z5773 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6769 u28 28) u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3885,Z7798,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4912 u84 84) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z6028 u68 68),Z2210,Z2210⟩,⟨(R Z3234 u64 64),(R (R Z6936 u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5035 u109 109) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u75 Z1381 75),(R (R (R Z5600 u38 38) u102 102) u109 109),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2417,(R Z6348 u80 80),Z2417,Z2417⟩,⟨Z3545,(R Z7303 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z5151 u84 84),Z657,Z657⟩,⟨(R u65 Z1703 65),(R (R (R Z5709 u38 38) u102 102) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6592,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3759,Z7605,Z3759,Z3759⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5269 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R Z5802 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4955 u38 38) u102 102),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1171 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2255 12),Z6084,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3352,Z7054,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5069 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5626 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,(R Z6410 u28 28),Z2463,Z2463⟩,⟨Z3595,(R (R Z7445 u28 28) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z702 u80 80),(R Z5178 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1764 u102 102),(R (R (R Z5727 u38 38) u102 102) u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6672,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3803,(R Z7688 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z973,Z5298,Z973,Z973⟩,⟨(R u71 Z2018 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6840 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z4993 u107 107),Z290,Z290⟩,⟨(R u120 Z1224 120),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6148,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3443,(R Z7075 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z5109 u84 84) u93 93),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1585,(R (R Z5657 u38 38) u102 102),Z1585,Z1585⟩,⟨(R u57 Z2512 57),Z6464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7508,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5227 u93 93) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1820,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R Z6720 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,(R Z7745 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5435 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6875 u68 68),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4687,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R Z5475 u107 107),Z1113,Z1113⟩,⟨Z2173,(R Z5996 u68 68),Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z6920,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5020 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5580 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6300 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,(R Z7134 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z621,(R (R Z5137 u84 84) u127 127),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5685 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R Z6548 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3715,(R Z7578 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1861 116),(R Z5784 u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2920 120),(R Z6774 u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z4083,Z7819,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4917 u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5516 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R Z6044 u80 80),Z2243,Z2243⟩,⟨Z3320,(R Z6941 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z387,(R Z5046 u127 127),Z387,Z387⟩,⟨(R u75 Z1387 75),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2427,(R Z6362 u28 28),Z2427,Z2427⟩,⟨Z3563,(R Z7355 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5158 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1726,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1726,Z1726⟩,⟨(R u116 Z2646 116),Z6612,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3764,Z7623,Z3764,Z3764⟩⟩,⟨⟨Z917,(R Z5279 u107 107),Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R Z6802 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1182,Z1182⟩,⟨Z2259,Z6108,Z2259,Z2259⟩,⟨Z3373,(R Z7058 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5089 u84 84),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5632,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2480 u64 64),Z6420,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,(R (R Z7450 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5186 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R (R Z5732 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2720,Z6686,Z2720,Z2720⟩,⟨Z3824,(R Z7696 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5305,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z5842 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z5001 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2300,Z6168,Z2300,Z2300⟩,⟨Z3454,(R Z7085 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5662 u38 38) u102 102) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6480,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7522 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5234 u93 93) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1827,(R Z5754 u107 107),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6734 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3873,(R Z7751 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z1077,Z5448,Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5958 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6886 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4535 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4599 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1089,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1089,Z1089⟩,⟨Z2147,(R (R Z5972 u68 68) u80 80),Z2147,Z2147⟩,⟨(R Z3120 u128 128),(R Z6891 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5006 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1254 57),(R (R Z5564 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3471,Z7092,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5119 u84 84) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5670,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6502,Z2570,Z2570⟩,⟨Z3670,(R Z7528 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),(R Z5762 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2848 u56 56),(R Z6742 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3878,(R Z7763 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z35,(R Z4904 u84 84),Z35,Z35⟩,⟨Z1123,(R (R Z5487 u109 109) u127 127),Z1123,Z1123⟩,⟨Z2185,(R Z6008 u68 68),Z2185,Z2185⟩,⟨(R u126 Z3207 126),Z6926,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5027 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1370 75),Z5588,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u126 Z2393 126),(R Z6316 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7293 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,(R Z6566 u28 28),Z2631,Z2631⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5261 u38 38) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1894 u38 38),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2940 57),(R (R Z6782 u68 68) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4135 u84 84) u93 93),Z7831,(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5522 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R Z6062 u28 28),Z2248,Z2248⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5059 u84 84) u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5615,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6382,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3570,(R Z7398 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z686,(R (R Z5166 u84 84) u109 109),Z686,Z686⟩,⟨Z1752,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1752,Z1752⟩,⟨Z2658,Z6634,Z2658,Z2658⟩,⟨Z3782,(R Z7643 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z943,(R Z5286 u109 109),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z6813 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2280,Z6124,Z2280,Z2280⟩,⟨Z3384,Z7064,Z3384,Z3384⟩⟩,⟨⟨Z484,(R Z5097 u84 84),Z484,Z484⟩,⟨Z1566,Z5645,Z1566,Z1566⟩,⟨(R Z2501 u128 128),Z6434,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3618,(R Z7470 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5211 u38 38) u102 102),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5738 u38 38) u102 102),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2735,Z6700,Z2735,Z2735⟩,⟨Z3840,(R Z7734 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z1032,(R Z5419 u93 93),Z1032,Z1032⟩,⟨(R Z2055 u56 56),(R (R Z5849 u117 117) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),(R Z6856 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4623 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5460 u38 38) u102 102) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2161 u58 58),(R Z5982 u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6895,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5568 u93 93) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2319,Z6268,Z2319,Z2319⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩,⟨⟨Z599,(R (R Z5123 u84 84) u117 117),Z599,Z599⟩,⟨Z1643,(R Z5674 u107 107),Z1643,Z1643⟩,⟨(R (R Z2584 u52 52) u58 58),Z6516,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3696,Z7547,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R Z5246 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1847 116),(R (R Z5767 u109 109) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6764 u68 68) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3882,Z7787,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4909 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R Z5498 u127 127),Z1127,Z1127⟩,⟨Z2194,(R Z6016 u68 68),Z2194,Z2194⟩,⟨Z3231,Z6931,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z341 7),(R Z5031 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u75 Z1375 75),(R Z5597 u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2407,(R Z6332 u80 80),Z2407,Z2407⟩,⟨Z3530,(R Z7299 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R (R (R Z5147 u38 38) u84 84) u102 102) u127 127),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5704 u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6580,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z897,(R (R Z5266 u38 38) u102 102),Z897,Z897⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5798 u107 107) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2944 57),(R (R Z6789 u68 68) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4935,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1165 71),(R Z5527 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2252 12),Z6076,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3339,(R Z6994 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5065 u84 84) u109 109),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1469 u30 30),(R Z5623 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2458,Z6400,Z2458,Z2458⟩,⟨Z3589,(R (R Z7424 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z699 u80 80),(R Z5172 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6652,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3787,Z7672,Z3787,Z3787⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5293,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6832 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4986,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u120 Z1217 120),(R Z5545 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6136,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3390,(R (R Z7072 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5103 u84 84) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1578,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1578,Z1578⟩,⟨(R (R Z2506 u80 80) u128 128),Z6452,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3635,Z7494,Z3635,Z3635⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5222 u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R (R Z5743 u38 38) u102 102) u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2744,(R (R Z6716 u68 68) u80 80),Z2744,Z2744⟩,⟨Z3860,(R Z7742 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z1047,(R Z5425 u93 93),Z1047,Z1047⟩,⟨(R Z2078 u102 102),(R (R Z5859 u117 117) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),(R Z6865 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4647 u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5468,Z1105,Z1105⟩,⟨Z2167,(R (R Z5990 u28 28) u68 68),Z2167,Z2167⟩,⟨(R u62 Z3191 62),Z6900,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),Z5016,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5576 u93 93) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2351 62),Z6292,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3505,(R Z7130 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z615,(R Z5133 u84 84),Z615,Z615⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5680 u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2590 116),(R Z6536 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3710,Z7561,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R Z5250 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,Z5777,Z1855,Z1855⟩,⟨(R u120 Z2914 120),(R Z6770 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3886,Z7799,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4913 u84 84) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u11 11),Z6030,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3235 u64 64),(R Z6937 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z5037,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u75 Z1384 75),(R (R Z5601 u38 38) u102 102),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2418,Z6352,Z2418,Z2418⟩,⟨Z3546,Z7316,Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z5155 u84 84),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5710 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z6600,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3760,Z7607,Z3760,Z3760⟩⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6797 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4957 u107 107),Z164,Z164⟩,⟨(R u71 Z1172 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6092,Z2256,Z2256⟩,⟨Z3353,Z7055,Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z5071 u84 84),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5627 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2472,(R Z6411 u28 28),Z2472,Z2472⟩,⟨Z3596,(R (R Z7446 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5179 u84 84) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1765,(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6674,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3805,(R Z7689 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z976,(R Z5299 u117 117),Z976,Z976⟩,⟨(R u71 Z2019 71),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z4994 u109 109),Z294,Z294⟩,⟨(R u120 Z1228 120),(R (R Z5552 u93 93) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2294 u76 76),Z6152,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,(R Z7077 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z5110 u84 84) u93 93),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5658 u38 38) u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6468,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7512 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z773,(R Z5230 u93 93),Z773,Z773⟩,⟨Z1822,(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z6727 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7748 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5437,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5939,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6878 u68 68),Z3071,Z3071⟩,(R (R (R Z4519 u38 38) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5476 u107 107),Z1114,Z1114⟩,⟨Z2175,(R Z5998 u68 68),Z2175,Z2175⟩,⟨(R u126 Z3199 126),(R Z6922 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5021 u107 107) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5582 u93 93) u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u62 Z2364 62),(R Z6304 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩,⟨⟨Z623,(R (R (R Z5138 u38 38) u84 84) u102 102),Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5686 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6550 u28 28),Z2611,Z2611⟩,⟨Z3716,Z7581,Z3716,Z3716⟩⟩,⟨⟨Z864,(R Z5257 u127 127),Z864,Z864⟩,⟨(R Z1866 u68 68),(R Z5788 u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6775 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z4105 u117 117),Z7823,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4919 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,Z6048,Z2244,Z2244⟩,⟨Z3321,(R Z6942 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z5050 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z5606 u38 38) u102 102),Z1389,Z1389⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6363 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,(R Z7357 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5159 u84 84) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u38 38),(R (R Z5715 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2647 116),Z6614,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3775,Z7627,Z3775,Z3775⟩⟩,⟨⟨Z926,(R Z5280 u107 107),Z926,Z926⟩,⟨(R u7 Z1990 7),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4971 u93 93) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1193,Z1193⟩,⟨(R u12 Z2260 12),(R Z6112 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z453 12),(R Z5090 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨Z2481,Z6424,Z2481,Z2481⟩,⟨Z3611,(R Z7457 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5188 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5733 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2722,Z6688,Z2722,Z2722⟩,⟨Z3825,Z7701,Z3825,Z3825⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5306 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2024,(R Z5843 u117 117),Z2024,Z2024⟩,⟨(R u57 Z3021 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5002 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5559 u93 93) u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2302,(R Z6236 u80 80),Z2302,Z2302⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u107 107),(R Z5115 u84 84),(R (R u75 (R Z545 u67 67) 75) u107 107),(R (R u75 (R Z545 u67 67) 75) u107 107)⟩,⟨Z1606,(R Z5663 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7523 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z778,(R (R Z5236 u38 38) u102 102),Z778,Z778⟩,⟨Z1829,(R (R Z5757 u107 107) u117 117),Z1829,Z1829⟩,⟨Z2825,(R Z6735 u68 68),Z2825,Z2825⟩,⟨Z3874,(R Z7754 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z1079,Z5449,Z1079,Z1079⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5960 u68 68),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6887,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4539 u38 38) u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4616 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1092,(R (R (R Z5456 u38 38) u102 102) u109 109),Z1092,Z1092⟩,⟨(R Z2157 u58 58),(R Z5974 u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3124,Z6892,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5007 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z6256 u28 28),Z2313,Z2313⟩,⟨Z3472,Z7094,Z3472,Z3472⟩⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z5120 u84 84),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1633,(R Z5671 u127 127),Z1633,Z1633⟩,⟨Z2579,Z6508,Z2579,Z2579⟩,⟨Z3689,(R Z7530 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1843 u52 52),(R Z5763 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2850 u56 56),(R Z6743 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3879,(R Z7765 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4906 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z5488,Z1124,Z1124⟩,⟨Z2186,(R Z6010 u68 68),Z2186,Z2186⟩,⟨(R u126 Z3208 126),Z6927,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5028 u107 107) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5589 u107 107),Z1372,Z1372⟩,⟨Z2401,(R Z6320 u80 80),Z2401,Z2401⟩,⟨Z3525,(R Z7294 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5143 u38 38) u84 84) u102 102),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5698 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6568 u28 28),Z2632,Z2632⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5262 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1895 u38 38),(R (R Z5794 u107 107) u109 109),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2941 57),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4139 u84 84),Z7837,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5523 u93 93) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2249 12),Z6068,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R Z5060 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R (R Z5617 u107 107) u109 109),Z1458,Z1458⟩,⟨Z2454,Z6384,Z2454,Z2454⟩,⟨Z3572,(R Z7400 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z687,(R (R Z5167 u84 84) u109 109),Z687,Z687⟩,⟨Z1753,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1753,Z1753⟩,⟨Z2665,Z6636,Z2665,Z2665⟩,⟨Z3783,(R Z7645 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z958,(R Z5287 u109 109),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5821 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z6814 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4978 u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5542 u93 93) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2282,Z6128,Z2282,Z2282⟩,⟨Z3385,Z7065,Z3385,Z3385⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1568,(R Z5648 u117 117),Z1568,Z1568⟩,⟨(R (R Z2503 u80 80) u128 128),Z6436,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3619,(R Z7480 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R Z5213 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1814 u67 67),(R (R (R Z5739 u38 38) u102 102) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2738,Z6708,Z2738,Z2738⟩,⟨Z3854,(R Z7735 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z1038,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1038,Z1038⟩,⟨(R u120 Z2064 120),(R Z5852 u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),(R Z6858 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4427 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R (R Z5462 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2162 u58 58),(R Z5984 u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6896,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5012 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5570 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,Z6272,Z2320,Z2320⟩,⟨Z3500,(R Z7118 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z603,(R (R Z5126 u84 84) u127 127),Z603,Z603⟩,⟨(R Z1654 u128 128),(R (R Z5676 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2585 u58 58),Z6518,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3703,Z7548,Z3703,Z3703⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5247 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1849,Z5768,Z1849,Z1849⟩,⟨(R u120 Z2907 120),(R Z6766 u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3883,Z7791,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z5502 u127 127),Z1128,Z1128⟩,⟨Z2200,(R Z6018 u68 68),Z2200,Z2200⟩,⟨(R Z3232 u64 64),(R Z6932 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5032 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5598 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2412,(R Z6334 u80 80),Z2412,Z2412⟩,⟨Z3531,(R Z7300 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R Z5148 u84 84) u107 107),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5707 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z6584,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3756,(R Z7596 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z909,(R (R (R Z5267 u38 38) u102 102) u127 127),Z909,Z909⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5800 u107 107),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6790 u68 68) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4936 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1167 71),(R (R Z5528 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5066 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1470 u30 30),(R (R Z5624 u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2459,Z6404,Z2459,Z2459⟩,⟨Z3591,(R Z7430 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5174 u84 84) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1761 u102 102),(R (R (R Z5725 u38 38) u102 102) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6656,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3789,Z7682,Z3789,Z3789⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5296,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R Z5830 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R Z6835 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4989,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1222,(R (R Z5547 u93 93) u117 117),Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),Z6140,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3433,(R Z7073 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1579,(R (R (R Z5655 u38 38) u102 102) u109 109),Z1579,Z1579⟩,⟨Z2507,(R Z6456 u28 28),Z2507,Z2507⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z5223 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R Z5745 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2772,(R Z6717 u68 68),Z2772,Z2772⟩,⟨Z3861,(R Z7743 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1049,(R Z5426 u93 93),Z1049,Z1049⟩,⟨Z2083,(R Z5864 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6866 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4648 u109 109) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R (R Z5473 u107 107) u109 109),Z1106,Z1106⟩,⟨Z2169,(R (R Z5992 u28 28) u68 68),Z2169,Z2169⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6918,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5017 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R (R Z5577 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u62 Z2354 62),(R Z6294 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3506,(R Z7132 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z618,(R (R Z5134 u84 84) u117 117),Z618,Z618⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5682 u109 109),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2598 116),(R Z6542 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3712,Z7563,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z853 65),Z5251,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1856 116),Z5781,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6772 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4067 u93 93),Z7808,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4914 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5514 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u11 11),Z6032,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3318,(R Z6938 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),Z5040,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R (R Z5602 u38 38) u102 102),Z1385,Z1385⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3548,(R Z7322 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z667,(R (R Z5156 u84 84) u127 127),Z667,Z667⟩,⟨Z1706,(R (R Z5711 u38 38) u102 102),Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z6602,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3762,Z7608,Z3762,Z3762⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5277 u107 107) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5806 u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6799 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4958 u109 109),Z194,Z194⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2257 12),Z6100,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z5072 u84 84) u127 127),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u126 Z1542 126),(R Z5630 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2475 u64 64),(R Z6412 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3608,(R (R Z7448 u28 28) u80 80),Z3608,Z3608⟩⟩,⟨⟨Z705,(R Z5181 u84 84),Z705,Z705⟩,⟨Z1767,(R (R (R Z5730 u38 38) u102 102) u109 109),Z1767,Z1767⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6676,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3809,(R Z7690 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z982,Z5301,Z982,Z982⟩,⟨(R u71 Z2021 71),(R (R Z5837 u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z6842 u28 28) u68 68),Z3018,Z3018⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4997,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2297,Z6154,Z2297,Z2297⟩,⟨Z3447,(R Z7078 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5659 u38 38) u102 102) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7515,Z3649,Z3649⟩⟩,⟨⟨Z774,(R (R Z5231 u93 93) u117 117),Z774,Z774⟩,⟨Z1823,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1823,Z1823⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6732 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3866,(R Z7749 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5445 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2105,(R Z5954 u68 68),Z2105,Z2105⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6880 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R (R Z4523 u38 38) u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4707 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5477 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2177,(R Z6000 u68 68),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R Z5022 u107 107),Z334,Z334⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u62 Z2367 62),(R Z6308 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨Z625,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z625,Z625⟩,⟨(R u1 Z1668 1),Z5691,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z6552 u28 28),Z2613,Z2613⟩,⟨Z3719,Z7584,Z3719,Z3719⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5258 u38 38) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1871,(R (R Z5789 u107 107) u109 109),Z1871,Z1871⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6776 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R Z4119 u127 127),Z7824,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4920 u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5519 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,Z6052,Z2245,Z2245⟩,⟨Z3322,(R Z6949 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z396 1),(R Z5052 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1427,Z1427⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6368,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3566,(R Z7358 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1735 u38 38),(R (R (R Z5716 u38 38) u102 102) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2649 116),Z6620,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3776,(R Z7633 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z938,(R Z5283 u107 107),Z938,Z938⟩,⟨(R u7 Z1992 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6809 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1194,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1194,Z1194⟩,⟨(R u12 Z2261 12),Z6114,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3378,Z7060,Z3378,Z3378⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1554,Z5638,Z1554,Z1554⟩,⟨Z2482,Z6428,Z2482,Z2482⟩,⟨Z3613,(R Z7464 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R (R Z5734 u38 38) u102 102) u117 117),Z1787,Z1787⟩,⟨Z2723,Z6690,Z2723,Z2723⟩,⟨Z3830,Z7714,Z3830,Z3830⟩⟩,⟨⟨Z1023,(R Z5308 u117 117),Z1023,Z1023⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R (R Z6847 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5560 u93 93) u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2304,Z6240,Z2304,Z2304⟩,⟨Z3458,Z7088,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1614,Z5665,Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7524 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z782,Z5237,Z782,Z782⟩,⟨Z1831,(R Z5759 u107 107),Z1831,Z1831⟩,⟨Z2836,(R Z6736 u68 68),Z2836,Z2836⟩,⟨Z3875,(R Z7755 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z1080,(R Z5450 u117 117),Z1080,Z1080⟩,⟨Z2136,(R Z5966 u68 68),Z2136,Z2136⟩,⟨(R u116 Z3105 116),Z6888,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29785 ok29785)
