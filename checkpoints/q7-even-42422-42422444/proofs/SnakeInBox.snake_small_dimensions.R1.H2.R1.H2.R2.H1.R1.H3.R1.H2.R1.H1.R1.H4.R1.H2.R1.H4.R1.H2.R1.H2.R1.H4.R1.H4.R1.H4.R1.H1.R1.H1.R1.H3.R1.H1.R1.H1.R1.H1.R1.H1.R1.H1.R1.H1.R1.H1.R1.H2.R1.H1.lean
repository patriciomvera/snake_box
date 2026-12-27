import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412670170690432434248) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 747687705076613156) (lf 97318390292645) (lf 97318390292645)) (lf 6107586579) (lf 3244315)) (node (node (lf 647215) (lf 6125012661583527231496) (lf 647215) (lf 647215)) (node (lf 837768498751226002) (lf 7305793463174249873470) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332622901280) (lf 3285391)) (node (node (lf 837756402579759250) (lf 972854491231715340) (lf 837756402579759250) (lf 837756402579759250)) (lf 55530505150531) (lf 13282196226605860044900) (lf 1785946)) (node (node (lf 15235063971) (lf 122058139484180) (lf 15235063971) (lf 15235063971)) (lf 119310502125765) (lf 8121147495) (lf 116559775957036))) (node (node (node (lf 2483101701) (lf 9150666036628746534988) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 855785095410728998) (lf 7449485359) (lf 7449485359)) (lf 134154915848388) (lf 3326247)) (node (node (lf 5435957257) (lf 7305658325498614562824) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 8191264204709729747014) (lf 105015911276715) (lf 105015911276715)) (lf 15369789635) (lf 136349911810076)) (node (node (lf 10537353356) (lf 720652913172807692) (lf 10537353356) (lf 10537353356)) (lf 125907840344261) (lf 1957999) (lf 136355548954736)) (node (node (lf 15369281699) (lf 882787995705966614) (lf 15369281699) (lf 15369281699)) (lf 113263389532354) (lf 1999084) (lf 8043645206227906461748))) (node (node (node (lf 1188989885118226436) (lf 136354475212896) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16040583343) (lf 91266445082662) (lf 16040583343) (lf 16040583343)) (lf 52232909840411) (lf 3260741)) (node (node (lf 12013723795) (lf 101164197412872) (lf 12013723795) (lf 12013723795)) (lf 12953575599) (lf 1099004218327990436) (lf 125356405981236)) (node (node (lf 14966595743) (lf 7453367388276404027404) (lf 14966595743) (lf 14966595743)) (lf 12027736546106405347394) (lf 62129856913489) (lf 7822338307344378200092)) (node (node (lf 12416589991) (lf 7305649331493499338784) (lf 12416589991) (lf 12416589991)) (lf 112713499443340) (lf 3326211) (lf 8486457135990288580660))) (node (node (node (lf 95118293082253) (lf 6051162634893771505672) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 909823887121399856) (lf 106114751766673) (lf 106114751766673)) (lf 12913153249393756454942) (lf 3342673)) (node (node (lf 1294487) (lf 74773770665992) (lf 1294487) (lf 1294487)) (lf 1597507) (lf 1108016365720846534) (lf 131954818023496)) (node (node (lf 123705863938193) (lf 882793492458504212) (lf 123705863938193) (lf 123705863938193)) (lf 48933703852103) (lf 64877763379250) (lf 9150611967044938924060)) (node (node (lf 3154468899) (lf 101165808025632) (lf 3154468899) (lf 3154468899)) (lf 14966972615) (lf 3260687) (lf 8855473082258443518004)))) (node (node (node (node (lf 548899) (lf 8412670172889455689804) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 7305703376888051138596) (lf 97318390243469) (lf 97318390243469)) (lf 14698569923) (lf 3211553)) (node (node (lf 1695889) (lf 6125039683181291503624) (lf 1695889) (lf 1695889)) (node (lf 29140413874196) (lf 891817185193279550) (lf 29140413874196) (lf 29140413874196)) (lf 15101313240) (lf 3187075)) (node (node (lf 981886983952621714) (lf 6051225687487578062860) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042086981) (lf 7449698347) (lf 1966192)) (node (node (lf 12013887651) (lf 108857020432404) (lf 12013887651) (lf 12013887651)) (lf 118760746303684) (lf 16712130791) (lf 8486457131592242069548))) (node (node (node (lf 4630618117) (lf 8265123246295321624660) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 101166210482214) (lf 4228243495) (lf 4228243495)) (lf 66526963769417) (lf 3309867)) (node (node (lf 9731940489) (lf 6494019600652427411464) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 108858631127110) (lf 104466155454634) (lf 104466155454634)) (lf 1035953273856082082) (lf 112161729380396)) (node (node (lf 2214846487) (lf 747674510937079820) (lf 2214846487) (lf 2214846487)) (lf 125907571875973) (lf 62129856897071) (lf 94568469331996)) (node (node (lf 12148056197) (lf 891795196571336726) (lf 12148056197) (lf 12148056197)) (lf 1679437) (lf 16040845503) (lf 9150449850652492824628))) (node (node (node (lf 9731907717) (lf 136355548954736) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446957) (lf 1071957877793341482) (lf 62126769446957) (lf 62126769446957)) (lf 50033282596890) (lf 3227975)) (node (node (lf 945853788618670227) (lf 855758702970912776) (lf 945853788618670227) (lf 945853788618670227)) (lf 864796144299262110) (lf 61029942616135) (lf 1523770)) (node (node (lf 12819095703) (lf 891789699013197836) (lf 12819095703) (lf 12819095703)) (lf 127007486189767) (lf 62129789796432) (lf 8855355975473992138780)) (node (node (lf 11879620745) (lf 828753601639006240) (lf 11879620745) (lf 11879620745)) (lf 5436465227) (lf 3260681) (lf 125356405981236))) (node (node (node (lf 112711552835717) (lf 720650709317615624) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607889) (lf 999903583229689918) (lf 132504104607889) (lf 132504104607889)) (lf 123710025195679) (lf 3277145)) (node (node (lf 50031738707987) (lf 693631310173995020) (lf 50031738707987) (lf 50031738707987)) (lf 13356277955) (lf 1108016365720617126) (lf 123158993305676)) (node (node (lf 1008894837821505680) (lf 1071944679626637332) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 48933166964745) (lf 2023651) (lf 98967589650476)) (node (node (lf 837765199746654370) (lf 882793494874718240) (lf 837765199746654370) (lf 837765199746654370)) (lf 53331750395977) (lf 3195157) (lf 8486529196882861523002)))) (node (node (node (node (lf 1597573) (lf 8265123241897275113548) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 882795693897973796) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 48933972369429) (lf 3326241)) (node (node (lf 113261375897744) (lf 720650712538939400) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711622837) (lf 891820485338775620) (lf 16711622837) (lf 16711622837)) (lf 1859683) (lf 105563585773596)) (node (node (lf 15944730714125) (lf 693631313797922828) (lf 15944730714125) (lf 15944730714125)) (lf 97926681115941660810297348) (lf 6577274922) (lf 131956025983066)) (node (node (lf 29140078338083) (lf 6979977236) (lf 29140078338083) (lf 29140078338083)) (lf 1663051) (lf 8121139304) (lf 131952938975276))) (node (node (node (lf 9463472261) (lf 8486529211176512684116) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 1071957877524906022) (lf 11879702695) (lf 11879702695)) (lf 123709622493385) (lf 3260721)) (node (node (lf 11879456905) (lf 765686710423339016) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 111057654382666) (lf 1564735) (lf 1564735)) (lf 57181383442468) (lf 123156845821996)) (node (node (lf 4228112411) (lf 7305703363693911605260) (lf 4228112411) (lf 4228112411)) (lf 125908377182341) (lf 132507192058063) (lf 7822230220953321111580)) (node (node (lf 6912532515) (lf 7231844337501482516506) (lf 6912532515) (lf 6912532515)) (lf 44535388872717) (lf 15973728446) (lf 8265060178308352278580))) (node (node (node (lf 1155085) (lf 9150612001129799385178) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 101166881570864) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 120410684874907) (lf 3162443)) (node (node (lf 46732801187861) (lf 882780300735184904) (lf 46732801187861) (lf 46732801187861)) (lf 4362584096) (lf 61029808136231) (lf 126456722931776)) (node (node (lf 53330676293661) (lf 747682203089190932) (lf 53330676293661) (lf 53330676293661)) (lf 126457260597442) (lf 16175186156) (lf 8486457122796149047324)) (node (node (lf 96768164659336) (lf 747685504442744864) (lf 96768164659336) (lf 96768164659336)) (lf 5302214727) (lf 3195149) (lf 8486484157588052852788))) (node (node (node (lf 918828891648401540) (lf 882780298318872584) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 909835988728627270) (lf 3959857203) (lf 3959857203)) (lf 14967070879) (lf 3244383)) (node (node (lf 10404369013426501148690) (lf 765688905285664780) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 13624729795) (lf 57731273498697) (lf 136353133035596)) (node (node (lf 1008911880453062800) (lf 792726996127137812) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 44535120437257) (lf 1859763) (lf 8486313016404165951532)) (node (node (lf 102266259726498) (lf 8781541979780278698016) (lf 102266259726498) (lf 102266259726498)) (lf 101553310987325458780586000) (lf 3162391) (lf 116561118134336)))) (node (node (node (node (lf 106663500726404) (lf 8855464088253328293964) (lf 106663500726404) (lf 106663500726404)) (node (lf 1433647) (lf 90166933454884) (lf 1433647) (lf 1433647)) (lf 119311307530437) (lf 3162407)) (node (node (lf 3288473613) (lf 6493992579054663139336) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 972885278631592004) (lf 34638576050203) (lf 34638576050203)) (lf 843875) (lf 1277980)) (node (node (lf 88521223397517) (lf 6272613637970259607564) (lf 88521223397517) (lf 88521223397517)) (lf 117111747289283) (lf 15906676941) (lf 136354475212896)) (node (node (lf 10773132750418740527108) (lf 101165136740374) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 120410416455883) (lf 136905708437688) (lf 9150620983040286703660))) (node (node (node (lf 13221601413) (lf 125358956118106) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 891803992664358950) (lf 12819226795) (lf 12819226795)) (lf 123159866671304) (lf 3350935)) (node (node (lf 1543675923) (lf 792708306576998408) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 130849266532432) (lf 4362592303) (lf 4362592303)) (lf 125909316706469) (lf 109963242962996)) (node (node (lf 6375858207) (lf 101164465651724) (lf 6375858207) (lf 6375858207)) (lf 8412670170696942895236) (lf 16040911055) (lf 105563585773596)) (node (node (lf 15503581351) (lf 828753601236353050) (lf 15503581351) (lf 15503581351)) (lf 112713566560397) (lf 3227907) (lf 116560312827956))) (node (node (node (lf 9887797112474236461060) (lf 134702523793446) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 132504104607919) (lf 882802289357127728) (lf 132504104607919) (lf 132504104607919)) (lf 120410617757850) (lf 3211601)) (node (node (lf 152834129715218) (lf 891787499989942280) (lf 152834129715218) (lf 152834129715218)) (lf 106115691323553) (lf 135805726941383) (lf 116561655005256)) (node (node (lf 10625756967207516225552) (lf 84669374873620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 44535120453701) (lf 16175169712) (lf 131951865233436)) (node (node (lf 1400875) (lf 7305703374689027883040) (lf 1400875) (lf 1400875)) (lf 7449731143) (lf 3326221) (lf 9150593965840568942644))) (node (node (node (lf 385041) (lf 74773770174472) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 111063023091786) (lf 12148170915) (lf 12148170915)) (lf 53332690018337) (lf 3228009)) (node (node (lf 120407060603027) (lf 882782497342128140) (lf 120407060603027) (lf 120407060603027)) (lf 15235375299) (lf 66528037642341) (lf 125358553464916)) (node (node (lf 2886000675) (lf 107764488110100) (lf 2886000675) (lf 2886000675)) (lf 57730333810761) (lf 2007269) (lf 109962706092076)) (node (node (lf 24741897609229) (lf 1071944679627227168) (lf 24741897609229) (lf 24741897609229)) (lf 101553901350691461164236816) (lf 3293463) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 131954818023496) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 7305676355290286866468) (lf 97318390292621) (lf 97318390292621)) (lf 14698586323) (lf 3277083)) (node (node (lf 1216014783430770704) (lf 693629114774667272) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1482805) (lf 882809985938522174) (lf 1482805) (lf 1482805)) (lf 53332622835744) (lf 3309935)) (node (node (lf 981871590655615122) (lf 999876089398591500) (lf 981871590655615122) (lf 981871590655615122)) (lf 46734412161093) (lf 13282160193960349040712) (lf 1835104)) (node (node (lf 11476983971) (lf 909834881834975252) (lf 11476983971) (lf 11476983971)) (lf 110514274869385) (lf 991351) (lf 8043735273822407524396))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 882806693175001126) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3162411)) (node (node (lf 3288604689) (lf 7453232278088559411208) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 909835983359918150) (lf 105015911276699) (lf 105015911276699)) (lf 15369789603) (lf 98967589650476)) (node (node (lf 10738704524) (lf 7305649320498383061004) (lf 10738704524) (lf 10738704524)) (lf 112713432342661) (lf 7584211047) (lf 7084324429206577840156)) (node (node (lf 125905692565667) (lf 882787997316579350) (lf 125905692565667) (lf 125905692565667)) (lf 119860593524939) (lf 16577847519) (lf 8265006135112823734324))) (node (node (node (lf 1188989885118226436) (lf 136354743648356) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450033) (lf 7305703380186586021930) (lf 1450033) (lf 1450033)) (lf 51683154083914) (lf 3342661)) (node (node (lf 14161207443) (lf 7231979435594699227144) (lf 14161207443) (lf 14161207443)) (lf 12953575583) (lf 9003074083391570215076) (lf 126455917625396)) (node (node (lf 10671579287) (lf 882782498147827724) (lf 10671579287) (lf 10671579287)) (lf 1468229558850879559) (lf 62129856913457) (lf 8265060165114212745244)) (node (node (lf 11879637129) (lf 738678305187987488) (lf 11879637129) (lf 11879637129)) (lf 129756131049612) (lf 3178761) (lf 9150539922645040398388))) (node (node (node (lf 112710479126669) (lf 6272523563778688778248) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 96764003221552) (lf 132503030833297) (lf 132503030833297)) (lf 1576312652513787934) (lf 3178841)) (node (node (lf 1269787) (lf 972852293282758664) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 1108016365720846502) (lf 116561923440716)) (node (node (lf 123708011454621) (lf 891800691847462932) (lf 123708011454621) (lf 123708011454621)) (lf 57729796874311) (lf 2023669) (lf 8855473069064303984668)) (node (node (lf 10994520702001000833058) (lf 7305793446681575456800) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16040714439) (lf 3293455) (lf 9150620987438333214772)))) (node (node (node (node (lf 1161964990027153412) (lf 123158993305676) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577741) (lf 792723701350400036) (lf 130304007577741) (lf 130304007577741)) (lf 14698569875) (lf 3244321)) (node (node (lf 1433759) (lf 7231844327605877866504) (lf 1433759) (lf 1433759)) (node (lf 134152768102578) (lf 891817186803892286) (lf 134152768102578) (lf 134152768102578)) (lf 15101313184) (lf 3219847)) (node (node (lf 1286173) (lf 6125012663782550487052) (lf 1286173) (lf 1286173)) (lf 46734412128261) (lf 7382777930) (lf 2031736)) (node (node (lf 15235113123) (lf 108858631045140) (lf 15235113123) (lf 15235113123)) (lf 110514207752328) (lf 2023655) (lf 9150539918246993887276))) (node (node (node (lf 2483200005) (lf 8412697198885266473044) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 972878685722574886) (lf 7449468967) (lf 7449468967)) (lf 1549291054346960968) (lf 3178801)) (node (node (lf 10805715085) (lf 7305676339897124077576) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 972886378143219782) (lf 104466155454618) (lf 104466155454618)) (lf 1876069) (lf 116559775957036)) (node (node (lf 4228128799) (lf 7305676342096147333132) (lf 4228128799) (lf 4228128799)) (lf 125908377247941) (lf 7449927727) (lf 8412490002516081475612)) (node (node (lf 15369412773) (lf 82470352060438) (lf 15369412773) (lf 15369412773)) (lf 44535388921925) (lf 16510730462) (lf 8412616116499787612212))) (node (node (node (lf 13490004101) (lf 9150593986731289870426) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 882798992432857130) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245066955) (lf 3260743)) (node (node (lf 29139004465171) (lf 7305793433487435923464) (lf 29139004465171) (lf 29139004465171)) (lf 1581121) (lf 61029942616103) (lf 116561118134336)) (node (node (lf 14966579351) (lf 76972793921548) (lf 14966579351) (lf 14966579351)) (lf 127007486173379) (lf 62129789796400) (lf 9150503880653881835548)) (node (node (lf 12416491657) (lf 7231871362397781671968) (lf 12416491657) (lf 12416491657)) (lf 5436465223) (lf 3293449) (lf 131953475846196))) (node (node (node (lf 112711552966797) (lf 747672307484491784) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 909834889216999492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101321423) (lf 3342681)) (node (node (lf 10404224882845128286226) (lf 720652908340871180) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13624713411) (lf 9076870067985174806694) (lf 125358016593996)) (node (node (lf 1008911880453079196) (lf 765702099425329172) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 57729259986953) (lf 2023635) (lf 8043591158634331406380)) (node (node (lf 95669055742114) (lf 7453376406470775062560) (lf 95669055742114) (lf 95669055742114)) (lf 62127843418185) (lf 3227925) (lf 8855464078357723643962)))) (node (node (node (node (lf 1335443) (lf 9150566957436944203852) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 891802891542118436) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 48933972254741) (lf 3178789)) (node (node (lf 1187857) (lf 720650714149552136) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 909834883848290372) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 109961632350236)) (node (node (lf 18143888187405) (lf 693631315408535564) (lf 18143888187405) (lf 18143888187405)) (lf 112713432342723) (lf 16175177957) (lf 125359358771296)) (node (node (lf 55528894275619) (lf 720658409120333846) (lf 55528894275619) (lf 55528894275619)) (lf 6107537483) (lf 8121139288) (lf 136350985551916))) (node (node (node (lf 11074084997) (lf 8855464092651374805076) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 882796791798988838) (lf 12819243183) (lf 12819243183)) (lf 136904298930389) (lf 3309873)) (node (node (lf 11879587985) (lf 7231916385199915925512) (lf 11879587985) (lf 11879587985)) (node (lf 4362592315) (lf 1071967769371410506) (lf 4362592315) (lf 4362592315)) (lf 55531914428452) (lf 125355869110316)) (node (node (lf 6375596059) (lf 792710507210866700) (lf 6375596059) (lf 6375596059)) (lf 8412670172896167502018) (lf 132507192058031) (lf 8412526031313100505116)) (node (node (lf 6912598055) (lf 7305631313796454940698) (lf 6912598055) (lf 6912598055)) (lf 43985633099844) (lf 3162371) (lf 8412634130898297126964))) (node (node (node (lf 42333143932933) (lf 9150666044325327929434) (lf 42333143932933) (lf 42333143932933)) (node (lf 11216124835161333661712) (lf 101166881767472) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 122060489244874) (lf 3195211)) (node (node (lf 46732801122309) (lf 7453376393276635529224) (lf 46732801122309) (lf 46732801122309)) (lf 4362469408) (lf 131407143526599) (lf 131954281152576)) (node (node (lf 10625612834976808796176) (lf 882790193923571732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 126457663258823) (lf 132507124990128) (lf 9150539909450900865052)) (node (node (lf 101166211170440) (lf 747685506053357600) (lf 101166211170440) (lf 101166211170440)) (lf 6375989323) (lf 3244301) (lf 8855419039062914973748))) (node (node (node (lf 918828892453732493) (lf 891787497707831304) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3557187603) (lf 108863999836230) (lf 3557187603) (lf 3557187603)) (lf 1008928926708908190) (lf 3277151)) (node (node (lf 102815008792731) (lf 792710503452540940) (lf 102815008792731) (lf 102815008792731)) (lf 14161600707) (lf 66528037642343) (lf 1736788)) (node (node (lf 1335331) (lf 101166478606356) (lf 1335331) (lf 1335331)) (lf 57730333745221) (lf 1728691) (lf 9150395803058917769260)) (node (node (lf 1417261) (lf 909815091028377632) (lf 1417261) (lf 1417261)) (lf 101553901283135817486237712) (lf 3211543) (lf 8265096213702441074752)))) (node (node (node (node (lf 1089541) (lf 9150611993433217990732) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 828755801064947750) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109380) (lf 3211559)) (node (node (lf 5435957261) (lf 738665111048454152) (lf 5435957261) (lf 5435957261)) (node (lf 34088820293674) (lf 999906876395864132) (lf 34088820293674) (lf 34088820293674)) (lf 811075) (lf 125354795368476)) (node (node (lf 87971467575436) (lf 7231844329804901122060) (lf 87971467575436) (lf 87971467575436)) (lf 125907840311491) (lf 15906676909) (lf 126459138850916)) (node (node (lf 10773348923200854310916) (lf 972878684648833046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 120410282221763) (lf 1121531563521802424) (lf 7527136372163099492404))) (node (node (node (lf 13221798021) (lf 136354072559706) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 909818389563260966) (lf 16040452267) (lf 16040452267)) (lf 136354006204616) (lf 3178821)) (node (node (lf 1812111379) (lf 792708308187611144) (lf 1812111379) (lf 1812111379)) (lf 4228341807) (lf 130307497435301) (lf 112162266251316)) (node (node (lf 10805829787) (lf 101164465848332) (lf 10805829787) (lf 10805829787)) (lf 8412670172895966150788) (lf 16040911023) (lf 9150449837458353291292)) (node (node (lf 126455515504802) (lf 882790196339834906) (lf 126455515504802) (lf 126455515504802)) (lf 130305886871693) (lf 3252619) (lf 8043735278220454035508))) (node (node (node (lf 9887797121270329483268) (lf 630578715964833800) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953460909) (lf 882802290967740464) (lf 12953460909) (lf 12953460909)) (lf 1826911) (lf 3244369)) (node (node (lf 10604437650) (lf 909801896888844296) (lf 10604437650) (lf 10604437650)) (lf 106115288670369) (lf 135805726941351) (lf 1638472)) (node (node (lf 123705863954589) (lf 1071941381091704852) (lf 123705863954589) (lf 123705863954589)) (lf 48933166964805) (lf 974931) (lf 8855446047466539712540)) (node (node (lf 3020251171) (lf 792721500716531744) (lf 3020251171) (lf 3020251171)) (lf 13893198023) (lf 3162383) (lf 8486529193584326639668))) (node (node (node (lf 647185) (lf 675614716265152520) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 1071967774337515594) (lf 12148170899) (lf 12148170899)) (lf 53332689952801) (lf 3309929)) (node (node (lf 120409073885339) (lf 891789696731086860) (lf 120409073885339) (lf 120409073885339)) (lf 8338874188302428700867) (lf 62129454227529) (lf 126458065109076)) (node (node (lf 11208532131) (lf 108863999754260) (lf 11208532131) (lf 11208532131)) (lf 48933703852041) (lf 2007253) (lf 8043681230626878980140)) (node (node (lf 26941055082509) (lf 828753601907441700) (lf 26941055082509) (lf 26941055082509)) (lf 1728595) (lf 3326231) (lf 136352327729216))))) (node (node (node (node (node (lf 548869) (lf 116561923440716) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 765702101975515172) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 3326235)) (node (node (lf 1302673) (lf 693629116385280008) (lf 1302673) (lf 1302673)) (node (lf 3557179428) (lf 882809987549134910) (lf 3557179428) (lf 3557179428)) (lf 53332220182560) (lf 3342703)) (node (node (lf 981886983952629915) (lf 76972793430028) (lf 981886983952629915) (lf 981886983952629915)) (lf 55530505183301) (lf 13282196226605860044872) (lf 1867876)) (node (node (lf 12013854883) (lf 107757508788244) (lf 12013854883) (lf 12013854883)) (lf 119310502125705) (lf 974951) (lf 8265096202707324796972))) (node (node (node (lf 1409392645) (lf 131955623329876) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 891813892429758502) (lf 4228243499) (lf 4228243499)) (lf 53332287332425) (lf 3195179)) (node (node (lf 5436088337) (lf 747672310303211528) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 8781560015069509140550) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 105564659515436)) (node (node (lf 1302559) (lf 738667311682322444) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 7584211023) (lf 7527046286976412385308)) (node (node (lf 11611185285) (lf 7453376400973216923670) (lf 11611185285) (lf 11611185285)) (lf 119860459299010) (lf 16577847487) (lf 8412580087702768582708))) (node (node (node (lf 145140366778372) (lf 131956831289446) (lf 145140366778372) (lf 145140366778372)) (node (lf 62125695688749) (lf 792726999885283370) (lf 62125695688749) (lf 62125695688749)) (lf 51683154083866) (lf 3162439)) (node (node (lf 12013756563) (lf 7305766411889671651336) (lf 12013756563) (lf 12013756563)) (lf 12819325103) (lf 1099008066820014244) (lf 131953475846196)) (node (node (lf 12819095707) (lf 882782499758440460) (lf 12819095707) (lf 12819095707)) (lf 1468229558850871362) (lf 62129856716849) (lf 8412634117704157593628)) (node (node (lf 12416508041) (lf 738678306798600224) (lf 12416508041) (lf 12416508041)) (lf 129756131000460) (lf 3211529) (lf 119858847760436))) (node (node (node (lf 112711552868493) (lf 6493884492663606050824) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174817457) (lf 891817192172601406) (lf 16174817457) (lf 16174817457)) (lf 123710025195727) (lf 3211609)) (node (node (lf 50031738724379) (lf 999873891047030792) (lf 50031738724379) (lf 50031738724379)) (lf 5033730115) (lf 1071983720075411622) (lf 1671244)) (node (node (lf 123708011454609) (lf 87966299193364) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453641) (lf 2007251) (lf 9150666010240467468316)) (node (node (lf 102816082665643) (lf 7453367399271520305184) (lf 102816082665643) (lf 102816082665643)) (lf 16040845519) (lf 3326223) (lf 9150666023434607001652)))) (node (node (node (node (lf 1204357) (lf 131955086458956) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 7305793448880598712356) (lf 130303739076749) (lf 130303739076749)) (lf 981901281160872082) (lf 3277089)) (node (node (lf 1695903) (lf 7305631303900850290696) (lf 1695903) (lf 1695903)) (node (lf 134152566751396) (lf 104460584615998) (lf 134152566751396) (lf 134152566751396)) (lf 123709958062240) (lf 94568469331996)) (node (node (lf 18143888236565) (lf 7231817308207136849932) (lf 18143888236565) (lf 18143888236565)) (lf 97926090784102505085681668) (lf 7382777898) (lf 123159932829786)) (node (node (lf 8338730055520019054755) (lf 111056043720724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 118760746303624) (lf 2039929) (lf 123156845821996))) (node (node (node (lf 4630683653) (lf 8855446078252865290324) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 999900283486847014) (lf 7449600047) (lf 7449600047)) (lf 1549304248956297288) (lf 3211569)) (node (node (lf 11879456909) (lf 7453250292487068925960) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 1071965570348154950) (lf 104466155389082) (lf 104466155389082)) (lf 57731139018789) (lf 1409068)) (node (node (lf 6375612447) (lf 765688909446594572) (lf 6375612447) (lf 6375612447)) (lf 117111747289221) (lf 13503521126143398363182) (lf 8486276978811053899804)) (node (node (lf 15369281669) (lf 6051252716781923729434) (lf 15369281669) (lf 15369281669)) (lf 44535388921869) (lf 16510730430) (lf 112162266251316))) (node (node (node (lf 13490069641) (lf 8486529214475047567450) (lf 13490069641) (lf 13490069641)) (node (lf 11216124826914795126800) (lf 891806191687614506) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610245066907) (lf 3293511)) (node (node (lf 46732801122323) (lf 882780299124572168) (lf 46732801122323) (lf 46732801122323)) (lf 35738356162593) (lf 57731273252903) (lf 1572928)) (node (node (lf 14966841503) (lf 101165136265236) (lf 14966841503) (lf 14966841503)) (lf 113263121064130) (lf 62129789599792) (lf 116558702215196)) (node (node (lf 12416589961) (lf 7305658338692754096160) (lf 12416589961) (lf 12416589961)) (lf 6376005711) (lf 3326217) (lf 136351522422836))) (node (node (node (lf 774704907479523460) (lf 765686706262409224) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466419) (lf 107764488208452) (lf 1466419) (lf 1466419)) (lf 15101321375) (lf 3162463)) (node (node (lf 10404368998033204142098) (lf 738667307118788620) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14161584323) (lf 62129454243941) (lf 126457528238156)) (node (node (lf 8265006124671624773776) (lf 792723697592205332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933703852101) (lf 2023603) (lf 8264952087519248678956)) (node (node (lf 102266259734699) (lf 891800692518862880) (lf 102266259734699) (lf 102266259734699)) (lf 62128917192781) (lf 3277077) (lf 8855473085556978401338)))) (node (node (node (node (lf 1597587) (lf 9150593979034708475980) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 891802893152731172) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48384216547396) (lf 3195173)) (node (node (lf 1140957193) (lf 6125057697579801018376) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261812) (lf 972885277557784644) (lf 136352328261812) (lf 136352328261812)) (lf 827491) (lf 112160655638556)) (node (node (lf 17594132414484) (lf 6051252709085342334988) (lf 17594132414484) (lf 17594132414484)) (lf 117111478853827) (lf 16175177933) (lf 126458870415456)) (node (node (lf 29140078338053) (lf 828753600967917590) (lf 29140078338053) (lf 29140078338053)) (lf 12175256455500821782594) (lf 136905775325369) (lf 9150566939844758159404))) (node (node (node (lf 13221568645) (lf 9150611997831264501844) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 882796793409601574) (lf 16040468655) (lf 16040468655)) (lf 136903762026697) (lf 3326257)) (node (node (lf 792721505079361672) (lf 7305703361494888349704) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35738356244527) (lf 118754235842640) (lf 35738356244527) (lf 35738356244527)) (lf 57181383196708) (lf 126455380754476)) (node (node (lf 4228112407) (lf 882806691430170636) (lf 4228112407) (lf 4228112407)) (lf 7822338331541218279556) (lf 16175194319) (lf 9150395794262824747036)) (node (node (lf 1324114368627269666) (lf 720660608143589402) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 42336164282380) (lf 3187075) (lf 8486421107193269551156))) (node (node (node (lf 42334217805837) (lf 134699569807372) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 1071957878195994672) (lf 132503030849709) (lf 132503030849709)) (lf 122060489244826) (lf 3244363)) (node (node (lf 10182836931262867980292) (lf 891787498379329544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115691389105) (lf 131407143526567) (lf 136352327729216)) (node (node (lf 10625756950164884652048) (lf 891797393312530452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 126457663250626) (lf 132507124990128) (lf 119857237147676)) (node (node (lf 101166882275464) (lf 7305676353091263610912) (lf 101166882275464) (lf 101166882275464)) (lf 7449731147) (lf 3260685) (lf 8412724202890844700724))) (node (node (node (lf 918828892453707908) (lf 909801896485748744) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 483379) (lf 108864000032838) (lf 483379) (lf 483379)) (lf 1843297) (lf 3318163)) (node (node (lf 120407194837147) (lf 101164465160204) (lf 120407194837147) (lf 120407194837147)) (lf 15235342531) (lf 62129454243913) (lf 119860995244116)) (node (node (lf 2617548835) (lf 101166881308692) (lf 2617548835) (lf 2617548835)) (lf 48933166948361) (lf 1108019663920054450) (lf 105564659515436)) (node (node (lf 26941055131685) (lf 909815092638990368) (lf 26941055131685) (lf 26941055131685)) (lf 101553901350691461298487312) (lf 3227927) (lf 8412670166292385923136)))) (node (node (node (node (lf 872488965) (lf 8855473095452583051340) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 828759099599880230) (lf 3288719399) (lf 3288719399)) (lf 134154915848402) (lf 3227943)) (node (node (lf 2214731785) (lf 738665112659066888) (lf 2214731785) (lf 2214731785)) (node (lf 34088820293658) (lf 1071964470836527172) (lf 34088820293658) (lf 34088820293658)) (lf 811043) (lf 126454307012636)) (node (node (lf 10738704538) (lf 7305631306099873546252) (lf 10738704538) (lf 10738704538)) (lf 125908377182403) (lf 15906480301) (lf 131956697071716)) (node (node (lf 11611185315) (lf 999900282413105174) (lf 11611185315) (lf 11611185315)) (lf 120410416439491) (lf 1121531563521802424) (lf 7822284277342989189172))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 909818391173873702) (lf 12819226791) (lf 12819226791)) (lf 136354476007624) (lf 3195205)) (node (node (lf 1812127763) (lf 891813890416492552) (lf 1812127763) (lf 1812127763)) (lf 11732417495893935505438) (lf 1099008066820260036) (lf 1474612)) (node (node (lf 10805829783) (lf 1071957875780075532) (lf 10805829783) (lf 10805829783)) (lf 8412670172896167501956) (lf 1080995317645164718) (lf 8265042150715703230492)) (node (node (lf 11879637157) (lf 891797393983979546) (lf 11879637157) (lf 11879637157)) (lf 130305886822541) (lf 3260675) (lf 8265096207105371308084))) (node (node (node (lf 9887797121271134814221) (lf 5682227753418909384712) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11879686289) (lf 891809488611885104) (lf 11879686289) (lf 11879686289)) (lf 53332690034719) (lf 3260753)) (node (node (lf 10604437650) (lf 909801898499457032) (lf 10604437650) (lf 10604437650)) (lf 106115624206496) (lf 131407143297191) (lf 123158724870216)) (node (node (lf 123708011454623) (lf 738678302235164692) (lf 123708011454623) (lf 123708011454623)) (lf 57729259987013) (lf 811091) (lf 8486529180390187106332)) (node (node (lf 3959791659) (lf 792721502327144480) (lf 3959791659) (lf 3959791659)) (lf 14966972619) (lf 3211535) (lf 8855464075059188760628))) (node (node (node (lf 385055) (lf 675614717875765256) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 12348883024) (lf 12550824099) (lf 12550824099)) (lf 53332287299617) (lf 3342697)) (node (node (lf 120409073901723) (lf 909804095509004300) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 66527500738633) (lf 131955623329876)) (node (node (lf 11476967587) (lf 111063023042580) (lf 11476967587) (lf 11476967587)) (lf 57729796874249) (lf 2007221) (lf 7822338316140471222316)) (node (node (lf 26391299309604) (lf 7305658340891777351716) (lf 26391299309604) (lf 26391299309604)) (lf 6107603027) (lf 3162395) (lf 112163608428616))))) (node (node (node (node (node (lf 548883) (lf 8265096220299510841420) (lf 548883) (lf 548883)) (node (lf 130303739125901) (lf 765702103586127908) (lf 130303739125901) (lf 130303739125901)) (lf 14295916691) (lf 3178785)) (node (node (lf 1433745) (lf 6051252706886319079432) (lf 1433745) (lf 1433745)) (node (lf 3557179412) (lf 7453376422963449479230) (lf 3557179412) (lf 3557179412)) (lf 123710025179297) (lf 3252619)) (node (node (lf 981886983818403986) (lf 1071933684510261260) (lf 981886983818403986) (lf 981886983818403986)) (lf 55531042054213) (lf 13282196226605860028488) (lf 1884262)) (node (node (lf 15235080355) (lf 107759119400980) (lf 15235080355) (lf 15235080355)) (lf 119310502109321) (lf 2040055) (lf 8412670155297269645356))) (node (node (node (lf 2483134469) (lf 136353669906516) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 909828290939273254) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3244331)) (node (node (lf 5436219409) (lf 747672311913824264) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 972886377069412422) (lf 102816351084699) (lf 102816351084699)) (lf 15504007331) (lf 109962706092076)) (node (node (lf 2214846491) (lf 828753600296828940) (lf 2214846491) (lf 2214846491)) (lf 117111478853765) (lf 7584210991) (lf 7822194192156302082076)) (node (node (lf 15369347237) (lf 891795194960723990) (lf 15369347237) (lf 15369347237)) (lf 119860593516738) (lf 16577716415) (lf 8486367063997741006900))) (node (node (node (lf 145140366835721) (lf 136354877866086) (lf 145140366835721) (lf 145140366835721)) (node (lf 62126769446959) (lf 101166479114282) (lf 62126769446959) (lf 62126769446959)) (lf 51683154018330) (lf 3211591)) (node (node (lf 14161240211) (lf 855758701360300040) (lf 14161240211) (lf 14161240211)) (lf 12819325087) (lf 1892455) (lf 136351522422836)) (node (node (lf 14966579355) (lf 891789697402585100) (lf 14966579355) (lf 14966579355)) (lf 113812943986883) (lf 62129454063665) (lf 8486421093999130017820)) (node (node (lf 12416589989) (lf 6272640670563140157472) (lf 12416589989) (lf 12416589989)) (lf 1695823) (lf 3227913) (lf 123157382692916))) (node (node (node (lf 112710479093893) (lf 693629111150739464) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 972881985465417790) (lf 16174686353) (lf 16174686353)) (lf 15101321435) (lf 3227993)) (node (node (lf 50031738740763) (lf 675616911396077580) (lf 50031738740763) (lf 50031738740763)) (lf 5033746499) (lf 1108012517094375590) (lf 119860458373196)) (node (node (lf 864779649745649808) (lf 87967909806100) (lf 864779649745649808) (lf 864779649745649808)) (lf 57730333745223) (lf 2007219) (lf 7527082324569524437036)) (node (node (lf 102815948431523) (lf 882793493264105504) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192783) (lf 3178773) (lf 9150539925943575281722)))) (node (node (node (node (lf 1335429) (lf 136353133035596) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 882795692287361060) (lf 792728653582860428) (lf 792728653582860428)) (lf 1744981) (lf 3293473)) (node (node (lf 1695919) (lf 7453205256490795139080) (lf 1695919) (lf 1695919)) (node (lf 4228177943) (lf 891820483728162884) (lf 4228177943) (lf 4228177943)) (lf 15101264032) (lf 98966515908636)) (node (node (lf 18143888236557) (lf 7305604284502109274124) (lf 18143888236557) (lf 18143888236557)) (lf 97926681079912863791333380) (lf 7382581290) (lf 125358956118106)) (node (node (lf 1351717) (lf 111057654333460) (lf 1351717) (lf 1351717)) (lf 118760746287240) (lf 66528373178456) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 9150593983432754987092) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 101166210678822) (lf 11879702699) (lf 11879702699)) (lf 12691900407449987481672) (lf 3244337)) (node (node (lf 10805715081) (lf 765686708812726280) (lf 10805715081) (lf 10805715081)) (node (lf 102816283967642) (lf 999910174259544138) (lf 102816283967642) (lf 102816283967642)) (lf 57181383442500) (lf 119858310889516)) (node (node (lf 2080595991) (lf 828759097855049740) (lf 2080595991) (lf 2080595991)) (lf 125907840311429) (lf 16175194343) (lf 9150359765465805717532)) (node (node (lf 8412526040113556504708) (lf 6125039693076896153626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336231399437) (lf 16510599358) (lf 8043699249423435006004))) (node (node (node (lf 109960827576452) (lf 8855464095949909688410) (lf 109960827576452) (lf 109960827576452)) (node (lf 91882494649641645491191824) (lf 93465468338218) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122610245001371) (lf 3342663)) (node (node (lf 29139004465157) (lf 7969876220142187741192) (lf 29139004465157) (lf 29139004465157)) (lf 4362584112) (lf 65428391780423) (lf 125357211287616)) (node (node (lf 1318945) (lf 738675003700232212) (lf 1318945) (lf 1318945)) (lf 1035941177416278210) (lf 132507192107185) (lf 8412670146501176623132)) (node (node (lf 101166882275492) (lf 7453232291282698944544) (lf 101166882275492) (lf 101166882275492)) (lf 7449747535) (lf 3178765) (lf 8265123228703135580212))) (node (node (node (lf 918820095555379332) (lf 101164196724744) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 434227) (lf 107764488405060) (lf 434227) (lf 434227)) (lf 14967070927) (lf 3211615)) (node (node (lf 10404369013426501156891) (lf 747674506507747340) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 15235326147) (lf 66527500755045) (lf 131955086458956)) (node (node (lf 1008911880453079184) (lf 101166210138132) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 57729796874309) (lf 1859795) (lf 8412526040109193527340)) (node (node (lf 102266125508770) (lf 891800694129475616) (lf 102266125508770) (lf 102266125508770)) (lf 62128917192777) (lf 3326229) (lf 9150503900445091135552)))) (node (node (node (node (lf 1597603) (lf 8486529206778466173004) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 909817290051633188) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 48384216547348) (lf 3227941)) (node (node (lf 2214731789) (lf 6272631650169745866760) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 107759119499332) (lf 1531963) (lf 1531963)) (lf 6778806339) (lf 116558702215196)) (node (node (lf 17594132414476) (lf 6125039685380314759180) (lf 17594132414476) (lf 17594132414476)) (lf 125907571876035) (lf 16175177901) (lf 131956428636256)) (node (node (lf 55528894341157) (lf 855785094336987158) (lf 55528894341157) (lf 55528894341157)) (lf 113813212455107) (lf 136905708437720) (lf 9150593961442522431532))) (node (node (node (lf 11074117765) (lf 123159932829786) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 7453376409769309945894) (lf 11745452199) (lf 11745452199)) (lf 136904298930377) (lf 3309887)) (node (node (lf 1204243) (lf 7453277314084833198088) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 122052770775120) (lf 35738356244511) (lf 35738356244511)) (lf 130307497681093) (lf 131952938975276)) (node (node (lf 6375596055) (lf 909828289194442764) (lf 6375596055) (lf 6375596055)) (lf 8412634141899923931268) (lf 16175194287) (lf 9150422815860589019164)) (node (node (lf 15503515811) (lf 720660609754202138) (lf 15503515811) (lf 15503515811)) (lf 130305886871749) (lf 3195139) (lf 9150503893848021368884))) (node (node (node (lf 9887652997286160605188) (lf 16443179028) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686383) (lf 7305793455477668479024) (lf 16174686383) (lf 16174686383)) (lf 122060489179290) (lf 3178833)) (node (node (lf 10182981046450943836164) (lf 7969885227341442498568) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115691389089) (lf 127008828350631) (lf 112163608428616)) (node (node (lf 87046201075363972919820304) (lf 84667764260884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1646665) (lf 16175186096) (lf 123155772080156)) (node (node (lf 101166882259080) (lf 765699902952259616) (lf 101166882259080) (lf 101166882259080)) (lf 6375989319) (lf 3293453) (lf 8855446060660679245876))) (node (node (node (lf 253969) (lf 74772159561736) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 1071965575314260038) (lf 12550840499) (lf 12550840499)) (lf 53332690018385) (lf 3342687)) (node (node (lf 102814874558611) (lf 855760899175251980) (lf 102814874558611) (lf 102814874558611)) (lf 14161633475) (lf 66527500755017) (lf 123159530176596)) (node (node (lf 2885984291) (lf 96762392346644) (lf 2885984291) (lf 2885984291)) (lf 57729259970569) (lf 2040053) (lf 9150449846254446313516)) (node (node (lf 26941055131661) (lf 87967910199328) (lf 26941055131661) (lf 26941055131661)) (lf 101553901350691461298454544) (lf 3277079) (lf 119859653066816)))) (node (node (node (node (lf 1409359877) (lf 9150621000632472748108) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 792724800862027814) (lf 4228259887) (lf 4228259887)) (lf 134154714497220) (lf 3309863)) (node (node (lf 3288473609) (lf 828753600028393480) (lf 3288473609) (lf 3288473609)) (node (lf 32438948806682) (lf 909835981749305414) (lf 32438948806682) (lf 32438948806682)) (lf 15504023779) (lf 131951865233436)) (node (node (lf 87971467575436) (lf 720652911562194956) (lf 87971467575436) (lf 87971467575436)) (lf 117111747322053) (lf 1080994217999302828) (lf 131956831289446)) (node (node (lf 12148056227) (lf 7305793441184017317910) (lf 12148056227) (lf 12148056227)) (lf 981897982156300482) (lf 2007277) (lf 105565196386356))) (node (node (node (lf 145136608681988) (lf 131956428636256) (lf 145136608681988) (lf 145136608681988)) (node (lf 16040452263) (lf 8781559997477323096102) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3227973)) (node (node (lf 10403111059) (lf 101164197216264) (lf 10403111059) (lf 10403111059)) (lf 12953575611) (lf 1099008066820260004) (lf 119858847760436)) (node (node (lf 12819112095) (lf 7305793435686459179020) (lf 12819112095) (lf 12819112095)) (lf 1468216364308684866) (lf 1974385) (lf 8486403079600620503068)) (node (node (lf 12416508069) (lf 6125057710773940551712) (lf 12416508069) (lf 12416508069)) (lf 129756131049668) (lf 3318163) (lf 8412670159695316156468))) (node (node (node (lf 9887797121271134789636) (lf 5903588682303826657288) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686381) (lf 891809490222497840) (lf 16174686381) (lf 16174686381)) (lf 12913153249393756454942) (lf 3293521)) (node (node (lf 1237138) (lf 972852292208951304) (lf 1237138) (lf 1237138)) (lf 869299194036617376) (lf 135805189808295) (lf 125357748158536)) (node (node (lf 106113677893777) (lf 747685501624123412) (lf 106113677893777) (lf 106113677893777)) (lf 40136939708425) (lf 679987) (lf 8855464061865049227292)) (node (node (lf 32438747488291) (lf 891813892027105312) (lf 32438747488291) (lf 32438747488291)) (lf 16040714443) (lf 3244303) (lf 9150611980239078457396))) (node (node (node (lf 647199) (lf 5903651732698609958920) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 130854232637544) (lf 12550824083) (lf 12550824083)) (lf 53332622901328) (lf 3162479)) (node (node (lf 120409073868947) (lf 76971182817292) (lf 120409073868947) (lf 120409073868947)) (lf 46734412128323) (lf 66528037642313) (lf 136353669906516)) (node (node (lf 12013838499) (lf 12348686356) (lf 12013838499) (lf 12013838499)) (lf 57730333745161) (lf 2023543) (lf 112161729380396)) (node (node (lf 26391299260428) (lf 747687703466000420) (lf 26391299260428) (lf 26391299260428)) (lf 6107586627) (lf 3195163) (lf 8043735289215570313288))))))
set_option maxRecDepth 524288 in
private def p22430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb225f4c5150b412f9e14c813101d52f960a68ada97c711f41f84be185c60cfa5efc0dd002a0d325eec15500b22f6e2e8860897b30bbc19c4bd787c20d5256dc24115b52f561f0835297a7011c5b283f097a32d140aa4bcf85d22f361f0834c97970ec402c4bc9810e02141644bc78a320f0a5e2c47d02a92f0e06c85f70b792f06174834c977f0ba419a429d802e0cda13ac27505392ef62bb85a095df0874265854315de06d2590c67f16412db633f8b6c9777104c06b4bab97560b222f6c5ed0b792ee608e806c976f0ba41aa4bb5852e03aa5d9c181035d2ec62e38042975f15f42bb8294965b13345968b38975b0f2c4f54bab848216aa5d4c4cd174f0b8c1a04ba5811e0b225d1c12f017a03625d0c241173f0f8c0484b9d8cae0fc25cdc2b105a12e6614b82cb05912e5e2e3804696ef171c01f42ef85de0bb42ba4b63806e08341de807096b704cc33f4b598b8617c406c4b3b841a168230bc1990c2e189a599c099004e07ec5994b2d96760d0257bc3ff15ed2ba60948b2c8d1702845bb4689879a2d62343c21f16b51a161e98b348d0704a406c468186f62ba22dcc6870b7119e634386788ccf1a1c33346178d0e185a2f5c6870bd519fe3448b628b671a242d9467d8d1219fa328c6890ca118e631c86848cf718e433e46778c7219da335c6390cd5198631c86608c8718e432146758cea1a0a339c6750cf519a634086728c7b1a04334460d8d0218322dbc68b0b6d1856345863c8b831a2c30a400b8b82002a2dec5bd001516e62dc800a8b6f16dc00545b38b66002a312c1270c492d2609f8b48972b16242cb4b93890e20822cec5770b3912fe2bc84be851b15f4146441d8af6107225ec579097913162bc84c4898315e426044c38af2130a210c57b0841106e2bd841a883f15ec20f428b8afa0a2a571c2f115c519b601a866c972314642d0462581760434075461d8c4e18743124b8f843e028c166824a971b04f40704b8b8a3a0efa31bc6750c6d2e262b585ae8bfb1a242fe4b87813207ec01380568c3b1a1c34586170c3a18b40cd81b509da09325c2c0150675036e09e80da969b04f4048408388c2020c5a686728bc31784041461f8c3e016a5c1c257012117b634085ec970315141f94b7f859a054a5bec6450b852dee2ff86468ca71a2c3294649845e02422edc0830bb61a242e1804300062c4a131c2630121177e04185db0bbe1a2434385c30c922dd65ba833e96f308c40484b7786e20fc25bac00500852dce05683c496e3007402d45bb813e0f442dd4b6f87920b9c1b2834096db195c1f94b6b815a15622f2c5e501052da604185db0d12170c0214b6788f62b4a5b2c5c70cb516ee1b585ba96c7176c0414b13962606d25b0c5c70c5d2d7e04e804696bb008401f4b5b859a09425acc47b07ed2c8e0058083164616da314c6750c512d5e0a580dc8c7f1a1c31f464f8c72193a30fc61f010517762ee8082964b0a640418b2501d52b4e04183f715a6176a5aac09500ae01045a9c5c70ba5205e4268393102d2d4633086390bb12d3e31486750bad2d06056820916812d3634085e08bc7178c04145bf815216fa5a5c14901b52d2616b80af02cd188e3448622968f1a1c30e4b458c16171e34385c6968709c414245d18d161742315c62b04992d0601b806c965f1a2c312461f8bb61a242e74619813207ec12645bf806201b22dac6190c3e16d42df85c30c9a2cba59fc5df010516ee04185db0bbe16d42dd85c30c922cbe5978042967b1a1c3244b3b8c3e19d43264b3982f206d259bc14901c12cd617383449667015c1258b318ba21a2c31645f58d0e17d2319c5bf0c652cbe00283408be31a242f84b2d80420274595c03f161f020c58785c28c071a043014b1b96361862594c6890c3117fe34585fe8c8b1a243224b278106177c2dd8649067d2c962ff8b238d161772590c60702a92c7e05e8b1d8106177c2dd85f501b12c6e34485c2963318242f4c68b0bd12c5e2df861e962b12542854b138c3e020c2df85e2962308e40f6462b810618ac587c6890bb52c3629785ac830b06140c385748b33161c149c577052616622cbc577086a165a585c06307892c262bb8598960f05441684b058b0e16b2581c5770b2d2c060b1848e95ff0aac156827d03d509a657e857484b309a412c809095fb004c00a84a895f708e40f44af9846e07aa57bc3fd08020c34005863b0d1216ca57ac00d002a0cd2579c17f02fa0aba578c2ab055e05f4568c23903d520861f08ad8903b0bc4568481b87b60bc41d348199032206c27684f9103d206e41084ef1039206640d881909e6205a46bcaf111be0d8c46b4af195d223841b388d495df093430c86890c552bb60428aeb811211ca574c37906c22362573c0af009d2b96002800107960d8419f80d90c9617de34085f6830305fc0c0857495c70f6c1a64ae187ba0e9a56fc0af027a059a56ec23515b70f940484ad9828211ca2cec5890b392b5e1e483f482d302bc09e81688cdb02bc1c3804e82e31a24336416b82e202140b5459b8aee161c2cd4ad587e21914569c6890cad2b461ed839e959f0e4c2214acd847607b2565c18303d12b262b28ac78a3a1682562c39308912b0e26e8aba9583031c081483f907e109c4124abf8b06164a55ec405080e006214dc27505660a6a55dc183046e06ea0fec24903f9) (q (ReplayFast.packedGroup 6 0xe52647c147191d349e0568d269a1700946854c4789da311a5b8c09516e111360a3844c980f051c6034acb846e2b2a6b7c5170a2a35946b7808900e601c46ad8011074935be28b85151aca0e8c1d08d5b002201d26b2cd571aca01c26b6c1eb047608bc2ab4d6b87460e842018d6985d6107a0f7c3a30742005c17b8c3703dd359e0e685569acb003c00881eb011e0e826b1c5ab0b6215ac15284549ac313442da4d5f8aba11226aec0fb08ad356e07d8d5988aa15cc1574d57810e02240f58017074135561f2823b0121354e24c85109aa30f8460d4d4f802e06ea6a6c56d0551352e21884889a93058c2454d4781f634d26a2cb091606138c27083e1183606fc2604d438b120a4a6a0c57109cd34fe04f85b49a7b07d45c74c1187be08ec29e45b5982216d269dc4f909e61fa269cc30918e9235e1b28a8e86d30da446b4aa7855e0804578468186d2238434088e286d30da4553444d818e113256dc0a915b534de1bd847d07ed30360548c0c9a6b100c22a4d338aea0bbc698c4a700310e5617283ab07292be60c18af89a5f00bc1b784ad061d34b605f8b4a9a5705ec0dd4d29843e029c569c54715a5349e1018d25807201b22c0c5810b21348e137856099bb134466e4d21823201ba68fc3fd08292f760128bdc9a3b186c0da4c8f889e040a314c1e30c52323a68dc40d0ae934660948d178172036268ac13701b1344e62083349a230ef42d04d0f84920b4a547ca8f06e20ddc5544d05825202746824d0b8226342a686c1790b6d342e04b805897bb044c5ee4d098ad61072683c36f11a926ce1b189b29a0b2f4401f4a9183f6016a547ca91151d340e22f86770bf534060ee829a88c717ec33b846299ff027c10e867f163a170c000803e99fb05e4589436986d20dac1b28ab49673088c59c462d8b8218b2555c5170b412a461be8a90954f2a9c1bd837d15552a9e553837f155121ce439898906fa262a4d9c35d119913a624f84be86bf0d7c54b44e589d215a4272490f921e26cc088891c921f044c086890e963f05d4672487f85ce0e52433c12f163d217642e886910b6043c433485d90ba217c088887e90bb044c086885c99f7065c25a4c118012000c6084cf984de32aa67bc513097933d60118041061e33ce30a85c499e3305402c4cef8a361682676cb5d0b8606cc33f4ceb81f60472674c2bf05b9339e24f84e696eb1724325836516e9339610e8b128b6b16d40da418d8ade15cc0c64ce3818a0472670c2e306b60cfa66fc17519bb08ac0da4cdb87e22ec65d8865a99b300c4054804e8cab0f241d58395061a18fc32a4cd787c60d3a66ac08d011205ba669c3b919a30bac1cf444d889a0422667c44101e1333609b85e2999702ac08c806c99930be42ba4cc7889e2072662c18303d5330e1ef82f907411be6360869b01a21be2660c587160532fe2978cbd8b1616aa2c7c5810b1d32ee1838cb9892a12ba65bc13f18bd32d624f84bc892713c424984ae996712642854cb18a3a01ac1094caf862e0ca400c4b85801a2e12656c03900e9294e50d8a270a1228c2523ca47127607dc5294cab8b0a12642b04ca98a2a0f0a586c58b1619329e2c48b08994b0b9c5914ca38b0e2c22650c5130b41327e2c18590993b09bc1434c9b92ba043c47644b1892a12c264cc3930a15304e1e88c12992f15f42d04b53803a01045a98b70992b109c55f4911822604344884c93807201c2648c189031615d2647c21b0bc532361e9867e991708a409c8b3e991311dc2314c87815a080c0384c85828a0a940804c838166320609f8090876f0edc2d04c7f816631f60a0809098f70f8c1a94c79845e08040be81e898ef04fc11982d9059100ce019804e98eb12542594c7380762f62638c3ad075623e2637c249059d2df65be833e98db02ac47f4c6b87960d94634cb7d0685319e0fa81e298cb00741d6805898a7009c6294c6384660b22630cb6507e52dde5bb85d2977700b45dd4c5f8472024262ec0b9017a23a262dc0c5021131662db85c498af05dc0fc81e298ab0f64264834098a70eb40fd805b16620932628c143189f02fc06e433d87b60cf2626c145054a08e41644c4b841631260568070988f124c2584c4585220a2a19ec2f1069d0cce19980110679310e13782849883100c20e4c3f8806107a61ec0fb024130ee21184889873159c2d04c3781f6115261ac4a3003130ce19083c48ab7156c2c94c318946128400c42638806114a12ac25504c530be0ad848a985b14dc048415b82c2056c048429f84e20a7a615c17d03d530a62bf8592984f169c1554c2582a2045a611c4950a2130861fe8448983f2cf459f43d587aa19fa60ec0ab0121306e17483810699306601c806e982f0e8c1d382eb078930562e8864698270b9c1b58c1196fa0d02607c023013e0ddc0214b7d96fa0102606c03100dd302e05f80da9813050c05f8100980f11345604bdb80ae2f6c0aa4c05813600a41d8805a9807040408280c708a52b7e2b185a084b7096c56f4c018042010a557c43f08e52a8655083cd07ae2a7a550caaf07962a82269c4d309b215d25ffc57b0b412ff6119826a97f70bd41798574964b08945924b1b86d613340228b1b03692fe6177833497ef14d42d54bf5879a19fa5f9c13f05912fc600e8371076201045f7cb5300b1096e12d85be97db022c0b34beb829a) (ReplayFast.packedGroup 6 0x39412f8cb0871304441da41ff832e12c20f7c0531b6e0e8a0eccd931b6e0e9a029c3910712167c28b85130a2a36bc0298cbf0f4e07bc0ec874f0ea216043a941d9997e07640ff8801106907fe65f8585162a14842d5857f03fe1e220ecc7bf0f8216043e140538712145c28a81ef0b3e1e9c029876f03b21454289839109321d846dc874a893332fc28a8d6f072212646dc872a83df356c0f783df1ac51cae2c08746893332fc2898c3d0931076665f851707221cac39787991ab607646a9472b9ade1cac65f85170722308c2c081d91ab61cb2395c5130a2e30f4395476f8b3e14543d38cbf0a26145c1c8876f0ee21edc6dc87de8ee320c46dc877090631ccc6ad81d91b611dbe3b787728f57145428b85b11a9a0f7c29b8d5701211e9e2c38d7f1b3e16ac1d08cc305ee1154151857480a70e2428a8daf0722363c65f85150a26145c3d380531b721dc43d547b5857e3532029c29700a61ed23d3ccbf0a26145c41887a70ee520c628b8513197e1dba2c7c6730c990e6e132855687130e241cd8db31b02163c3d9818f1885163e2c784eb0a4232fc1c888309b7b03f41638b8908a920c658a8cb310611e262c087889b03163c2758521197e0e4465987c08b1f36042c784eb0a42372c1c88cbf162a35de659875c8b1f0e246c7858e986b108c660458f997e0e442c7858d0f4f161c2d58521162a1ed22c7cd77197e0e442c7848908460e4455f8dbd0fbd163e61a87a90f461e943d384270b1d30d66b88551048614841698b1502a21f523d9c4c5097e0cbc61a44c3873203ec6ad84550ade15cc57882ab09860ee408f87b3196d37562b88af09b7f02cc2ac4b8388a215d256fc2651ae1202613380908feb099c2ab47b380c60482393c26717050e266be8adf0c2e37541c487270e9e373c39847878b0e16aa1c4cd7d0c2e37541c48d7707221e1c6de87f48f0f36bc1c887870f66200658a85210b56161c6e7878a8f6732fc1c888310f6620d23c3ccbf0b0a2c5429085b1056236fc167458590121e1c41880550b0a20041da43898c2e375465f83910f7e1f042c083890f8537566be8dd51bb20e4456f8cbf1bb632fc6de875d0f661d826edcdbd09331d7424c858504de348c2c9841188220a1a6eccadf072236f43994adf9ab62b7c0f74dd59afa363c6ea4dd78b0e10dc5814dd5997e36bc14b839100a632fc6de87b58fb61f7c3d9c4990a17161c2d585210a151eae3db87b30713161c6d385aa80a71dbc3b8805300aa0ed455f82fd0606108c1c487aa8ee31ed42c087b28edf1dbc2c087709ba700dc03a41ff9ba601541da81ff10030bf42c9859108460dcc1c488009ba7373c40441ff832e2c540ff85211ba3090c2ab4dcf832e310a6dcc30918460ed40fc8d3899930bdc66446179b2636e2029cc2306122c5411383b51a72015402981770c2e315a6decdbd162937366b28c3c9b9703ec6c84dc987be02426e3c56b08a936266c481ea9b8b01541da4dc3806e01ba6e0cb070f7936fe12185528b1f13bc2c74dbd8a4215426ddc2d10a420ac42d84db9874236de1ef85509b6b063c142495b92b625a408789069b67102c07f84549aef0afc6bb4db19846354c3ed4daf85e20f6c1d04d4d9a9a16ba6d2cd9b1b4936b607184469b4f148458a4da581ca369461ccc39055d36966d28103002a1a041d34da581ca0e646ac80fd01fe0e6c12a8211042601a40ce80189b0f02146c3471382a21c4a6c3c103011200541d344b589f612d2427c32d083d03d60b3848a81cb03d4072806b1b4a213c6c381090241361e009801503e2023c1d3484f811602346d64833802604223f4c4271079143e61187de85f30be41d344eb8b42158c2d540e581ea36946d9884f1b62361c40d81d90722369c61188331abe143c2888523092213ac3f480e50eb920ce419875f1b5e1faa427cdb11b0e206c0ec83911b4e308c427850f0a22148c24884eb109936ce2a88db187be08ec6d64d5f9abe1442275c58b09d5369e0c581f1011e0e9c6c9c2f91b4d36261178d888317062c6c94daf81ca30826d6c1f1002e0e9a6d5c321196936a60a180bf0205369e17584bc9b0b0afc6c24da59afa03d42d08d850ac60b1c2d583df074e317c17580650789368e07182aa9b4316242704d9f8b0e2fda340c3df04be155a1b4c3690d012b7e56f8bf69b3b03443484d9b858e35da6bcc0a716d903d607a8d789b3308e461747e99846143c3f585230fd103d6035812107320e6c07c80f500d6366410b825d0c9136660be81a5834a00626cbc08b02dd36560be84c29af335e46c84d9382fa12fa6c8c4550aca16826c7c0d11939363606884169b1704ec0484d7b834e131265dc4fb197504560a881149af335ec6c18d789b1308ec2a94d87830608dc0f84d858b6216bc2c58c109b07021c04281f1002604026c0c5790b4135fe2c385ae9af30e646bc4d7d84be15626bdc2a51aed35e66bb8239028a02422afc4170abe0a1a6bbc5a10ac616ba6bac1510909336e0508cda97b7025c5ed4b2582622c9269bc0a11a6d1606277858097bb025c5ee4b7581422dd232ac2e50ca9124e18284929ae702740aa4c89879a3222635c0a118d52a460138a9093670dac4d94ccf8266333a5e5c09b1795320e1198c829ae314542ac4bf181362fc2344c0a50d111a1e051868696ab00745aa43958792))) (q (ReplayFast.packedGroup 6 0x30dc3bb88528317128c289818b097e09b46da43178a321e9c1978af2819b033407d831707ff0afc418431789361fec3a980cd01f610a4072849b109210443c941d981f6121423f814f08b6047c6ac8d6508ad039607d8513062e0ffc072857308b20764261c3dd0741039615782ab0472039224dc0cd08521f6424d8c9501f62afc41f87f1093b10443c0449b819a1f6407d84290b06164c41f87f90f1a104612482d2862f128c2898cf703160ca418b8b9087ff03ec2618456819b03343e680cd0f8e10a464a87b885ff13040d68d46832b038c30b41918a6a1542066c753032a0332075c4111955033641d83ff07fa0334420880f07262b3c23b83b308263272069c1b709cd03361ff83fd1a3e105c06680d301d61e4c1fe82fd04de042c14b8cab09362b1417f8191159d126e24d881e81d70ff4214810b052e20543cb882f05fe2b3c0718133109603ac13682851aa618021ffc429104d06560ca8837192a0ffa24dc49f0f5110060be8ade87ff10a437a41958ea60ffc64a880b0b061e341fe810b052e09bc2b08285050e12740ca849a87ff042c2de8393052e09bc2c18c43050e00ac691855d07fe100428880d702ee17b2691cc43005609bc691849d093516f6214880489372b3c2b08ac50266126c05d85bc8323117407586010b720644621455b8ab610526a9c1910b7116f607586030b79212e258800f1a8d20be40a882f158a212a6a3c11d024202ac0384cb187fa2b12072c0e503d6328600780170669315e01a81d09847201c41483931abd2bce2518519097a12fc18d8af31845128e2b884a3096120be42583fd105d30f65c882a8831712c40c582ae90a3161c15f87df160a0f944288472984b0e8c5a7c3dd07be1e1a214c429161709dc533c1ab051910a621486bc8f5b022c1638afe8f2b0fb43d6474f90a60aac09f811c88531d3c21484031a8e03ec23787c108b110a63a78331063a1e54214874f06560c9421e8a670d992bae5c882aa94cf0afc20e856b0fbe16b4575899b87ca2b62214c74f06620c7421487958b0e1eac3db8c2288531d3c1988325063a0cac3ec8703087a266c5c88429107610741fd87951b462c2a3cac2cb05621e52214c4290db5266e14182cb052a10f455f8b911846004c06f899b059610741fd8c2514ce1e563ca82c7169d3096158828f05522be45154c2397220064610c0f709612bae091811d192603cc5754b9184fa09fc00c4831855615b44184b7388920e4c3724b4f81c6214e08e8121015605ba3cac2cf1616214c124879496172b144074adf845e07aa428c1470eed1d3e20f856f0e9d20c615f8aff055a204e11d85ac90030f942d647e9811e11ca3efc2bf0b5d1f662bc8ca08f830cac3dfc2eb07411ede2bc827d094615d23dac51317791eae2b5841916051ea66da84c08f4f12f46ea84c48f33139c271878987c60d323bbc08b029a2bfa3b9c5191b551dc628c832b19691dbe07182d28ea715e45c847518a42152a3a7cc43031e13023a3c2490a991a0624f84c085a70b4c30bc14f0239130e6ad8dcd0a32130a2c2c58b1a65143e00c827d1a6512d60cb84b4874b0bac1d241a39b0a1ed202ac5190979014e0d1805500a615ec5f487a689d7070c27244b1855e2b44155405580aa068e0d183a505d60bdc20f80528347014c2bd8be8822f065c27584b280ab0154029840308aa03f42bd85a1057e1eaa08ac4a3034212fa02ac05500a6144c5ff40f58a26185a067c4a3034612fa02ac0531a8e12c4201845501fa1a0402a811701ea033c6e7872e819f1fec1c88d470806115407e850f0752038c14b80cf0f2e065c201874e819f2c546118227184a0454067841d083e108c17e8d7518ea026c0cb8c57169e016a07ac0531a8e1a043508053080612c4340839101ea1fbc2c2877681eb014c2018d4708aa03f407a811709621a041c887470f2e161440a474782a236ec58a41178d02210a02ac0e307221dcc02a81170a1f14543a3848a822f1cd43ef87a90fb2143c0a8811703f21d3a02ac7350f52038c07a87b70fb20154612474f89d631d23a3cdbf02cd1cae2cf841c8d03014c620859f88462afa07ac0f51ad20e8207ac08901e9161602a83b509d70bf420f44b18a2e2ffc02944998076107a0ecc5131b2503962c281ea80a7039456f80e500a60e8c1ef839a81cb076407287f083b3014c0ec80e500a612641c884b10a422c5441144b18a2a36dc3a3449987460f7c2d882b107be374416741ef84fe0aa2072c05303de076407241ef80a6367c27583a281cb014c0f784990a2a0394258457f8a2a154224cc05303de0e8c1d2808f002e12640f58bf70afe15b41c88489055e108c07186810b26167a24cc053093107be0f7805303b3144c0ec44eb8a2a2ef20f7c4eb00a607bc3958cbf07220e9c17587470a4214dc3a78b151b1e35da3a7c5151b362c2c0484747874e0bac28a85b1058a0b1c0488b730aa913ae3e483911b4e07bc28a84ea8e5714546db40e58a2a03920f7c05307220e8c1d2808f17ee367c00b856d0afe07bc28b81eb055e038c395859f0b26109c3c68db91015167e610859e8e571a043f488428d0330842c988508b3f204c6dc87948b0b128c6ca458186121052258c48b1b6e0e9c60b801101561684665806d0ace0abc6cc82aa884b0c0c2128d1e89331a041d140e59b4a) (q (ReplayFast.packedGroup 6 0x204626884cb14e9202e10e8d3e83cb0794033480982760402403c0a7170118d6053824d07e6198431a4805803e02ec086809d01da1e0c02047ff875634ba3fdc1371a2d1fe61eb8ce08fef0f2c67047f387a20b9c19f47e18176049c07647d7817e323a3e9c2e306b61f46209830c8f9f146c65a47c58bee03623dec56d0ad603ec6138c368f7702740a98b4500811ee662c80428e9f116c3a747b58a3635ea3d7c14d15b51eb604c8a90819f146c067461d843a1872223c589088d1a0e1b88023008100065ba83650bee1a0c003800116f91296252834c8f53161c2d582411afd1e9e0d384e88f47162c29d85ac8f43144c208479f88da122a066c5ad0476033415680c502050b060b282c08f2f14d46164795846a31fa160c2c3058202423c6c467091514ce01c811a84af095c29985568f0b02a403844c5898a12fc25083348f0717fc2e2478189b615d2373cb910dce00623bdc0871b2d1dde00c80f715d50a7e0ee829e8eeb07d4167476f863a101420f476d8a2612fa3b5c83303d11da60a682aa8d4f03e435344bd807612f2145c029179509de13b828a82130514084475185d600623a7c3d315411c4611c81f08e1f0bdc1cf470d881603e438684c308b11c3622a80f900310c5618a883a8dcf03dc3a746c1804231aa35dc36306fa22f235cc06102451a9e20584548c5310241d0461787c20e321cbc3c3182e0e5c57041ff83fe1af22f6c4ef09f21f822dec14f091d161618f84208abb03ec22c4511883e142e17483508903075401981ce87ff32fc2978b0d08d6155c1628808868f0b1429b85ac86330ff43c0431587fa209a066c2c510260aa2033c0cd0e0a0c541a3849500ce15cc08b86ac862b019c13b86bc851b15bc20287988353129469840d3894e034a0cfc319083d019e033819f068e1ab42118197035231d20cfc19f0d79019e55f806683530bf4210406780ce067c240850a833f0d1c146806707fe06a40cf8511157a107c20e8315087914460cf81a900311436120823d09c9142e03387cc894714541e2449d96a20fc224dc5150821121610d86288903373c3c944118a5e15421a3c7030de6019c64a870a80cf0d1c03380cd10790d1e033878d00ce0d1c6e787c687ff004c6104323886a3302169cd7f065e11ca0c5c197188d019e1ff8067031615dc2d08515019a0c8c20882d30d6e373c38e42d389021acc36f83ef05a512066e786ac88230c8c06686cf1b9e1dd2191c067031615dc2d08515019a0d1c36286c10f3e0c8c3b4434784ee3112191c31309f61ae2189c24918de0ac43a88b0485ff08ec58242fb892a1432033c067019a1ab46e7870480cf120407980fb03160c4c17f82a300ce0bea189c08f068d0bfe17f84810aee062c2d08cc1086a1454189832f05620c8a197cb0507ca35fa191c79f0ed231bc3e5431381e603ec19780f70aee168428a848508220c4c191840d0b091046079841101210d1e16282fb88e635fa033c27f04fa2d3c033831306460062033c5710ae60f040338b91068e0bea242c4730a7a1e1a240c7ad10a50cbe2c38577065d104603183c0865f0cbc3c383b387ba11ca197c3df19920e9a18bc0170819062e1ff818a83b30e4c58a418b83160334382418b85fe0cbc06683b303160c5c1f48305082231d40cb8cc108460764357441187d2330421181d90d7d062e066832f05fe10441d984950d7212040c58403022e1a9a240cdcf0ef5062e0c587fe87671b6c1d983168853120422d8b9b1afd0ece1f4830507260eca208c2ff065e03340c584110e1e1bac21286de882310a437384110d7d10a618b8425072636e43bc432f865e0ffe1ff80fb10a10cbe214832f05fe0334660843503161eec3c18dcf105510a619782ff019a062c3e286e71072104669c81970d5d062e07d818b186e11c4429432f85fe03341978cc1086a1ee43c08dcf10450cbe66083170846347c1848704862f1bac35d8dcf0d510bfe1488ca281cb2fec1aa40cd819a0cbc07287c6819b0bfc07d8317065e033417f80e5186a1ed40ec87950f950cbe17f80fb04ee0cba17fc7530fb210a40728b0b019a10443e787b10f7a1f5c1fe88510eda1e8c12482fe882321443dc858708221ebc3b587d30f420fb43a385210a461e1c3e88447893e3512208c7cb0d760ff41f6879f0ed21d1c567852108b61e1a197caf105190ca61f2847285ff0bfc56740c38186037a169c2490e8e0b3c29082b116090a0e1ee83a2835706ac260426d8bd2191a072c283019a1664072826d031703ec19740e5819a1d4c07284291982108c0c582d30fee1b9c38886af07da092423f82ff859e116c1588d7e85a71b343a98cc108460b4c19480e30946104468f82fd05fd104624e882485a720141fe8b730d520b4c37743b59a8e00e4090418b819a1c040c580e30ea61b94194c393158a111c2ae845b0a150b4e124876e81cb03342c38293019a1d4c2148cc101ca0b4c07d84a3087209bc142818f1a8e0ca426042d38ea63304211842904de0a140c782d30dd21c3468f8cb105fa038c25184c085a71e1440387f3105a20a41248393059e0ac46bf845b1b5a0b4a072c0cd1982108c3a984290a2603940c580e3082209bc142818f098a0bf41da8d1f0e190ed63c2882918460e4c0fc83b48823201c4088c431a3e063c17e84c4865f15cc3a7426d81f6) (ReplayFast.packedGroup 6 0xdbc47f458f920a02bc019838511fe163c47d4543920a150c6cd467b91da2dec33d4db186ae0ddc1a782e911f135e617287fe9a6f0f8c0578cb7047623dc5a68d5698d708ec05788ff1b6202425d0c4cd099623ec5d08906989f08c4479823f120e086405383cf0a8a179431c852c8a0715146bc424d89ba23ec482809301120214043824d10b602bc6dd88ff11d623cc1e58547043607d4627862a849b137447d8905012600841b580430b96140c31988f3043607d4126854711fd140e47f850307960f3c47d84dd120d140e47f8021098e140c63588fa8a0702cc47588ff01120084482837d1b46131c0c785c30b96173459486730cc2372c47784dd120e24141be85410a0634dc5bd8c1b1201372e0bb822303692e6610d81f50f0a2e640f14abb8c8a2b0c55d88fb098e0d0c1b5890496cf0f345b34dbf91ea06fc4764dbb816202426dcc12b043e19fa6dbc225167d2cb6057866d0282121c47c88bd1b6e23ec47f82e307960d64482858f07ca024410c823b047e23c459688ee9b6f0e145ea8d430879313e0928129024e239c62788e89b6b0d8c4824db182ea08741e580a707ca0f7c48188fd1b6223ac0968dad19c936c61e58d811b622cf459f81370266239c60588e89b630b9c1a08dad899a241269fc137026634fc4734dab815e31b442d8d811b4b00846d1c0a10085163e6ca89010cda23e417189070cea150447981c90b1d36560578d810796368c17388fd1b4a36541ef8dab099a23bc11f8091024a050409f890311ee11dc6948d9a9b5736041e583429b47368c6d2c9070cea366a6d1cd8107960cfc6cac0af1b020f2c3268b3d162e196c6d18d9911e636546cb4da3967a196c6c083cb07ca240c23b8d971b3723cc6ccc1cd11e9365e053854707ed365623b89030282024410c823b047e23c447781791b2713340da4d858cea24126c0c36506c20d6442d89010cda23e26bdc23b07be30441d08017155607aa6bbc1f50499163e26488f916f60d7462a858f0a050bde1ee82f69aeb01e41f94d6f85422a9a6b4c0a704560d94551481b889e206a696c5091a5a23f26b2c3cf11fd358e2a184cb15a30874589862b02e605e40f98ad111e135860e588f49a5b23fc33a88fb1036358469688f69ac304e40988903089e23a2696c1251a5a23a409780e111cd34b62278903026e34b44734d5f8792176a6adc3c915c623f26acc3a91b5d355e14788e69aa7037447346758a8a0884264836307960d0c32686750a59353e4798221014e0d9455188ef0d831b046a2c1bf11e91b0648284c90d8223b26a0c3cb11fd34fe62888e89a57150447f4631971e0b34095863083af34ac0eb46a38d561a3406886a29a7313741f1823f1a9e0d524c2cc71130934c6698898d075e23fa698c3b1075623f23b6c0a1176220a20c3c017030e1db419d4d23879611f41b083f69a3b11ac5fb4d0d80760cea5a9c09516a520a61d588288f8b04bc3e24cf181420dec5d883f699c32d441f94ca5800e0cfa64dc2af028a0aa2547c0c5020126b601a804e92db0d941ac88d0905715bc2b5882a92bb0df41bb898492ab07e40fb896c929f0dac54749159936253a487c915135a04444ae489987a23292432c111122d218e487895490c3218c44c886103ea219244cc1f703f2226266fc56d1a8132c60fa88f296f723b425688f89153043c0aa46858d0a2dec667486390c6225c0fd88a88f6714643d94c3d802e00541404aeb95d6079c61e4aeb803203fc5754cab8732119422947dd815a01ba139c2a70ae9032e13980cb050d1f6e10185be8bdb17b43ed84f30fb932562278ad898b305d4623c21d036931161e68cda986f026c3f983ad19e130b609a8d16984f02843414b1b875a336a3e9c01f163507f601687d283bb07740fe42f785ee112c1d3429d801e0a725c1c51b097d111e22387868f2b0f943ca4769828e1da25b0c5790b420ef428d8c9296670cec218833684a3027c2a38250956711ec0ab4aa5813e086c2f047a7859a087c599478596c22d72257c0310f09125e5c182ae8603146c3d3400583f60024002861b0ba217043d6819b092e0c04257490b82260434485483d899a20f2551c3d91ac128fe04a8042947b04ac05285e4936314f41f285ae92cf08ec0f8496188662c0a48dc91b147a2a8c2688ab29237246c51b84c9147d246e26684cb154924364868111021a246a486c90d022626c24aac95511f525464a888ee92a7254c087896092ab258c087895492a32544087895e92b3259c482810f12b126de0898111136d18c60ab860d0c61308e00e8056984302f40764c17992207a25f1c3dd089e33424c5c99106ca262a5e5c3dd19a12f1609487ba96c32d841254b9b899a16d25c0c2e707a20d025bec01d00812dd60808af3801a2bca5b9c14b01c12c2e31986869063088c4184af3802a0cda578c017002a0a04177425184360942532ca25051e299256dc035009e0e1c24747638c86176239fc73f09f61d8a548c0a5178922f6057816e90a3038406f8085001a013a425c3db05e20d5233dc4cb19be188433d8502907b307c1a0883b80122c4a41cc6cd02a21a6241bc36117c520ce17584c29063343468e482f88ce1152416c465091120ae29784e090530f241f9482584ae0b2240fc3dd073d19be22f80ed0bfe19ba409c03b0ea110a666084230851)))) (q (q (ReplayFast.packedGroup 6 0x2441208d65120d34b6026803311fe0f344814b5996b201ec1e380150f052d6605b807f09ae2d644734ccd802a33341aa4cd7804621443b683f311fa0ea46634ccf849a2da2666c4d711ce093405b83c707c2240c47f813710a22c72342c685120d2e861be8904954f36544774783808e0d5c1a647819ac62412342cba1120919a66c08aa310b5169642888fe89af0004070426189ae137c2ba424d84c2093448382211a8909361308219002606ec29c82610432004c00080910b4a07c4478821b11e619a41268dbe8cd3099c29e45a58432098400a800d002621545c885a50b7306ec26ac4d50f01169600a800d17220a5c1308219016e004c20580c7074e23a447e81bb098e137447d82ab0d0a16a4481426180f2086405b8015001a004c00088ef045608a410e8223120e23dc47988f111fe16e46418dbb11d6216c130829717220a9447481eb154e095447685a90a7a008448185a508f619a420583a711fa2d743c18cce8cd3131c040807910aa15d426988fb120a0d946098cdb11fa0ea4661426191de08744798001043216e411488f70122088c478801315f6098416445b991de08ac48383df11fa0f8c47d82e707ca240c47f822311e20874479822911ee020403e8219016e004c0f581f104020a5c15288ed11d205d42208ccf0c0218142dc86770042118442d847b0cd132260968b668c43132c11581b50c4218e469b4c5d802600046a984c718ba06dc4774c5d98ba08ac1e7885102e62c4a62ec137025204d448188eb11ee0f846414ba986ae11f442889050a8e35641fc47ff843a163c47580a307c604a41c287ff098e0d3c19e8bd505c20ba447e890311f23234638863b1a5e24123ffc21d014605d40da861b162e18543ff8903079a33323ffc3e315c635441a688fd11f20b843ff89048f0b02740204033920a2f3417882e911f223fc1e08d3106de1b5a000c78510b600cc1ab8001175223ea3c2c03311fe000447d808d06f60dc469641b3870a2b8a019c78511de23fc01983cd19ae240a019c8ff024a00cc47b8149028a05344738c5d120606cc48080d90bf619dc64441b38366216c00088fb070a2ea604680851a7900ce47f88510366216c01988eb0f0a23bc09282290bc218346ee88e70296240c23d8ba902b137361c28d3d869a303e008804e97530b346cd41b3806623ac47f885103661e1447781251a7a176c4818229043a11ec02385c90c1a0b3c0ac403391fe21440d9878511de0494019813f10b623dc11485da90a302840528c0e8cd3163c47541b3898e000447d88ff0366216c2c788eb0cd20e0c1c2890511f2240423e800111f6212c47f878511de049404588fd1a620b941f8865b0cae18fc33f87ff0446087447688f111e605f410081ea8cd3000447d808d06a506ce263800111f6049404681b310a20d3c174866883671e140d988ee90a321444808dcd1209214600088fb024a0e04334c8f900462da2000c8ff0002239c09e88eb014a0f2c0a188e9024a1e14477814911ee08a433f86570296240c23d885110b60d941f883a90bc219a40468461087e110447e8b6919a2008c47c48518002239c5d488509b330d645f04ba991fe0f2c00088e7024a1e14477813d11d602940a488f7045217843348b3f167a052c4818ba9191224025d4c357070e24145d488f8800323fc6e888eb014a0f2c0928ddf00022cfc59e8db5068500063c288ef043a23cc47f8dd111d60f2c05280011b31377e3c28dad11dd37763c28ddb851e23ba6e8c78511de04fc6584d999b32216a6e6c78511de34f4481837f008e170c2e385f11916376c47b4dcb992207c269ec78511de335e0a5814d19ad33161be8dd08f0b1e146a2409f8146027c607c8eb0b1e216a3c2c08b11ea07140df885b11da303c2e586331bba23dc3c288e7027a23ac69e8b8f11e207cc662478591ea07146ee8dcd1206372c2f8878511d604ec62e8d149bbb372c2f88ddb824a05240a288e718ba03626e5c5c31b96303e4828d45011a027c607804711f20dfc1b58dd99202306c47d4dd586fa02846e8c3cd16d137360a681410f0a23aa6e5c54310b535166ca88f28f0b365404588f310b623dc166821f013a3514476878503e607d466288f09b2b070447a4d2d9202306c47c4ba18122317c11e823311e223bc47981791742027c6968ce49a6f08ac1e3852c96f702845b44b2d87c60d5215cc3ed02b20ae4167467b81662d32316c1c31b0a23ca2c7c0330a87071447a4033920a02bc47785430b1e2404336862d11f60e1469b8ae7006623c4008801b11da2dec0bc867a8c5b163c4808b2d120619b447c854311de241405784cd06ba0b8c1eb83410c9a2cf458b865b167223c411d862d11ce2d341ef88ff11fa366447980a718d7151c414462d91de2414266858f120219b447c835d05c62cb448183d70682193458b8b3911e2150c14788f511ee072c0e6813f11da31ac479458f91fe163c2a188ef120a02bc6ca88fb07c634dc478862d01222d3409f8cd791ce32c614788f68c5b150c4778905046a23cc05385471ac205e411188f911da2dec01781f51aee18b40cd467b99ae131c59c861b0b8223d40cd81cd1961150e2a1858f8cda240401a8905015e013c1c188ff1b2a23ea2a1c90511de241c47c85430b1e24041b98d610cf5163e483854311f22414477858f0cf6) (q (ReplayFast.packedGroup 6 0x31b409b89030066216c1b8837b05aa23e21a5c09f09ae239c09488eb18da04dc48180930066216c341804711f236041bd88fb05ab3544480424b830623cc26b88e7006633fc42d418389ae239c04f80b311d604a447f8093011200cc42d867f1656170c0118047030623e41b28dd8846f135c47388f71bb6351426b88e711ee376c26b88e711ee04d4019885b013e024c33f85c3046e23e4125801b00420946476817b013e021c019885b046206ec26380190ea20ba447e88fb0b762412125c4d711ce23dc09a803310b6027c0498b2a846f00cc42d8023013e024c019803f10b506f6243883a83070dec023409f846e23ec04f818307c234fc48141838066216c04f84d711ce04d447b824b000204dc4818be50d09027e47f824b037a060c477821d0066216c04f825111f2008c1b88b6884a3092c11b88fb037a060c477821d013e0ba41288b3e856f0d5c5714251846e23ec15b834d056e23fc125823711f606f40c188ef013e0f8c483854506a2131c1288ad111ed0ade019885b037a0d5c16a4253825223aa128c183069623ba125c8ff0496240c0c188ef09ae355c47b83cf17ca241a125c3cd11fd08de47f81bd030623bc10e803310b6027c1b283cb1b5a16d20c1c1bd048600cc42d8183047e241c47f82371a9e23ea11bc237030606e419e8250846f060c11f8907037a23fc2a283cf046e23c411e88f70432027c019885b046200041ab824b11da05ec6c288fb120a094c4818355098e03744738135189d094e019885b046204e4662867f0036195c2a1424b804207d40bb80430b86172c311863303c6188412582b70a4a19fa128c183046e23c411f89070a1223f20c1c8ff037a0004482809104a216e447d8675030606ea128c03310b624140de809f0462000412888fb09ba0f841ed8907120623f40db80dd0b4a140a128c4c7078e00cc42d837d037a151c04f80010cea241c1f283df120623f45b7864d167a18cc32d8d970d1211d4475816f0596094412988f103e62be2310c21b1aed169609b88e68b1f008c1b8876c837b23cc4828aa7037a000426584cd120e23ec282c235173d06f62c78907000206f44778621012208cc47b834b89ae355a0dec6390b1e241c0008b79069623ec0de88ed0b4a197a1a5c3c704620f841a5834911fe240c282801b18ba0062282c03310b623fc1be854110a2368c2e585cd0ce6198428283f70b1a11d423b843d120118e631c8aa68cbf00cc42d836b00420f1c63446398b1e241c019885b000208ac310864911e2169459c8b290b86197c47d83d90c71197e019885b1b6200cc023885a8c4308ac019885b078e169431c88fb07c20f6c47f890311fa15041be8d5f0c4204cc09c817911d223dc47882a518f205d4476463986d616d22c7c03310b6000411a88ff012221441e383e307be0f9447d88fd12062dbc3268b3d162e304c01088ed037a23bc6458b3911ee23c463c82a51add150e00c82e905e223e447e836f105100ce6cd88ff0a8608c40008d53043a027c482858f11d604a401988fb07960d8c41e40338c72163c4758129043a24142a3809f006624041c28d5b0bc618cc34388f711ea358c0e589070ffe23b2019c58f11d604a410e89050a8e027c1bc8b67120600cc02686c1079e0f2448388fd17ca2ea447b8b0b0cbd1b0610e8ad28c73163c47581291ac2163c475847d120211ec4818475013e241447681750c7223ec6a883e1070a0d3421c866985e6107a31cc3cb099a3392316c3cb06b22e9a0c1c90707be23f41f289031b6a0b9c42883c7030623c410d8d3f164d16e61f183db120e23f40dd81830a1223c2281c37d04420f1c2818b6918e2006c174801886ab36541f088f306aa0ba447c802305e223f42dc890106f61db42edc547120916e66a88ba111f2212c01188fd120a365447985470ed90b5604f8b96849b04b4646423185aa23ec6a088ff0b4a08c447782d511f6135c473824d0b7223ac09487808b730b5447d823111de36042dc89070f06240c3ca88f30b1e216c6d6880a8b7323fc16a88fb046223bc26885a509ae239c1268639025223ac2c78668846316e411888f3013e135c473823d11ee04d412680b7163916e62ed88e9018e031400988550b7223fc316885b05aa1b0447d45b98b72241a316c2d50c5a23ea41dc3dd19291e0e3c188ef09ae239c09b82d511f6365447988f5013e07140df883b10b623b40108cce90770714482836b10b51e0e2d284d711ce04dc16a88fb049a1e066d68639983e20ec1a245db89ae239c16a88fb049a169447f83cb10cd0b5626b88e716b2215466682d511de176c474812f049a241426e89070372137c26380011a5616ac29683e10c72024404985e48bb70314063826085ab34b442d8ccd098e135c4738015051e0b5447b88f500ee04dc094812f120623ac47483e105ae31344788b391652170c3c142d589ae239c14788f7049a33342638b591a6e000447a85db11e60b5416488ff10a233f44788c4d162605d46b788ec8bb734b442d8b59199a131c1268015013e1e041f1834d06ae176a3c0c09f16b2135c473828f11ee1e044834d37846608e447988f1013e33f2696c543199a2d6426b88e70b1e23ac09488ff10a2131c47a81cd039623cc58f88ec96b32d6442d84d711ce34b447b828f0a87150c4774d2d96b2216c1e380011a5a) (ReplayFast.packedGroup 6 0x16962d28066936326c42d64a6f8192213c00c47e98fd20b22536cbf30b6124ee53a893b14fa25b45374939920a14f249bc039189524d649c8937075a0eac49a493794d60ec449b4939927229e41d78a6c9733086c50d499b8b5e266c2d64b8795e20cda5bcc1d3039e2dc6058804e96df30f43414b678cda2d7666c81228417336410581d080c7018c09141a388ce068a1ffccbf08da0ffa5acc0ad00e52d4628b84108c53119c417862908ad2d2e2338d489647300c22b47fd86121ff211cc1f112ce08e42d642158aee2b1a035c51d00d60852074c52f0735039e07380e916452ce62c58cbd0d0a16bc1208c2e862f004c18b4b31861230d468f4b27888226ea58cccad083d2c4e2198b0b88ce122215fc4670b55068e3ef85630ad60afc31085b11a9a114c2d081a30a2a35ea1e2c51907892ba61528104927b08ac49e4ad387960cfa568c65b167a1fca55dc51b17fd1dd6159877505352a9e03584d680ef01dc02048fb825a0552478c4031581235e2ba82a7182d0d7e46b88e106be2aa246cc23911f5235e46b88f111b12a4e5b98b371afd031e0638d46922b0eb45b8490992122452547ca8f0222043c4b24a8f8002043448f4a51981a243e5c585be9213243c089810d121124be5288939014e24ba528c0990136294252ac2e9070602241a64a4b814e292a387c44b07ba1c3a525c0a513b1093623d824c87b30f641a1452d879e08842a2852c94930f241d683f116a2016a522cabd083d28fe20584090031282e28e83c486430bac19083a0940f0f3c2a283f6938f02cc16c826a937f27e44f784d113a526de1ef83a09313029c1b78c6a92db23ac60a8c04849b0f24052824d173925560a282a3151d24f604a8aa292672a745258509152524b60cb8b428d8b00d419d469f8d3e0344362492592aa000248bc5ad0f2a16ba01fc01f013a00fa489c21b167d241e2b6857109c50efe1e18d25077d2416044808d02cd240e1ef8cd0920310c421048ff828e04123eac7ad1662186237fc9b71242043448946138b66184c0cd41a5827e176a0cec19d03491bd60c2828104c11afe37a80d10d7d1b1e37f86a101a21b1a134ca8f04d20402399c7d50e6605443d242298452089450d46d38e2e1b4c0a8869e91fb330c22948fb8ada159c2b98dca91f303045a548f7811a023c5c882c8907b049c41e4805824e201247ac3d7068523ce0528d2291e30d8c4b64807879e201a386c0130e1923be28c8c328b0b10c42c2487f87a221fa476c37d1b4923ae1e58d9891d314541df48e7803a28fa3f0c10d0fc1033616280cc91530264629470d801a1c32433c4711b7919a6174866890b7340c68b41d783ae075242ac0ab183121460558d208697113c1a5483d812e22a2418c1f7184520a601c82eb07720cda3b5c2a5010a021c35c876a90172b1c03347ff88de2fda274c58909d206fc673438f871e2edc1c642ad858a0ab23c1c57919dd14960d085248333119c3c340cb949224f40fb8a54800b05d40fd80270c3600142e885c10b6e2e1c06581988f0302cc0b74289987a2fea138c27105111db611e81ba82f305e4418476387960fca26dc029061a1d8c02c42dd84b20b7226ac4db09aa061414046fb870e0cca361c12902a91b066a1867509c91a162c5846b0a7216aa083c101020e051c229468397f60d3233ac23d17d5197e0438bec8c73004c00b8ca10f660ce2311c69d0df60344361407f8856198c33386450c160cfc03f807b02a918862c585ae8bb72eac2d745bb937e245c0fc89c68b7312b40228cf3062116d65488b191775169628b8bfe889b0a942264543829a2c32292cc310981140e05681d489af147410b43b3847e37221aac3dd18f908c61188933124a07d449642d585aa1c2a1a5c14707650b5638184270de50ae6276854884a7088c67e4251864a106c2b78cf6849717ac06b423784823202118c231148a07e4505423183f607dc5034183814a2fd204fc0390ea100ce1b58988800300044778d95006608c40c1400191ea000411488f70456241c04f88ff043a00cc42d823111d6020403e8093046e23b40108b5d0b9217343068661120a0df42d4890308f61a2415c8cda846f000410e81c711e508c6000809f016623cc10d88f10442241c10e88ef010200cc42d82311576170a118c09f016623cc11888fb000208744778dab1b7d08c6000821b11e20884483821d158623ba0c1c0b5013d000600084d711ce359447f8907079a060c48188ef0b5232c20c1cd4111f600cc42d83cd079e240c48384dd06a9000626b88e704a2094c04f82510696170c31184d711ce04bc4748237049623bc0c188f30126021c019885b0462000428188f105aa36fa281cc8502be313216ac1771731094612588ef030623cc04f80930066216c595801b0046008412888f8849708dc26b88e70066216c16a88ed11ea092c16b8ae911d5092e019885b00020b544768175013e024c04382370496170c5948623030623cc5cc88f1036a135c4738c4d19da04bc474424b8696092a16ac18311e608dc26b88e7013e00cc42d824b026e04a448188eb18da0d2c2e185cd1652198416a88fb1ad216a448342d5813e135c473812911d631b409b8903025e23a4044803310b608c416a850311f2176c66b450380760ba400c8173036a131c5db42d5813e135c473812911d6))) (q (ReplayFast.packedGroup 6 0x24344a98000837706ec3b686fc85230a4443240eb987e119c07582db04c523465668b110b591d1616489b08dbb04fc2d74105820a05140a385ae8997132c36e4307924a25aa177c2ef1a350c0e18183070e8909e669d8278919f262c43c48cb811607ac64d484384f6210a464c8c9150a0dc454646d5869a0d7a350c6d50d411ff626681788db31b643fe86de85b70e9441982db1ad522fe1bb837d150522ee45f88bb15020dbc54448bf951622fc54648c1846a09aa390c8c9151a0d94545471989da1c8236ac71902a21b5245fc359150922ee1b1835d1505219613d870a909b023c5eb484581160214135469d8d3a1b4241bcdcb041d20c61ac8a9c904b268c1ac89a88feb0ccc3f5471793ee0d944f7437f8fea1c5c1bf837306f22332374c6e910f9206669889851305205e44e88bb03ea22c23fac7170fea0dd41b688e08feb23441bd8a968f97005419c47178f961c5c1b7837111c51c5e46f837715691b861d1828317ed1b7637086d707da1b72374c9ab06e2268a265c4cb0e2e0fac37446ef8fea227a265c3e907de1bba264c4c90996133453b44c9944a132451847f5944a1fb61b28a288fd70d7c36d47cb95322a541be88ce8f8f137463d47c583ee25b23d9ca69133a0a3c5164401949e088c5204201840210023d8c01f003a00023d2c09d02b10d7e45f835e8f3706fc3cc46bb8d761e6a3cec175000a311a3cdc8c114fa0d9453a477397aa31ec3c34733966e2dcc2d7471b89ea1c6a398c3c10a3d1cae53b8a31099a29fa389c9cd166a273a035caa700d608bc6e5470d997e14bc25246fd847e16b2365c2fd0f691afe1c485748d3f119c65e468f802e097c0ce8517175519be57080528cbf367436546438d3e1bf231cc65f183918c603080908c3b1a6c38986ce8b7b029c5034187812a20c20bdc17b030d101e0528406873702941cd45b980aa1eca1c4c56d0711164e0a28ae88b0708cc4e344a1802a1c3202ac4a100a9101615088d8833f10140cf4561804216e22adc0bd0f89033604580cc89fb04cc33744f982ea187227bc36b173513ce007863889c7028c6dc4183825a060a0c3c00f030d10c60518630883702ac5b0422b84562a8a203c3cb106d0e6e0968ab2871315cc465882e864f056c08e431f860e0c1437142db811a2dd2142c52f0aad0696233878d034a16ba13dc0e9193d031e063857484f31fb427787ea84a30b143d140e98c8603a412884f681d303a41cd4251864a167c20341ab8b16138a074c1ab01d209e412885830b26108c18086ad16021b342de8d0e84f309442798706835713dc0d58a6684df119c59c41ab8ae209e413d8caf035506461048c4881d710c462040e98d7a064413784f909e603ac14284f701d2163420d89010eba0bf418f8c9d0e5620641fd8403109a205c1c48ac4832303ac14284f708620c9c2c689010e56310c0c88abd031e0e0c0db81d303a20a5416d848e84df03a414284f701d6160c20d84fc81d7156c07584f30c463272075c0e90dfa03a42c1855b0e3e09bc075859289c714ec271455b8d32327427b855b0ee60c0455f8d8f08460a1435186e31886063c34082fd091237141c984670d7d156e2ad8560850b1af41cd84f70c860c9414246438ab60942188c00b0c860c42142cabf04de108c60f82848ac303a43e587591b1e1bf227ec26f0e3a125427e455b89f21c12128c0e90e1106462b580d3157903a65ce80e881fb03f40c884570ae61da20c8c0fd08b103a627b819101d2160c2c9842304a114c60268bf3016913fe14a81d6884f14d42ab419181d2144c0c8839b0ab21c9c2368c3b157d0ffe43184cd12a2242c43289ae8737160c2c682d50b2503a6074870509de1c1a13bc1c10aad03a60748c3107fd03a613b806701d20e6a143c15d08d109de14384f701d209dc1cd8cbf161a053429787f50b160d1c0488557038214c213bc277073732fc586814d10490a1e3d0828709ee14bc1cd83ff084e1caa27ec4fd0ac1109e5868cbf029a20ac2018349869211ca143c427050e1cc42978b0d05620e6c1ff8dc10f39109e143868f050e126c2978b0d05620e6c1ff842709fe0c243cd8b070f6113fe39982d10f49109e2ad84270f8d0a1e1438c4287ff2c3465f814d07fe2092143c26f17da0a1a27bc4f70db513f61fd872a89ef13dc27f894f108a1f6427e45698ad223f24a7c94f0db5232e23388ca929f30d427f8708919725542d748bf929e26cc68388ca8d771aec45f836b14e530d63d084fc9867162c2978b0d197e11b4252823d07fe0b22618c58b1a3a14bc5868c03858609642ab457995e20cd225cc5790972300a47ec56f08ce23f415f4c23917a12bc0914bd7811209aa596cb2d17ae16aa18dc23503a9015618d8054982f127c67382e90f31106e1928431080f305c203841a983f063c60b4407880a101c0d041ad947e114a0d0c1ad0342006260bc4c10ade106a234c469091530561b5836310ed1c5659685508d3b1a740a88714980710642ba4bf58986014a5f9ccad095e01cc03a838b0fea00445964b75987e2dd469a4bed8df2065c3514bb78072048a193c32708412eae0f3821097530ba43c444a589ca138c1f084a4974f00ec62b44fd8db613f438245318a620d242724ba18a7614e40484a4595e629125cfc4711afe051469a4b9d8a2e35f253cc4730bb5) (q (ReplayFast.packedGroup 6 0x18cc17b8a2f0d0e28842d48a31099214b217bc0ad143a09362c98a2881cb039403ec07d124d039642c8089008628bc6a88a23150a28a404983b1049a2874059845f05ba28c417b85a301c90b761e782dc85ef288c51483b100a228bc021885909a60bdc1e08ca301d2203a22fc9c9089719642e889ae849b010c6a88a2314520ec40288859011228bc54282430a8e09341c2889f016a01742438ad90b1e0f3c5138a311096112c269424d97aa1a0c40184d90aad01765428a29012628bc473854718c1010e0218a29145a11ec4e480af01660752021ca2d0086289403e892700ba2724057824d1532289a126c0af113e007451483cd150a336c514808907520ec43df8a2280bb28a41e68a85012604b402e8953167e14a444f80b10b26287202ec24d14520f34542852b113e02c450e821f0436288450d845f0cb6196459e85d100ba1fcc513405d9452024c04385bd0f5a27ec0be8c2b12ce07cc15285e500b916f61d483b1136e0bac511452b825a2a8a294ca851515093651483cd150a024c51885bd143a02cc4e48529144e0eb41f8824d0cb614ac47a4529946216f450e80b1113e02cc4e48a85145229fc2948a9d0d1114a62de8a1d016627240968a29079a2a1404980890a521bf451188f50cb619c41f88461075210fc66848f5950a2cf447a4a7f939228a454281830b8629fa2deca29079a2a1404982210b7a195c33f8b5b0cf704dc54145938a8e28ba03ec0ad01520752021ca29145a0f340218593144e0bc403e8927015202b444f8a1d0442117c518865b136e171c1dc867a80fb28b451483cd150a01f42e985d90b8e198422f8a1d016229fa03eca2d0086164c51382f100fa227c05880af143a27241108a31136e0ea44d7407d80fa2a8e51483cd150a024c5518a1d016627244b7811317a2239a551ca8508be2a7632d8a8b8b8e239a2f2c10f1371164e51483cd0bca196c32c85c70ca617442c98a1d015a02cc49389c9075a26ba2c9ca851452087c10d8a2114362a2c49385931446239c52a889e8b270e54145843f0882042c2c989b8951702a4055889f139200fc4b7467b984e288a2f2ca851452024c1f883ad124e02b454e8a1c808728a451683cd150a010c49380ad0156287454e89c90bca28a233bcc51137117960c1865688bf2a1454e8a28808728a451683cd150a024c0218995026e19fc2f286570cee0fc41d483ad144e207421f845e808728a451683cd150a024c044808715162724057867b113e287400e80430b9a198454ecd97145d2a6644f801d14520f345428b1a951728a451683cd03062a2a54ac1f303f607dc4fd8c2b14352a2e5428a290126170c32b83f107620eb45118a2715c60e0c5be889e950b28a40448357150a28ac1b6836114462f045124a85945202245428a2f06de306c5114a85945228941b18a2e950726e4540cc51132929fe473889e935f342c4b746f78dee054434b45b98b0e1e1c5f585ac834315dc405416f919205ba02ac055034216e22a6cc5f1aaa16b2241c2b10b5e16b422d852109060b342a649a184f61b1a4cfc4670a3a15942b18455057e16bc0a28241135e01946c1878d0166084a412c44f103d1f963f2899f104a26aa4cfc35d06c626823f2c9a9134e0dbc4cf47e388320ce23e4c7e30f910c1e3f283068f930a443e447178e2e29fc1b58363112129fe4f6837d111905e605c802b02f120c6556883115710b762a083f282bf0b740af80908f37127c2c4879a94fb32d46a884e894ef0d9453ac7b100811c5e38b889294e70f4459f41498b0e2dcc0a48d7e8e2b1c541c54a6f85220a52534cb6f06991bf61d88ad50c5905260a486fc94cf0f045c58bb8949f0f241d5868a94930a8c1404a47803e304a3b1c3590ec518ae053862b16da07cc1d484ae94870a8c62d4a078be219141eb8ca51a29273e0118041184e02744e84181862e0602464c13f028235fa461cbfb165920e641c8702917f232445f88c706de230a4e3c48710121152445c88b06fa279a33acb050cea1e1a462c37d06c62312357c4f104611aa635783930d511e06091878102411f2e00687ca936b021c04282c905a525c64658103096108ce1198b0486a30d4c1a88089181d258e334835092af2f5463d85aa927b004c00681ae922328941eb8a2c91c7238c3c3475b85b6218c1ac8743951e26d4547891112ad1cf639e87430eb51e0609d8780833b0674107471b83f2290a36fc71b0dbd249649e89628ea31d441e147e5800224940fd897088cb11941cc8b2283bb065c0ee47e38fca13b43f149b39ae20ccc1af468f8d1e00624d7ccab0121237e1aa88de93470f841f185b0933b11bc29c8cbc9317171402246bf8af6100c2b486be8db30c7c36c4985843a22a2292c00f0a491bd614886f489ab067c537420d85221352105c20d041525b61488bb292d70e1c5b34953814a32223b5c76b0b2515861bb856092a3371c2d5494f987a33220d6c751035924ee04d8a48800b05d40028cdc90b704dc42d490d89a6242e1af838b0db5240618b818489c3291c49d4191816a1e5a01bc03703210d262c58cbd0b5a13840a683488eab324411c474d8e9a0ff43aa42c38586040247ec7270ab1185e5fe85b0871f185c1c748e38f5214f235dc6bb0db5237e1ef85aa8e870fbc1f5874285230a4446ccca310c91bf65b985da85b7) (ReplayFast.packedGroup 6 0x151c3158205173100be0e48c8713f6286c01784ad02ee0c4202dca2f143a073c2a3862b07e6087c10d86591442286c2ff817d040a2ed457d40578762136a021c02901be00340278385144a28a41e580a5145e0d5c00a8013007a288c4dc896f017604340938a2d08f602f44938043166e2882021c2b11a522c9450e8a1b045e080c3ed877703d100f61c3803516f20724240402980fa25bc5148029145a010c4e4847b079a2a140498025022602f4511803d093a016201ec03d145202241d483ad19a2289a021c029145a010c0448085010e30740598927143a25bc02b860100b607cc0fb82f7143626e4099818903d2044405d8bb480b7015c2e98085010e022460e8927015e227c00e803d1452024c602891500b6288c51383a919a1015e04280870112307449380af0a52227a01ec029008615cc21f8455007a042c5148029145a0f340218085018a25540808a21054e04e450d8057124e02a405680ab113e28744e48aa508f60b3430687a480af010c01e810b018a021408082a712aa28841148029145a04e402b889f015e02c202bca29005228b41e68a85003a2dea01ec043150a00f44938057139202bc44f80ef018226540ab8c21021e26e20abca8b0c01043e0598a1d015e227c54282f716a9030606080da81df00a451681330cf5039668c896e817b0ec424e828a80af00a4516812d145211ec0498155005228b40968a2908f60f34303817108c100f65148029145a0f340218093015a02ac50e89c9007a23e451082cd043e0e6c3038b5b0ced00f65148029145a02ac4e4847b0152024c4ca86c30c16171c072402980862a14514809309a62724202803d1446015c44f89cf0046170c2e285c90bfa174430680291372043c14587bb02aa249c23a80ad15da287421f82cd01da288405e80ee821f043c03e4029807a288c54284d300ae227c4e785c30ca200a40218a29010a03140818c8f0895043e26980b1821e272202ec43f0729015e26989c90152249c087803d144628a40548927076202c450e8a85051617643308807146216a40588a1d0052134c4e48a2105be0b3439c402989a600a402b80a9023d015e01489b9021600f4511804309a627242028a851452024c44f89cf00462fc42e185c90f76249c2fe860d015a055450e8475059a2bb4510843f11f203b405e89948053042c01e8a23145200a444f8bf100f900a6085803d1446010c26989c9080a2a145148093016202a450e892700520ec414582f70baa175c2ec860d0c6619844038a310b522884166821f02ae093c1f3861e807b010c26989c9080a28a4049803d113e02c40548a1d124e01745158d51144a0f2c087817f12de046c01282f700ae173c271867f144208842d48a3082ff134c4e4803d113e02a4493805d1456043c1c38a850d25017601e889f0152249c26989c9021e00f444f805d1452134c4e48043080a2a4430485d108fa00f444f80a9124e02c450e809317b601640bf83ad05d6289a202c12b02522884077c8f9132901760548927004a25ba01ec4d3139228a401e84d9132a04a402e8a2b08fa03942e4860d1ae6043c281892680bb010c01e84d31392354451280ef015a287426c8995025228a41e5809300ba171c4898a1b0a561014510452b807a134c4e48d51144a03bc0568a1d14520f2c27185c301c9136602180c116ad134e2698a230112021c63f8a1d010a307449380af113e28a426c83a9075a20cc513417f8086021c0f981fb03ee27ec50d817f00762e440f444d9950a239c2e285d1003a024c5a9805905ee13644dc44d38112021c0428c1d124e02bc44f8a2909a626e45f884d9822225ba269c085010e022460e892714520ec463f8a1d015e227c54282f716a5112e21f844a85ef010c2b8856d0ae6021c42c81f303ee0bda225c395144d0bde46b8a1a81cb227c02eca8516bd010e03e82f70112010c043805d139231fc50e80e5113e2a1454a8b5287f30f2451342f7808628a41d484d282a721642d0405d81ca227c00e805d1456010c5428a2908fa1e142e285c90ba2183441e89b905ee288c4d783a9075a054a17bc0e5113e007454287850b8a174451483b1135d039605480af124e2724072810f822625ba072c0a9124e28a40728a230762017451580af139211f40588a1d150a024c14585d90cc2164c1fc40e581ca295451240e58152249c05789c90162287402e8a2b008628a404980e514460bdc1d483ad144e0bac5e58825087e26e40878127089603b405b80bd16ae2652225c3cb08fa181430185fd0cc2178430388f3048e055a17bca29015e272402e8a2b080e19642e880a9124e02bc4d789c881cb02bc4e480a9124e28a41d884070cb62cf43fb405d9452024c0728a2505ee249c02e80b1015e28744e484d914460ec4517854708961d8a26cc05d070e2a1436d405d85ee249c51480e5144a0f2c0218089010e227c07789c918fe287402e83a900860bdc4938a2909a70eb451383b11066288a077c927113e28a41e58a850126053c29480b50ba61804305865b0486239c2e184d3144603bc1f8883d07520eb415ac9b902a72f8c51340ef94520f2c049847515da10fc4d783ad144e113c4dc810f024e054c077867f056a0b3a269c8e708bf170c32288ea85ef2a1405480ab113e27245af8a290086039405589c9015a28742e185cb0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x191423b8a2707b60f7c5128a310a820f642678591085901465158a2908ee227c1bd896f003e01042e4863d04f610b200ec0c308a9001e4b78057000e28a44b78025003a28ac02882eb030e02f444f833f11ce0ea42e285e901ae103c07a81d300760e3419a40f592de0094514801d145601440c380bd113e356419f40bd800e014419e80bc81830bac689881c817b28a4003801d145601440c3896f004a02f41d480c101ae17bc3358833145a11dc21540c1945203d400e8051000e0bac05e83a9018228bc1258541136e28c2125ca29144a0f2c00e8a2b00a2061c04d83f70cb6199c074842c8183103c515847507da030205eca29144a0f2c00e8a2b00a2061c04d896f004a00a402c80bd0ba6176459e866107e2101c23b89c9145a0d0c1aa8a2f0a8e132411a8a1c830f0d8415b8a2480a300745158a29013625bc0128a27075a01642e985eb01ae0bdc003896f004a28a45158a27075a061c44f8035081e014461b8a2505d20e0c19c8bc70669061e1bd833e803b28a404d896f004a092c44f801d144e2ddc632401d8496227c21180071452026c4b7802500a20f3c51286ef14ee0cfc2e185c50b9a17c42fe85e90cc2035c00e89c90516061c5168d1501dd061e04d8051079e289453b85cd0cc20f2c175848707ce0d2c0c3428b87520f3c51282eb07da0fe42618a2c803b28a44b7800705fa0f1c00e8a2d08ea0d2c68f87e11371092e23180079452288c0588a2914462fc444f896f049628ac003840f051628941c2803708710a2e14585d306f32cf4475425792de015e05c80bb1505001e14585d30bd6026c0128057000e035a125c28b0ba617ac04d84131776001c02b40f59452026c4b7802506f228ac07a8a2306da104c14580570ba6001c12540f586f228ac29f8a2912de009407a8a27075a0f2417b80bc81eb03d41748379145614fc514896f004a0adc12b8a2d08ee0f3405e8cf10752227c40e80350706344a12bc0f5056e0de45158a2904ae272423e801d113e0cf61c18ae284af03d415b82e900520d5420e889f0706095c19e441d92de0094473833f075220744128187887e061c4dc40f586f228ac29f8a29013625bc0128051144a0d841e580bd07520eb451382eb08e6272424088250e1e2f2c4dc841d087e03d444f818714ed03d617580f50d8912065148a25079628ac1b0853f145a11dc1fb8657140e03ba239c3cb12de00941b080bd075a289c1d4809b08fa23cc32e860d02aa20f409689b9104a28b21bcc3790a7e28a404d896f004a01442398a25070a2b8c51383ad079201642ec866107ea12043368d51139211ec5164481870a2b8c1e086e488e714fc514896f004a0f2c2398a2307620d6405e447386f2118e014803c86f314fc514809b12de009444f8bf114460de4473833f0b8617341d483ad0bfa198451383cf144a0f2c1fb847507f228b41a58bcb137210fc3f0818713910fe63448a0701de27221e7c38115c50de65148379113d0f1e4b7811308f600721b3c96f005202e409b8b1d1a2e08642f98d8b0ba2342c4e4418792de044405d85c30b8a17f42e880ed12de04440148133026228b451083dd196e320c0c34351940e2a02051c0a316fd09b605c84631a2904f63fc826d177500de0148037027a0c6e01a8366827b00dc1748475145225bc44f801f014204f41a6808d078e28bc1be8bb106a104f6514889f014225bc00f847500520d5c1c08041145e170c2e485cd0be21834330813d06a20f1c1e78091063628c21a8c02907ee365c2a08a1d0a0a28c209ec47512de010c516848d0ff604f44ca404392de052c0a08147132a27244dc810d0d8500de23a8a2912de288c1fc8043024a0d4444f8c27014217243068037079a28b42438147139226e40868154806f28bc514889f184e1734330847506e21a2c6cb83a90762287401b892686a302340148dcc80870fe451184751452010c2438a2d079a112c44f83850876329c1a8444b984e10142e68a270cc23564345404387f2288c514896f1392010c44f8c270b8617c40708d191329010e1c28ae308e626542258c5107c2010a239ca231452289c1d583c9014a11d44b7802902522f744938a5102161b0c59086110432198404883f507c6149c518446196e62652225c38517bd10166138b65149d0fe64b78a231456104c379437386e628ba011c0230f090f9e1ee881f19a60ea4493809b07e10ad61ab8383113e028415a439b87520ee41fc83f086f30df4517401d812a239c00e85c9145a183447d41879436061c50e40d982521b0c06c860686cf0e0c027433f91ce02545f7431184320242185c045113d036632285f1067e001c06c42b587520ee451383c917a50076052801d11ce17142e485d10c1a0164632883d07520ad202ec3e10696051c513805d08e50c265cb889e85ef0de451742df921e0f02127c6eb0de213bc376422f88fa11dc4e48821145907a61718647167a185432d8d2f13f6072450e80a70a8e1d8a0bfc4ef0e3105f6074884682e30d9c5174037806e074a0abc2291ba9043e64181d481df2e344ca40df971a272206dc23507be2d32060c83f0b36212205ec09b19c20162058c36f145d02ae06d899481530f3c1e68a310f2a28b203ec81b145900be5178029075201c40f9807d0392321c01789fb14360c2418581770c2501f65178a1d039e) (q (ReplayFast.packedGroup 6 0xf403e8a22807b28b40148007006e289401e87ed113d001e51686db00ae001c4b78057144600b41ab802f144e00dc51282e707a211d421b8a29014a0eac1f8865b167a18fc517862d061e131c255817f11d2093a02bc357005e289c01b8a2505ce0f444b78029070e28a444f8a2f014a007c02083090b861804322834109922f94510812b1b6e286c6aa8147029626e44ca810d0c4a0a6c5e24007806e288c0178a2714520eac0528357144a28bc1c580071372051c02887630cb6196459e86530c5a0e54264843f0651014601485470a82287456e8a30800f00bc5138a29075602944b7802d05ce0f4401480bb021a001c4938ad113120b740288a1d146227ec11a8be51af2288431d8b250b66286c0b9820303d501460178a271312072450e4037805e289c4b78d51144600b41728a29014a0f241d5803706ae0e1444f8a2f080a309c67a84750b86173425685fd0ca219844fd805d131226e450e82010176049c3128b2b0f72077c50d40379aa20f841a682f300a2107c01b405197aa329c21e402f92de00bc4e4805101ea249a028c15300de28a401789c900a225bc02d8057144a20745718cc7087e0e144dc8805113d015e037802f00ae227c606811d089e0a0a02bca2900ae288c22f8c2680df00bc4e48a29014a015c511896f145a0f34096847b00de0554085810d181a26e444f8371184e170c03f8351144901fe51480570896288a037c0571446014430585c7184e227c03781b3144901be02b8a2306f2182a02dc05714460d5c1ac8ae3144900be02b8a23005228a4017889f0142309c2e185fd00b601bc51283db05e201fc04883551b16049409f8a2d137228841e68b5b057603c404fc43f074d01fe514802f00de28941ed8b8d132a015c511889f184e171c0458a29113e0284014810f144204d40ea80a90c9236dc50d406f81de0f2c028805b00ae288c017889f184e170c2f885c7014200a468a8a2d090e0d2c1aa89b9043204bc59f405b92de02dc05c80aa805f01bc4938057144601440148031009e0d5c1c28a25145e0b8c1e5802f03d2095c1a084c907be08dc03f8a210be2027c50e80a70a8e087c31a81f3199616fc4dc810b0262016a04fc02901b61e544ca8d15145901fe171896f005a18ec32b8d2f061e27ec27681c90ec6029c50e402f80a200a403789270062013c1c28a250796015c51182e306ae25bc1d48851137202ec0178133025e1184516406f92de01bc061407d86ba28ba037c051181626540de8a2d026e25bc05c8057144600b40148a29013601bc1e68a2507b62b8c6c58357070a0864587830a80df0d641e58d150bf6193c5f0405780a225bc02b8927079e289451480070136044c08889c9137219b444f86ef14ea170c6058995140e06f4516405785d625bc01483b9007201bc085807d113e007c03f83571452028402085c50bd2027c19d840f00ae035a04fc0290772324c067809f017a00e401483b900de0f7435383a4817b0ee43df407f807200a41dc8c9305d60cd455d882880fb00a401e805180fa249c0288031017a01fc51183b90706030203fc13d021601fc4dc8143145a04cc4b780bb14562eec2f385f10ff6265451485b501bd04f603e892700a200c40a18a2d00fe26e4515896f005201bc1dc8a2914460db423b8413085611dc1e6836d006200a403783a912de02ec33286630cce17a42f8865b17761fec1f8810d132a029c4e4825b143902f603e892700a200c4515896f0052289409e806f07520ee451480bd144504f60a18a2d14562894488896f00fe26e405d807d124e042c09e8a23077228a423b84fd087e28bc48184c909ca1c1a028c143145a01445144143828601f449381538776054a0a1c1430022130a0a1c83314460f744b7807f137202ec03e8927145600a4037810b1776179c2fe814313920e8c250843f01da04bc055414392de28ac03f89b90176049c2da8a28817b07f431d86450fed01fe03f8a2d017a042c13640bd945228ac03e892700fe28b41ee844f19a6288c4b780bd132a02e45dd85e70c8a1fdc40d8a24817b01fc51680bf16ad01fe514807d124e28ac1c8896f08ee05a41258119139204b403f80a502aa182c30386110bea199c33087fb132a050c0c18a230772061c34480bd0741060e0528477025a055430886610c16199c303839100520db434480bd0622060a125c16900fa249c5148051145625bc60683b914461084209869682d301f44938a2900a228ac23b83cd12de042c60683a90772288c209836d02d20fc432d866704f610ba0b4ca29145601f4493810b0722014460683b914460db44b7802d075216fc23b83cd01c6029405389c9143a05a41018b41132a286c4fd817710b62bdc2244051913e0284028407f88f225bc17082eb05e2288c512841306b601fa03ec96f00fa03d44e4407d92de01f4061c9b90222001a03ec07d018628b4227824b144a0f74514800702161f5c56c828b1329092e03e80c3145a227c125881b1371092e178896f02220adc20e407d84960cf451183db12de28a400383b1021604444dc8169132a01f404d83cd06cd092e5128a2b12de28a4003810b022226e40b48995051620ec516847704950a2e4b78475049628b4136c44f191e0054570424b879604dc13641698fae12240b441d392de03d608980068187227c04a8050817b) (ReplayFast.packedGroup 6 0x249c42a82e90072009444f835712de007c05080410b8a17a40858851137202ec06b840f08360cea01ec025113e00dc1ab896f003e28a405080410b9a19840178a27079228bc01e8a2b000e27241f883f308ee28b40a08050805300dc1ab896f004a227c00f898b12de00f45158413004a227c0178a2705ca00dc00f8357145e15844fd8007139200a430a85e9061a0ea41d789271b86042c08c805b177500f601b835712de009444f801f0046001c4e4802f144e00a41c08a29145e288c0508c27080a0eac1728cf50b86173425686510cc227ec1ca898905ba10fc50e8a3104022e4c1f18237145a288422e8156806f28a45178025113e00c61be86da804b008c014831b004a28ac5148023005e289c4b78a23005a0b941b683ab08260c3432a8641087e18f451780e9085e11d411740259452008c00389c9005e0e143368cd9144624d41e080b10dad008e00389c9171a00dc011896f132a02e40178a27144a0b9c00389c9007a1fcc02185f30ca6174443f843f006228b422089b900ae042c08c8927004a016404c805f0b6e28740f9817303b62b7c50d4057800e272409d8357020600345734031944a00bc5138995004600f402185f30ca621fc21f85f90c6e17442ff87f3000e272401481410062355450d805d00ae16a4510806f1372040c0f788fe80df0894165812f05320af202ec10b00de01744dc406f8216001c4e4896f02321e544938a1d004a026402c405d800e27240a080291aaa286c4b780b917ce16a45104031944a00bc51382e707a2265401e80310689015e00389c9028200a40b6848714520d845154043805e289c5128995007a0b9c1e8834512de02e40148d15185a28b45108be5006100f64b780b9005e00a442c864b0bee34545d18c2d145a26e45108be514a6113415285a70ea900de4ca8a25005e289c4b7889f003e1bbc01b87f2804726540118a28806f192c32785f70b9a01dc68b4023875225bc05c802f144e28941738007139200a41d683ab124e288c01c88551926214408589b9025e008c05080a7113e28743368203041228ac50d89fb15ca05dc5e14023825e25bc05c8a25000e27240178a27004617cc2fa85ff14e603b410c8441145a050460e83e5146208841138a1d0406286a011c12f1a2e25ba003c029000e04b451481d3014a11ec4938037144600f41d48c1902160554305805d03a6249c01b8a23005200f41d4803900e2008c17483370602142a01ec007145211ec052802f144e0f4c096896f007a2cfc2ee8b210bea2cbc085810d1372017401b8a2305d2010c0728994808700a40e98927006e288c01c806d03e602fc6d48c0900322bac14b82a502e6078c50d403d806e288c011803d132a015c02e8ba9146208840218a1c80bb008c0e98927144a017466c86ee80bb00bc51382e7167a2b4c514405783a6249c01b8a230072001c514847b014a04b422d802f144e25bc014860b0cb605540ac8ad702160434123806d137228741018209017e36a40d6818d08a500f60e98927006e288c0038a2908f60294096803d143a03942fa860b02aa05640858d2704520b3a021c1d3124e00dc511803910b2089c50d8d11190d00f64b780b9000e28a423d80a5005e289c1e9824d07ea196c2fa8d14806f074c4938007145211ec0178a2707a604b41d58405113e02c417e80a507e21974306815502162942011c007145211ec052802f144e0f4c4b78357007a28940118a23005a0b941d5840507e2227c32d83850c7e1f445154023807a28941ab81d3124e001c514847b025a25bc0148383113e008c15a8036807b0d5c0e98927000e28a423d80a5025a00bc513802905ce010c511803d14562b4c3258b3d0c1a196c0378a90808700bc51382e7000e28a423d80a507a60eac1f8865b167a2b4a01ec35703a6249c0038a2908f602940968029070e0c24305865b00de055201bc10b183100c62648a2e8047007c3c28b451ae5001e0178a27000e0f245144007800e28ac0118357145a00c45118bcf007900c60038a2b06e6008e0118a31006e28840958007145628b44b780290062227c00f809d0f0a01f42e482290c1a3554021847d145100c64b78a2d004628c401480371442015c01882291aaa051c4dc810d0176052c4ca812b000e28ac514847d0b6a0364511805d144900c6516802314620f9401b8a210256001c515896f0052178c31981d3124e00c403f810b021a01b44dc81f3028e024411a8b8f143901fe095867f0c0e2a4451440238046074c493403d82e22892011c007145a008c01e8a2880fb2c3c3c240238046288c01b8a21045a001c5158a29025600a4052847d147a2c84330806f82160e6c60c405d87062f3a011c00714560dcc0038a2b006e28840118057814a28a2011c02f144e04ac1168023113e0b944b78413005a2cfc1ea863f0c0e0c341d483af124e00c4606810b0146015c50e402386ea0274587802280b702ec4dc4037800e28ac516802f144e25bc0148a2903a6029423e892717ca28c401b889f003e10141bd878519e2288c2e685450072198450e839b00af321c2848a1a806f001c5158a29005228b40e9892717ca28c401e8037144a00bc51382e7145e150462a8b3d0cb623ca01bc3e1006d00f6515835706da0d845118bcf144900de01780290f5e053462f8a52800f001c5168037144a))) (q (ReplayFast.packedGroup 6 0x9ca014c99106e2261a011c46700aa008c2bd8263076e30fa011c27b006600a414880570d8e01cc01480230d3e119c31086850a76015441781450f1a0244057845300660e24148829510ae0edc486405780ae2b2402a405780ae01541d4803300520a44011869f0a76119c585868508ea01bc43380910f1a307405786c708762604437897f06ae1ec4622406f87f600cc014829100e6015423380231616108c65f875300de1b1c03f807d1b1a1e2a03fc4170f8501f603e8271032e363441a407d9b1a1f9a037c7370e761d9439a876103ba1cba02bc029052201cc14a405580aa008c342869f0a76119c3108629028a024403f8073006609ec626858b0d7e00a41488b0b08ea1e3460e80af0d8e0a5402b843b12fa21bc4b9897512fe0d5c3d881f712750156011868508ce18a4310858b006601cc0a285db04f6313435f8569071200a414884970d8e2ebc42b403384de008a014c0230d0a162c2bb8b0b086e1e3401483890d061a7c29d807d012202bc60e84670c4201fc58982b1197e01cc651829100aa15a4314857509ce313422881bf041e020c35180010ef2233c037877f075a00cc43b405580462c2c0398467197e1a7c58984370d0a14ec03e809100fe1e342c58029183a02bc1c485770d06069414880d31b662b1c02a81eb0db60d7c63980a3014f08c418386f909f6190a051c6b30d5632ec35b4083860e190c35e8c6f0cbd01fe059878c80fb2324234402380461e32012c0250e7e1d72012c4f109ea1d7a011c467004a008c03e84891626367c21b81991afe1dcc11b8c830db602bc4d9407d80e6008c13d84670522211c03e813f01060afc03f856b08a6014c42582c9047a0a544088006810701f409f829100e6008c29a82410f2e320c05784fe80ff04fc148807304f6119c15f856b0ac6114c4178053189a31dc164808f052a02ac55580cb0f2501f6148802308ce16bc2d8807d0ad614d429b8453105e056c0298809002a35c41d040238046028c23385af0ad6114c42580b108ce16c42d7856b08a60f7c03f821900e620bc09d83b318a235fc148843f01560a543d9892f08ea029c4cc8997079a04e404140a7925e11d4532813707ae020a051c02308ce16bc2b5882f18a216c42298c11109635fc14880b100e6024c0b080af052a1aec1ab8d4b134225fc4b9897510de25344c0897b079a086c09b85de804702c42338023010e022405788e3014500be14884fe804704fc0398467004608dc12083df014e0b22011c13f004a02c403982bf0ad620bc62680a9011e08f416281670156119c039878705220a540ea846709121e1c1488073052a0afc2b58453109625ac0e7802309c2063c423802f168609e2054c467057e15ac417807301520242058c073016601f463b813f190602c415f87bd02cd02c609f807308ce0f7c053cd5d02cd01f605984670b5e16c42b5823508a60f7c03f402580e6119c3ec802501661e0c4608616804b1f64039846700fa115c229813b0ad6176c01282bf01f624e203ec46700fa1e1c03985b1057e15ac417827b108e212c14882950152029c0578d8b047a008a053c07308ce01f42d8813f057e15ac41780a9014e02ae08c8638814f119c03e8073057e15ac41780a9014e1f0461f40a9811e241407d8a6c814f01cc233807d0f0e0a4414a84890b620afc2b5882f189a09ec425843b014e03ec536808f06420e2a053c9050d8e015c190897f12e625d44bd87c512f101f63ec83df00fa14f2051c29100e613fa03fc4671b1608dc5c4882e80fb119c3d48521072209ec659884680e7119c0d1807d00e61e340b1815d0582059459180911afe16bc2d8823504760a442b58563105e2024009800d002a01b41d0848900fe161447781af13420c1c04cc27b0f2501fe21d83b7083d01ce3c6899d011a0224047807d08ce068c0b18465164601cc1ef83db169e237c24481ed0b6215ac4e382d705b2004c006876d00fe2b9c0eb407f83ae0e1c053407d88ce068c3c1807d169601fc0518453013202344ce83df07b60e744168b4f02021e342d88013001a0b5c42882d90e221db459980eb0876029e1c584e1004605f204ccb4b0132028e0d1899f158d026623381a300fa01fc22983a1002a0a1c080407f8ad6102c16185ae80fb119c417845712a2102456489b680ef10d42cf870a80b30164337406f931e26341be887480d30dac36d4065897a12fa02fc46b08da096202eca5d14c225dc52388b880b702b40e8405980b6016428a8c9700a6113c61c40598a2a016c02c844f0b4215f402940598a2a01646c481891b2214542a885a90555016e28a85a10a2a0f0c2b2855d00b214545b583be80b3145402c805b01fa097c02e8217042201946aa855480bb016c28a85a100b2017410283c280bb097c2b3851504260aa40328be50aa5016e02c8515089e0e6402e85a10ace097c3b482ab055e317c032805a80bb01641cc827f0ed209546b8405980b236cc2298409195201a4347405b8a2a084c10b84a303ce204a02cc29100a5015e363800080a30dbc438404399b2046a020c721118a2a241b588c6807b00ec19b84351a1900de00b8011035d00be2f687c8803b31445b9801c8053056c012c467057e09042d74023804a2044395401f930627940898940800f001c4e4803d075200a45118023006e28a40178a27075a) (q (ReplayFast.packedGroup 6 0x28c03e87a903d6328c2c382930fb233043c385210b5e0ac421b86db00461c0466c81cd03961a042608491015232643bf40a984621c2463784f50da1028e01d8cc10b0e0a4c3ec87870b5e0ac43d484370db610cc00f80230522122c06c814f0b0619b43a98af501461f1c0ad81650d0a127c60e81df00e6048435e82d10cbd028e0e884bb030500ee66087a90b0e16bc2198437194600ec68e8cbf0ee604c4199890b185e044a01dcca30f521e1c2c385af198210dc36d8433003e008c148803b091603642c1866d00b606fc3e3815b09e605943428b3903d61a8c60e80a680b72e9c0e880a303b500ee66087870b0e16bc21b86db003e00ec245816101be2ce466c877306bd00ee6608787086e1b6c00f8587052200ec2df835f12ae1e2426e8011006e016c036403b998210cc1488ca30f0e14843d485870b5e10dc36d801f00461c040998ae30f1202a41e08017002a00dc16381eb020600ec0868029039a029a099cca30b0e16bc48581139692122a086c29101db1a8c40c815681bf08dc5a78731177902a61f181e680c328340fd893e80a3008c09c8123020500ce5678724803f330400f80330396328a01dc6f90152190c27d8b15164e2a6a019c43700661dcc3428bc10f9e007c21b80330ee61a142c381d50ae210cc148834d002a2f0436d80230e022e740be8ca3005206fc0e38907035614840c1820b01b2024405a8161090e1be40548643020613ec58a89bb088203b2019c01f0332007c01185870866060421b86db00660d7c199803b0f9614743a84033834e007e00f825d1982007c028846b0065014606b85870122037c3cf4025804a1b6a019c7a90f0e161c2d781830a3a1e0c0198091046e1e7a019c78707c600cc0e68ca2806710dc21987f4803f008c2c38051041e007c01984890b5e1ea421980610266122c3ef82a502422412030c0510b0e083c00f80330b5e018465b879e806711b409f401f80a2008c6eb8cc102d202bc245816d14163304219802300a2375c0b480af091605b43da845b173a108c043820f0e02161c5ae810d026633a465181c5152607f441187f1003e1d345678740803f021c09986db02260c7c16d876b003e131c4d8401f8db6024c04482a70066075424887e5117604d418f801f03160f2416684b3163e272a089c6db01121d0c153876b03aa22ec18f811314b107f6148845b0db61c041fe81fd0406080454784448407190c40c880c84030fac65d86ea83fb1c041fe86db060610520c5ca5b06c6295a0b6c049086605b437d851b098905b628e839682d333042198dd701120144107818b02da05a426b833282db161c0b381d5054207445618b0482d3375c3f5412f8d361a5c598869480c3024462f82fe80a3161c66084370866336436d817d03160ccc097805101b20d7c030877303061a140b6820a825f008c2c3812f02d10146660843702fa10cc66c80510317008c2c3830102d3056c0e8405185221b6c66c833306be2b8c0c181d1040e1f1c0b48029805225740288876805300a443c41698df2190c05484fb1265059e2c3829103cd02c6206818c80ff083c35e807f060e02c203fc6f90c86188c0c586a280cb146c24f807f196a01940b38bbf09d1050e0b48142829705a40a5412782d2049a0adc16902b505460b4815083e305a44a7413382d204ca061c169018507be0b48b8683db05a4144403382d200ca0c0c169030107a60b488c283cf05a453441e382d21d520efc16905dd07760b4883680d705a403540c782d2031a0edc16912d901be0b4806e83af05a413441d582d21a0a0e9c16917d1073e0b4820c839305a413041bd82d235ea0dcc16915e106ce0b48bd8835f05a45fc41ad82d2143a0d2c1691a6506160b48184834705a41db419982d22cea0c6c1690ae906260b4880a830f003c00884a8830705a42d0417f82d212644b6417d82d22b1a0b8c4cd02f905b60dc809082d315dc43241678b120c745c8879b097216720b2c8cf182a21ca0b1c58704f60a443e6858704f6057401183150b1633e4423400b8cc2002a0aec16302ba30a20b1c5870e1505762c382d482b724040dd41598b3221920abc7670efa363c392415389a2001a0a8c2910af1049e148812682970f7c0a14145900216ba0a1c291129e0e9a0a0caf519420a0209fc46b0a9904de65381c1026d04f60e38b088277150c65f4139828a051c6bf41378b0e1c32099cdcb062e07c2098cd1d1ae20364393412f8b0e2c2465f852f04ee1292096c2910d79017e02f8556824f253c1cf411983ee07ec5014113859a279a088c4f10db503a607486da821f0ef4091410d80463092080c27b108d03f63a587ef02a2205207aca6f02d62784078c27b0d41017602e8a6281df29045198377114903b654d8ab706e22392075c5a90afd03a61b4850b06fd0396334834c81bf320c48b40db809e00d420f40d988da1b743cf40d7846a08ca067c58714f1026e34686a502a21ac204ac0950142026c42f40959122025448f40cb81960f245d640cb93da0f444f940c3807625b2060c3ed09060b3a05fc21b02ee319a05ec1970d7902ce5a783a08163085435640ab893e015a054c6f906ae1b6202cc05917e9028e17687e281070314524407f893e2e0a03ec0130a4901ce0a28a4280df137c37a40578b12305c26040559ba62d640e84033980e) (ReplayFast.packedGroup 6 0x7604c85870526008c5ce80c103a602cc611805f01321f642c38b9d03a60074651859701661ffc39380cd03a219d40dd817b1a720e2a066c291006e072c6868b2d071503060598099003a074c5ce85870ffe23f406085570f2e166402f802302d614c2060c0b30132161c3ff854f01822c12059c09903a602cc09c847108ad02b61678722803b02642c38b030132161c3ff80ad003a2c142ab80c184b2318a00ec05f0132161c060840301b2074c05982630b5202b429b87ff0fb211640eb815f0216024400e8b9d02fe1dcc01182910e4e033206cc1850375033636d81d1095e22f402481ef00c21f9445d80730d660a3c06684f10d69033650f89290f4e2802060c023087102b604c8023015902ce2c3829103e202ca056cb9f0871026614880c1173a02643ec8dcf1085017e02f82848153280c49181f71411017e132805f09361e845a8852f161a32fc09d802301520d242b884a70e4e0f842758c6307160e34033897100ee2e12054ccbf027602a202fc13b197e017c054c46f0e4d017e09d8727093632fc20882830a2e2c343d086db04860ac42c5802305220f844158265026e1c0405488430726033421283e901b2030404c817f032e285a011c1d3002a02b40118701002a0e4c02f80ed02c604142d5845b0885041600a80230e020e4c3ec8da71085017e0118701002a1f64421805f0a42076202fc0150fb2210c01187010522154428b849500be352c22d8acf07f6030408b809880bf005402f87d910861b6c082858b09260402082c0150fb2210c36d83050b5a0ea401186e11a3a1c041c9810514f629ac14e8bc114e230cc3b681530201041600a8a6e80bf017c68e8c030b59017e3ec81050db6017c6a54105802a162c0808493108503f61f486da81530b3c05440ef81de0b4405440f981f21c02077c27b01f903b613d831481bf09ec28340d984f6209a066c27b1081030613d87cc815b09ec40740a984f61fba053c4030e0101fe28f818280c70a040c64057987e1c02028c4530e0100fe69a87008077018404d80728067004c522402d8eea2d0a014cceb0e01007e12480c0802b330421b86db006601fc1af805100fe00cc660803b090e11ac23684370db6007c011858d08ea2f545e68bdf098e0054651802902ce015c2558681088e06fc2d48ba10a7622fc57f80930206042c01f802d00c60ddc1b780ef051e21ea031c6e9051e274c68288a6807f00fc374828f146900fe445812b02aa182c2e38679007e140445985471199015e2c3801f198210dc01d806317aa0a4c619851f1779014606b803b08da11ac04880ad00fe00cc6608487086e1b6c219801f0b0e0a441af8bd5179a005417a80510236328c1498c330382071c02b80a880ff00ec235846d00fe035c6dd407f80fe330421b8ca30396336401980630076121c36d8433003e161c1488bd515c62f343408293038a30cc00b801505ea01440d5811b03d6029c07640a390321dfa03fccc1086e1b6c0198cd91946072c030801f0d5901f63ec878e80c301f4030836f06b2252450a81fb14bd01860c5806106c625140fd8a1080fb01f403f835d14b2283c0fd894280ff298c50c81fb129501f64a38a5d03f6284a039c07313da27dc1ae89e680e701cc4f4836313c501ce1b7835913dd00ce660843700fa336400f8cc1086e018c2198ca1066600cc03e8c93010e07ac0498587007206bc056810b007612ac0118bcb1aa2121c23586db0b1a11d40a881650e2e0a5c5de84bb064e0744039815b0082131c09581550c16183c2e386790c6e00fc03f88170a02028c16682450579028e45c8363116901fe21886a9116d01f60198063198210dc2198af50076121c028811a8067330401d84370866018c6a8848708d611b422d801f0046161c03e8293010e2bd40818cad06661f641488ca10db61c042c3807f1b76328c0e581c5182e07ac05183190066055c3c883eb0e85028e18382310c4613d4321407f8fb21b6c2c380b51946028c0e08c1680fb00ec235846d0122018c660843708662bd419980230b0e0a440668183096e05040ef4063998200ec24384370866007c011858700c6021c06b807d00fe35446928adb01b20f0c28c80cd01be2c1411f805a81bf1f2c2c382910b5206e419c800f0502077c360818681b3068c03fc07d00c6330421b803b090e11ac01180870db6161c066810500fe2b8c1d38011009e0d7a03fc6db05be299c00886d480fb018c66084370076121c23586db00fa2d741af8bd504a2059a03eccc10076121c087818280c7330401d848708d611b4048806319463304148843300fa10dc01d846d08d6024400f8587026202a466c81cd0396071402480d91aa213cc0d981eb19be01fa06ccca30522161c011801f198210dc219803b08d6121c03e813108da024405481c50396073466c86db05be2b8c1d381431b0e0be400b8aff0eb6139c0f585a9004a08c441887590a461cb2054c6db015200a437c86430d4613ec0ff40a985fa35440b286f90c861a8c25a86bc80fb330401d84370db610cc00f80230b0e1f6428c807d1aa2328c1498a7d014633641cb40a38522059432186230d461af427a83130cbd01f628c8cc1007610dc36d801f078a32d42df8bd506bd00ee01d87530076028c6608587086e1b6c148807d06be255c340818f18861af203ec01f0076)))) (q (q (ReplayFast.packedGroup 6 0x40118d0902b9000600380010ab2099c2a8827d1ada00743cb4001800e09f46b6805f0ae6036401180670522144c28a8159003a002c581816b001e015400882430a9e04f458285ab01061c9c0b58291169e11bc1f0870112160bf400086db0e2e187404d80bd0199000648582fd160a0ac4211829106ae10d400080170d3a246c1c98d1f0dc5005e04a85bb002e27544f5850913e1005e00b8623099a26fa00bc869045625a2000c09b0d4602b4000895f12b6249443440118322155a007c00b1612359c29a81cb039a008c03385bf000e09f46b6801d04fe03740ac816b0a2a144c02f857301b21e5c024804d00321b6c1708041001e01cc3df8011002e247448f83631241005e29f801713a627144fb89dd130a27d200bc77f002e27b41d689ea802f0d8c03e8993138627444b289d709e205e2008c23100220d8c4e1891f03f2275a008c91d02322762007c6db052236bc285866900860182005c00704fa35b400e81590a26017c2b980d9068e008c033800b0aae1e5c010805f005d002e28a802300be04040ac82670a9e1c9c01585ad08de0f741f082b10e02002c48d4007800e35b402f81bb068e008c03382910fb212c446582a900221ffc39380910aae16a40298453147e07a40248ba71215001e00385130229001e00b800f0046019c02f80070ab2155c28a853500ea00dc025804d015e1b6c14e834f19d2008458481cb007500860108100809702d4023c15902d50086421804d015e1b6c6748020806f00ac3b48796800f008c033805f04ce09940f48037008e070c0e68b0901e203d40b5800702e2277a023c017001e242c14e833b008b01dc1c64037801e008c033806d0522005c02c8ca8805716ac2d782c70f2d008627880f4803b0b1c0458aff028e3532008c10315820314059400b872603ba004c41f0871000e5ce80110132161c0118b03000610e41c2804a800702642c38b0308460a4402f87d9003a004401b88d102b6008c06089b50e0214fc0e8843902de035c1ab85b90a6a052c2a780cf024a04e40238b2d0e2a00ac05b8b850752018c085800901d603b40058003014a22240ba88868007000c5b683f30cb617ac33c81e1116221b444b80df03260352004c53f004602643ec801d0e02030400889b50522017c2c380371606108c21c815b03a2035c2dc854f0a6a033c09c8047165a1c540158b850752018c085812502960d5c0b788d100120284051400980e202040048003008a170c322802100f602741a089f7099a2742010c0210e9e01e4065407193da26f454f809d088201e2023c0990b0e0a440f681b9071500ae04c8023018200742c3801100be056c14887d9006e074406b85b90a6a033c09c8125160610e42a7814b06ae26d40b7814911a21c0429f8b2d0e2a1034015818d0502003c0b9833b0752002c03880a3008e172404089bd0ab6269a040c00b00e2011c2e18b29004202041e88ab11b2628ea051c3a9013203042c38b030292008c00e801100be056c14887d9006e074406b85b90a6a033c092843902960d5c468853f01460f2c01040a387520d5c29f80a3147227f451b88ed07923182051c3a906ae14fc05883c9014502c65b683f30446196c5268a030b8e23b2015c0990182161c581805f165a00440118439003a056c14887d9006e074406b85b90a9e1c5429a80cf027204940a58357136a05bc46887010a7e061c254833b02e60ea4058800b81d603b4005888d11562284052822316d9002e00588dd115a223c45184cd014a094a005c2e701ce2224440889510d6029405d802b00160fca073c2e7020a133444988b1110a21e436480a50446039c015889c820b2e043268b3d162e196c6ba81b481db22bc45288db110621dc44d88e111aa0b9c05d802b0ff903ae07588db07a22352075c3cb0792234a058c53f004602643ec801d0e02030400889b50522017c2c380371606108c21c815b03a2035c2dc854f0a6a033c09c8b2d0e2a061c19d83a900c6042c2548173024a052c1ab816f0292234403880210e9e032c03c83cb079228dc051c9a515420a3c0758a8680f3011c2e4860d08fe0552038c079014202744b289f713da1f4c4e84021804201c41f98b970cb501c650c8a0513fe284c11184f6804300846008b690b961734339866107e61af420080df032e1ab2031c2fd06ae05bc692806310c621744848743079602846308c0080c71d5c34884291a3e1bda01bc181006e24f414084a90161012e14880990b0e2c240608023003a26d40b78b03002210e4468805f02b61f6438081cd0096072c1c38d71084e01c409380cf024604e403083070462188c1ff812e80c31a8c0514043860e08c431184f10df1010630e869d0d5e026a008c0c1003a02642c380230022266c46487e90bb5004604c85871612017c04c85870b2e1dcc36d80c1003a008c0088d7f15da010c4d680610081010e060809900be161c2cb801d0046004416981390ee6010a030c6c905661b32021c6db173a0d7c03981cd039633640218060802302642c385970fb2017c14880110f56074c0f7829d15e6061c03140cd98ea1872008c09901822f2402f85870b2e1dcc36d801d004603340e681cb19b2013c007800d002208e40ce8109008600ea030c0610135033604c805f0b0e165c3b9890a8183166404c40b395fa0632051c3070145) (q (ReplayFast.packedGroup 6 0x24744e089d91496009c0fd85470226273427c821d02ea02fc3ea88a915de27541d489eb037a27c2002c00700e6044466c802106a6037c4fb89ef13ba2714490804913d226b4089808713a60004002853d13f1008e4e8821d02ea02746c9402180e6001c006808901b5002e039800701be2d72003c00d00e6144401580b300420024011800b058e001a011c0730056242c06f800f0166003400483310ede1edc03d80d50011002e01580b3001a0364485802100162abc044802501be2ffc031812316c60742005c0730046030438485210016132c086400b804601cc48580df00da0a4435e82fd001e00240be800b013633ec07a402b80e603a2011c07312c6037c00780090b4a01ea010c0230096212c02280230096212c0104023803a008c03b838e804b01dc011cbd5008d0086023801d81be0034004802b00ce004408f803100420074318401b81b6003606f856b016a01dc07380c70ade0004399802d00463364088811301021304273802f024600344788089019a00ec027802500360b7c07e89ab13ee2904554894b14c6264455880b90252025c08481b100f900be2b98009020e0b1c155400d8ade15ac016811309ce039c0538aaf001900b62b580b500ee15cc03c806f03a9008e2b580b500ee031c3f5400980e2002455d812d00331b2401686ac80130a4435e803d00e60a4405781b9005e00d419b800901be131c00080150e66026466c811116e226b403a811308320214069802303c6017c00c84d501f2038c02b820f0d920a7c029402f815e01cc004807501be000400a800f0d921c0c01b803f017616b43d180cf00421484048802f00d203bc38e86b9125a1ada017c00f0002005402886b900a603240178d01014900fe2868105015216a4083803e806f0024148807300ea000406f803d013202bc39980150e061b24007841903720bf402f808b020e041429080a1021e073c57980ad00a201ac02980c9005e00dc3a380a4819324b438e40ad80d232e438e40a181be008c3cc80c903522e9c299824300a2152c077403d801201cc01e890b00eb01bc0854057841e08c404d804d9242274c4ee879d138900f60578009022601cc146841e804715c461e8798801301cc011800900020054026809901e20a4405781b9018e00f419b80d9174e00e406b8075015a040c03684cb0141013600080af009a05f4063832d00ae076c06c81d101ae03ec07f402380e601e400a8023009a015c023c04701d701ec0074057800202bc4d68087010a03fa026c0790fd6336408b402380e60a44057804d014e015c06c81b915e60cdc14e8023174e0a0406b818d19860412026c073002a011c0758079015e017c0428107023226b460c804d0d3104660008015008e1fac66c82db01fa009454b40eb85fa01cc004c099002a03ac053800881d702bc075801500be05340034117852202bc1e081f1019a027c02b40a38146123a08ac2310135019603288d881db03b446c4113838a2362059c0b311b104460e588d8821f06fc46c40df802a053c38180df00e10186030887c80df14e41f080c080ab005402a80ba809b013403740eb81d6023400640fd8e7a03f401b8748821b1c1c15c870480bf056402f405182b20142003c00710c9042e0b3886481af035c432406580ca2192084c1590d39041e09c8864815702ac432409b82b2026a01ec03d10c9002e0058864820b05642dc8864820705645e4400d801a2192080c8c910c903fe0ac874481f7056442240f582b21872078ca9310c903be0ac86d281db13a443240eb82b2176a073c96110c9037e214886481ab056437340cf865e2192066cb4f10c9031e3d58864818b056442940c18f0e219205ecda110c902ee6bf8864816f2e5443240b596062192059c59510c902c62c48864815f161c43240ad82b209aa054c159059102960ac86ce814710cc43240a1948226ac1478a8c813b009c0fd861b168e1704317819b005e186200ac01510c902666608864812b070446c408382b22132040c1cd11b101f610e889880f7056441c40798ee6219203ac15902461e043bd81dc80e70c8c432407182b21b3201dc2db10c600ec037c6ff12b1000e001886480db01b438e81110e3d01b601786de80d300dc2a440638246043c49b4061935201044d5405f8bb601545d28aae80b309d40ca82d08047041c0114055828a2aba015c011005500c60f282ac801f003c4f689f700d22242007c00f0082010c449400f911a00c44f740079afe0cbc007808b155d000e00387ab093e1624195831d06620c941808cad031a0c042c48c1717222b2c0db8019018a350c653879b038a0704001834d11ee268a001c16b009a000c394400786021eac24f8589031a001c18e83311722350c2c4831d064a0d3460b8cd519c601ba003c58906560c7419880d30032001c06283b4800f127c2c4800680a71adc01786b2800721840348002802f005c0d640518c3a00bc369404d90ba01a4431404b814e0142024c3590db5010e1b186da80830d9436d403b86ba1b6a01bc3ef0db500be27d86da80571154380402388b21c02010c4710e0100762378700802f03fc380401181f61c02007c0011361003600088e2801700540d04007801a031a001c0a9000624ac0fa89308007046438d400180062e7400380010046057403b80070002161c011843c800f) (ReplayFast.packedGroup 4 0x2044d6808703d6002c08984c701be0132007c01d001a000c20f800501621dc40be80c30002001c07380b701be003c07a812d00a2026c0cb8a19142a010444e4021803a0034001841f000a02c43b8800902fa030c42780b7000e067c00080df011e022404181ad135a3494009800f03d6002a00ec00d0006107c00280b10ee200240be884f016a02dc0cf8001178202240418b91135a072402d4003800a02dc006841f000601bc5e04003801a107c0008007000a02c405b80e7098e037c00482970006336458c80391832019400781f3033200cc3ee81a9012620a407a805101ba02f403085210252132c17d8b151552286402e817707a21212001c00d083e001c00280b1016e039c06f80030f062bcc00e80ea8007008c0018021000a02dc57c80aa8047003420f8005016205fc25d80ec8007003420f8021000e001405880b701ce037c0558003012a08c4089809b001d0086000807e803b0014058800d006a0694002811319bd002e00380050162039c05b80510229001e00280b101ce0074004800b01ee03cc00382a300a9002e06f811c800f001405880df001a107c5db81a4800b037c05180070102002c03d800700e6044466c802106a6037c00280251386276c4f6891f0226008a012c00700e6044466c802106a6037c00482970086))) (q (q (ReplayFast.packedGroup 3 0x37c0d6801303d6002c0118021002e270402189c28043008c000800500061dc4006841f016200240be80c3016e003c66c8081033e213c0d68013135a021c0f5800b003a037c4ed804313b1005e000800500061dc4006841f016200240be80c3016e003c66c8081033e213c0d68013135a021c0f5800b0752037c14b80170ba6189c3d680bf1231005e00e8001000a000c3b8800d083e02c4004817d018602dc0078cd90102067c42781ad00262e444d6808703d6002c06f802101c2135400b809f0196044c2638b3d168e3164389402380120034001884f000a02c405b819f083e06b4009800f00021dc40be80c319b2) (ReplayFast.packedGroup 2 0x163848071002a1c0c00180050132108c05786f30dca007c68f86cb0d590016001809908461c1437983fd0b021b92001c005016e000c04680e50012001c00280b101ce02dc02340098006021400280b70035000e00280b1016e0034001841f001e26b40438cd9010200743b8800902fa030c427819f0002)) (q (ReplayFast.packedGroup 1 0x160388005000e1b241598058800f0054014801102020312002c071000a001c001c0030de5001e14886bd193a034414886bd002a1a640be81890031) (ReplayFast.packedGroup 0 0x10132108c14886bd000a000c2af80d10d31))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22430 : (runProg 6 (evenMask 217) (s22430,get4 s22430 0) p22430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107) u117 117)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z7499 u116 116),Z1103,Z1103⟩,(R u57 Z2102 57),Z3445⟩,⟨⟨(R u7 Z316 7),Z6766,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u91 91),Z7769,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3823⟩,⟨⟨(R Z646 u69 69),(R Z6897 u74 74),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1718,(R Z2688 u20 20),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R Z7134 u28 28) u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1846,(R u57 Z3020 57),(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R Z7588 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2188 u74 74) u110 110),Z3506⟩,⟨⟨(R u7 Z341 7),Z6811,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,Z7820,Z1484,Z1484⟩,(R u121 Z2541 121),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z6944 u116 116),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1750,Z2825,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z7267 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1920 u69 69) u117 117),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z5344⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5800 u43 43) u107 107),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z7625 u104 104) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2310,Z3637⟩,⟨⟨(R u65 Z427 65),(R (R Z6846 u28 28) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u127 Z1588 127),(R Z2610 u116 116),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z7010,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1788 u3 3),Z2884,Z5002⟩,⟨⟨(R u84 Z1001 84),Z7404,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z1972 u104 104) u110 110),Z3327,Z5377⟩⟩,⟨⟨⟨Z287,Z6717,Z287,Z287⟩,⟨Z1222,(R Z7718 u104 104),Z1222,Z1222⟩,(R Z2425 u63 63),Z3696⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z6876 u104 104) u116 116),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,Z1659,(R Z2660 u116 116),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨Z799,(R Z7074 u74 74),Z799,Z799⟩,Z1823,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5045⟩,⟨⟨(R u53 Z1036 53),(R (R Z7451 u28 28) u116 116),(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u71 Z2021 71),Z3386,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5711,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z7515,Z1114,Z1114⟩,(R u121 Z2126 121),Z3470⟩,⟨⟨(R u71 Z322 71),Z6780,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7777 u104 104),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3866⟩,⟨⟨(R Z651 u69 69),Z6918,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1729,(R u53 Z2735 53),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z7153 u74 74) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1865 u104 104) u116 116),(R u121 Z3046 121),Z5272⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2259,Z3524⟩,⟨⟨(R u71 Z361 71),Z6818,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7825 u104 104) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2556 u117 117),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6969 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1754,Z2832,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z7276 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1924,(R u127 Z3257 127),Z5350⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5814 u43 43) u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1197,(R Z7651 u28 28),Z1197,Z1197⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3645⟩,⟨⟨(R Z436 u74 74),(R Z6854 u116 116),(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1600 u91 91),Z2619,(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z7020 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1797,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5009⟩,⟨⟨(R u84 Z1008 84),(R Z7413 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1981 7),Z3355,(R (R Z5384 u43 43) u107 107)⟩⟩,⟨⟨⟨Z292,(R Z6733 u74 74),Z292,Z292⟩,⟨Z1228,(R Z7738 u28 28),Z1228,Z1228⟩,Z2431,Z3729⟩,⟨⟨Z618,(R Z6885 u74 74),Z618,Z618⟩,(R u65 Z1689 65),(R Z2664 u116 116),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z7081 u74 74),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1827,(R u121 Z2955 121),(R (R Z5199 u43 43) u107 107)⟩,⟨⟨(R Z1070 u69 69),(R Z7466 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2041,Z3413,Z5572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R Z7544 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2140,Z3475⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6788 u104 104),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1435 84),(R Z7801 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2507,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z657,(R Z6927 u104 104),Z657,Z657⟩,Z1736,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨Z869,(R (R (R Z7165 u74 74) u104 104) u116 116),Z869,Z869⟩,Z1871,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5282 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z7596 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2279,Z3548⟩,⟨⟨(R u71 Z366 71),(R Z6827 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R Z7835 u104 104) u116 116),Z1553,Z1553⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6985,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1758,Z2857,Z4942⟩,⟨⟨(R u27 Z932 27),Z7299,(R u27 Z932 27),(R u27 Z932 27)⟩,Z1937,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5366⟩⟩,⟨⟨⟨Z247,Z5826,Z247,Z247⟩,⟨(R Z1207 u20 20),(R (R Z7692 u28 28) u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2339,Z3661⟩,⟨⟨Z459,(R Z6861 u116 116),Z459,Z459⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2632,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7055 u74 74),Z774,Z774⟩,(R (R Z1815 u67 67) u107 107),(R (R (R Z2925 u104 104) u116 116) u128 128),Z5016⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7418 u104 104),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1990 7),Z3373,Z5392⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6740 u74 74),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1242 57),(R Z7748 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u127 Z2443 127),Z3753⟩,⟨⟨(R Z625 u5 5),(R Z6889 u74 74),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1698 65),Z2669,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z7107 u74 74),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1831,(R u121 Z2962 121),Z5203⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7473,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2052,Z3422,(R (R Z5608 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5740,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1129,(R (R Z7559 u104 104) u116 116),Z1129,Z1129⟩,Z2164,Z3498⟩,⟨⟨(R u7 Z337 7),Z6795,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R Z7813 u116 116),Z1461,Z1461⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z680,Z6934,Z680,Z680⟩,Z1743,(R u126 Z2815 126),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),(R (R Z7252 u28 28) u104 104),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1899,(R (R Z3119 u116 116) u128 128),Z5305⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5790 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R Z7616 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2290 u76 76) u107 107),Z3613⟩,⟨⟨(R u1 Z389 1),(R Z6834 u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1558 27),(R (R Z7848 u104 104) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2596,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z6996 u28 28) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1762,(R u127 Z2868 127),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨(R u84 Z950 84),(R Z7322 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1957,Z3321,(R (R Z5373 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6410 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1217,(R Z7707 u104 104),Z1217,Z1217⟩,(R (R Z2346 u110 110) u125 125),Z3690⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z6867 u116 116),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,Z1640,Z2656,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R (R Z7066 u74 74) u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1819,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨Z1023,Z7437,Z1023,Z1023⟩,(R u7 Z1996 7),Z3380,Z5401⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6746 u74 74) u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),(R (R Z7754 u28 28) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2461,Z3795⟩,⟨⟨Z632,(R Z6893 u74 74),Z632,Z632⟩,(R u65 Z1704 65),Z2677,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z7129 u28 28) u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1835,(R u126 (R u121 Z2996 121) 126),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z1082,(R Z7488 u116 116),Z1082,Z1082⟩,Z2056,Z3428,(R (R Z5618 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5677 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,Z7505,Z1105,Z1105⟩,(R u121 Z2115 121),Z3446⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6774 u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1288,(R Z7771 u104 104),Z1288,Z1288⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3824⟩,⟨⟨(R Z647 u69 69),(R Z6898 u74 74),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1723,(R Z2689 u20 20),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z7146 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1848,(R u57 (R u27 Z3022 27) 57),Z5269⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5755 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z7589 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3517⟩,⟨⟨(R u7 Z342 7),Z6812,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,(R Z7821 u116 116),Z1485,Z1485⟩,(R u121 Z2542 121),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z6952,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1751,(R u53 Z2826 53),Z4924⟩,⟨⟨Z897,(R Z7270 u116 116),Z897,Z897⟩,(R (R Z1921 u69 69) u117 117),(R u127 Z3254 127),Z5345⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5805 u43 43) u107 107),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1182,Z7636,Z1182,Z1182⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3641⟩,⟨⟨(R u65 Z428 65),Z6848,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u127 Z1589 127),Z2611,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7011 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1790 u3 3) u43 43),Z2885,Z5005⟩,⟨⟨(R u84 Z1002 84),(R Z7406 u104 104),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z1974 u104 104) u110 110),Z3351,Z5380⟩⟩,⟨⟨⟨Z288,Z6719,Z288,Z288⟩,⟨Z1224,(R (R Z7725 u104 104) u116 116),Z1224,Z1224⟩,(R (R Z2426 u43 43) u63 63),Z3725⟩,⟨⟨Z599,(R Z6879 u116 116),Z599,Z599⟩,(R u1 Z1663 1),(R Z2661 u116 116),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z800,(R Z7075 u74 74),Z800,Z800⟩,Z1824,(R u121 Z2949 121),Z5048⟩,⟨⟨(R Z1044 u5 5),Z7461,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u71 Z2022 71),Z3388,Z5410⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5718 u43 43) u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1118,(R Z7520 u116 116),Z1118,Z1118⟩,(R u121 Z2128 121),Z3471⟩,⟨⟨(R u71 Z330 71),Z6785,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z7780 u116 116),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3868⟩,⟨⟨Z652,Z6919,Z652,Z652⟩,Z1730,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z7156 u74 74) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1867 u104 104) u116 116),(R u127 (R u121 Z3055 121) 127),Z5275⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z7593 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2264 u12 12) u43 43),Z3545⟩,⟨⟨(R u71 Z362 71),Z6822,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7828 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2560,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6975,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1755,(R u53 Z2838 53),Z4931⟩,⟨⟨(R u84 Z905 84),(R (R Z7285 u104 104) u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1925,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5357⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5821,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1203 u20 20),(R Z7665 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2332,Z3647⟩,⟨⟨Z446,Z6856,Z446,Z446⟩,Z1606,Z2620,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z7029 u104 104) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1803,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5010⟩,⟨⟨(R u84 Z1010 84),Z7415,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1984 7),Z3357,(R (R Z5387 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,(R Z6735 u74 74),Z293,Z293⟩,⟨Z1232,(R Z7742 u28 28),Z1232,Z1232⟩,(R u127 Z2435 127),Z3732⟩,⟨⟨(R Z620 u5 5),(R Z6886 u74 74),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1692 65),Z2665,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z7083 u74 74),(R Z807 u76 76),(R Z807 u76 76)⟩,Z1828,(R u121 Z2956 121),Z5200⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7468,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2042,Z3415,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),(R Z7547 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2151,Z3488⟩,⟨⟨Z334,(R Z6791 u116 116),Z334,Z334⟩,⟨(R u84 Z1438 84),(R Z7806 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2509 57),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z663,(R Z6930 u116 116),Z663,Z663⟩,Z1739,(R u126 Z2809 126),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z873,(R Z7197 u104 104),Z873,Z873⟩,(R u53 Z1879 53),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5283 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z7607 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2280,Z3550⟩,⟨⟨(R u71 Z368 71),Z6831,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u27 Z1554 27),(R Z7842 u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z6990 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1759,Z2858,Z4946⟩,⟨⟨(R u27 Z935 27),Z7300,(R u27 Z935 27),(R u27 Z935 27)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3317,Z5367⟩⟩,⟨⟨⟨Z265,Z5835,Z265,Z265⟩,⟨(R Z1208 u20 20),(R (R Z7695 u28 28) u116 116),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R (R Z2342 u110 110) u125 125),Z3663⟩,⟨⟨Z460,Z6863,Z460,Z460⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2651,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z7060 u74 74),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1816 u67 67) u107 107),(R (R Z2926 u116 116) u128 128),Z5019⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z7421 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u7 Z1992 7),Z3375,Z5394⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6741 u74 74),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1245 57),(R (R Z7749 u28 28) u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2449 u107 107),Z3754⟩,⟨⟨Z628,(R Z6890 u74 74),Z628,Z628⟩,(R u65 Z1700 65),Z2671,(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z811,(R (R Z7108 u28 28) u74 74),Z811,Z811⟩,Z1832,(R u121 Z2963 121),Z5206⟩,⟨⟨Z1076,(R Z7474 u104 104),Z1076,Z1076⟩,Z2053,Z3424,Z5610⟩⟩⟩,⟨⟨⟨⟨Z35,Z5741,Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z7568 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u110 110),Z3500⟩,⟨⟨(R u7 Z338 7),(R Z6801 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7815 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z6938,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,Z1744,(R u126 Z2816 126),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z7253 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1902,(R Z3120 u128 128),Z5341⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5794 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z7618 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2292 u76 76) u107 107),Z3632⟩,⟨⟨(R u1 Z392 1),(R Z6837 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1564 27),Z2605,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z6999 u28 28) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1763,(R u127 Z2869 127),Z4989⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7375 u116 116),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1960,Z3322,Z5374⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6713 u74 74),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1219 84),(R Z7710 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2401,Z3691⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z6869 u104 104),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,Z1649,Z2657,(R (R (R (R Z4840 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z788,(R Z7067 u74 74),Z788,Z788⟩,Z1820,(R u57 Z2940 57),Z5039⟩,⟨⟨(R u53 Z1030 53),(R Z7439 u104 104),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u71 Z2016 71),Z3382,Z5403⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6759 u104 104),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z7758 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2463,Z3799⟩,⟨⟨Z635,(R Z6894 u74 74),Z635,Z635⟩,Z1706,Z2678,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z7130 u28 28) u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1836,(R u126 (R u121 Z2997 121) 126),Z5250⟩,⟨⟨Z1088,(R Z7491 u28 28),Z1088,Z1088⟩,Z2083,Z3430,(R (R Z5623 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5708 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R Z7507 u104 104),Z1108,Z1108⟩,(R u121 Z2117 121),Z3449⟩,⟨⟨(R u71 Z320 71),(R Z6777 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7774 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3825⟩,⟨⟨(R Z649 u69 69),(R (R Z6899 u74 74) u116 116),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1724,(R Z2691 u20 20),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z7147 u74 74) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1853,(R u57 (R u27 Z3033 27) 57),Z5270⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5758 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z7590 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2253,Z3519⟩,⟨⟨(R u7 Z343 7),(R Z6813 u104 104),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z7822,Z1487,Z1487⟩,(R u121 Z2547 121),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6957 u116 116),Z705,Z705⟩,Z1752,(R u53 Z2828 53),Z4926⟩,⟨⟨(R u84 Z902 84),Z7272,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1922 u69 69) u117 117),(R u127 Z3255 127),Z5346⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5808 u43 43) u107 107),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1186,(R Z7641 u116 116),Z1186,Z1186⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3642⟩,⟨⟨(R u65 Z430 65),Z6849,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u127 Z1594 127),(R Z2612 u116 116),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z7014 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1791 u3 3) u43 43),Z2888,Z5006⟩,⟨⟨(R u84 Z1004 84),(R Z7409 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z1976 u104 104) u110 110),Z3352,(R (R Z5382 u43 43) u107 107)⟩⟩,⟨⟨⟨Z289,Z6720,Z289,Z289⟩,⟨(R u84 Z1226 84),(R Z7734 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2429,Z3726⟩,⟨⟨Z609,(R Z6881 u116 116),Z609,Z609⟩,(R u1 Z1666 1),(R Z2662 u116 116),(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z804,(R (R Z7077 u74 74) u104 104),Z804,Z804⟩,Z1825,(R u121 Z2952 121),Z5054⟩,⟨⟨Z1051,Z7462,Z1051,Z1051⟩,(R u71 Z2023 71),Z3390,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5722 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z7539,Z1121,Z1121⟩,(R Z2131 u107 107),Z3472⟩,⟨⟨(R u71 Z331 71),Z6786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z7789 u104 104) u116 116),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R (R Z2505 u104 104) u128 128),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z653,Z6924,Z653,Z653⟩,Z1734,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z7158 u74 74) u104 104),Z859,Z859⟩,(R (R Z1869 u104 104) u116 116),Z3071,(R (R Z5278 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z7594 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2267 u12 12) u43 43),Z3546⟩,⟨⟨(R u71 Z363 71),Z6823,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7832 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2576,(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z6980 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1756,(R Z2850 u63 63),Z4932⟩,⟨⟨(R u84 Z906 84),Z7293,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1928,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5364 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5823,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1205 u20 20),(R Z7671 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2334,Z3649⟩,⟨⟨Z450,(R Z6858 u104 104),Z450,Z450⟩,Z1614,Z2623,(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z7043 u28 28) u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1813 u67 67) u107 107),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u84 Z1013 84),Z7416,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1986 7),Z3359,(R (R Z5388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6736 u74 74),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1235,(R (R Z7743 u28 28) u104 104),Z1235,Z1235⟩,(R u127 Z2437 127),Z3750⟩,⟨⟨(R Z621 u5 5),(R Z6887 u74 74),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1694 65),Z2667,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z808,(R Z7084 u74 74),Z808,Z808⟩,Z1829,(R u121 Z2957 121),Z5201⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7469 u104 104),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2044,Z3417,Z5578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5736,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),(R Z7550 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3489⟩,⟨⟨(R u7 Z335 7),Z6793,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7808 u104 104),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6932,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1740,(R u126 Z2812 126),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z881,(R Z7217 u28 28),Z881,Z881⟩,(R Z1893 u5 5),Z3107,Z5290⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5777,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z7610 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2282,Z3551⟩,⟨⟨(R Z386 u104 104),Z6832,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1555,(R (R Z7844 u104 104) u116 116),Z1555,Z1555⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z6993 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1760,(R u127 Z2859 127),Z4950⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7302 u104 104),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3318,Z5368⟩⟩,⟨⟨⟨Z267,(R Z6030 u74 74),Z267,Z267⟩,⟨Z1212,(R Z7696 u28 28),Z1212,Z1212⟩,(R (R Z2344 u110 110) u125 125),Z3665⟩,⟨⟨(R Z461 u12 12),(R Z6864 u104 104),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1637,Z2652,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7061 u74 74),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1817 u67 67) u107 107),(R (R Z2928 u104 104) u128 128),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7427,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u7 Z1993 7),Z3376,Z5397⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6742 u74 74),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z7752 u28 28) u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2454,Z3756⟩,⟨⟨Z629,(R (R Z6891 u28 28) u74 74),Z629,Z629⟩,(R u65 Z1701 65),Z2672,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z7118 u28 28) u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1833,(R (R u121 Z2964 121) u125 125),(R (R Z5238 u43 43) u107 107)⟩,⟨⟨Z1077,(R Z7477 u116 116),Z1077,Z1077⟩,Z2054,Z3425,Z5611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5744,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z7578 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2185 u74 74) u110 110),Z3501⟩,⟨⟨(R u7 Z339 7),(R Z6804 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7817 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 (R u53 Z2525 53) 57),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z6939,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1746,(R u126 Z2818 126),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z7254 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1908,(R Z3121 u116 116),Z5342⟩⟩,⟨⟨⟨Z141,(R (R Z5796 u43 43) u107 107),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z7621 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2293 u76 76) u107 107),Z3633⟩,⟨⟨(R u1 Z398 1),(R Z6841 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1577 u63 63),(R Z2607 u116 116),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z7000 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1764,(R Z2874 u117 117),Z4995⟩,⟨⟨(R u84 Z997 84),(R Z7378 u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1969,Z3323,Z5375⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6715,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u84 Z1220 84),(R Z7713 u104 104),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2405,Z3692⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6872 u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R (R Z1656 u94 94) u128 128),Z2658,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z794,(R Z7068 u74 74),Z794,Z794⟩,Z1821,(R u57 Z2945 57),Z5042⟩,⟨⟨(R u53 Z1032 53),(R Z7442 u116 116),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2018 71),Z3384,Z5405⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6762 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2472,Z3800⟩,⟨⟨Z641,(R Z6895 u74 74),Z641,Z641⟩,Z1712,Z2680,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z7131 u28 28) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1837,(R u126 (R u121 Z2998 121) 126),Z5258⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7494,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u57 Z2089 57),Z3441,(R (R Z5654 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R Z7510 u116 116),Z1112,Z1112⟩,(R u121 Z2119 121),Z3469⟩,⟨⟨(R u71 Z321 71),Z6779,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7776,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2487,Z3854⟩,⟨⟨(R Z650 u69 69),(R Z6900 u74 74),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1726,(R Z2692 u20 20),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z7150 u74 74) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1859,(R u127 (R u121 Z3045 121) 127),Z5271⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5759 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z7591 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3521⟩,⟨⟨(R u7 Z344 7),(R Z6816 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,(R Z7823 u104 104),Z1490,Z1490⟩,(R u121 Z2548 121),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6961 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1753,(R u53 Z2829 53),Z4927⟩,⟨⟨(R u84 Z903 84),(R Z7273 u104 104),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1923 u69 69) u117 117),(R u127 Z3256 127),Z5347⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5809 u43 43) u107 107),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1191,(R (R Z7650 u28 28) u116 116),Z1191,Z1191⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3644⟩,⟨⟨(R u65 Z431 65),(R Z6851 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u127 Z1595 127),Z2613,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z7017 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1792,Z2897,Z5007⟩,⟨⟨(R u84 Z1007 84),Z7411,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1977,Z3353,(R (R Z5383 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,(R Z6732 u74 74),Z291,Z291⟩,⟨(R u84 Z1227 84),(R Z7737 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u127 Z2430 127),Z3727⟩,⟨⟨Z615,(R Z6884 u74 74),Z615,Z615⟩,(R u1 Z1672 1),(R Z2663 u116 116),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z7080 u74 74) u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1826,(R u121 Z2953 121),Z5197⟩,⟨⟨Z1054,(R Z7463 u104 104),Z1054,Z1054⟩,Z2038,Z3412,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5723 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),(R Z7541 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2136,Z3473⟩,⟨⟨(R u71 Z332 71),Z6787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1358 27),(R Z7798 u104 104),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z654,Z6925,Z654,Z654⟩,Z1735,(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨Z864,(R (R Z7161 u74 74) u116 116),Z864,Z864⟩,(R (R Z1870 u104 104) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5279 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5772,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R (R Z7595 u28 28) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2268 u12 12),Z3547⟩,⟨⟨(R u71 Z365 71),(R Z6824 u104 104),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7834 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z6982 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1757,(R u127 Z2856 127),Z4935⟩,⟨⟨Z915,Z7294,Z915,Z915⟩,Z1931,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5365⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5825,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1206,(R (R Z7680 u104 104) u116 116),Z1206,Z1206⟩,Z2336,Z3651⟩,⟨⟨Z457,Z6859,Z457,Z457⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2630,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z758,(R Z7054 u74 74),Z758,Z758⟩,(R Z1814 u67 67),Z2908,Z5015⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z7417,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u7 Z1987 7),Z3372,Z5390⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6738 u28 28) u74 74),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7746 u28 28) u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u127 Z2441 127),Z3752⟩,⟨⟨(R Z623 u5 5),(R Z6888 u74 74),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u65 Z1695 65),Z2668,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z7097 u28 28) u74 74),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1830,(R u121 Z2961 121),Z5202⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7472 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2047,Z3420,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),(R Z7552 u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3491⟩,⟨⟨(R u7 Z336 7),Z6794,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R (R Z7810 u104 104) u116 116),Z1447,Z1447⟩,(R u57 Z2515 57),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6933,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1741,(R u126 Z2813 126),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z882,(R Z7248 u28 28),Z882,Z882⟩,Z1898,(R (R Z3118 u116 116) u128 128),Z5296⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5789 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),Z7612,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2285,Z3611⟩,⟨⟨Z387,Z6833,Z387,Z387⟩,⟨Z1556,(R (R Z7846 u104 104) u116 116),Z1556,Z1556⟩,Z2592,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6995 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1761,(R u127 Z2860 127),Z4977⟩,⟨⟨(R u84 Z947 84),(R Z7305 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1956,Z3319,Z5371⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6130 u28 28) u74 74),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1215 84),Z7705,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2345 u110 110) u125 125),Z3689⟩,⟨⟨(R Z462 u12 12),Z6865,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1638,Z2655,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z782,(R (R Z7063 u74 74) u104 104),Z782,Z782⟩,Z1818,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z7429 u104 104),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u7 Z1995 7),Z3378,Z5400⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6743 u74 74) u104 104),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),(R Z7753 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2459,Z3757⟩,⟨⟨Z631,(R Z6892 u74 74),Z631,Z631⟩,(R u65 Z1703 65),Z2674,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z7123 u74 74) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1834,(R u126 (R u121 Z2992 121) 126),Z5245⟩,⟨⟨Z1079,(R (R Z7481 u104 104) u116 116),Z1079,Z1079⟩,Z2055,Z3427,(R (R Z5617 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5745,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z7586 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2187 u74 74) u110 110),Z3505⟩,⟨⟨(R u7 Z340 7),(R Z6808 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7818 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2535 121),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6941 u104 104),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1749,(R Z2821 u117 117),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),Z7265,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1919 u69 69),(R u126 Z3204 126),(R (R Z5343 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5799 u43 43) u107 107),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1174 71),Z7622,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3635⟩,⟨⟨(R u65 Z424 65),(R (R Z6843 u28 28) u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u127 Z1583 127),(R Z2608 u116 116),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z7009,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1787 u3 3) u43 43),Z2878,Z4997⟩,⟨⟨(R u84 Z998 84),Z7398,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1971 u104 104) u110 110),Z3326,Z5376⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6716,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u84 Z1221 84),(R Z7716 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2423 u43 43),Z3694⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z6874 u104 104),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R Z1657 u128 128),Z2659,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z798,(R Z7069 u74 74),Z798,Z798⟩,Z1822,(R u57 Z2947 57),Z5044⟩,⟨⟨Z1034,(R Z7446 u28 28),Z1034,Z1034⟩,(R u71 Z2019 71),Z3385,Z5406⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6764,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R Z7768 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3818⟩,⟨⟨Z644,(R (R Z6896 u74 74) u104 104),Z644,Z644⟩,Z1717,Z2683,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z7132 u28 28) u74 74) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1838,Z3018,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7496 u104 104),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u57 Z2100 57),Z3443,Z5664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22430 ok22430)
