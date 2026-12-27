import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292945492) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 125356540198966) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4362584096) (lf 1103478674856214536) (lf 4362584096) (lf 4362584096)) (node (lf 131407143526567) (lf 972878683709308936) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 12885606464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1103490770423824406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 64877763379250) (lf 8191237151226128269324) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161240211) (lf 8486457131592242069548) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 9150539935839179931724) (lf 11879702701) (lf 11879702701)) (node (lf 16107962512) (lf 134701315325990) (lf 16107962512) (lf 16107962512)) (node (lf 3195139) (lf 7305649331493499338784) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 98962087002164) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 15033172054) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 5534653800828964536328) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342661) (lf 107764488405060) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 1026943869403299936) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1035930175722291258) (lf 2617548835) (lf 2617548835)) (node (lf 1153027619828400288) (lf 137997836943368) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 62129454243913) (lf 7453376393276635529224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918828892453707908) (lf 8412724189696705167388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882259080) (lf 1117004865827602504) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745161) (lf 1130511268944838682) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 891813891221798932) (lf 2040053) (lf 2040053))) (node (node (lf 12147990677) (lf 123156845821996) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 138001461477438) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293453) (lf 972865487422292000) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 9150611980239078457396) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 1080990361923141722) (lf 16711622839) (lf 16711622839)) (node (lf 6510280736) (lf 828743704423596040) (lf 6510280736) (lf 6510280736)) (node (lf 3342687) (lf 8781541996272953114686) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 9150359765465805717532) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 1026922976333479994) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336097181763) (lf 1130507969470382092) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 9150395803058917769260) (lf 1433759) (lf 1433759)) (node (lf 11879686285) (lf 131948912230472) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 1103490771094913056) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 720658410730946582) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 8486322028001467220020) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 1080980466318393428) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130522266477199422) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 954863182198407222) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 1035953265735155812) (lf 12819325107) (lf 12819325107)) (node (lf 7181475939) (lf 7305604282303086018568) (lf 7181475939) (lf 7181475939)) (node (lf 1026906486007955484) (lf 1071965570348154950) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 581639) (lf 8412553052910864777244) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 105558888218688) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 134702523645972) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584202856) (lf 828750301761896460) (lf 7584202856) (lf 7584202856))) (node (node (lf 1319057) (lf 9150449846254446313516) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 1080989262411497544) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 1103503965503078436) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 891795196571336726) (lf 2105589) (lf 2105589))) (node (node (lf 14563942549) (lf 1080962874132201524) (lf 14563942549) (lf 14563942549)) (node (lf 65425170161703) (lf 1080980466318524500) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1130525565549002822) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 16107044970) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497435301) (lf 738665112659066888) (lf 130307497435301) (lf 130307497435301)) (lf 105562176667712)))) (node (node (node (node (lf 155655) (lf 9060434006) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 12214681654) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389089) (lf 1103486371437723656) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 7231979435594699227144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 8855392004271011168284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 123158187999296) (lf 12416589991) (lf 12416589991)) (node (lf 126457193447558) (lf 1130525562327777302) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 891789699013197836) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1008900880974135340) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 1080976068271849548) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933443) (lf 1130507971886301232) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 747685506053357600) (lf 3293443) (lf 3293443))) (node (node (lf 87421711769747) (lf 1116991671688151092) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925142) (lf 15301640278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393488019486) (lf 6493884492663606050824) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260743) (lf 108864000032838) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 1035953267681312868) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 918836584336949306) (lf 1351843) (lf 1351843)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 8781541966586139164680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 123155772080156) (lf 253963) (lf 253963)) (node (lf 102266259734690) (lf 1008922871206674504) (lf 102266259734690) (lf 102266259734690)) (node (lf 50033081294923) (lf 1130522264061280282) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 7969876226739257507860) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 8855473077860397006892) (lf 14295670933) (lf 14295670933)) (node (lf 3557187603) (lf 131955086458956) (lf 3557187603) (lf 3557187603)) (node (lf 119311307415701) (lf 138002266783818) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303))) (node (node (lf 17594132365324) (lf 1116991671688314932) (lf 17594132365324) (lf 17594132365324)) (node (lf 1515701) (lf 16643981402) (lf 1515701) (lf 1515701)) (node (lf 17248821471) (lf 7969660047360073564168) (lf 17248821471) (lf 17248821471)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 8412526031313100505116) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 8412724206189379584058) (lf 12148056227) (lf 12148056227)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 7822239236948668891180) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 126450683035720) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336164282380) (lf 1130525562998865952) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 747680008495218710) (lf 8121139288) (lf 8121139288))) (node (node (lf 10805764245) (lf 100067638165556) (lf 10805764245) (lf 10805764245)) (node (lf 29140413874196) (lf 8486511196778003169364) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287348809) (lf 1130534361105285182) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 8191237165519779430438) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 1026920777310076982) (lf 6375612447) (lf 6375612447)) (node (lf 1126004372998078618) (lf 1080989262411546724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 6493974564656153624584) (lf 15504023779) (lf 15504023779)) (node (lf 98965106786356) (lf 1071975465952804952) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1630343) (lf 7822284264148849655836) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 1080969471201968192) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 1103500665894404116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194349) (lf 720652913172807692) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 1035922479140896812) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1080990361923141704) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 828750302701420570) (lf 2007261) (lf 2007261))) (node (node (lf 12416458889) (lf 918833285802065972) (lf 12416458889) (lf 12416458889)) (node (lf 531458844581576742) (lf 131955623329876) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033349713947) (lf 1130534361642156102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 7969885249331675054128) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1130480481410842632) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 7453232278088559411208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116553870278663)))) (node (node (node (node (lf 286739) (lf 131950455947350) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 864793390150582330) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744801) (lf 1130512367248523272) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071983720075411622) (lf 855758702970912776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 1026906483659030556) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 126456722931776) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 1103469879971020826) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 675621314945531924) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645553156100) (lf 1116987273641639980) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106114751766673) (lf 1117004865827717196) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1130514568956166192) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 972878685319921696) (lf 3227913) (lf 3227913))) (node (node (lf 837756402579759250) (lf 98963160776756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719541) (lf 868438) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034212510) (lf 7453115184498247565320) (lf 15034212510) (lf 15034212510)) (node (lf 3195211) (lf 1071975470918910040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 1117019160485757030) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 8265096210403906191418) (lf 1466531) (lf 1466531)) (node (lf 15235326147) (lf 1103469879031496716) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 972852293282758664) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 8855473069064303984668) (lf 647199) (lf 647199)) (node (lf 12483674274) (lf 1080980466318344264) (lf 12483674274) (lf 12483674274)) (node (lf 58829979639883) (lf 1103472079396962336) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 891794097059708948) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 9150666019036560490540) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 1026937269984608340) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 16443179112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178773) (lf 7969786164642314584102) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 136351522422836) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 15101304993) (lf 6124994647185017716744) (lf 15101304993) (lf 15101304993)) (node (lf 3219847) (lf 972885278631592004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 125356808634426) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 1130534357749841932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833871) (lf 666609717644263436) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 8486322023603420708908) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1026943867054456904) (lf 4228259887) (lf 4228259887)) (node (lf 15906480331) (lf 1130494776941264932) (lf 15906480331) (lf 15906480331)) (node (lf 1153058410315284664) (lf 7969786155846221561878) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805764233) (lf 105565196386356) (lf 10805764233) (lf 10805764233)) (node (lf 1098979476296319124) (lf 8486529211176512684116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 1103503967650562116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 891803992664358950) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 1116992771199664182) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 131956697071716) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 7305631303900850290696) (lf 15504007331) (lf 15504007331)) (lf 864791193073483830))) (node (node (node (lf 9740205138888510980100) (lf 85767678918684) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 112163071557696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 1130491477466808342) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248952497) (lf 747674510937079820) (lf 17248952497) (lf 17248952497))) (node (node (lf 10134659219) (lf 11543314476) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 136347495776328) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079629) (lf 1130511269750145062) (lf 16175079629) (lf 16175079629)) (node (lf 17249018081) (lf 720660609754202138) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302433935496) (lf 954862083089530932) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957927) (lf 7114276950) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 1130534361910591562) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 8781623053369664536624) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732817) (lf 1116992771199778870) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144299327646) (lf 1130485978969063432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616103) (lf 7305703361494888349704) (lf 61029942616103) (lf 61029942616103)) (lf 123154362794056)))) (node (node (node (node (lf 1106053) (lf 125353386082394) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 102260353335354) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 1130522262853320712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 7969876220142187741192) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552966797) (lf 1026906483659063324) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 136352327729216) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259986953) (lf 1130500273828397082) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 11543461932) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 8486529206778466173004) (lf 16174817457) (lf 16174817457)) (node (lf 46734814781461) (lf 1130525564072607792) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 7305793446681575456800) (lf 3178765) (lf 3178765))) (node (node (lf 102265185853586) (lf 1008905279691817012) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526455) (lf 123152416637018) (lf 12953526455) (lf 12953526455)) (node (lf 6510329944) (lf 5534689829625983565832) (lf 6510329944) (lf 6510329944)) (node (lf 3277145) (lf 7305793463174249873470) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 16643981319) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404707) (lf 1008908577555529786) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 7181451338) (lf 5682263784414951669772) (lf 7181451338) (lf 7181451338))) (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (node (lf 3221594124) (lf 123151745466440) (lf 3221594124) (lf 3221594124)) (node (lf 13691871426) (lf 134702523744288) (lf 13691871426) (lf 13691871426)) (node (lf 16712130791) (lf 1071938082557460500) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 7527091336166825705524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1008922871206723668) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1130511271360757822) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326229) (lf 909828290939273254) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084564) (lf 864791188845625398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576115739) (lf 15033253984) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248821409) (lf 7969669054559328321544) (lf 17248821409) (lf 17248821409)) (node (lf 126452897726475) (lf 8191327255104513048646) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1105927) (lf 8486322014807327686684) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 9150666026733141884986) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 1103472078591655956) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 828747003226963980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187981) (lf 100067101294636) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 1117015860944044104) (lf 7449600047) (lf 7449600047)) (node (lf 15906480325) (lf 1103489671851704356) (lf 15906480325) (lf 15906480325)) (node (lf 2056379) (lf 7969876227838769135638) (lf 2056379) (lf 2056379))) (node (node (lf 14563860617) (lf 98962086887476) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987481672) (lf 1130534361507938372) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195173) (lf 999890383721447462) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 8486421108292781178934) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893935505438) (lf 9150666050922397696102) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57181383442468) (lf 8781370829800298774536) (lf 57181383442468) (lf 57181383442468)) (lf 1035927978913873974))) (node (node (node (lf 1187977) (lf 1080949679992668188) (lf 1187977) (lf 1187977)) (node (lf 12282355879) (lf 954868681233039424) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 1130500273559961622) (lf 56630687883331) (lf 56630687883331)) (node (lf 974899) (lf 101164465848332) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 9150503889449974857772) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 16643981384) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16107962572) (lf 1103500667102363686) (lf 16107962572) (lf 16107962572)) (node (lf 17248821441) (lf 891813891624452122) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878685320429704) (lf 954862084163272756) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 101717107859607) (lf 1026943867054456918) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 104465953521726) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808796176) (lf 1008906379203444790) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 1103472077786349576) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (lf 954875280248963148))))) (node (node (node (node (node (lf 155653) (lf 1008922873824018516) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 1035927976967716918) (lf 10805829789) (lf 10805829789)) (node (lf 35738289045536) (lf 1130500272620437512) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 999900281473581064) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 954848888681562140) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 1026926274868363328) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768226848774) (lf 1130512368188047382) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023669) (lf 882782499758440460) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 954857686116761644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 137999850209318) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 738678306798600224) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1008905279020646452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 1035953265466703958) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001999) (lf 5682227753418909384712) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162439) (lf 909835988728627270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 1117015861950873696) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 1080966172667084858) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 1103512759717183496) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 7969885227341442498568) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 8486511165991677591580) (lf 253969) (lf 253969)) (node (lf 12550791341) (lf 13690830920) (lf 12550791341) (lf 12550791341)) (node (lf 468422744657674308) (lf 1103490770692259866) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 2007269) (lf 972878684514615316) (lf 2007269) (lf 2007269))) (node (node (lf 14295474325) (lf 8486529189186280128556) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 1117004865827848268) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 134703329247300) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 125356405981236) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 15435874394) (lf 16711622839) (lf 16711622839)) (node (lf 15101321437) (lf 7231790284410349322248) (lf 15101321437) (lf 15101321437)) (node (lf 3162467) (lf 999903577860980798) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 102261695660090) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128323) (lf 1103489670241091596) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676909) (lf 828743704692031500) (lf 15906676909) (lf 15906676909))) (node (node (lf 95668115996806) (lf 98967589650476) (lf 95668115996806) (lf 95668115996806)) (node (lf 11611185293) (lf 136347495612488) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 1130512368859136032) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440295513) (lf 6494001593950499291158) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159251) (lf 819754095341912116) (lf 12282159251) (lf 12282159251)) (node (lf 29140480991253) (lf 1117009263874228308) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1130525565012131902) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 7305766428382346068006) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 100061330079798) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8855473108646722584676) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323)) (node (lf 1035913685262712860) (lf 8191327257303536304202) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1122439) (lf 9150422815860589019164) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 1008911876090298432) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 138001058529300) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129789796400) (lf 7231844329804901122060) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1450129) (lf 954857684640268332) (lf 1450129) (lf 1450129)) (node (lf 1433767) (lf 1117018059967332424) (lf 1433767) (lf 1433767)) (node (lf 8707854107422429315212) (lf 134701181108260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 972859989864153110) (lf 2105581) (lf 2105581))) (node (node (lf 12416360585) (lf 1116991671688036404) (lf 12416360585) (lf 12416360585)) (node (lf 65425170161687) (lf 1117009263874359380) (lf 65425170161687) (lf 65425170161687)) (node (lf 136354476007636) (lf 134703462809670) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 101166881767472) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 8486457137089800208438) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 16643981418) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099008066820260036) (lf 828753600028393480) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 12886007872)))) (node (node (node (node (lf 155659) (lf 123154362794070) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 131953610063926) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744825) (lf 1130507969201946632) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805189808295) (lf 7305766411889671651336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136398098442) (lf 9150539909450900865052) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637129) (lf 9150611986836148224064) (lf 11879637129) (lf 11879637129)) (node (lf 15436669062) (lf 134700241584150) (lf 15436669062) (lf 15436669062)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 1026915279752052780) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1117004865827684428) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 1103489672657010736) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 7305703374689027883040) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 12080300084) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 1080990361923141718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1835231) (lf 828739306377019400) (lf 1835231) (lf 1835231)) (node (lf 3293511) (lf 1071965575314260038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 1080989263955099748) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8265060181606887161914) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1130485979237498892) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 7969903241739952013320) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385035) (lf 8486529180390187106332) (lf 385035) (lf 385035)) (node (lf 11678351522) (lf 1026937269984591944) (lf 11678351522) (lf 11678351522)) (node (lf 50032947060803) (lf 1130525562596212762) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147495) (lf 882786897804951572) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 126455380754476) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 134704671424600) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260687) (lf 891802893152731172) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 12080463924) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377)) (node (lf 3162487) (lf 891820485338775620) (lf 3162487) (lf 3162487)))) (node (node (node (lf 10000375941) (lf 8486313007608072929308) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 9150593969139103825978) (lf 15369281699) (lf 15369281699)) (node (lf 55531042054213) (lf 1103503963892465676) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7453151215494289850380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 819749695953223724) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 131948912263240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5167939596) (lf 134700912672800) (lf 5167939596) (lf 5167939596)) (node (lf 8121024600) (lf 8781397859094644441110) (lf 8121024600) (lf 8121024600))) (node (node (lf 10134659209) (lf 8412553066105004310580) (lf 10134659209) (lf 10134659209)) (node (lf 3557064724) (lf 1008922871877861460) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769431) (lf 1103490773510832196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 882796793409601574) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1035927976699035702) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1117018059967381604) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 828750301493461000) (lf 15369789635) (lf 15369789635)) (node (lf 1080962875676033076) (lf 1071978764487688286) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 1122313) (lf 9150449837458353291292) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 1116998268757803072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 134700107366420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952559) (lf 828753600296828940) (lf 17248952559) (lf 17248952559))) (node (node (lf 3422724115) (lf 94565114118188) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 1117019159478976584) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 7231844337501482516506) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 9150503893848021368884) (lf 14563942537) (lf 14563942537)) (node (lf 531458844581576726) (lf 136353669906516) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154083914) (lf 1130525565817438282) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260721) (lf 891809490222497840) (lf 3260721) (lf 3260721))) (node (node (lf 8191210140627843104918) (lf 100061598629942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1103463281693196296) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099008066820014244) (lf 7969741112153366380552) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 116557292929096)))) (node (node (node (node (lf 548883) (lf 136348502523990) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 9150449853951027707962) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 1103492968507588616) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108012517094375590) (lf 8781505937789120135176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293049477) (lf 1080949679992782876) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 1116998268758081600) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1130491477735243802) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 11543429164) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 13690945612) (lf 132504104607917) (lf 132504104607917)) (node (lf 116562394103954) (lf 1103500667773452336) (lf 116562394103954) (lf 116562394103954)) (node (lf 3260681) (lf 101165808025632) (lf 3260681) (lf 3260681))) (node (node (lf 86871888846994) (lf 1116991671688183860) (lf 86871888846994) (lf 86871888846994)) (node (lf 12416639157) (lf 16107044950) (lf 12416639157) (lf 12416639157)) (node (lf 1826974) (lf 7969624018563054534664) (lf 1826974) (lf 1826974)) (node (lf 3260747) (lf 122058139566174) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 8486457139288823463994) (lf 1859747) (lf 1859747)) (node (lf 13624729795) (lf 1130491476795719692) (lf 13624729795) (lf 13624729795)) (node (lf 60480320979018) (lf 999873891047030792) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1117009263874179144) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1130493677161185312) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 909808495569223700) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 131952938975276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 116555346788436) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 16845832296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 837769591081353270) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 8855473106447699329120) (lf 16711688377) (lf 16711688377)) (node (lf 17248821465) (lf 828744803935240200) (lf 17248821465) (lf 17248821465)) (node (lf 112159246352395) (lf 999906876395864132) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 13221666949) (lf 819740898920677404) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 8855473085556978401338) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1130485979774369812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058031) (lf 8781316788803793485836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 819749697295401004) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1035951066443415624) (lf 7449485359) (lf 7449485359)) (node (lf 13758980237) (lf 1130500274499485732) (lf 13758980237) (lf 13758980237)) (node (lf 9445854497302812229816) (lf 8781442895090918227990) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458903) (lf 918833285130944564) (lf 12416458903) (lf 12416458903)) (node (lf 9002839869819446395028) (lf 1026937270387376212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 1130525565414785092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 909818391173873702) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 12214403126) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 136354743648356) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 7453205256490795139080) (lf 1876069) (lf 1876069)) (lf 864791188308672523))) (node (node (node (lf 1188989884648439812) (lf 1008892084880998428) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745419427) (lf 8265096213702441074752) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 1130493676490096662) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153054011731837104) (lf 7305703363693911605260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 868424) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101173905) (lf 1103490771497566246) (lf 15101173905) (lf 15101173905)) (node (lf 17249018049) (lf 6494001596149522546714) (lf 17249018049) (lf 17249018049))) (node (node (lf 972865490509791368) (lf 8265096207105371308084) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107957911) (lf 131948912263254) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 134704670769240) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777233) (lf 12214517814) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144299262110) (lf 1130488177992351752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 7453277314084833198088) (lf 57731273252903) (lf 57731273252903)) (lf 125353386082376)))) (node (node (node (node (lf 1204357) (lf 136348502523994) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 102260621770810) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119024) (lf 1103503963624030216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755045) (lf 8191237149027105013768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523460) (lf 85769021243420) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 112155958018120) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745221) (lf 138001058578458) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 8486511174787770613804) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 9150611993433217990732) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 134701986414640) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 9150593965840568942644) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 15033172058) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901280) (lf 5682263782215928414216) (lf 53332622901280) (lf 53332622901280)) (node (lf 3211615) (lf 882809987549134910) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 16644104312) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 1026922976333447226) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 5903624713299868942348) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 3020193804) (lf 125351037157448) (lf 3020193804) (lf 3020193804)) (node (lf 1671371) (lf 138001058627616) (lf 1671371) (lf 1671371)) (node (lf 16712130743) (lf 6493947550754970746902) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238822162438) (lf 7822239241346715402292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 1026937269984641108) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1130512370872401982) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 972878685722574886) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084556) (lf 8412580088802280210486) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4161232946) (lf 9150666047623862812768) (lf 4161232946) (lf 4161232946)) (node (lf 9445746397716005191840) (lf 8191029983444245594120) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 819740903148535836) (lf 972886378143219782) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 73735) (lf 9150404801462079504412) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 131953878499386) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1130494775867523092) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040902830) (lf 7231817308207136849932) (lf 16040902830) (lf 16040902830))) (node (node (lf 11879456905) (lf 8264979109117012951084) (lf 11879456905) (lf 11879456905)) (node (lf 1450159) (lf 15033172040) (lf 1450159) (lf 1450159)) (node (lf 13758931085) (lf 1103490771363348516) (lf 13758931085) (lf 13758931085)) (node (lf 2105595) (lf 882787997316579350) (lf 2105595) (lf 2105595))) (node (node (lf 14564139159) (lf 1008905279020531764) (lf 14564139159) (lf 14564139159)) (node (lf 34638307680295) (lf 1035944469642133588) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1130514570432561222) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 8781650069469870669862) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 8855355989767643299894) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893667069982) (lf 131956831289446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 55531914428452) (lf 7231862342004387381256) (lf 55531914428452) (lf 55531914428452)) (lf 12214255627))) (node (node (node (lf 106507) (lf 1116978477548503068) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 9150539929242110165056) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 138001058545686) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 8191210129628363997196) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 112161729380396) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 954875276960628812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15034056848) (lf 1130522264866586662) (lf 15034056848) (lf 15034056848)) (node (lf 1157561459784024256) (lf 999900282681540634) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 972878685320413320) (lf 8855392017465150701620) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 135802102669479) (lf 123152416637014) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 134706147213416) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 1071961177267748926) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884652048) (lf 9150593966940080570422) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 1130493675550572552) (lf 35738356162593) (lf 35738356162593)) (node (lf 4058752127208773959718) (lf 882806691161735176) (lf 4058752127208773959718) (lf 4058752127208773959718)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 286725) (lf 1026937272333533268) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8855473083357955145782) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362469408) (lf 134702523547656) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941383) (lf 101164197412872) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 8265096193911231774748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 12885639232) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 1130514567211335702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 7453376395475658784780) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 9150539918246993887276) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1008918473160179788) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1103512761730449446) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 1026919677798563892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1080989262411497558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909938767) (lf 5903588682303826657288) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211591) (lf 972886383511928902) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 15033171975) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 1116994970222919738) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 1130534357481406472) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 8191246156226359771144) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385041) (lf 1008892085552283676) (lf 385041) (lf 385041)) (node (lf 12550774947) (lf 116554004594760) (lf 12550774947) (lf 12550774947)) (node (lf 468422744657674248) (lf 1130512368456482842) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 2007253) (lf 101165002719252) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 9150611975841031946284) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 13691076684) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 134703463465030) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 972878685588357156) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414484) (lf 8855473082258443518004) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526453) (lf 868442) (lf 12953526453) (lf 12953526453)) (node (lf 15101321433) (lf 7305577260705321746440) (lf 15101321433) (lf 15101321433)) (node (lf 3309929) (lf 1071961172301643838) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 810733699665920028) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1116994970223067194) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021443) (lf 1103490769752735756) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 819749695013699628) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 704584) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167988804) (lf 1130514567882424352) (lf 5167988804) (lf 5167988804)) (node (lf 66528373178456) (lf 828753600967917590) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12282224791) (lf 8855256909476329340980) (lf 12282224791) (lf 12282224791)) (node (lf 3557179428) (lf 14227816532) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603593) (lf 134702925938750) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 855775195645329446) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 100061598515254) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 9150621013826612281444) (lf 12819325083) (lf 12819325083)) (node (lf 7181459523) (lf 7969687068957837836296) (lf 7181459523) (lf 7181459523)) (node (lf 1116987274648551468) (lf 972888577166475338) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1026926274868215872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 1130507970007253012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202800) (lf 7305631306099873546252) (lf 7584202800) (lf 7584202800))) (node (node (lf 1204243) (lf 94563771940908) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 15301640264) (lf 1564847) (lf 1564847)) (node (lf 5302214727) (lf 1130534359360454692) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 999881587628425238) (lf 2105565) (lf 2105565))) (node (node (lf 14563844233) (lf 12080185396) (lf 14563844233) (lf 14563844233)) (node (lf 65424633159703) (lf 14227947604) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 138001997692998) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 1071957878195994672) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 954863183674900534) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 136355548954736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260004) (lf 7231871349203642138632) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 12885426187)))) (node (node (node (node (lf 286731) (lf 126452897726550) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 136351656640566) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 1103489669972656136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846534) (lf 7969849198544423469064) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 125357211287616) (lf 12416508041) (lf 12416508041)) (node (lf 126457193447558) (lf 137998776467478) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056439) (lf 972854492306014220) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 94565114232876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 13690912844) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1103490772168654896) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 792721502327144480) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 1008905279020679220) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 15435874390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212510) (lf 7231754255613330292744) (lf 15034212510) (lf 15034212510)) (node (lf 3342663) (lf 999917876880851032) (lf 3342663) (lf 3342663)))) (node (node (node (lf 873787397950718084) (lf 1117018060974129252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 8412634134196832010298) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1103466580496564236) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960349040712) (lf 909801898499457032) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 385031) (lf 9150611967044938924060) (lf 385031) (lf 385031)) (node (lf 12483674284) (lf 1035944469373550664) (lf 12483674284) (lf 12483674284)) (node (lf 58829979623499) (lf 137999044902938) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 7969885233938512265236) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1116987273641803820) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 116554273046612) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 138003206307928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 972867686445547556) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 9150666023434607001652) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1026943867457142880) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 666607518621007880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3252619) (lf 8781541999571487998020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 810733701947621404) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 1130525561656688652) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929871) (lf 7969660049559096819724) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 819749696221659180) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 136347495645256) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 137999447556128) (lf 13758980293) (lf 13758980293)) (node (lf 141303956054201) (lf 7305703369191469744150) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416376981) (lf 837768493851426868) (lf 12416376981) (lf 12416376981)) (node (lf 99517816152213) (lf 9150593983432754987092) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1103492972534120516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 7969885243834116915238) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 100062672257078) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 15301689444) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 7010483398720960593928) (lf 15369789603) (lf 15369789603)) (lf 1116991671687872519))) (node (node (node (lf 1188959098322862084) (lf 105563585773596) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 12885491776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839556) (lf 137998642249748) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194289) (lf 7231871351402665394188) (lf 16175194289) (lf 16175194289))) (node (node (lf 5570207763) (lf 1080958476085690412) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 15435874376) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1130507971215212582) (lf 7449731143) (lf 7449731143)) (node (lf 1153058959936815324) (lf 7305631313796454940698) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14564139169) (lf 112162266251316) (lf 14564139169) (lf 14564139169)) (node (lf 531454995955236886) (lf 123151745499222) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 51683154083866) (lf 134703731245130) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309873) (lf 7969903263730184568880) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 1008906378532274230) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 1130484879457419272) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 747672311913824264) (lf 1892455) (lf 1892455)) (lf 9060401224)))) (node (node (node (node (lf 548899) (lf 1106006) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 1130514566271811592) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720617126) (lf 7305793433487435923464) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093893) (lf 1116978477548617756) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 12885770304) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745223) (lf 1130493676758532122) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 828750302298767380) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 1008900880974168108) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 8486511192379956658252) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 1130522265537675312) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 7305766425083811184672) (lf 3293449) (lf 3293449))) (node (node (lf 102265185861787) (lf 12080332852) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416639157) (lf 16643981398) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 1071978769453793374) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (node (lf 7382851682) (lf 1071931485487693832) (lf 7382851682) (lf 7382851682))) (node (node (lf 81605370723245044590002182) (lf 10469851164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 14227767368) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 1130494776672829472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 972858890352525332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1117009263874195540) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 138004682702958) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682637) (lf 8486340043499488362550) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 9150621011627589025888) (lf 2039993) (lf 2039993)) (node (lf 15101272225) (lf 7231799291609604079624) (lf 15101272225) (lf 15101272225)) (node (lf 116557292929035) (lf 7969903275824812474438) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 13221798021) (lf 819740899860201500) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 126456320278586) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904068) (lf 1130488178797658132) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16108085478) (lf 7305586270103599759372) (lf 16108085478) (lf 16108085478))) (node (node (lf 10805715085) (lf 8855256905078282829868) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 123152416637000) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 138001058660388) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 999900282413105174) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942551) (lf 954862082686779444) (lf 14563942551) (lf 14563942551)) (node (lf 1098977826827436180) (lf 8855464092651374805076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 134703328591940) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 972868785957175334) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 918834385313693750) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 1117019159479009382) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 8191075019440519381000) (lf 57731139018789) (lf 57731139018789)) (lf 100064618414134))) (node (node (node (lf 1188989885118226438) (lf 1026906483658915868) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12282290339) (lf 8412670166292385923136) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 1130494776001740822) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 8412634126500250615852) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 1117024657037197384) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174915729) (lf 1130512369261789222) (lf 16174915729) (lf 16174915729)) (node (lf 17248952545) (lf 828753601236353050) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878685320429716) (lf 8412670159695316156468) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091751) (lf 136347495645270) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 134705073422430) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 891817192172601406) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 1035927976699183158) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 1103469878763061256) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365607) (lf 7969786148149640167432) (lf 61029808365607) (lf 61029808365607)) (lf 126452897726536)))) (node (node (node (node (lf 1335429) (lf 1106010) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1008908577555415098) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231119008) (lf 1130525561388253192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273498697) (lf 882780300735184904) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918820095555379332) (lf 1116978477548650524) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 1035940071326974024) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 1130507970409906202) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 747678908983590932) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1008900881645305900) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 125358016593996) (lf 132504104607889) (lf 132504104607889)) (node (lf 48384216547396) (lf 138000521297968) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244301) (lf 7969885240535582031904) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 123157382692916) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 1117018059967332442) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510329888) (lf 5903624711100845686792) (lf 6510329888) (lf 6510329888)) (node (lf 3277151) (lf 7969885257028256448574) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 774704902646890524) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 1116994970223034426) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 134702523580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 810742495758942252) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 126450683002952) (lf 26391299260428) (lf 26391299260428)) (node (lf 13691871426) (lf 1130507970812559392) (lf 13691871426) (lf 13691871426)) (node (lf 16577781943) (lf 828747003898052630) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 819754094268170292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 1035944469373599828) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 999900283486847014) (lf 3211543) (lf 3211543))) (node (node (lf 990878240020267148) (lf 105565330604086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34088820293658) (lf 131956428636256) (lf 34088820293658) (lf 34088820293658)) (node (lf 1859683) (lf 675614717875765256) (lf 1859683) (lf 1859683)) (node (lf 85770967367708) (lf 999907975907491910) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 136351925076026) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1103478675661520916) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 1187977) (lf 8412553061706957799468) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 1035953265466703944) (lf 11879702695) (lf 11879702695)) (node (lf 14832738445) (lf 1130514568150859812) (lf 14832738445) (lf 14832738445)) (node (lf 2056429) (lf 7969885235038023893014) (lf 2056429) (lf 2056429))) (node (node (lf 10805747849) (lf 1026919677798449204) (lf 10805747849) (lf 10805747849)) (node (lf 34638307680279) (lf 8855473099850629562452) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 1103500669249847366) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 882806693846089776) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 9150503894947532996662) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 136354877866086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57181383196708) (lf 7305649318299359805448) (lf 57181383196708) (lf 57181383196708)) (lf 102263641669690))) (node (node (node (lf 221195) (lf 10469572636) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 116561118134336) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 1130507970141470742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 855760901994168332) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 954857684774584364) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 8265096220299510841420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16107798672) (lf 1103503965637296166) (lf 16107798672) (lf 16107798672)) (node (lf 3162371) (lf 7305793443383040573466) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 9150539922645040398388) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 1080987063388209238) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 138004682096744) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 891820490707484740) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738289045536) (lf 1103473177297993736) (lf 35738289045536) (lf 35738289045536)) (node (lf 4353927054535982366758) (lf 891813890416492552) (lf 4353927054535982366758) (lf 4353927054535982366758)) (lf 1080976069815566412))))) (node (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 126456051843126) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 138001058430984) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 1071957875511640072) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 8486457122796149047324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 9150593972437638709312) (lf 11208532105) (lf 11208532105)) (node (lf 13356253318) (lf 1103500666028621846) (lf 13356253318) (lf 13356253318)) (node (lf 2007267) (lf 7969885229540465754124) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 1026932871938097228) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 1130534359494672422) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 7305658338692754096160) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 1080962874132316212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 1117018059967332438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 6124949611188743929864) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 999907981276201030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 12482838586) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 891787499989942280) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647185) (lf 9150593952646429409308) (lf 647185) (lf 647185)) (node (lf 12550791331) (lf 116554273030216) (lf 12550791331) (lf 12550791331)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 7305793440084505690132) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 125355869110316) (lf 14295408773) (lf 14295408773)) (node (lf 3557187619) (lf 9150666036628746534988) (lf 3557187619) (lf 3557187619)) (node (lf 121510599237829) (lf 138001998348358) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211535) (lf 101166076461092) (lf 3211535) (lf 3211535))) (node (node (lf 15944663597068) (lf 126455917625396) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526453) (lf 16107044954) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179297) (lf 7453151213295266594824) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342697) (lf 7453376426261984362564) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 7527082315773431414812) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 12482986042) (lf 11611185315) (lf 11611185315)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 7231790286609372577804) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140957193) (lf 7527091331768779194412) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 123151745499208) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167988748) (lf 1103500666699710496) (lf 5167988748) (lf 5167988748)) (node (lf 8121139304) (lf 7305658333195195957270) (lf 8121139304) (lf 8121139304))) (node (node (lf 819742003734659206) (lf 9150404814656219037748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179412) (lf 8412724220483030745172) (lf 3557179412) (lf 3557179412)) (node (lf 66526426882133) (lf 138001460822078) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1008906378532159542) (lf 4228128799) (lf 4228128799)) (node (lf 12550824091) (lf 126459138850916) (lf 12550824091) (lf 12550824091)) (node (lf 106993846205060452603936802) (lf 6125039683181291503624) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 819754097288069172) (lf 999917871512141912) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 1368199) (lf 864776895194464284) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1035933474257174592) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1103489670777962516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584153648) (lf 8191075021639542636556) (lf 7584153648) (lf 7584153648))) (node (node (lf 1543675923) (lf 1008900880974020652) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 126450951569480) (lf 1958063) (lf 1958063)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 1071939182069088278) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 7822338320538517733428) (lf 14564139157) (lf 14564139157)) (node (lf 279253416822489110) (lf 9150666041026793046100) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 52232909840411) (lf 1103512763877933126) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 882802290967740464) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 9150539923744552026166) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 1103458883646619656) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099004218327990436) (lf 7305658325498614562824) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112159246352456)))) (node (node (node (node (lf 548875) (lf 126450683002891) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 864793387868880954) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744817) (lf 1103490769484300296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 8191210127429340741640) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479126669) (lf 1008892084881113116) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 9150620994035402981440) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964805) (lf 1130534358420930582) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 999876090070286348) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 1080958476085805100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686381) (lf 112157300310092) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 891813892027105312) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 1026919677798596660) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653868811560468630) (lf 136347495776342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212510) (lf 7305541231908302716936) (lf 15034212510) (lf 15034212510)) (node (lf 3162443) (lf 118759604682840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 9150503897146556252218) (lf 1368227) (lf 1368227)) (node (lf 14161584323) (lf 1130488178260787212) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860028488) (lf 8191327221019652587528) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 385055) (lf 125354795368476) (lf 385055) (lf 385055)) (node (lf 12483657890) (lf 116555346772040) (lf 12483657890) (lf 12483657890)) (node (lf 58829174300739) (lf 1130534358689366042) (lf 58829174300739) (lf 58829174300739)) (node (lf 8121147447) (lf 8191246162823429537812) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 11543593004) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 1008922871206690900) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 138003608961118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 131953475846196) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581241) (lf 9150612004428334268512) (lf 1581241) (lf 1581241)) (node (lf 15101305049) (lf 5903633718300100444168) (lf 15101305049) (lf 15101305049)) (node (lf 3187075) (lf 8191327254005001420868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 9150395794262824747036) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 9150611983537613340730) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021381) (lf 134699570495500) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856929839) (lf 8191020978444014092300) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 8264961094718503436332) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 737352) (lf 3288719399) (lf 3288719399)) (node (lf 14832738507) (lf 1130534359092019232) (lf 14832738507) (lf 14832738507)) (node (lf 1153058410315284696) (lf 7453277321781414592534) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563860629) (lf 9150449850652492824628) (lf 14563860629) (lf 14563860629)) (node (lf 1098979476296319140) (lf 123159530176596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332425) (lf 1103500669115629636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 8191246172719034187814) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1080963973643829302) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 9150666049822886068324) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 7231844327605877866504) (lf 15504007363) (lf 15504007363)) (lf 1116991672695062580))) (node (node (node (lf 9740205138888510980100) (lf 954848888547246108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 9150503900445091135552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 16175177905) (lf 7305658327697637818380) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 1116987273641525292) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 131948912394312) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1103489671985922086) (lf 7449862223) (lf 7449862223)) (node (lf 17249018097) (lf 7969714100451206758426) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139145) (lf 954862082821095476) (lf 14564139145) (lf 14564139145)) (node (lf 531458844581478422) (lf 126450683035734) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 50033282596890) (lf 138002266128458) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162431) (lf 972874283515314224) (lf 3162431) (lf 3162431))) (node (node (lf 35736342749213) (lf 1026920777310191670) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299327662) (lf 1103464381204840456) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029942616135) (lf 7231916385199915925512) (lf 61029942616135) (lf 61029942616135)) (lf 123151745351687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 704523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 954865381221662778) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695649) (lf 1103500665089097736) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 10469687324) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 9150666030031676768320) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964745) (lf 1130494776270176282) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 7969714097152671875092) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 1116987273641672748) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 123158993305676) (lf 12953460881) (lf 12953460881)) (node (lf 48933972369429) (lf 1103503966308384816) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326217) (lf 855771897110446112) (lf 3326217) (lf 3326217))) (node (node (lf 102265051635858) (lf 8412724202890844700724) (lf 102265051635858) (lf 102265051635858)) (node (lf 136901614297269) (lf 1026943867054456922) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690018337) (lf 630578721601978376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178841) (lf 130854232637544) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 1117024658043895920) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 116560715481146) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 7382851658) (lf 5534689831825006821388) (lf 7382851658) (lf 7382851658))) (node (node (lf 1187975) (lf 9150666010240467468316) (lf 1187975) (lf 1187975)) (node (lf 3221594148) (lf 6040502344) (lf 3221594148) (lf 3221594148)) (node (lf 13691871426) (lf 1130500274231050272) (lf 13691871426) (lf 13691871426)) (node (lf 13798705064517816729654) (lf 999880488116797460) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 10256632915856606773254) (lf 819754093060210740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 14227783764) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1103489673596534846) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277077) (lf 891813892429758502) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 141302345441441) (lf 7305586267904576503816) (lf 141302345441441) (lf 141302345441441)) (node (lf 9060401163) (lf 909835983359918150) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 7231862348606289805445) (lf 8412535038512355262492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 12483117114) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 1130491477332590612) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108085422) (lf 675616916899020812) (lf 16108085422) (lf 16108085422))) (node (node (lf 11879456909) (lf 9150404810258172526636) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1080987063388209224) (lf 7449468967) (lf 7449468967)) (node (lf 14832738501) (lf 1130507971080994852) (lf 14832738501) (lf 14832738501)) (node (lf 1153058410180837560) (lf 7305793441184017317910) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12416376969) (lf 98961818452020) (lf 12416376969) (lf 12416376969)) (node (lf 1098979476296204436) (lf 9150611997831264501844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691792317210438565960) (lf 1103512763743715396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178789) (lf 8781623047872106397734) (lf 3178789) (lf 3178789))) (node (node (lf 10805829787) (lf 8265060179407863906358) (lf 10805829787) (lf 10805829787)) (node (lf 96111964126363120197550110) (lf 15435907174) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57181383442500) (lf 720650714149552136) (lf 57181383442500) (lf 57181383442500)) (lf 954863185621057590))) (node (node (node (lf 1122437) (lf 1035913683047874588) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 8486457142587358347328) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1103478675795738646) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 891813890684928012) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 918828889097732140) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 16107044936) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079569) (lf 1130514568285077542) (lf 16175079569) (lf 16175079569)) (node (lf 17248952513) (lf 7969786158045244817434) (lf 17248952513) (lf 17248952513))) (node (node (lf 972878684649324680) (lf 8486457135990288580660) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015777091735) (lf 737366) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 138003608305758) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 972881985465417790) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 12214550582) (lf 53330676293649) (lf 53330676293649)) (node (lf 860289795624386718) (lf 1130491476527284232) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 65428391780391) (lf 792708308187611144) (lf 65428391780391) (lf 65428391780391)) (lf 1105992)))) (node (node (node (node (lf 1597573) (lf 737291) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1026922976333332538) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 134699302060040) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642343) (lf 8781532959386884407304) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401540) (lf 10469720092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 112157300195400) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259970569) (lf 1103489671180615706) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 792714905257377812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537312389) (lf 9150593961442522431532) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 8855473095452583051340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216547348) (lf 1130534360165761072) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260685) (lf 891800694129475616) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 15301640282) (lf 1515703) (lf 1515703)) (node (lf 53332622901280) (lf 6124985639985762959368) (lf 53332622901280) (lf 53332622901280)) (node (lf 3318163) (lf 891817186803892286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 8486276978811053899804) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 12482953274) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 6124985642184786214924) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 810742496966901804) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 7114244168) (lf 11879686309) (lf 11879686309)) (node (lf 1663170) (lf 1103489671583268896) (lf 1663170) (lf 1663170)) (node (lf 136356019617974) (lf 7305631311597431685142) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84023517546408279781031942) (lf 8264961099116549947444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 116555346821204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 4353854988144777773126) (lf 1103500668712976446) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227927) (lf 101166210678822) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 918834384642572342) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959832602) (lf 136354475212896) (lf 3959832602) (lf 3959832602)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (node (lf 85770967400476) (lf 8781650087062056714310) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 319495) (lf 8264979100320919928860) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 954868679756546112) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1130500273425743892) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913457) (lf 6493974566855176880140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 9150422824656682041388) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 125351439925320) (lf 12819243183) (lf 12819243183)) (node (lf 15906480269) (lf 1103500666968145956) (lf 15906480269) (lf 15906480269)) (node (lf 2056413) (lf 8191246163922941165590) (lf 2056413) (lf 2056413))) (node (node (lf 12416458901) (lf 1035926877187407924) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 1103503967784779846) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 891813893100847152) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 112162400469046) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 1117024657037197418) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909316706469) (lf 7453223270889304653832) (lf 125909316706469) (lf 125909316706469)) (lf 1116994971229945914))) (node (node (node (lf 614411) (lf 7822338307344378200092) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 1008911876090413120) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 1103489670912180246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 7305793435686459179020) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 8265096202707324796972) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 8486457149184428113996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429389968) (lf 1130525563401519142) (lf 131956429389968) (lf 131956429389968)) (node (lf 3187075) (lf 7969885237237047148570) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841239) (lf 1117015860944044118) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260741) (lf 972885284000301124) (lf 3260741) (lf 3260741))) (node (node (lf 10625756967207516225552) (lf 8486529194683838267446) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362584112) (lf 1130494775062216712) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526599) (lf 909828288926007304) (lf 131407143526599) (lf 131407143526599)) (lf 13691314252))))))
set_option maxRecDepth 524288 in
private def p33707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e41c5507d83be41f2899c6d9226544d636c803100663104632913381e606c40cb513199360e641d28942a25f0b7c87047338e661ec4387512d864a0ef2895c5070d0140068008bf2a253184c32d512785de0a7a892c2ef21c1442627584e72211448e069884aa13703cc84d5121817241aa88fd11f224230a40ce8c2ea243068c0cf8c54a23f315c64981a11865442e36c910aa23b0c941a24c47988e446e018806ca23312ec62384c1222f00c404351158f5a1d7a889c0cf01962fa2888c753221f1eb4388510d80be4402884ccf7204633d209fc05d016a431409f510381ca03bc88450f58a7a43d2870d0e120f243fc881510b87e60e641fb5109a136325a883c2b1005612fa623d0230976134c623510581a2033c5fb50ff8db20ebc87f5103a1b60b9484e5101806601b287fc39f07dd427636c86970d1a076c84e838b07ed438683c90e09ab733dc2fc8d5aa1fb1ec438d5071a0e20bea87dccf521f317bc6814d658bf217c46b250f7992e329c2fc9023194943d62c98cfea1e7013404d50e183ca1b6417282ad05620fdc12390e0a187430c3af50f1842a1082877c4490bb943b60e1819f016a021c875c7250f5e1c62874c0d909b6439e027809e9097010c04d483f907e212c11f88aa8e171b6452a46ff89d213b46ad40078eb61d8c37f870b0e1a1e2c00347878e5202d2382c0b50e4a1ca437f87050e1a1e1c003c00700e1439605a847f0e52438e3d68786a1c30ddc14c50df8ec61e7c3c550dd80be018467a50bf84d603bc85f8760a1b71b6c36c86970d1a0e2c21083eea1b310a429e8484a1af087c15850b1a16241e436c82e5055a0b0c1f983f707320a6286ac2e50561434e85c8cb6a1a3164c68c4d1d8be23472867c4e909da343e68890231a1d43368118d60a16342c484350cb994a408c65350c980da000c09b42fd85fa02d23b3c71b0f621d9a860d0c10169431e3d6873ea18b1cfc861c7ad0e51430639590bfa03604da17ec72d05fa1db6385876c800f001c23f50bd8f5e1cea83cc2e920f142de02e8035019a42be036908b816a41b6836870c8e9b1ea43a650798db241e269ac6d91a6a0ba483cc22f056134d685e8ce51a0e088402f908705661b6469a80a3015e070483c8ccf081a347c17283f707e60d641fc90b69a6b34d468f90870582422a69ad0bd19ca341c110908705661b6417282b1004e426c657807d215e42fc0688ccf213a34d2857c6d905ca0ac401190af20d2030c0f48d78a17f0b3c02f86d9016a41cc39483f90e0a0fbc3af835904d542f684582c3210d4246848875aa177072c09b50b9835a428a85bc2f9203e09aa85ac7af0eb542ce3d88748a117314484390b1081a333c064907905be01ec15986d9057e0ac46728027005600ec84d8caf033e021438c86ff0e8e422c1f981e903ca12fc6bc8c8f1ae203bc2b38184a117421c84590b18dba1b6416582e5215542be84386dd0db202e405d83f306220364856c2cb215708a415847838f5e1e0a854c7b10e4d10360ed86d905be10341f950a78e9e07ea852c1f9016a41b43a750a38db20652850c3f705be1082833c6970d1a0194033838b20cd427e37f870d00d9427636c81db08120fca84dc1e120c5426613590978e821ea43b05095826e01b4849c73b21231ebc386508f8ea242363d88732a117101c69a508981c2030a843c6d920f5421626984baa1071c2c3b150818b8218ca83fc763016a1c2c396507d8db241da83dc2e5055941e60e086d9038607146478caf20ef03e40cc507589b6178a839c2f920e302d4837c76520db1ebc392506b8096026a834c4eb09ce35a48118d70a0cf1b6405e80bf07ed419612c9020a0c71b640cc43f18d2a1a3430743ef87e203041f7506185da196a82fc55520bb18ac362505b8d56188c3625059820a05ca827c6a7209d415e17783fea0ab152c364505381c20872828c5050a3d413e1968350a09b1a8437786d08d9f1a8437786cea0971a841d186d4a09308ac016504782421a8419783ad06a1410e1069042a08b07b4821c123037141060fa8400a07f0ea481ec6a5065e04a41a8503b81fe1a7a81cc6a10d9d0c7636c83c906760aaa184c31d0612030a81bc2e5055140d617182aaa0671a8c2f186eb0a5940c62a2902f8a0a1472816c01b0052119a815c3c9205308a4813c2e50555409621984b6a04710cc25f50218d4e0e941a746d78de21b5a80fc75b0f5e1d923b7c7af0edd40763c4901b8f521d0280cc32f069d08ae115822d0d3d405e0348486a02b07742c650138de61b5a808c6b90da9403e014842f086204cc1a6869ea01b02dc05e821ca0171a8436b50098b561402803c6d914ad40162dc85b10dd9400e2d485a30dd9400660a856718393ffe35382590bd53fd62168ff49ffb01a421584889ff707747fcc5ab0b1d3fde03184889feb133425b4ff384c6093c0164ff18af61bb27f7c4ad0ad53fb611782a89fd715cc3764fe98d3a1a440ef81e107113f9e256856e9fcb18247e746898d221a2437883a30ac21b4a7f1c10103253f862a38b7c9fbf1abc3644fdd8a1e14440164fdb8d923f6633c83449faf193432780b49fab0bd43334fd386563f461e683ba9f9f08bc171828094ff15fc286856a94c329842a5854d14c52986530855514fd27b67e789c30aaa27b27e7c54b0a9a271a7e6c2f5056d) (ReplayFast.packedGroup 6 0x33ee0558c9d01de01f40f6813503d603340e080b900b633ec09c873b0f5e1c643a7917d03f6165427d84c109b6445c620517d817206740cf8c651882012c89bc4db013933ee05e858b0b4a350429d91371a7533c605586d906b20fbc1af8c9d01de07b409a81eb019a070405e805b033633c40fd87530f5a1c4439f8cfb0272162c2d28d410a76127469d8d39226f10ac2434cf183da02ac36c835907de04d467881ea99f7033403ac05b00e91d263a487b10ea207ec678c5950b1521961fc86d90fa60d641f780cd03da02ac0e0805b0dbe325c676807d01de0f346758865033606e40c1812302ce1d2c3a48a3719f61eb43d8873f0ea204e42a181fa90cb02ac64b80b90db221940ce819f18b630e40258167013a33ec26d8cf1093a289a3e9c0cd0156070402d87d32192325c8b6873b0f5e1c3489b8cd122ef00d40365137819a02e402d806d005e00c461c82c30135446e018917ca19302ac0e091912236326486491751929432606680ab0382030402d8221212a432416b879f195e1d8c8c4511b8382464489b80cd00b645b439d87af0e1a45dc88d8c3aa32303341679094a2ef016c0e0916d0e821ea43b0873b0f5e1c3406680c1212a01b416b8005006a45dc8c4c26f0bda196a8bec19f010945de8ba8ce48fa71f4c36f81ed015606ec89bc05b038244dc8b6873b0f5e1c3406681c10182016c84a806d059e00d48bd917ca26f033405581c101824254167917b19311f4e36f81ed015606ec0cd80cd026a070402d8c9700fa03bc8b687410e7e1ea43d6872b0e96060c0c287d3210a33da3e9c07d03821a5c346856719fe07a41c78ced200e0f3c25880b48157070406086970d1a1b6483e81e103c6075c05587d32312457c1c7913719da33fc65a914322620ac415980270056065c25f819b19ee01fc8bb83fb13ee339c8c8917b0f5230e438f8084a2ef450c89b81f922ba1d548bb87a918b61c7c89980851871466602d90ae986730cc8998c56a31302ac0f1918922be33fa8c7c6090cb5462605581d703c20704060805b0db2457c89b8ced196a44248a1913105620acc013802b032e12fc0cd8cf700fe46243d8871b010a30e48bd8ce707f60b4483951898e4e1d4405a83d303f1450e0188033187244cc62d513d80b644f289ac3fb05fd1f4e055907d22be31d2055c1d703c6078483e81c10182016c055913518e231f464480cd05aa46143e99189016a1ca43d6875f22891f4e83e81e1226a31f416a81d718e2033405586970d1a099c1c7805b0db6107c63c83fb0fa6463a89ac1d700d6450c89a80cd220a32da89ac0ab038244d48cbc2d5212945160609144a12b016c864879f0ec609ac00880052129450e05581c10182016c36c913505aa465c864879f0ec6450a864c05b0e2a1d0c864519783ae030406680c7232b45ec619519389de41a2861d0c304e144d6055907d03c21a5c3468267071e075c0f1805b226a32f46a180cd00da1c4c3d4919113ed330e6629023198546463aa87410382016c36c8137027a03942bf8197033607ea629d175196502ae05581d703c241f402d86db18e231f406682d518a6107c8c183fb0fca463e83e81d718e2078463e83fb03c632248c281c1231b41cc8c5c2b3226144068aa8c8e98a741f46298c2b0062078c644918503c231f416a81d718e203340e0805b01824624857509fa13e1c92629d07d03c632248c281e118fa0b540eb8c71019a070402d80c1231202d439287af0e1a44cc8808c52a31301ec8c3d17b1855461627384eb190a408c64140ab83ae0784060805b0db20d7c89a8cbd019a01b4386870f0f5e1ec4392873b0e36461405582cf1a1244c48bd82b10566310401380850336065a8c2c1e103ae32f406681e31a86070402d918518ca039c09c853d1a76408c69e807f09ce02d28c2c1e103ae32f406681e31a86070402d86d9226603cc620819700f6066c05a84e709d6446469e51839a120d7c63c51818db20b7c89d517fa18e1d2a854c017016a42a4380517d8db242ac6695175845245d23bec7ad0ef91e363bb878ca2f71b6416082aca1d743ac05a51798e4e02d289bc0cd018e32d489b8c38a2ef03a40738c9720fa31d28bac6d9057e0aba8b9d11103f145c602d80c7010a01bc8b7d10f0e3945b60778136a2d714342bf856ca2d31b640f0916785be0fca8b2d06301e606fa8b1c2cb22c30b6c158515f8db2456a8aec05b019a07140fc8137218e1d4a879c0d7058a43ca8adc22f05c60ac28acc79f0e1141b605a906d00dd455e00d8043037e065a8aac66d0cad454e36c840707dd454639680b4a29f327483e8c7ca29b0c941a35141897e34f2803c3f92282401a508c6d91421452e13c9148942345045085149873e0e1a8a3c05f228b1b648a1d0d704d5450650483cd1529426e84d9006a2631b64898513f8db244bc89dc1e107ed44e61d7841aa2630abc15680270182418a84dd09b226244e489d513d893e00dc038513b94120e7c64d5139a2620f3454a83af193544c61e59131079a2a5436d86d9075e44e2898d07d079644c289cc41d03ae083c0ca513783ae42e2898c6850d2e1a5434686dd14120e241c783a1050a09f45f185e517ae1aac5e6861b0d8d426e34286970d1a0ef41958325141226ac1c983512262426c83e8388a2631a5c34686d9193a44bc89883f303ca)) (q (ReplayFast.packedGroup 6 0x310439d4c4780fa13bc5428cfb1883159c68847e58db60ff40f281d9083e13bc05581c101821b6464b8c9d192632641fd82b10fca087c67d4a4789de19440558a47192e02ac0e080c1017a016c36c82b122f600ac10f8c2f00f616142f685f909123292523c4ef0ca20ff40ec81c100b601f405a87250f5e1c34523871118a5291e27786510382016c03e80b510ca1c943d7870d0e32030436c8a470ace0ab48bd82b322363122523c65107fa07645234c378c1e122a523c0ab01821b7c8bd91750376227c0cf8711186d219606087718db2441a1adc35b0d0119461fe81d90182033406780c7232a32da1fec3db05fa02ac0e080c100b61b646378c75191201f46a09185056200ac1fe8c8f05ae19442c280cf018e461c63c4651817a17b42fc848d19050ff617e80ab18de0f6c64486d9018231d415691851a8201f40e0805b0cb6195c2f683fd0b0a0b3c1878c788b0b41fc13643fd819e19b463c43db85fa079c63a81e918fa077463886970d1a0e3c06083db07f6401c39d8c79220235040558c6f00fa0b5406681c100b60ff43b1879f0e5a1c5405a84b109da311c64243fd85aa09b42f88c8c87b70bf40f38c751a8202ac637807d03d231f416a81dd18e2033434b868d071e0704060805b07b609b42f685850cb631e464785f91906408c64284e9016a1c943d7871907f916166a080ab18de01f463880cd18fa070402d86db05de107c50887db191e194467d43db80b60bf40f381e918fa02ac6378c7503ba31c406683db00fa0b5434b868d071e070406086db0ec61d6c3cf87af0e5a1d942c29183083e0bfc508865d1fae195c647458585fa1d8c3cf872107fb02ac0f38c6f00fa077463880cd01821b64156917b0566446c61543db80fa0b540e080c10db245143b1875b0f3e1ebc3968765016a0ac4156802b056612fc17c8c8518f213a488043d586be465a17ec2fd07fa0f541af82d5038203048a3875f0f5a1dc41ed43d58156161464e83d5197a0bf46a081350182291c43283fd00b6316c6908cf1188235246939183019e1f6a693c0c10cae1b6466ac30f055931060558c9d00fa350409a81c10182016c16b84ef19f6460c66a826d0ec61e7c39680b5018e45ec6204cfb85ae016c06780b50e4a1ca43d787ad0eca1d7c17f826d0c962a52678c0ab193a01f46a081c10182016c36c84132306033c16787db1a9213bc8398cbb85660ab23edc2cf0182196c32b85ed0cba09b480f82fe8b0b030409a83d50156427464987db1976101c87043fd87aa04d405580c10b0a291c1fe8c9d213a324a523c1dd03d232f21fec0c1026a0f542c2886507f20bf436c87db18b60ff416782d7148e460a1fecd4100b633c413687630f3e1e2c67d8d3d09ce0ff267dd023097e34ec211853d09d61212678c0c10bda196c6a48cd58be2351a1fec07d0382016c39680b5019e0ff262dcd410382016c85f80c10db20b3c16b8d09148f352452382ac8fb70bf41ea813501821b6484e83ef06b21f6c16782d7196e333c8438a47861e195a432cd43213a33222c2c2fd07aa04d405586970d1a0f2c1c785850fa60d7c16a87db8382016c8b687410f521d848a247d399560774649458586be27dc16a87d30382030402d87db13e6161443280b50e521eb43af914690cb02ac06080cf018e32648bd8c2e8fa70f2c09a80ab0afa07ac4fb87d30302217410289fd0afe27ca3e9c6d9136d0bf61ea81350156030434b868d0db2325c65a909d03ba0e3c6768cff05fa1cec2b3910719ed1cee36c89f7079a291a17ec3d5196a077467f9109018204d484e8ced0156325c03e81c100b61b6439d8d070cae197415882ad00560acc25f8cf70ace2a141898ce7019e0b4417e473b87aa32d40ee8cff018204d484e8ced05b244240558c9700fa070402d86d905620ab401582b3097e33dc2b38a8519d6104c67380cf20e50f561ea873b10ca1f4c1ac915319d51f4e43287d307aa1cec88180ab192e03048ae819f22f630e2432c3d503da04d487f90da8e771b6c36c90c906b20fbc0f6873b21fe108239dd0c906b207a406680ab038202f402d9153193634bc03e80ef22ea335401a82210e221c343d786fd0e76005c09c84230a7a121c693471180b645da1eac7d3019a02ac0e0805b07aa1c448c88865193a3424077916d22ba1cec0cd819f0f5e33ec620870d00de43cc01a8cd690cb07041ea8711019a465a388c3d501561f4c06680c1192e33b4077886522ba316c61c43d583da04d405581eb0fa603340608711192e33b44328c3907aa316e0cd819d18b64484159805b22f60b0c6738cd105a200d417c806d0e93443c3b443d590ca30e40558c970fa603340e080c10db207e43a4875507aa1ea43b582ad22f60acc17c8ce690cb02ac64b807d0fa603340e080c10db2067c0fc87550f521c7c15682b3006202123a4c0ef00fa1d240c1471183da02ac06086df0db61c440dd8cf122f6107a388c35f0e211f4e36c83f90fa60d641f7886506be33c4388cd4119f602ac64e80ef00fa07b409a81eb019a016c89b806f0e1a1ebc37e8017084612fc2c58d3d0b2a1c4289bc0b9005e00c401b8c41226e34e2388c0ab193a01f406681c100b601bc38687110f5e1eb437e8753002e07ec213917d1a71350606086d921ad33ee0f68135015607ac67d8d39093a350488bc5a50b15) (ReplayFast.packedGroup 6 0x1b20bfc17f06b6430c69d8069186d430e1ad908701161b6c36e90c321ae341a861c17f218601f402d835b0912436c843808b0db61b7486590f9017e17b48808ba50c9619cc5d35101891635a287cc0b50e4a1ebc3b286d9213e16141ac821f0e760abc15982f8a197436c36c90ca9ac30abc159907082ff022c1ad868d0d2a11bc30b8d6106b6430c244868d0d2a11bc30b808b1aa601f486d817f1af2349c6be50cb8562432c15650c3839a070c69c90c2a197087c15990caa1b7421c1ad915f1a3e022c36d86dd21af19cc5d286950d1a2e9c32590cd8c1e2e8a1add08706b5432e03e805b016a1ca43d6875f011641cc13583590e750d6e055835aa1931c3403a50c59a3214f463c50c3839a073c6a150bf81c6030a84fd0c3016942762c98d42a10f022c05580e3103a356283fc0e31ab130de34a868d186d41a60cf86509faf0b848aa4d619a0e43e45d147918f621e426acc2db018501c602d80b50e4a1ebc3868071000a161218ac315018530e61fe8c389aa717e45d14d49816a431409c4d399ff632f22b2c0670ac9296e34a868d14b533ee175918e94b70b84894486787f6219a045c17f01151dc610f85848e0b16942c745f786be42522fac2d105aa339a1adc2e7198505fe0558592811733540458d7902fe408c6b084ed00fa457c67f82d70bf217d41ad8d43039a17da2fac08b0be917de2fb902306c635822fbd0231ac2124c7fa8d5282ff022c0bf85f5819e031c68c83fd1899159616e80c287fb0b6c8bd417f811635ac0bf8d430116438405586d905be3f5c1f9435b80fa02ac02d86d922be0b948438cff05620fdc1f982b305ae087c1ac83f904d61d8c3ad879f0f5e1cb43b280b505f2070c68c840d199105fe8af808b19fe33546bc84e900fa073402d82d9016a15a40bf8d1906b6197c6bb43dd8d6a1a021adc2d9016a1ca43d6875f0db241c415982af043e161413585f70bea0d6a0bfc7270f621c0439287af0e32022c03e805b0db20b6c8bd82ad05623134159821f00621dcc04284ab02fe005a1dcc0c50185022e8af8cd501160d841ee9193039e01f43b882cd05ca0b6c25f870519da342421685f9019e33ec69c43619a6a3522045d15f07ba1dc425f802b059a1b6416d82af0116421461d408b8566335434683dd20461a5430b84bf085a12ec2b29193039e01f402d86d9016a1c943d7870d07fa42140458a5714aa192c52d84f1149a15fc51f408b80fa016c05a87250f5e1c6425d84c103020ee40459119187217e41b043fd80b635a41fe8d588ee31dc41ee4773806202221eed069059a33542b39193039e01f402d82e522be0b6c69e8cf71a22033c05a872b0f521dcc83f83dd07b20d7c1fd87e51a52054c662507f99aa464c03e81cf20d20b3402d856705b63444067915f19ee35c41728d3d0aca0ee41b085f11add0d8605a87290f5a1d7c2c28271044a0d84340506f9ae21a5434686d920dd41a62b39069019e031c688917b189141be30b8d5b14a941a666a85671ae2464c0e7807d00b61b648af82b119ee08a416b8cdd016a00d484f501f819e13941ed4fd7880e34ba61dc0cf018e30ea693c0cf09d617cc1ed4cfb89260d8a661c6d90562008c36e86d9055a0ac406182291985335636c8cd519e3008c05f82b099cb13d40614cd581561b7436c82e7055a0ac41148657018619b4661c0d90595323636c8c7d85ce441a62dcd790a7a323a620c59509f51cbe39780b48fcb32242b38c848fb71eb438147059a76350c81185671a791bfe02d81388ca3159c44f43fd806e124c03740aba2be02aa1edc49906c7016c382435d86c60d7434042fd8dfe35a42728d7084871c9405a40ab81560704060805b07b60ff40f281d90486195c32e865105fa325c65a8ced19fe442403e80cd016a1c943d787650fb644d467347db8182455412142fd8182090c1fe81d907b6016c36c82fd0fca33240668c411a320fec86b87da988303048aa47e58ca20304121865b0bda0ff40ec80ab0382016c36c87e51926033452382b10056087c25f858500fe329a523c4e709d6432a3f2c6510182090c32d85ed0cae0ff40ec81c100b601f43f28d41148e161427384eb1985291e067866d196d1f9603e82fd0ca20304121865b0bda195c0e0805b0d2a1a3436c80cd0c26408c86b865d0b0a09b4273875b0f5e19b43b291351a210bfe05a83fb20de0bfa17ec6510182090c32d85ed07fa07640f283db05fa070402d914f197a35046a1807d019a16143abc4e709d634f48118d3a8ca30304121865707fa079436c865105aa0b3c66a8d088ca30304121865707fa079436c8ced05a23354673424387fa0794121848989120b5c16c8cec8913341c16a8d48848719441ed80ab0382030402d86d90912341c6578d7920d201f405a87250f5e1c343ab82b1055a087c11482b319ca00d42c28071048618746be44898ca20f6c3f2848919fd21968668d6a891302ac655807d0382030405e805b0db20ac4015821f097e35ac27485850bda17e42448d608fcb19441fe81d903ca1b6c523841f0fca21946208cb519da33dc6238ce698a70fec5424c419a823102623c3fb0ace2a12620c4ef0382016c03e80b50e521eb43af86db03ca076420f858504d617e41ac8c531882311c66285670e75314e2f680c1017a1b6469d82b100561232620cc4707f6))) (q (q (ReplayFast.packedGroup 6 0x73403e885d07f6034450884b110da18c44328c7506ba26f2436cd0710cb017c839485d8d2e1a341c7835b0ad21b646739183137a401c7f787db936e0d6c0c0885d0132277a394c35f1379122636d82fd083e01c424488651805194636d82fd083e121c2fa865119ee3444662805f07f603443948737998a073403e86d9232602d45428a150e4a06043d7874f03f1194617e8c2b0b26122636d82fd083e121c244865110da1cdc3ed8cfe90db1b6c36e8ccf1992159c33990d719991cde06986db083e1cdc0e6807d01a2017c2fa84e9016a1c943d787650e9e0fec0ff91350b2a19742804737988e35e2328c07117ee400462944898db6107c36f81bb091221b436f81bb091233242b386510e6e058c88f486d87f61f6c4368c4c891301c45fb8489183930ae36d841f00e2300c3ed90d094b7017c13649eb8dba1b6485682ac8fb71a5c34687da90db067c436448785ce1b64158865b0056008c34a868d090e184a4dac72b0169219634b868d1a321f6e2b3873706b6055c1c747d38ace05a439bc6970d1a1b6c1c3841b06b50bf603886970d1a1b6462880c10172070417e8c9d194e2fcc64b807f00be0b547eb8caf22ea0ff415684e9192a30bc159803b0e6e1d7c06487d3192607640b5838f18de32a41af853913e51cde260830f09f90bf67eb82fd18a202f461b4489a0d22fa217ec2fd00e21c2a17ec68d18a2296c34a86170d2e0bf467b8d711ab6219452d8d711ab61a3434a86170dbe07648378ba3030222cc1fe81ba85fb314452d84890d1a1a5430b82fd21ba01f40e080c10dbe1a5c36c89eb071e1cdc0ee8c3b22ea0ff415682b103760acc10f89b5185633d463a8cb51872334421480ef033e00ec06480170fb60212615c35f190631c461585f9019216124dac9b521f635944dac6d9136a27d40c0885898771a3434a86170dbe1b646838c8f1ad20d7c6be85f3136a27d40c083fd0376216239bc6970d1a27ac1c78c5114b6030436c8737055927ae3468c5114b61a5c36d81d903ce30ec14a8387083a02ac1ad4865871e21923f2c5f117b51cde4f587370fc927ae34686950c2e27ac6838cf519fe340c2b385ef13e927ae62a89f513d6359462d8d6898ab159c6bc8d65140d314636c82db0562008c85f4c3b8d1a1a5430b807117fe309460890011aa51f96185835a8fb71f6c38e475fa1d6022239bc5670fca0d7c67f470b98160a5469040df860e030a055c5671a5d022e3d4873680e301c438580ab0db20ba41fb837507e6019c36d808b2146037c21082130185037e055807105d2037a045c0710e1602ac36c82e907ee0dd40458c9a8e7f45a48c0840707151c2e87c90e100e3022c05586d900e232740cc8029228201c4385915f19d91c2e0458071229e1c2c0e981c51a72350a385d10100e234240458c9d0db202ac0cc80f318ca30ec886870d0f5e1c94167807f00b602d4273909c80e3457c04580ab21a644042fa870b2046129c04580711a1e329467a80cf20fa446a038d1010e1602ac36c807103321cee01484be80e317d464684a70116016c6578c99192e43dc27680cf097e10b4650849300e2001c006826c8e17457c38547298b2635aa385c08b0156434c8808cd50e1612246288c3b20fa446466a848922021c2c628907d0d2e1a341c7808b21361ca485884e709d212c48674729a26201fc36c80ab0332039461d907d00b602d439287290f5e1eb4386873f210e315439d914300d91cee03f805b016a1ca43d6875f0e4a1ebc3b287190566022c84d82fb20e6192c39d858504e212b4002822106be022463982c31855315602d8c791912339a628c08b015632bc64c8ca7194a325c03f84e921a6033c045909b00b61b6405a87250e521ebc3d6870d0ebe3144637835f213e09ac325821f1ac13146067808b18a203c48868c5498a301a4045805b0e2201b464a802f006e08a4016842b19411c2e8af870a901f0fec0fc470ba21202ac2c98cd509124404881907d18761b64055819901ca11bc17e805b101e02d439487ad0e7e43d466a91010912440c83e880f0db202ac0cc80e5187611bc17e90c522620acc385480f8d1a11bc34a861700fe35c46428d6b1ab614f4407470b88de1a3434a861700b6314483985f90e160f3484f50c59a22460c63c90c500fe04fa881c46f05fa022c6578ca7192e440c2fc807f0116326406783db1959446e2fb8c82a23333dc2fb8c84a213022c05590d38b2605fa61dc0ab019a033c8698c3aa1eb31d487a8138a207071c0bf8ffb192544068af90f9a1f202ac880808b01561b64652806905b60ab418680c2a1f33f5c05590f922030b6c06f4c518db202ac0cc80e520fa022c0bf8c8f18b6341c1af813f019a031c62850f98d1a1a542378617011602ac6578c9701c617e416d88330185037e36f86d901bd436e1af90c0a10f016c6478d0719130d7c09b486590ca3212628cccf21723142432c35f140d037e8518199004203cc06180d701be06fa1f8c7830e1905fe0e881d5191241f4655408b811605fc0678cd5210e347c8af8ce707e234745d143f199aa457c1f8417fa10e43840bf435b8e762a120bfc17f210e022c055835b232642c486784ed09d2164c43250cf8db60d846bc8ffb083e314c66750b1a19e347a0bfc0ab02fe421c858417fa2be05fa86bc65f174d432e00190c380b6) (ReplayFast.packedGroup 6 0x1d8e3d4879c8eb71ea43cc47558f521d52380c7b10e011d663d8877a8e0f1ec43ac46b78f561ada2e3c7a30b8d005e38380168e071c0c00b47018e02005a37ec6fd002d01b6066805b00d91d5e077805d21751d1e2bc90428913070c2444741a25e442a36bc6a10dad1cfe35090108e6f1a84809472d81ba1402395c0e12011179635185e486a71a9c1a943558d4e0d52393c0671fc90a06033828087931b641e4452f8d4a14ba0a3c065028d178e35185e28bd71a8c2f545e78d46179a2f4c6a30bd114d635285348a631a94298452d8d4a14b2299c6a50a650d46353835086af1a9c1ab434f8d4e0d3a368c6a10da11b5635086d48da71a84369448b80d2122a055c4a701551b3e35c86ce8e4b1a9c80c471b80ce3f3a385c07118391c260388c188d0b01c460a465180e23042318c071180517d60388bf08b4f01c45f6456980e23082259c2ed018512be32086ec891b172c21e406da2e601b2244c07d01d206740c1438f819e44321b0c2d101a20fec17c435d839a017c1af916c86b701a4246426d8b4e40520bfc79f0ee902ae02286970d1a02ac83e873e815709b45d2826d2136011416f86d902fe02aa136c04502fe454c64d804502fe0b7c36c83ef0d2a1a341ad83190cae09b21adc04505be1b64055c3f703d2454c055417f808a1a3434b817f0716079483382df217d0bf63bb879484db183c69a8569174d05fe87f8044816b1ebc3a3404584da34a4022826d1a4101168af82fd02fa1a5c346907d04da0e2484d86db06ba106c1ad84b1008a1c6c36c81d70332039485190b900fe1a1424486510bea3fec0b5817f0da6084463d81370e821ea439580b506c2032c61f43619a32345429c89ed13e101161368d2122be0bf434b868d20fa09b41c486db06ba106c1fe86d9071e011406090aa808b41f40be909b0e6e011436f86850d2e1a5436e86d92146066401380f3037e0d4404c907504c909b61ae82fd20fa01c41368c151a7a3444642828d052617d402e8cf719ba0d7c110826b0ec61e7c390836103ae42e48518c49033601ec06582b5007602121b0c2fd06ba09b40388c15051a33dc1498cdd044234f42fa907d190a01741af826b0eb61ebc3b28d11198a03441fd918b05f109b6318828d052605a483e84890c6201fc0be838f229e33b465e8d091a8e335c0e282cf01a2088413690630182078c6a187570b0a17b42f8865b06c109b611082cf00fe05f484d802901ca03cc632803f0966161413684af10b912ce2f685f31fee34ea1c7c6db083e41f424486970d1a0e3c318807f02fa426c2fa835b096212cc39381d10fca030405c8725196e32d4659835f1a8245143b1879f0e5a1c2405a80cb1866039c385472583a217d483e848913d644cc3ed80d107f602d4839872505661ebc425874f033607e23f2d07d091217d439386d90332039407987e5196a32cc62b835f044200fc135885d802e45643b147e58db2066407990a3033607442fa907d09121f6c06883fb21491f6e2448ce718be334c8c1822121321f4a393d07d18e231e40e380d107f64632318c07f02fa426c83e80710db6302c6018bf10e360b4402e81d1083e44145fb83fb22620acc31890728e3701fc0eb90a30356066c85c907d00e2300c5f8911317d22fb4168805d03a200e48c580850e361ec439380b509ce3fec60e47d381ce04da1aec07106ba0a241458c068e1700fc00b435d85fa0d7436c81d70332009c38547718052006c235470b8db24582328c65118f50ff60388c0686bb01c438582fd20fa1a5c346838f0dbe1b6c36c835d01b644c41fe82db05620c3c0139063032e078c0df81650b76140239bc73706b5011602286df0db2455a39bc4ad18f6277c328c35f19d5122602e805f18e90d760be909b20fa01c45ff8c1517ee2fc402f82d500fe071c1af8fd7184a13a4898917507fa0acc5fd8be9019200ec3af84ad13ed0bfe0a1810285fb457c17e835d00e22fcc0b48c9a85fb0d7464b805f194e01fc17e8c9d0bea326484d86db0db2107c64981c707f6034424482ff195e13a405a87250f5e1d9483991350566192c3b882ae85ff327464b909b05fe18c62588c5285ff01fc31880d1038e017c17f448985fa0d7464e8c970bea326464980d1194e01fc0e3805f1956291c05a87250f5e1d9489a865d090e32bc32f8cac890f0b9c32b435d86ba121c690807102d2302a243c35d05fa121c1b08d0919da1a5434686db0dba19cc30786511a8d121e6908d09197a034467682cf00be01c460586d9090e0a4c66b8221091219742c980c10cb617b4136875b0f5e1d9465d82fa8e530b9c32d46318cba122632b80c10b25121e0388c0b05ce330c0ab81ea86bb0d747fd848705fa12246b88d1119ee1a5434686db0dba1cda244c35d090e0bf43e984890c6233fc34a868d0db61b74339860f0e5118c634a868d0db61b7431847d380e230943e98d788e6f19cc30786511add18c6339860f0c611ca66bb86518cbe1f92318c567174e2e942b4c64b1745122668c85671a3e339c34a868d1a3a43321aec48705fa17d434b868d0db6107c328835d19ee3444662805f07f6034439b8d6b03ce0e3c3948c8486bb194406086db05fa107c24386970d1a1b64244857d03ce0e3c1ad82ad13d60d7465a8c7106be26f480384ad0fb50d7615986970d1a0e3c1ad85690bea)) (q (ReplayFast.packedGroup 6 0x45d607e8146a2e706ec64e80f3033145c61cd841ca2db0194031821902e545a60c0856ca2c31b64376515f8d561b128acc6f90dd9455e2878468a2ab1aec8a9c3a10da5453e22591478b82175a8a2c6770a3d450e1ca904ea283076c83e45198cf614642ed513b8dd606ec0dc804b013d44de2e485e2a26b16fc2eb4d398bca178c02a8d38a2670ccc08e83548c67192c2e18632a263378c79a84931e6d44a635c9104a24309441ab511f8de6157c369511b8ac235f288cc23f056d444e35985c30d01443635c86d0a2130ebc882c6f30da1440e2b086d2a20308640ba50ff8432108287dc219083943e6226851ca1ef18ec37650f5895a29fa749ce951d26067c72150ed824606f2875c323068d438608281bc895708fc88e44a9895212ac85450df8b82176286ec55119fd43660828346a1af12b431c4cab89ca32aa869c03100de45bc3b950d18aa23f7a867c5070a3d14fe33a867b0a7d08c611882330d3d433607184fea18b017c11086fca17713a421485f9090942e60778d48a16f01fc2738242a1630b540ea8786a15b032c0688d84a15704941ab50a781ae0b0404f50a583c20f140c850a383b6030a574c6290c4a2ba2570c61f0c46186c5704fc98c463f247aa85f91f75427e283856c8ff717042ed47f380aa30ca3f3c7f30fce112c3fd47f3889a111c3f9436f85ea0ffa1b3c3670cf20dba84ec5670969426e3048280a1331d3438f8086a10f072c07781829d970a247654c57818e00c462985ab09f6066c62b4c038082300a83ec2e501851cce24e851b0e6601ba83ac0e701de38e2399c733021d41ce380870e9a9301746a4506f8396060c8bf8138a0d3015401650678b9e410e35e869ea06f13b42f7847e8ecf1d9c17d502b83be03e40a343ed83c20f1417283eca03f0f1481b50198106132a163c2c72027035c04f50118af602640df4c4d989a1082807c5610dad351e10c85711a8d402628285430a3d401e2df8680a00316fc2ec4ff78ac215d42dd4fe5861610827e7c3ab06a135f61d887369af304841a84d7784a20d3a6b8c129074e0d426b7c5710dd935ae2b8852c9ad303cc0c84d65887e14726b0c6990bc5356e17283f49aa710cc1ad4d478b761084626841c9a8714142a2851e9a831bbc3764d3d847e0aea236c67d0bb51196232801f08d934ee06c809e9a7310b42334d35a0721a3c2f24d2f8d3617a2694c6f7063219ca693c5510d91348612c83569a3f1bd43764d1d8d3217942f18055085e119a68cc32d06a5345622e85e89a23151c28f4d0f842a1072684c5cd0059341e37b83190841340e37b86ec99ff147c67bc6770d9133d633a85d699db04b429943158b9a172c016430386060c52673c6ad0d9133762a086c899af150466ac1230a5d334e17a82b899a310fc2644ccf8a8e1b22666c325077d332611482aa998b0e941ab4cc38d521b2265ec5c10c7132ee283856e996f0b941e2913a996b017c3c590e3210632ce3c3800d14b532be03f84e9048532b6027809c98a703846294cab8852126464c4ca9a17a1c62653c1a301090f5e16883fb07ad329601b80cf093e01ba650c2d107f645440bf83d6993b15d40df4c9b806e124c64cc47f07e201ba64bc043013932560ef80f90321324e32284e2991f02ec32b4c8d810a30dc0fd422b84560144090833f19131a7c115802d0b960992642c3fb038e01b2641c39f028d18160e8835f026d17fe2ff86050d3d31ee2bc86ec98f310dc21a869e86bb0d7c1ae909704d531d6270846697ff0b1c5ff4c738afe07ea638c32d069d31be26d846698cb45bc0434c5fa17a429a62dc66d063d315e260808698ab19c433786ec984b031c6124c538b560872628c35907e90f8e1f180c2989b0b7c0f490be989307a42594c47884a11f261fc0f1028d30ee0f28065096530e60fd8087186f43f43a84c3389c211aa617c7350e3930ae88881fa9423443c39a90c7142201ba612c0312185308609c901b002d307619283ba98331c341c74c158856405a608c42b08cd0ef6015846886570cac1de4c0b827242f43984c078486429a601c51b021d2ffe26f809e97f70bb41f94bf7a17a1d5a5f9c0ef03861c7438c871f218e02d43aa8137030607e41ac83b707f20fb25f8c08517db1c745f4d10f2185291e06c809a942b10ac2354a11821e151409c49f1a126430a4f5c57304391386218842f0d3d0b2602682c909c2027a4dbd0c321261d5a436c2ed07e92196191834490971bbc80547e581c213ea1c6c4470a390e161c2869307191f6e86f847e8ebf01ec3af458580be16123e9c05f213d1ec606490ec8f5f014c80747ad80fe407a3d5c2cf1a4d001e03080068f53071485b47a785a244d23d2c4e721b11e8e03d91708f431b64815479f838a1f4a3cec069217d1bfe0e286fe8f3307148c8477380f61dca3cac071200101ce02d807280df016c037418380fa060a135c05f04d5022603d8088830b01f40c2418780fa061a240c061090111fe030847e810b01ec042447d80c211f2242c0610909120e030848284df017c137427180be09c209cc05d027104ee02e813a827b017409e413780ba04da25ac07f0969021e03d80868e071eb438147358f5a1cd235bc7af0d6d171e3d785c684871ebc12146fd8f5e1bf23c7c7af0f1d1dde3bb87a68f031ddc3d0477b8eee1e023bac79f0f49) (q (ReplayFast.packedGroup 6 0x1c34865480d901a02dc27d806700ca016470c8499100a3dbc7aa8ee3099a136c06782cf03a63f146fa8e8c9c33203405b84fb00d2019c03280591ed23b747a68821019e074c16784cd09b63ed47438df5a16e00c4408c70d2185203603484a1092e203440585971d62057c78f480d8a9215341da8822900746d42dcc06900c616e475a84150a562034408815f100601a403280631dd9204605b84fb00d2019c032806300b237d47118db91bd613ac0e98e31092217cc70c84cd09b638ac6c987a501964652406c52b00d2018c4088e2300ca36e429e80671bd6305c3848e31092217cc70c880d23461844376866b0de23ea2408c52b2376468c79591bb236201a403280630ca236dc71386ed0a721bc437a88109e43125424d8e149d6b01a40318f20882b01a403184151d6a3c866d28da9092a36b275ac4151e42126424b8eb49e4301a475684a11d613bb66db8dd10a72165c405480380c614dc24a880b0b2e375a2dccdfd1c02125470244158ff202dc034806500c610548da8dfd1c0230142478c551bf614048d1900502f110562958803082a1b843fc80bf016e315428084fd051e0c7c37885b909820acc7948fa9100a126424b84db1e423cb47768e8c9f5314ac03280631e5636e4718853d10213cae295853710293ca605b84fd00d201940318f291c4636dc71385391023204431588129e531304034882109b63cac2508f291e3a3bb47434f2b80d23c7c7958e891ddb033401a871122de0222410c8211f5212847d54821893a2082401c069100646c48de8d9d900a357424e8d4a900b124c24c84971f61200e3fc857d0dda057c2dd8f5a8b5314f4405452b9b3a200c4028eed1f76124c24b85a90a56168c7d745a99006201477685a91f75474611f834a8b53124c24b91d30b5247428e9d1b11a9d474624b8499092601c437691a31f613eee40188051dda47442d4807100d2168c8ea8d5d1f76127c8e98fa8a3af17c48c551d59dda128424e8803100a47442d185a900e201a47d58d6323a71bb48d1c0b709b2468c27e48078a9a151440351d180d2474a2d4c06923a216a48e9cfb909423ef28e8c499092e16a47e351cf83a217da295c025003214ac8e6c57308cd472e713848f1c39472600c8d3b238f18fc37651c59c4646fe70c84911c6146ee03480632376385424d8e26a377018c8dd51bd80d2018c60b8c0f091e30328ddc48f092a3872776c8051dda02f42c951b1804a006435286a308d53bb603480631c5e389424a8e329b77009400c84d70a56119a402c8031b3a018c6dd85a502ce380a3fcc06700c6009425f80ab81561a123f3c7e70ff211244024dbb900636ec249849f00d216947de4dbb900636742d28dba9c6b009400c846b0c82119a6ddc0691b76059c7c34dbb893216bc2d98dbb0a523eca6ddcfb300e2009400c846b08ce1a8c25748039b3a200c6dd8e351066018c77681671d6f38142488dfa9c6b20cc0348167236136ee4018dbb093246fa6ddce35017a202c2c88dba9043127c7dd48039d6e3674410880300d2059c8d74eb79b3a2084034806302ce37f2410c0bd00d23adc8dd48039c6a20cc41188211006154c2b191bc904338d46ce883310463abc034852908ba20843148eb71f753efe33c83469d6f38d44198eb710453abe05b84fa9b3b36747574eb78a9a202a757c06300d2369475780bd1d6212843828eac9b3b367424c84971d6a3adc2d28fbe9b57067c5f64225844a088c3404d9d80c636ac0328d991b4238d48e28d9d02da36a429d85ab101547160318dab00ca07b40b985a500c63efc6d551a98be620a44184e358b2a20cc8d485989c3f38d42488e1ea38717242f248298c4618a441447b180fa1ec28e0ccaf0e1946fe24b8fbf1f8d46f605e8069237716447dc51b9875204ca30ac6f722c1184630a868f0c2146de01890aea36b01a48d9d1b30942125c7c451b39f0a12647c751b18ac614a48d7d1af093e124c7c451af9efa12647c051ad801e12128d5cc55053d3bb6294856297db00c45f68086985f068c6174e5d9cba3bb40d08e649cbb068c0ce8e5c8ffb1a8c37686410c761ff28d4c5550a92204a8d3c221232546964198562a347009400c863d0c7611a28d0c429096942e60e590b89b7f02f40108ff103251f3e283851c8f8b1f143e7823f1059360e6c18d85034236fa6c1c1a3033a360a8cfc23f0bb930be0438c2f021d4676839806e993300540028c989f970c8c8894f938c76178a7c6c6bb073a441264dc6430dd91fc62128c9a8fdb1fc42a1854f0fd91fc63f88545101536ee034806500c638bc6dd853b1c4920ce1da88331f7e019403480671f1a3e1c76a8f3d0a761b5435c880d0be63e4a7dfc0bd0b213d6e05b85010c7a13ea7a7cfbf1eb23d3c2f78f5a9f7f3f2c7de85f11f7d3f2e2f985f91f9520ce1da91a1017a16442a0919d10661fdc23b919ea34302fc03480670d721b4430a86ef0cad467e2cc880aa33b01a47c3519b864614141ee47d187f60d7c3e84d2f8c86097c697834ea32f01a403390078b92184a358c6b1200d0f5e0e383d6a32b0b3c65a5193859e1612003c00714b54646158918f866a0f228c6c425091e11f28c5c22123130b5c52d5187803e00940158fdd0a61461605d865aa30713548c0c42d096d45fe2b38186a2fb10ec34f517b85ba0b048bbc22f0555) (ReplayFast.packedGroup 6 0x1bb42bd87be8a573eb424f8fc0882f0b240af80cd006614ac20b47318b5e366a295cbe90ea5105e2ca82c9019a07ec05e819b004201a40af82c9082e064c72e4417833a066c05e80b70042006404e857309b6064c03480630ca2328c77e8d9b093a3bfa164c06900c619440af8065181e37f46db80e70a560b2471184171ba2071409c90c70ea61cc42d7880101921fb2400c5af0b2a018c03480651b6e0714607865103f6068c3f6cd9b1b1d1cc6031806900ca36dc0af8dfd0a56105c6e881c501ce04e43a1876d0e7a018c0348dd1016e13ec280865d0e621fb401c80411b1e136c70a47ed898243f403180690b5a363c05b801901360acc033806900c6379c1608df1059e034417d45ad834616b2398c105017e008c80882aa8b5b0324043441780d2018c164816d1c450b260318069017a02dc0128019059214542a7851b0aa6385423385ad106e105c2b9821d0766208a20bce3500c601a460786510dda105c80686f1102516b61648515004a006403480630a363854233857b0b5a1cc408281be8e6308443f645ad804a006463742c980c601a40328541020a02f401087311b1e0b246e08193035a05ca164c06300d201946db81050e62363c2a080e7181e194405b8019039604e439e90b30592027404d8645106e1ef426e8801101214d40c091831c4245fc3768e250b5a405241bc06300ca150482c42c980c601a40328db701ce072c09c873d211a42cc3988d8f0a8204140cd810f030a010401f8e151bba460c71085671c4a05cc05b82c900c601a46078651017a06d437685ad0b191cc6031806900ca36dc07387311b82072c605882c8e6300e4031806900ca36dc07380671bce02f401081930332066c0878731217a18141e28e0a905b00e40d0810e90571cd43a547fd804a00642b891cc8fa3068c61c452b8a561654031806900ca36dc607865102be041401280190fa237440e28da70b5e16cc2ae85610ffa13c423391c91c2a363c02081a3019207ec3a884b921fa388426180868ffb01a40318e270ca202dc27e84c1105a18a431587fd105520b603480631c4e303c32888370c4e12bc4164da78fa2367e031806502e520c601c87e3819230ba3e8c06300d201946db85ab0b6a389429c8e228a573d6c05b850109f6018c034815f1bfa01946db852b1c4605b46e880671bce041471383b50ac615dc1cf83af0fc61f4471485f11062367c4144da58d3214ca3e8c06300d237f40328db70a56388c0b68dd1016e14041cf83af00ce379c05e866d1be221b43e88e0a8fc702fc05e806900ce018c308866d07ea37c470583fb0fc5368e2bb8d9f88ba1e566b085328a5714e42a4854d1066208a1b2c5f3059e034465a8485001e00548c9415f8a560d94034806302be3adc6fe415f8a56057c03480630f2a059c6d24d9b8b661bb437180b709be472427e4807816e13f431d87e68f2b0d94295880702bd15f62be80bd00ca018c01280210bea12fc831853d0f2a2022615c06500c6202e6da84911b79201e40380630922059c6d1480780c6059c6d6479986be1e622d3cc2b218514ae403849f0a56169c40580691d61169e1b285a69b3316d47ad480780d20d942958f7d02be059c75347a58c7644da2d3c069235d14ae1b28069235e057c1b284930932059c755436582be0d9420ac0250032119c05b855d09f50d961b2815f02ce46c40af80630b4e10542b98806882b018c20a852b00ca1e9429e8d9909323a423d2c52b082a0d940af87a509321e9426084eb016e019c03280591d3a3a4426684db0a02074c7598e5100fe366c85d8eb90cda37d474f4d9b818e02fc011878521fa1dcc40dc2b305551e9603184c109d602f4033806500b200846cc8d9f09ae133426d8da7085236b42f987a50f0a1e4425a85671b36064c40cc16d037d202e0b3815e882b057c20a85af00d2018c32891b1100f468c1d64415904e057c2958365016e13ec20a855f08ba15044038819103618a436548078afe205220ac3b50ac50d968d8815f016e019c03183fd06ca468c20a85b9a356140220ac06307fa0eb62d986ec86cb057c01280190a4e135c233415f816e009400c836502be0eb420a84d708ce15c427d441580d2018c20a8dfd093a3df220ac497091e37ea1d6c15f06ca01a40318ea31c023e146dd84931efd057e1b28025004200640af85730aea15c423383ad237210521d6c021003216e409983ad100e20042a988128b7301a403185b91b4a127475345b9892e123c6d1415f86ca02dc032806309f6135c2bb857b02be10542dc81730766403220ac06900c636a475684931d51057e1b286df0dd602dc27d86e50dd236fc26e857b0aee135c260852b00ca018c010801902be04cc1d683a70b721054405853d1b72124c76c480b90161ef43f087b783ea16822dcc7ed100e200220ac06900c6388c78e8e871dfe03346d5436580ca16e41b28499092e3b8c29584150b720d9424c84971c321edc7b74e1980ce3d521b2c5b900d2019c1b28f4d09423d421b2c5b900d201941b2880d9dba12847704365882a16e4034836510073da42508f6a86cb0b3c2dc80cf0a56074c20a8803101a42542fb835906ca38642508539076a1b1c4094e1980e201a46ae8f9d1c321bb4718d1a31041386605f80bd0df20fd23dbc4eb00b2074c29e87b71beb033c16782431a92))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc3dd87d70ce2355437647d78f763d9a3e3c0cd1d06068c5f646ff819a00cc4f880b709f6130402c849901ce02f420b86ff08e211d413485911d1d1f060e280cd0066039c01280190b2a16942ae87d70f8e119c26087d10f82105c74747c7838a039c3e390c70ea607ec0d18e828faf033403887bb13e21f1e20b8fb28f7746c43f64781819a0b2424c849302be00cc038859f01ce019c3c085a50aba1eec3e0841719fa1fb47a447c1819a27c23ddc59f0b4a16540e2815f01ce0b2403387bb1cda3d240d18c5f082d1eee2cf85a502be0b2403380250032119c26080e71ce23d642d68ca9082d1e0606680330a82039c05b806709f613043c087bb099a39c47a987bf8b5a30bc27284290e321e3c3e784b48f77019c7a54781816e13ec03384db1e9516a60e280cd01ce0e3c167870d221e42f485a86ff08ee11d4659447380f60884239871108e241ca239c22100f6031c388870d217a42d4862813908e602bc52d459f82be018c082806502e6167c2d582c90f02125c24c87030f761b2c2d447bb8592126424b8fc68b3f0b2438187bf0b3e16a629e87ba8b3f0b243df85a90f02125c0af810500ca018c0b981ed0b3d16a641185a910651efe1648781092e126436547818f020b2429d88148f770ed4409478182be0414032806302e6018c60b80671bd61c2438182c902be02dc3c084fb1eb614043df86f708123834376835f07360e9c10785770fae1eec08587c68f7f018c16480bd016e057c3c0821d09f61efc6c9819b098207b43e085911c5d1f060af803901ce0b2429e84170fc21cf487e8087019610123dfc063182e1c243f691be8f03039c05e80b700c6008400c85950b5638bc0e984eb0a7a105c3a282110f021ef42c381931b8a06842b38d931c56134c04e470380c61f041648eb700c61f040338c0507fa02dc40084d70f7e16e2134c03900f6039c0e285ad01921c7438c90c70e06090c13481368f7f1efc0af810500ca018c3fe480182be041405b806500c613ec3df87fd8b6a05da3f6d1a3016e136c27d84fd0dea1ff437647c1859202dc03484990f82031c06691af236639e478984db0b6a13ea3e0c15f0066430c164849902be00cc05f80b700d2008c38790fd235e46cc3df85b509f6130426d8e791036022220bc1d3082714f409c42c980d20b2420991af0f820b240af80690826349420b8033017a02dc01091a30b6a13ec28084c109ae136c73b80c721861c3c87e8087033606848068ef90dee45840c847c1859201a48d98413882e0b240af806908262fa44018be9101246c420b815f05921f0403480630ca202dc3f68801200a13ea3e0c80d01ce033c05e80b700d2019c02c8c0b1fea1f042508f511f6e0b3c1c7870d0e1e42f487e86051f3e102462b8bf31f791f0606780bd016e01a403380591e9a1f047da82cf071e1024386870f21fa315c5f98fb898173a242508e8697e7074c85b480d80d201944064be982da105a508c2b5010927ae0e981369013105c164806902da20823e0c0cf00d2019c0328edd1e9a3e7416791ce882720243e0841290133664400c0691c61104e0348105016e009400c841302da208427d846708d216c42978699051e1792209c413100201a40318651016e401462a8500900302f405b857b13d51fb626d88208f8301a48d88d630883127c6a544178592057c03484171e1e1f0478584410fda3c7c0348cc100c6194405b84a11e3a1cc427d47ed80d21fb478f444180d2019475f80e700ce3c1c0198059004a0064732807b018e2024400871d010e13041478f010e2208843878701211a11040878f190a2a119a400c0691cca031c400480980d2399406380651d7e019c783819b1cba202478a883783a20f52404c02121491f060af806900ca105c75f80e700ce3c1c1648021071e1c3485e86051e2a1f040cd8809214a3972404c15f0592105c03487c10336019475f80e700ce3c1c1c7870d217a181438a876d059e033c05b801901360acc20082f88fdb127c26d8f188f8301a40328ebf01ce019c783838f0e1e423487e80cf0066043c28a87c11e32127c78f47c180d2009400c84670982136c0438e648f7f057c082806500c605c2295c1c5019a169a20bc417038a019403481c91dbe0b240af8063020a14ac366c5a502e514ae0328069019a00cc05b84fb09823b8424f8ed72186136c3878e5521fa16b220bc2c902be033401980bd016e01a4010841709f63d6c28084c10d9a14ac3df87c10af6135c0c98e5d0fda127c404871d0b5a3a22404c0cd100300cc5f447ed817e02f403480651cfe3b5c77e85ad01ce2fcc38e8f99218e18123e0c4c1019a00cc03480630ca201643768c550cd61f0424f90c30e1a1c3c87e85ad1ce63a2c73f82cf099a32bc74247c180663a247b585ad22de0e3a3dfc10500d2019435186e9236232046a58c45037e039c0d18c2f08961f02295c0b70a023d6c27d806909b6134c26e852b0d4a1a846a5849d0ac63572295c0cd006601a4031865100b21bb462a866b0a560b5c3df849f1f4e470486147bf85ae033403480591f6e3dac6578c188d9b02dc27d82c900d2057c0338f370d9a39bc26d8f47093e3d42366c06500d2019c76380e719e602dc27d84c11eb6033401980630ca2068c2d68c2f0e3a1c7c28a90c714221d5437f8f4d03f6158c41986cd0afe) (ReplayFast.packedGroup 6 0x1dce02e879e8e17031c3b946518db2065c0148195097e0784022457d817a018c03486510afa164c385410183c60402405c121228520261718fec900f013413248038bf2001a400c67b0add1ff600f84b88ff30b9c06147ed824614ca3f3c2190b751f8e35686c48fc304141a547d7866a0e1a3e8c3b520151f1e35c87c5876a1b423e1c6b922111f0634d86128f7f1a741c547bd865e0f223ddc42509011ed661f817a800f32640034781889a1fea398c5710a5d1c0e31386210c562f12342caed0c962bca2fac5c90c1916a64ae8aab021621d22d3c6190c4e1894575459f95c62b8456e4471806211c2080c101033116360698c9688eb17440164473845e40d2238c0c717e110562ba86f5238d0e3e0f283f48593089c140415f86461a02044c5f92311006603282c9003202240af849709323b8a0afc06500c636e424a8dbc8113019403180190e060b24044815f02da36ba0afc49900ca05b4760408981120064164815f020a07b420a849309320e3c757847308e211d403280630bea02dc03480671eb61404376866b1cae3b247738611034617e43e1447580ca135c76d44738926126403280630bea1eec76d4415811202dc27d815f0032019403184151b02068c0f680890592041405b84711eb6140423984d7101511ce031806500ce36c45f785f500d21bb43358dbd0c2217cc3e144718af606fa20ac0190592018c03285f50f76202a134c1a31421022600c82c902be09a4044438f80ca46c463f4269893216942da806504d20e3c0e48ee4871f01947604269893216d40328ec10932124c03282691db6019403185f50f76395a134c0cd006616540d185a68113019403180190bea0b245f78365234630aa02cc5770a65008e01c87d080330b240af87030b3e022401184710f0205b41c78025003211ac2ae855f00b209a407380bd00c61eec6c88d8500fe13942398d89059e102c29e858d1b2909a603380630f76361a02cc019004a11a4260846b0a2a039c0338063007201643f18dc680b3020400c802508d2130405e80b700c601641348dd30a02139420a85a91b9242b423a81d30b2237522d4c06900ce018c3368dd70c2246a220ac2cf05ae37243368dd8871f16a43c091b1087e05b420a84c109ae11741c780390a82039c03380630d0a371c6f480c90f7d1a16040806300b209a46e48dd3215a0b3c272847503a637542d291a488eb01641348039010201ec07380630042430423a835f21fa3734043819b214a360a134c03900f6039c0e280c904d216b22d4c78102da039c05e806700c61eec6c88d851b0e01fc27284731b120b3c205853d0e0a3652239c41509ae46c41c7cc55071d11c601184730b3d09a638e90fd218e11d409c80b308e209a2239c4cd0829008e01183ad804a12fa1b2c5af0759008e164859f01121a14239870302da057c073806700c60164011836509ca16a46f28dcf1bde382416781c501a2436a2d4c0630922375c24880631bee124403380631bda03440e280e700c6016416790c106be38421b2c0630f69008e164859f01121a14239870302da057c07380bf00ce018c02c802306ca374c6f48e171be60714212804101a20b3c23a90b321fa1c041108ddf0b52407c1548dc3076e067484345a985660b0c6538d90881707140688d4886cb0b2438187810b3e0224342847302da057c05b806308160d9427d8f5b09c61b94374857b0aee36fc6c185a9106614f43de45a98ac6167a1b2c78102da018c2d785a50b6615741b281c503a637521b2c5a90dda139405f802306ca324c155436580ce018c4038de51b9e37bc70d8e1d0a7a0d922d4c0630dce1a8c60684e30fcd102e27280e700ce018c20585a50e62306c5fa8bfd1802074c29e80d1059e3522205c4e5016e018c27d8f5b09ba102c3e081c50f8a16a40688df68f8b019c0318df7059e37b23e0c0631bad16a627280bd00c6352429e858d1c65102e05f80bd00ce018c24885a91bca373c6f786ed0be6071406882cf081631443e947b98d4a1ece35085628f0302fc05e910b00891a16031802500fe1e0425f86848f031e0403f80630f66134c3dace17092238b23d9c0b700c613ec3d9855d0e621ed42238c0c8f0301ec0318d8d0922365a23ac73d08ea45e2338c35907d911d623a813888e702242cf87030592057c03185a9071e19b470f806700d2184433783b500c6039c0338059061e0a3c1d485eb08e637b470e8de10bf2109402082210f7221748c5447380c6124441487c51bb50e3e05b84fd0a0211cc2d785b30c8a0e3a2d4cc1f09223032239c0bf016e0ebc18f438f8ff21bb2044c59f0e0605b41648071092612642d480890f763c6a044c5a9059212642cf870302da019c78485a90592057c019859f0e06039c044849902da016473480c708e60a3c78140898b52167c381816d0592057c3388089018e033c72f4089882a13040b680e7016e1f041c7870d217a105c04487811cce197437fc5a50a0102261c7870f21fa00cc37f80888f831264786478189320e3c16787150eda0bec73486ff8566039c1c7870d217a181438790fd093200cc011808703423bc480f8f168ce316a416484990926167c381816d1e3516a616484990926057c2cf80b70b5216bc27d84c109ae13743e345a985921264249815f00e2167c05b80590f0216a43e08f5b0a02)) (q (ReplayFast.packedGroup 6 0x30e600f84be8cf71a9436c8d030cf630e262bc6250c4e2bc261cc4bf0052064c5a3c0b90a012cee2bb84bf077f10b41df49978aee117c67649758abe14ba44dc55d0b751cee2aa854d16f51ac62a58fde877f157c29642bf894e0afc2bd8099077e30e439d819903760844358889b1132315a44dc4a716751ac64ba86b1094e226404c857b11351ac661c80990d622d1c63e915b2046265a6c1c20f202130e606091068d6331f48118ba5137622645f1850722b615ec659868d0d2a185c3584a5783c20fca358ca57179a2f5c5c883250d6126ee5d284a713752f16082914c968f08445e24a438aa21b2a4bac89912e9265e5dc85510d921aac3088bd6877f0afc52183bf168e02642bd84a71137226c31c867d100205f461c43bf854602642bd83ad094e2e944cb8bb904220efc0dd4d118876178a659c6a10de21bb261fc543170d30e686c81bc973319fc1a24b97861e0b2a1dfc4f3077d080e10180c296e709f43084b4792ea290e4c88459097d26462f1843b097d263e0c68113037925d62538d82877f062c06142bf857e129c1df8975113232f45a38801030229424bac4a71132226a4a6c50516e5226e65e8b9e877f0afc1df889b116a252c52b489b857e226c1df494b8302333244dca4311362cfc085914c9003200431c43bf857e0efc44cc4bf10af10ec5cc484d85b630fa424c2331b2d0efe2538975109a32f41df894b131e0604424484d929a26444268181197519ee2b99158857f215c15f84a70cf62da45b58b650c7219d455a862b0d8d19ee68882bf172e129c61c88990c7216f433d867d1966154c654887c9b5f151c2a98abe9b3715442a38b7a9b2b187c8af4d858aa23f8261cc4a717c618e445d85bd0cf619f40858c389a2325fc2538857057e26c44d589af0c7219d44b2855320b932ce28e8c97887e178a646c1df01f2064a61cc3490a4208d421f85e8985f03842804bab8afe166a5ccc42d0bc52e5e15f84a7172e365462b4b97935622645b24b47997a22ba59dcb4b167e29fc5994a838c4a1b2a53ccfbf0d8d29d653f8b92835307d40d445bf8b7e18642eb49bb9772265e53f8b90890f141c0af42bf90ae29d437886f3097e00a421d8439090e0a9415190231376140405c80dd0326265c19a8281076a0afa53ac4bf085a10ec42b84870d421b6481184a70dda15cc2f189bb1b5e26ac5dc88b516ca366c5c842bf853e0afc14e49bb8d7218324cbc6a10db21a7c1e486bb07e926162a585551549229653f8b369143265453f898a91332e942838d1090af12fc216843b0bc61b645cc889910ae133c25384f103da261425f8029003e04cc216843b004a0a9415186d9204613d48a085630792464434586930dda19ac3068281114232f44528b47175e2b445d585531f91229665e8a79192e1682450c56316ca229456185a090af13c425f86d91732009468182a3094e13d40618a831676265c65e8857168e2e5c4508baf15a2141c08585530a3d215e2538cbd097e00a400f813316b2129c65e82a3097e00940618c9713760f2c1f5904110ad26ee53a81ea932f32cc4cb8c97185e0fac4dd4c2f854a0a8c8c889ba96772cec1f58d8496770a9415191911b092a0e27884a7130929e659d8a7f1b6126164c289aa94eb29d40ad8c2f115d26ee65e89bb1fbe2a2a42bc857115929d661c88ae91330c3c44c499794ea29e244cc17d1a061b6426982cb132e095427884a717322a0c65e8b59113232ec5cb489999321edc44c4a83894e2a0c53accbd14e92a0e65e8cbb15052e662678d40932f05f468186d909e2129c2678d4116ca2a544cb8cbb1731265e64687b71b71261665e898f132e29fc4c24d418d42350244cccbb113136e665d889a9a070a8c37b8313097e00940148db9099e1b64681868b09ea0f8c1e44db9878a064c0eb841e8f6b1ed40bc4db78c962d7a6dac6ad20a936c665e8b309b5f32f45e88633178d36b611485e89b571b146d4c6ad1315369e22590309b37042c8044d99821643726cbc2290bc936566c78d911b27151c6734d91997a2f4a688cd11021622d2688cb911a222f8a6c7ccbd171136362a78543157d215e7ef88569b13042c8754d859b0a2d926c3c10b0a3d36165f18bb921a228223fbc0190fed360e4d58cbd1345360613085e89a431f240164cfd8cf61472660c1d7018532ce65e8639168e228433e8ca982160d1a5d6c6490ce522964528bad15aa2dec085844b0a8a3aa2653c10b06951f2600c87c8994709542f54c998a9e15445714c978a9e154465e8ae2991b153c2a88af0990315040ba47eb80321faa637c627229d06960fa81a498af32f45ac4c538a922cca628c50502bd30fe17386729873042c0fa8e94985f042c0fa8e969587153c2a88543158530ae0858522983315042914c0b83ae08725ffc30d059525d64ba8cbd12f12fce28f8bf18cfe0d1a1dfc6390cfa17041df894a92933f7c4a44bed8a9e15444b14be98a0a444a5e2c57522e52bae0648c8c84d3034413440238192008a574c05f216120b606681fa86bb0b541ae482181d220b2402c80510412b861088ff69423186c57449f181de41ba436c039194d1e9e06887a68f4700c43d1458f83c6163a42ec1e3032516b601c85ac90670ecc88f48298c324002411c2eb2135206e0f4886c90270774629480d874a34823cfc0d917fd) (q (ReplayFast.packedGroup 6 0xd2415d808121c13b5e0828ec983da06e2763c51b0d952a7e54f8bcc9d8321241554ebf85ea18ac3334eb9952a24bc17a8af317ae18843334e1985ea386275bc2350bcd3ad617a86649d6717242f34eb18abe2f8a756c2b506953aae2bf8b909ac319046b04bc9979218943158ade97932f243148aee9d53150472f4ea784963f72751c5410d953a7e35686c69d3b11744fcc6410bc50c467128310937737444fc4311862226ea72fc1230a6934462af8d7c914318fc8b043bf8a96155455f431186220afc25d8577097e10e41df47d787461f5a3f6c23f0ff50c4671283110975185611f8e5e86232284188899b1326129c53f898886230c443f682be875b1af42e8869e86230afc31e88a11a220c441d68615087e1fec44ec23f1269185630a85770a5a15042538a99177e1edc44e8a7f11293a2e81383c88fdb15dc7fa84bf08721fb2450ce8b1c4a228274ccfdf126d1856352863d0aee185274bc6ad16ed3a5609187949d231aac7424e8f8d561ab45c64e859ac23a12745ce8b09753a362a086c49d170afc2bb83ad099a39ce29685330a8236460828e729a23129c6c88d109d1315345bc4e5f8692397c2ed4e87887e451a742ccdd0a5939fe3148449228d39ce7df86c89ce31b243558bb69cdf1aac5904e6d8b9a09342f24e69887e1fea733c39f1b8539967ed86cb047e18a44784e5f887e04142994e5da1d63f7c08285410a5d395e37787c49cab1a8436c83350d761a7a71acdad055538ce31d8856857f389415f8b45094e22945a74de785de379a718c50d166937ce2838de18a0a2dd26c8c63b11310afe15f863d0975210e4ef8fcb164110ee2e0815f119d0afe42182bf08761bbc35088b51c5e12ea54fc44d08962a7a15fce2510860afc44c8d909b5b17346d64d9190a22f32236c46d068921464d5892f17c637845dc48439b2210ec15f88990dde1a8436084bb1c5e22bc4288df3108538be36c8ff09c5b112c28e4d919b22389627884ba9bdb01542354d91913236426f5cdb9174537a6223854f0f9d370e13e8dc29b23129c6c88cbd1762154436486750c7137862a88dc7847e3f6a15fc2bf097512f62bf8b88887722646e3843b1356042c5e691d1125d10ee15f84bd087634e415f8dc7174a2f344d58b250a0e042c22685209b8f22646e384bb057e37842538de91bd613c47124deb8216066c81186d9094e420425f802b0052007c21c813304ca38b46f5823f0ff631641a48e9908960c8419185ef13a6419c5764deb821637ac6f64e2da1be453c11f88f09c5708fc86f4e25894e34426f4c6f50dde2efc5d48de594fe2e526e3cde1021612ec6f488991b8d378671284bb1bc20fe42678de49c531a0c343860c9bc3129c44c89a3210238a42788de112a138a637789b09c4b38946ed89649c4f1a4c34d860c9c4b22644d14e238cfe0d221cec33507be1aec1ce8473070d38862a686c89c3f101470f82bc9a1317ac2f284611a11387e0d1834a9c3b0c6420d4e1b8a9625ba70cc1f50809385e2a888729c2b1a6c3d04e0d866a382635e838a9c0308d42f24df78a9e150c5624ab98a8e154c55c4df3847e21943fd844b10f637644294df1847e329a6f7c6ef1bb137b608590eb11b137ae6ec88ef0896148c2a784f1123d37a61a583470cfe19e429085d50d8d371e2788dc69bcf07b42024de592a226c4350861492833f7c4a04de18c9219cc177840503ea26726efc61d229d37762a98fde81bf0c6c06f4ddb8c52453a6ecc6bb1baf0e843684dd584fa45226e9c23f0689374611f88649b9f146c3fd4dcd887245f26e4c2352385371e6cc8bb09b8b0cd41ef83c89b871af43eb4dc18106131a6dfc23f0f01213642682aa9b7b020c264485790ae12e26ddc3231b1d36e635586c89b63042c5f84d978d5a2a026c7c23506892fc65f88520987f30fc5d74ced821633fa672c50521f1330e1918c7d8a1a1a0261cc9f71fbe2ea2450c4a71142267249ecfdf12792eae1d782988cf70e7c14c43ad8a1e12fa188c3110aee0eb461c82a501322eac33d8fdd0fd92eae7ee852d0a5e10b459dc11b005919ee2168529005a06340de44d58d8a103e35686af13e50c4615283ad18723f742bb831108ba14cc08b8cec862315dc36c82a5094e0c442078cb318fa150459d440f9b2e0c421e0c1f517550c4615283110aba31f2188ccc30aee1a9436c86ed1b621bec6d88d8f198619ec15283ad187215dc35286d90dda0a8c188840f17720f0415283ad18723f7436c857717c636e401681170a6610fc26a82cb046a33945e64db98d4a10ec34f86a915e6417c5f043119fba15dc1e4833d005a10b42998161029e059c0f584190622030a6d8c55f1b1f0a9463ec3ad18723f742bb852d18fa14ba681c6bb2095330e15283ad18723f746614ce595e62f8431585dc998730e436c85771a8219ec15283ad1a062f8c661816102aa14cc216802d067a040a661c3ad097e150415186d90aee1a9421d842d0a66053c67281eb0782330c34f4d03875a15dc296852f08be31f62168117005919ee15283ad18723f7433d4b3b9b22339c6c7467b8cf62cec63e85770d4a1b6437686fb0aba15dc266852c98fb30e436c83ad1a0615dc35286ed0dea31f46cbc4a7197a34465d88b8914fe2e7a681c2a50aee117429980f319db34440164c7d8aee1a9437686f51375) (ReplayFast.packedGroup 6 0x3c545cd499396722bf47f3850d165d251600b86d90c8215ec6a08bbd1df21904544882712423a147008fcc8d63367c89b422592761ac44b741ad9dae0d1a00bc017035a264c26489711b2626020d6c4c9002e08944be81ad12d6266c28389a91b2a3fba412cfdf1289089600b84c9044a25fc2a88825066a2522412c4c9035a005c78c897e844b13244b98d931305005e0d68017044a2ea22e2c2770c2508965f18bbf18722caa00bc017044a17142a88cf70aa2147421f86c90cf21aac5d185c91dc117162648b44844b132459c8d9316d9005e0d685c5002e15441128fdf104a28242568a7f13e520962a88fdf13bd08962a88225066a141c3e7843f0a3e041478e817d22d63f9c5c84225866a154428387cf087e147c0828f1d02fa45ac586401797723c6c4eb85071fce01f40cd83b71e8e151c4f8882513fa0c8c357836d068a0d1c112803f002d3d1e7ef89fc93af275c7a38fde9e370cd45dc8507162e12b47f3817d0c7219f478d4f498c76470a78dce8b003a0d1c0828f1b1d553d1e2a38b049e5718ec2f548a5875e05ea2e2cf2b0b8a13245b284ad11493cb68b58b329e57132458145c589922d3a00bcfef0d023f9c0e785c501d2005a5cccb991fcd24e67ef89389e53111c7844f1f97522cac6f48af89e073c0c5df401783061d3400b4f198a0e3c643e7851f02fa10fc0828f1d9dda1e8474585e9003a3c6e37580d49e3332ec4b684ad13553c5e77687a11d16007401584670bcd03560dc81bd01aa027a78ac5071fcd3c3600e802b08cd200625688009e1718ac5b44f098d9219dc28e4f078d4617248214f0395b62e6c77f85530f9d3c0612d85ea9dff2c5c2238ada9d0b17342e58e849b3f11648cb8d9f0bc93bf62aa8b489df315ec320801f012a118425f4ef193f6153c4e84eed8d3617347454ee79dce29ca70dce1b12c6266c2a7897c9c373bb45f6cbed1c353bb64ad855312e53b9e2aa8a5e9d5327842a989c6835b06b456cc461155311643208ea88f972aa456189850f951e5601385130f292aa65548ab915b13aa64248815902a3a12554cb2f169a15345544e15a02e18426cfc24b1d092b6656c854516fd1f2e59a854915650afe35786ab140d06b62c581ad011f190404785cb0bc5023e2bd8641097e023c28041ad8992158c2bd8641057e138c04a85e30bd61a6c2e685cb0f423a140d881ad1b3d132675490470f96117475484c9133a34842bc81230abe3b7c2ce81ed037e439c0698e1502f60e8c8154ea98f96118c22d845d1d520cbc0978355049e3abc7424ee38102132a754c4c91d52267276fc57902461d1c87381bc9d5721247454ea9931234842cc49899d5215542a489889d53258c74bc54b12ad36ae2e1864b0c6936562bf89888f9736443e54d21932a15fc4c547cb82461f2a40ac0bf05551f2e2bc8d21102a14cc34c85110a1e14d42a084c90bce3a5c4d8850f0d321a446d587cb232e3b74113825b1fb91f2e6ca825b0f9536566ca8ea78c56257a3e5c7cb1d4d348626485790c76178c34c85cd0b9614cc08d812d025e348274bc263207a3fcc0b680b7013e06fa74ac33b07913a1619d802d1cdf06347454e1f8dc6179219dc33b067a00b270ac20d037e034c0b944bf897e138a6b0c0d90a01264616d82aa9133043c84781fa902b15e43208d610a66205470a84e2902b19044c847958d461b6419d85cd0d3d13263ca8579099210fc22e881516262b3c5bb84cb0a92020477385a0902b226470f845d087e20542bf850d0a923fbc5514e1f95e615245c84899887e3aac6f288159c6a117458644c98992226440a8ba91b2315e470f48158af23aa46c88eab102a379458684ad172a2e4c31987c3171920566f28b0d095a20543718b951502244c5c982f50c6619945c686490b921ae42f3860f1bd70a143684de58af215fc8b5859b02fa41126c8c5790db239cc5958be3187312b46f248998c8220562bc8e9489933bb440a843f08ba116c231881d0992207461c8ba711322b3a61cc81d08ba10fc71a8b291546226631586ca903b152c2aa8ac4899315e43608d911132132440e8deb1dbe30e2264c4ad099202040de817d0d9219dc2b748998c7639bc6e48fda902b3bb440a8ef111323a5c36448999de2339c58684ad0af2168426381ed010236440df48158c8222642bc84e3102a1ab47424815902a02543208ee29de315e47544e6f9cde1b22776cba5077e3aae75585989dcf07b409181be9dcb1af413e85c90c1d3a462a085348f2b2ee45cd8795087e117458b8e35895a13123cacbb9173622642bc86d91c6a2efc5c0850d1ce62ef43ca8b17095a15bc319817d176e17242f382350f420c841a24e1583623852739c63b1a8138d65dc8b9b113215e47488bbd1c6a2c5c2568633176e17247394dd58d7a3752739cbb91ce6140c34e8fe702fa1e842f34e358d82209c2bc86411db2138c37d80951c6a27f43578e849d2315e431d87a51d222eda771c5e30af21a642e685cb167614ca770cd8f0bcd1e56320857909c638540d887949c2b178c70a85ea8f2b19043ca4e358af237140d88e350a660a9c7ee4edf866a1a8c36c85c90d7a1a7c7ee827f1dbb405c3094edb818207a418e4ed98d4619047174a7594ea2e9a44cc4bb0c8222623ebc6bb08e61f5a72fc64108ba44da70fc55f1cbd0d2617a8e1e8577)))) (q (q (ReplayFast.packedGroup 6 0xe760d68bb9035a15b41ce89448adb06b42b68b9b0f622c5a4a2d047128915b60d690470ad926060138e6e8adb15ec36c8aa3151215b44904945924227f46e8899c8adb26742b68bbc857b37444f041ad802e06b41ce82bd208e2e245cf8bcd13462804286857f0646444c5e386b914e220cc5ac482f90522dba15ec945035a0af42bc882e87671f0c5d142bd873a1b6415e82bb076617044a889bd1872141c4c08a711fde2c324c0c56719790af615e83b3974a2e445b2857f14e10af637985c1130225441d9820f08420bbc4de8507213e3fbc0be8a7112262c3411f857b057929c62a18598937b2cdc4b889e887bb0c8c1ee49818b8225442bf8b37172631bc562495196ee27dc8cd8b44928b06b4823898b13562654690850d1fde25b48b5857b041e2aa4493c17d037120be419869112e90aee2bd8aa2835b005c0d682bb173e2c745e690f517110aee0d682bb208e249c4a2882f12a226ac5f0823f0dde21946ec8a0892a312b453f898b047e1fec2248ac4928b1a844b68b0d164a23ec11f916b10ca1fec0be89df087e0cd435d8d911289249e82381ad174a24644ca8b13047e1fec2248ace8e8f04bc1a84403820a08d41aa42bb835a411c20182bb0e8e23ec417c92f21ea244a3a3c2f50e8e1ec488c89aa8f6312b465e474792da15b611f8fcc8577411c15d8918880729c45408a8521ea2a5215dc2bb132906b62018017035a05f45c4916b173d12c621f85da880706b40be86d90af62a8c2588403047912c6489916b1231100e8238403132a45ac4c54403857645ac5c88e2b0c4e2b1215dcba51c56189c567423d974e45ac5c941ad835a005c82386d90af62a8c26086a1151a268c5e88bcd124e20bc5c48b9f05ea15fc286856d0ad612c411e8a01066a1aec3eb89450796048c7648402847b0bd4432836f080a08f41e987b119a506b682386d90af62a8c4a881ad07961f5c1e483210e8e08fc15d4975824625d23a3c8d91226246428686b502be170449741ad8db215ec55186a1035a0cd435d83a30fae1e844a283e908e6048c3a3831f071606e40a88296835b26044de8323035a10024deca0b11b20bd411f840303da0af615e8081037526064de8a851502260454a4951935e2544461898b155206f40408cd295530414091900912fd2a8e31e8d4094eb170431a49d780d2030a4c9c44b0f9d26062e08971864614341ee49458db23a2c013894492b331e41ad49458056144c1184843889a1f3a41dc44d228d1ffe3d0812106a91fae1d487248f2b0e4c1a84785865e13261d48d78835f10fc047c2590bcd005e0478017065e4194264808f035e005c4218ada89931e1404781af002e13243f5883a8f0b023c0d78ed90df6005c3c28843159d1e1619787950f0a15443ff8843803220ee19786411d5606343ca8e850bc6179422c8ff28fff1f3c364843f0d561e9457647858c822be441d854f108506be26481af169e06bc0478f028c6742343c241af8992023c00b81af16d62ad42aa8fdf101627a20d7c08f002e06bc5d48acf0aaa3f7c40589f6835f13240478017065e1e5478b86330c7605f40d7854f1bd21ffc421ce85192e1f3a319c32f1e2e05f43198ba9150a2b3c48c8ebf174d18ce0d78de914e22cac5948ebf11f506be4218aa2811f06bc77c857b0db239cc554808e835f18cc0d7904712d918ce0d784c9208e18ca421cf1513251e56095826306a918ce4ce863312ca37a44bf463392e225642239031130106be42184c90682005c3198945035e1bcc76c89d702fa1e524ebcb391e5a2cfa4c9cde915e506be2648341002e18cc3798ed90f2a0d0400b86330db2264c73981af13370ec4683499382fa13241a080170c661bcc76c884312561f0c597492b9e2a2fa4567484389920d0400b86330de63b6459286f31db21f0c7c68b031626141c42147959dda3c5c1908347068a041411a85e50bce1bac358c0d5009e06f2319c945002e13245b689930c66172435c89d70d621e544fb8865046a179437187c48f2b17243ca892b095a131453f843f0bce08d443289f29257277c53888fb05ea266c0be8c388f2b2ca42568a748c67264c5b68945002e132456c8795165e3144283863317b62c844958a91140e3c5417a817d1dda266a319ccf7064618ca67bd1130c67282c31989de8f2b13243ca817d187231465d38ba312322a143258eb495b3264c56c808e9327005c26486d90c7639cc377857b13261ae43d291c30da201542e4846708560a1430949938db2005c739857b16da25142648def132605f461c8ba3168a27dc5bb85c30d66314261cd16b161a3c5459b4be9888e40c45bb4b6d928a13245f48b6d0d63005c35c86b093af005c35c86b10b92395435c84c913ae3472358c5c90c823be43584be997d23ae45f04be9932605f45d2916b17212db65b28b2516732bcc6f48ba4965f2c0c5a28b5f16d218ce256863295fb27c405c81db227527c66ad83c88cc70bd43314945802e13244a2839d169e2ee44fe832322121ae45c08be9176d25164a28eed002e1324544892113262ef417a899b0f2a27f24cdc32310ca10141a3823503da04142f286eb03711e5619a86bb1d1600ac3ca49939dda18ec75585e50642363a4a2c017099205f44a286f31db22ee44c9817d133525160be84c9128a2ee44cd899293af1b8c6eb499b962e) (ReplayFast.packedGroup 6 0x62c2c948518aba005a40ac0bb01720fd2102c0170aea1b644f8820510a11f5e2ba87d7035616ea35fc0170aba08ca334c61d17b116de11985b7065e04bc1a883930db2005c2ba86a50dea1bb4197812f06aa0d441d58285102a143c29984e108561afc3348610917f0a4c0b945b78466231c4648017065e04bc1aa85750b6e22fc0df804d0492027c05d82aa91930cbc0978355002e356c39848c7802e1a942ba86d90dda191c45fc32f025e0d544c080170aea278445f8025102922fe1248d3d17d11f5e26c85348f63141c4a6456d9fbe27da1d9c0170df208541d94403874a341a119c23308060cbc19a856d0642234c4a1456d8fae100c19a832f0d1608cc00b88c90dea15b43d88fdb047e23343e78fdf089a231a3d8c939089a1ec43e788be8f631ec449e48c988060cd419782331192371c7ef8a8311a9232654188248faf100c19a832f046623247ef8dc71275100e48e823308062d9448b80170dea1a9c2b687d71749100e49f840312321f3c22588f0880708cc48e893f080625bc3e7844b15b225924b7c233123a24fc2018dc71329100e00b86f50d4e15b420186c912a31ab4586493f923a24fc48382331b8e25fa49fc017168a1bd4353856d0b82435c581493385be0fd2464cfdf1191247611984c9123a2a0c119493194e21b1248ec9af1b8e24ca48bc9ab1b8e24ba48acbe9069d240e3568b9291ff03340374851920606ea421c44d10a108ce119884311fd240e2ba84df0dd923fe19a832f165d23ee34990389087005c34986f10ac240e23a3ce2b12fd1a26498823f13590ece1ef917084670ecc1198b6b0e8e210c5954233802e15d436c8cb30c8e08cc10a899a846708cc3448b650faf2a7c3e74689961e2dc46728b3e846708cc0be90470fae1a2447d88430f9e112c54d48fb95f623f44b7823f17311a26286823302fa005c3788689108623ec4b68dd11bb2277a3ebcb1312322d146df89948d133f9c5814233802e15d436c8cb307923a2c57e82330d1239521d9c017076613c43eb48d783163b6a3ebcbe316d62f946378af88767005c1d987d7119f062c378859315c11f5e00b82150aea1b6465984df03750ece1d987d716ca1f3c2258af28faf1b6400b857515460ecc3eb88cf13262bda467c7d718de23c4637850714da147c0828fcd046a08fc1aa89648faf1b6400b857515462da44838a7d1f9a08d411f897f07560d3a1d9c6d9002e15d455187d722121ae45d288cf07662e846ef8aca876713cc1d948cf968213cc3e18b3c8faf1b6400b85751546233c3eb83cb150a24641b78ba6919f2e942e08b4512a2233c2828b76919f147c0828fcf132921462258aa08e8f1d1c5ba47958b82057a30ac5071c6113ce3258a74844b08d486f41ad89e6030a00bc225002e06b45d845d18b8618d20d6c1ad044a005c6da8b88887704bc3ca42bd820a14ba0d6c017044a06b45e94225844a174419782bd1332247419a89ba857b174434e82bd0af2335c30a88d6857b240c4288b29044a174419a82bd11fe233c48a86af0a0e10ea15ec9bd0579240e59485c1044a174419a832f064224fc4b986af22562632428cb290c2b08942e883351e8d08962e8869d10a215e466b85d1044a185448183350642234e1a2823f11a5240e30a8225035a24b442885790ba21a742584615844a174419781ad0c2a26a2428c2250ba20cd41978b2910a215444bc89e51ba2240a428c5d1066a2ca41128c388c2b0cd44a14225922e08942bc88d70b82174419a83210d3a1854428854b1225245e46b85d1066a0cbc0d689891291089611288d70ba20cd41908dd31b2a2142112c8d70ba20cd419781ad17da314411248d7835a334c2e085d1066a380446b89110d6a330c48b4e0199a62ca42bc85c10ba20c8434e861499a717441978cd28fff1a642878edc8ba317443ff8b810d5a1b1c3148ada88eb173c23a4de99cd214d22e8c1ad0ffe2efa2e2c5d10b8937961d6802c9ab7143c40a4d3d9fba339e22b8532992f339c5c047ff8ffe325c1df8de48fff325c6f285550a96356c3ff857911ca150411f834b0ff6041469e48d39fbe234a6f2cd5b1cca325a6adcd5b099206b44c44d5b9ab613243ff8de51315375e1cc8dcf8dee38726cfc3cb1ba936562a5855111f9356e64b8cf79b6a2dda258c23f06960d14082867d096214ca597c9b1165e24d264bc1ad192e13244d88b2919ee05f40d6916b172934f621f853499ef15e449a8d3d010243b2669c1ad1361325e0d68ba8902b092412b881497d3092412b802c955337444e94a09941237444d548519fbe23623ffcb29035a1ffc5f488511bb6325c5548964992f246456c899498a325247ef8ad911b12fa63ff880b17d130e67ef8a0897d31544365862916df3f7c4e94b6d85da0ba430847ff920e1ffc4bf823f130a3f6a3ffcb450ffe05f48b58b36965306b400b8b2917a52ce61d78d06965306b45948934965f37445064b29835a2f8c0d68b290f0a26c411f87fb08962be2594c1ad16d52c9635686af13dd2c4667389ee95b308fc8e88dcf1fb52aa62a88fdb0f9e175436548cd9fbe233249ecdc712792a563c7871894e319d42ec4403889a1e04201852293c304ac12b835492873f7c4a149bd847e1fec28d834a928b1894715474799ca2c422b6c63d1c5d0e761cb8746835b0e740d680171761)) (q (ReplayFast.packedGroup 6 0x17ac2f18283051e2cba106c96f063602fc2bc820d04b6027c243c6df0dea2b2a1c4cedf005a3f7481d420d860e0c6c05f863b0bd6179487386990b9a0a04106418982da0622106c579024614bc3c281bf031305ac14e40bf8c761a8c68e820d1e021e942f585e30d361a3c47280bf03121bd4339865b20c2452a0c4c63b041a1e94472896f142e1a8c68e8dad1e0217ac2f185cb017e1a545cc868f0d360e7c2438189022600b20c4c39f090e1b9406a8c89028606241c5838904f20fca05fc6950d1e1a6c11a8b3f0dea19cc4c6865b017e32241088113119206dc2a080f9117e05d25ccc6f7119a285a5bad0b30e1d239631d820d0bd60a3c14183070632178c347869b12de239431d820d0bd6178c34a82350d46233459fcb3f11912c0e0db902b02e128262a989df8a8e2b12303c6070d3d26ee10a8c9c841b1a8c31d820d21d225bc2ba89de9293059c0b2829e919323247ed8948841b08344dd896f160628225b8c2790cb5282631d822b142e1b6c35185e50d361a3c63a8049073e0a824ddc96f14c508ae31d91c30b9209f45a0825b18210836115902d0c7634744b786a3135a0fbc10685df049634e419f80450d3e1aa43e589ba841b1a8c31d85e50d2a1a6c3478c75009e014c0df820d09f526b637b84fb0172084c06c8a088dbf0c6c27d422b8c76347437286df045626b427d8a17016e470c2e48f0704fa2d0412d842b11d526b64b789ad1607092c5814b418d7a184a4d6c3070c7625bc2f285cd055108ae31d896f0dbe1b948168d1d0d4626b427d8a17016e02e406c80e1238606640db8235168208aa4d6c63b12de1b7c81686a3135a119c01585cb067e179463a823516831aa44dd8b3f9c36219442849bb8d9226ea4d6c3070c76096c8e1865b0dca26b24b7c63b0d461f5655180168f931f2400c88650fa919ae33586ec90a325bc428412f88c604ba59ec51103312cce52e911d13612cbe34d868f11c92cb632982b096531a8c62a4b0f867206624bcc97915312c0e1588afd817613ea4efc211119a32740dd811313be2a9a570c02d031a3a5256cc199017a00b2565c123042215742dd81b7020214ba55bc32d20cd18c68928630954f12ec0224aa38db2233254fc9a70c46259254dc47717292a0e22d850f0a6525ce294897294e318ec2f24a6b83d20f22531c2db055928263769165037523264648a08946302e427d4a1789f646143394a0b80aa178a504cb6b0f9e2ea24f2c229055d2786197835093bf07840cc442d885a00b2497c92f143a154c518492f8aa224ba4ddcb6b1e3e2efa4d6c57b0c7619cc4d4c0e309f52666073813891932324595496f9d5215544b749938172164a4c6c4f11a75262677b83fb1ddd260629e90b892f329741e68a0c8c2b18546f08b4292e706340818155037125be4e089c70aa227424a6c6bd11d61a7a4a2c2dd0c1d250e215890c927f1f2c364492f8aaa285a496c38b01fa1a7a48ec5e50d360d3a08cc119005924361988333005904be22d812e91f70afc36448eb866e23aa243c067017e121a477c8ef123e153c48248ed83ce05e2475c3390059236602f8df4825f04bc46c48e5870e0e2c0f283f291b344cc1aa83310059235e58b84ad1735233e2bc8fdd005a046c29748cd8aea347a464caf9088e2daa461ca5d199a26c244ec12106ad214677889e6903320645358a7b0a9e2a1a40ccee70aa6154453147e19eee3d841fd8f1081eb03d407b869e8f0b15e440c852e8407083410147478af6324a243c065017a0fcc1c243e39d1e1b1a1f0c3e107c510ee2ba9158840b08cc2a08205002e15d437c82150fc1081600b84f1046610ec46182330a82081421d8487002e15d440588cd17be315c4d481230a6a10fc8cf892c887708cc1028487002e15d4428843b0e8e23b42a0889c8e8f1d1c5c9854d15ed1d1e4a2878488770cd421d448784661d1c24387d78d7e2f8a3a3c233040a202c42887470fad231e74f8b3690a308cc1028851126a15044664851840a121c40589b11c562f943138af8890f08cc2a088cd040b005c2788233002e08142438851118e23ac2a6890c918f23b42a08575113921461198541040a121c464885111872bcc2a68b90913b048c743853490a31e1411f891d21bd1e164b2854d1315121e102878510a224bc2e089071186236448c86af090d21463c28205046628243a3c74710a218942a98e2b12c921462a989bd12c11d1e3a3862516d11f5e3eb85530a8e23923ebc8fd0a9a238a35fcdaf155e153459945b78b6e154c2a38ab68b6f2cb42a68aa6840b1e145978233002e1bc42a088fb002e1bc435088cf040908ce2db86d9002e15d411986a50df21bb435f8647042a214444e46bf90a21b6400b85750d4a1be437682150b76137c46b87d7037516de35f8017118e16dc36585b70c4a240c364493d8d9224ee3578a0a927340ac0dc491d8c5218944768dd1139d23b6314862511d9245e7898f6307f63de22dbc0170b6e1afc463c211113b005c37a85750fc316ec46b85928b6f231c5f18233118e16dc35f80170aea26c444e8de90b6e231c4d8889d0fc12356348852c91a708d43fd47d78dc6164c3eb48c78d7e08cc00b85750db232cc32388c70d3a136429648c7802e1bc435f9155118d233600b86f122a9231e00b82330de215d436c8cb30d7e191c35282050fae) (q (ReplayFast.packedGroup 6 0x30de61b8e9294ab2a4452a83cd140d29465008a8d079a29427e2c2c905413f0606681f890d729ec435810b129d3efe21290369f7b35ec6b185f91a01359e06390d29a0b012c0994c7380a604ca3a6c1cb20361d343aa813918e60612679ccf30be217cc6b34cf39a0a17bc6794fbb8282040a7dcc04f1e013ede009847c9f6b08242dd419583c606527d9c0d909ba13ea7d8c449203103fe07f81908bab17545554a3793d228dc1e68a7c947f28fc4f983cd15013ebe37787d09f5b2fa41a94fab8ac2162a7d4cd3908c93e9e00e8f9d805611aa641c17b190605ca6c7cd8f23853e6613e829e9a330e5468c4f7f8afe16627b7c30f0ce53dae3228ff08eef00c43178ebf0eee1c5a5d5c63b17553d9e2e486b90c2637ac8e147c18d261f027b0ce3d0baa391a7adc19f03f53d6635e827d0c261a6c1c34d098c8234227aac693069d19ee13e830f0cf5350631f8d409b4b15dc22e8da5182133c61658cf11ab13d4e10781232021360632184631b010ca62e6824d1821041e1948107068d3d4616091228e1745bc3854f4d8d461a9c7a6895d0c36257a7a6c6a30d4e18a4311899e8277039c09d42238442088c1a24f4b844209ba33ec67d06893d1e03983f187e2347a796c2150b753c7e24e8d549e3b43f42d64f1b89b61192656c0d909b632b24d0c6a30d421a9c4d0810b11593c660e889989e2f086459c4f158dc21b9c3394f138d421a945ca8a09166d3c461cf8d30987f1a8435287ca91df1a9c35086a51c361a8c477823f187e2d5a781caab0c362ab2780c6a30d4a285277cc6a30d421a945ab8b670c4e2aca452c20f11493bde11a911c9ddf192453a408d811a0b2a63dc6a518f50ef600e83bc9ddb095432185e49dd715dc22e852c94d7078c53542f985f21c4276bc55d0a69226607381c511311aa602186a89cb3013469d4ad98c862b6261bced7186e3962774c6410bd53b9e2bc85329dc30e4c6384edf85ce422276dc6e903713b5e0d18e589d930b54138480389da200a75fc0c700dd398e17382b09cc30e64648c27d053130c62bb8534985b30c464881a3185930c60d0819d1861396e72d81a1033a398a72dce5b03463baa72cce61033a396261bc1a11dd1080606481a30b5a30dc100476b85da195a0fec1fd0eaa1daa743c31909f939b60778138829b07b47438529029a39b46494eb981de06120a6ce87029a14a40328b989327264c061474987f201b217cc74905f13abe07184fc9d5b0b541214eab8a76155a754c6af0d5a270a74ac0b909f93a1e0f68e6d0df215c42ae817b0b7605cc297839b03ce45d2742d0b30ea139be2ef8e1c9cdb018c2ae83af173139a626d858c9ccb190c2f14e55996a11fc007c00f1c6700542c24e318c7634a2715c12906ad387e1078b389c3b01541324e018dc644da6fac3ab04b20d3c349869b1c3e1b421b6c3a906d92ade486802d022a0d42498c27b07ed10c6312893086db18ec12c88491ffe17941a9843100a60454016436986d20db40e881388f371a9c55b45878b0e0614859879a873b0cb41ce4de9840e0f9c20c4bab86321bdc7a486730cb60bac5d54de186321bdc89c43918722413a6efc39118e1374e0328e9501f200b26e3c5671de936fe2fc85f11f1136be0eb9088836b06d43764dad80b641b26cdc6d720161bbc2804d95806603a40ce80cd030a2dd40374d5b83a614e44cc4d4789d6463269ec2e30185347e272842908f9345607481c30309335e2cb81c91059335607c885c8e6700cc399441188221bb2669c0dd0b4a13ea661c3cf07fd1f6e27682210fb532ce2bc8cd4994306048b54c93875e05e2644c53d1e790c4e31f86f7062619ca628c09d059509a601c82688e8f02643a349758af225d261cc643194530463208d1490db03244364bed8c8639b25ecc6bb0de20e8c88144a980fe12a25d0c05d21812e6637c8d46967f071c65047db8bf21f6c0444b33838a2662597c4f10971011e023904896533ab42024ad984aa470a565c05308cd285e2ae87308fcf15743f349ad9b362abc2aa8b4a9187030432b40bf8c7602fc12c83a9123902fe31d80bf1186026412a8b96918702fc27888c291cb20148e248c982860e2a461c63b1092005c15748bf8d221a4c08147c98c76118478040bf8c761a8c05f8255061e17941658695011a233427d47858b921b7e35e827d1db91aa6069809e8a4b172c22d85e287132e5457c854516d508362f585e50b96119a05fc96f017e15e4243820d0dea22fa106c63b0f0a470c11a80bf0f4a116c2e4848710920834467806700d22d043e4420d92de1e141068e330ca61e9405f85290a4a1504351863b0af226b422d8487109217242bc86a301aa05f452b804515b203fc36f869e841b1e143d280bf0a821a8c31d820d12de21248e1823508b6172424386730db63abc1c486a90d922cca3c2c7850dea02fc2bc848712de22fe4c68aca8f0b18ec42486a30c7602fc2bc820d0fee285c36d84871fba1e142f585e30a661a6c347811b19111e1605f87f7090e116c467820d017e116c4b786a30c7615e450b86db090e34ec2a085250a5203540df817d02d61e1414f82a100ce177c1c486df8d521b2446144878c76118c780420d8c7608348e18291051e0ff405f85791651083618d863b12de0c64183820d0dbe439c05f8579090d103620680448dbf) (ReplayFast.packedGroup 6 0xd8e25c8e53004202f406180c506c638fc07c8e3906ba17e427686008973008405e80c30c06391407e80fb005230a461390610cae17b42ff8e490ec6392c27a84b88ec7008405e80c3018a0d8c71f80f91c720d7427286018c023f2c72a43b9804202f41dc460b9c661212301c0f9079603ec01386028c0f13b480b8e488c070f241584363a06203f407d80271852309c14083631c9210ce301860b0d3d0d8e01080bd0186424401080bd018603146138c2901fa03ec01382810866394c27685ed01f238e403e835d0c0e421c1b14607804202f40618601838610de0708e3a86bb009c6148c27059a0d7421b8e530c0e0a043008e3701f603f421946018c02392405780e50ec6061e05e84170272393c29d81868ec70b3401080bd018639443008e49014a406c389876181ba35fc24c80748c0f0d7485d8e4105a21d8a300c35d0c0210dc72946018052429221bc35d05a62602219c6010c0d104e2c98e4e86bb008471f8271817a416209ec0bd027a061e3828e4c827b037409e8e4900c602f47288495018640d4173806301ba02f406182cd1a7a39447248e530bde13b48218e3b1c82034471f8fed1caa0a640e281571c6d04f6728813d1f9238da09ed0170856391c05e87051c9a126c8c380dd086e410c71d813502ea0a4c14a83af076a3d842f38e4114ca2b8c55583fb1c8a151c7f98e53208638ec0e2828d052638fc71e813d23ad02f605e8e41030e40d46bf40bd830e35fc72880b906ba14042ca82710cbe394c20980bd1c7e0b3c72180bd1c7e03041498e3d0442296c2f686588827410c71d80d1017a38fc0e080b90ec21d5480081ff1c9a0fec7218e4502ae07a471b8e4f0a7204f21aec65d04e302f471f81871afe39447f68e3d04420bbc14c90431c760344167805f038202e40b781571c9a38dc1ae87690f4e39140f081e91c72393c03e85390f0e04f413884e714b6392472585ed1aa50d7605e8e3f059e445452d85ed0be6122c72441879ca202f471f8187019a38ec0ec81d703b638dc71c8e4506be432c1ae874320360014841871321a617b476442d78cda14020c3c433017a38fc0e081871c9217cc24c8e5505aa3914209909300e9061e8118e4b00fe02f471f8ca51c9e10cc0e082d71ca6061c89e90b8830f01fc05e8e3f00be070405c870d0e26443c85e80b5216e1d5457482cf1c8a39040ed81e503c243443368e3b1c6e38e428090750ace16540c38fd303fd26de11882b0886702e40538ca51c9e13ac2738e491c9610cc4db849f1c8e13345188b2f09f926de0538ca51c9e13ac72489b72191329605e8e3f0382079c0f48e3707aa3912138c0b3017a38fc2f984eb04e2393c0f381e91c6e0d7c72249b7a16a02cc05e8e3f136e17b413890c11c6e0d7c72281e9194943060f38ca59c9e139c7f849b7814e02f471f81c1194a39144db8e4f03ce0f5471b4ca583d2393c4dbc4e71aa6392a05ec0bd1301162606880cf1c76410c6bf40bd8182390c1468d7f194a1c543b690e11c8a02f471b81d91c7643041b040bd9c860a3487085891c9e26dc86d90bd017a43147298e3b03ae41d420b87271c91438686d90bd136e07942098e371c9202f43938e52882707040f281e103d238dc83a84131c9d436e38690db194b39444c080cf194a01d47238499182a39224dbcfe1136d434e039849f0932391c7fe8e48936f38f44db8980a19707640eb90ca936f426c6bf803506b2033c861870d217a434472183791c6e26dc86950d183ca0784865d0cb1c6d1d8e8138e448b1307a40ee90d08a2714dc6a385890ec61e22241c53d090502f628981db017a38ea86dd09b1afd144e84d851300fa434e71c81d721a3431471d45139afe391416c90c51c76075c0ee8e391c9e13bc86880351c7a0a0c28980cf1c8143460ee8e4f09de0b6402e81c1215e033c4c0d0bb1c8102f684d81e91c9e13bc0f08e3900fa07046bf80cd017a2602862d0bb2189432e3ab8e38a18b030417cce411afe39141fd82d1019a3f8471e82f921830acc8bb50bb8512390a289c07d0382144c8cc4981930242ec72440bd817202f416c82d31c8a39048a081e5051205c285dc07d233200dc85ccc151c8d0b5e02d82d70be216162c288118486001440850b180d241f2856c1e90e094296304835aa13f038c7204cab995617b438d508183ca051a655c0a51956144e01a90808703019c1c0869f09c203f47ee8512a1370a3472144b38966394a848c0dd1afd423e848806e880f101c40d508789323942840ce43050a38f209ec0630ec2406c09e813906be41d4722907f83c241f2839cfed1c7941be00980150272425c52d478b8f121e2c80d90830272004452d506d876e066c0c85069838e0b441214c83a0c6320c0a98e42a0c7056c7215059859e41fc7204c838286051482c80dd190541660a280651852309c7e4817b06fa0dcc82c8e4918f2405a82cc4ed0ff2394a82ace4306f238fa825c4e120d1411e2f98e50a08b0044135504382d2390a81dce41206b0a54721503186f2390a813c3751c85407e8118e48a02b09c43e990b500022042806c5f909da438c88a847f002a0222800c16f1c853fde7fa8e469fe7018c06e8c489fe3408c7254fed8526390a2fbc5f71c6d3f861428e429f97390c0ab815b1afe125c7264fc982ae390a0fec3fb038e07f2749c0dd0541)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc0038e371c8a074407c800b000e38dc72281d105f235fc02d8015018a0034121870d0112391c053802f006a38f409bc227002a02ec05b82f91afe003c14085ed005a10b42158e4b1c921eb472840a7800e38dc72281d105f235fc02d8015018a0034857408985f235fc01b80a6801b39140038e37000200340448e3d014e1c3485a83631fc238fa053c015018a0be48618d7e81130054722843705f235fc03e8e390002001c71b81d1002a031400780bd07f63214388819b0e1a06443b783b707b1002e7228015213e029c03e8e3900160d640038e3703a2005417c8d7f001e02f40708e3b07f604dc8ae8743033605fc04440a786b2001c71b81d1002a031417c8d7f00b6090c3c3874f218e001c71b81d1002a031417c8d7f00b6003c05e80e101c638ec720875707f62cfc71c906d1f81001e00780bd028e41540538e49208e02c472082cf05f235fc0538e49001e02f40a38c83002a03147e580068163038c00a40a7a0c6003c05e814719060d6400a80c505f235fc6148c2701c2038c71d817b1c820de41bb837d06e638fc7228959059e071c2f69014802b029c72480bd00d2005483e81cc802b061c725807f002a029c033ce490bda122a00ac0b1002a019c71f82cf05f235fc2c4805b0b09073672280bd03aa071c7278ff91c75061e053901e8163029c72480b11ca613a47f840b1830e393c00a80671c7e0b3c2c482f91afe02c40e68e45014e39240348c48830f00540338e3f059e162417c8d7f0162073472280a71c9201a405e84ef096502c600780bd0441029e00780bd030e02c405382219906051a0c3c2f91afe00542c480671c7e0b3c82383b91ca1029e00a80671c7e0b3c17c8d7f0b1202f471b80a70bda39441dc84eb1c9e3fe401040a7802a019c71f82cf05f235fc2c4805b014e394c2fc84ed106a1612053ce37002a019c71f82f91afe02f472885f3093220d43d58e4f00421fd476f406785c6019c05e80c2802b39047288601002a02f42f885f31ca6392417089d6802b0be46bf83d500ca019c0348e37014e38fc7248499030e0f5c3ec835f1c8a390c1478e3d044200d4037870d0f0642d400a8a5b1ca602cc20384831c9d0f5e1ea82f91afe01a4724849900ce38fc03280a706b20f5c71e828f1c85061e17c8d7f07aa01a4724849900ce38fc03280a70f82061c1ac86bd07160a3c71e83d79e9600d484741879c860f541eb806900ce184417c8d7f1c9212640328e37080e393c275818709050f5e17c8d7f00ce38fc03280a71c8a0b540e643d5817a35621dcc499000d0d76169878685f340ec7f682f91ca6018c06e80bd018638f43018e510cbe0b348218e3b0be2088452d91150ed21e9c2b242f980c6037405e87f8811306441db83d6802b42d43c18089002a40da0e6ce3703a217da09fc4fd0ae61402053c5891c8202f409f879d1c92033471d8e37014e14ec726816d1c85029e71b85891c8202f409f879d1c92126405380a3014a42fc0338e3f0be641bc3c5847e830f12643c4878d20361c5c20b800300e504fe2c485fe827b126481b4135839242da07cc3d51c7d008605e8591026a1b32007c0bd004200a407c8e37097239240c38e39001e13b427584e51ca6393c72584b71ff6163c71d81ad05d60b841768e3f1c82391409e87991afd003e0078e4f017a164a007c00f1c7e04fc2c48e4105ba0ee209fc4b91c92039407c8e37039a074c29e835d102e04fa0e6c00f1c7e03e471b81d30972392429e835d06b242ec7208e430b120a3414281cd1afe38f401a806f0e2e1c6c6d6878d0bda46b20e6c28d1ca212646bf400f839a390416d83b9001d07362c4800f81f238dc0e984b91c9214f41ae9047196a003c24241878972392407c8e3700ba0d7403e81cb030e38fc0e68e4107b616242f682f91c9e14f4275872f0f1a182a17cc1cd1c820be401080bd132507360e68e53004202f4209c2e1217d0f6e72082f9039a394c01080bd230a030a17cc589039a394c0c38e3f01f238dc25c8e49017a0bb4722835f0c0e13ac20941cd830e38fc07c8e37039a0f6c720858905f20d7c2b2c2e51c890f6e16d81cd877212e472484ed030e38fc07c8e37039601f402e835d22a2420c1ed8e41039a02244088d7e87b703e471b81871c7e390c25c8e4909da072c1ae807d00ba454484185f9051e462c71e42f98972392427680f91c6e072c1ae807d030e38fc2fc87d2830f02f40c380c50b121594720418785f203e471b81cb00fa12e4724835d030e394c721828d1ca235fc2f783da830f01f407c8e3703960d7402e818705f226d480d80e5004e0bac1408359026d0be625c8e49004202f427684eb1ca6393c1758992830f0be417483b901f238dc0e584b91c92039401080bd1ca2030c3b0870d217a061a303c0f91c6e01f40e580e506ba2e8217cc17d097203e401080bd0c0e0bac06180e101c6037417c8e3a8c0f22fc713860d0d32040a301d09b1c7d180685d8e3e86c70d7c13540f986c603e41738e5281f30d8c07c85ff85b6390207cc36301f20b8c71f41cd8b1217e48d3907281f300a43038589039a017c07c8e3900fa0d743c38029202e39247e5900c839b0d8c05d80f91c720d7401080a3039e070c0e68e4f1c763914624904305d2394c6bf8e3f0bfe392484388028bff02f4858436386c6392425cc029202d) (ReplayFast.packedGroup 6 0x97631484491d05061e0c3826304ba01540268a2b1492236c773844910be020c73a4bc5866235c25d0c6411b4519f635d867c973315e429a4b978c9619825bacafd0501296652c862714492cfe5e48bcb18ae2f7a59dcd2113392cbe35287cb1ae52c862b187cb1f1d2c7632091c2961f3fa41aa4af58ae214d2574cfdd0a651e6e03084ed21c910e608b8530824b10e40924769842211a62ba81b8887310e43cd4361874e10621afc35f06c20b44234876894cb1eac5ba89929423202483d8386878714e430240ff83c20f0c07f49d7953a2bfc2258b18936f15fc56248fd8a9a154c47e49b59f2e36fc79f49978a8a2e524c9c033019a430a4c0c6930d36183a4a8c55d178a1cc24a1ceeb0d32304249cc33905fd24b61e59040924f09541878f2b11b332b416548d7911a154c43e41338052007c09948bf848e094c01648b5a05a31ca2a7c87d0c5222ba265c4470a9e148c2d081a3099520d612a8f2a90231a4c34586970d3a26da401c0fb210108c634d86930d2e1a74118915b1cc6183a35ac6b51419045e08b812700591d5e0e18756847b15e411e47f583863652102c5d3040908ce2e982328fe313948d0455b8ae2156a16bc0e305ad176637c85d88c031be430047e78b463eca003c0e3000d1f662bb8ce6845b08b473747bf80623afa3d6c5371a8d1eae0ce8d148f330e6c6f4476b83be41da2bec68d0d2a195430990230ed60112031c0e10afa003a023c063008d1e2e19c892c875b15745cc4337866e0eb23b3c42b086a14ca3b1cfc5053d1d8602890488eaf03247ad4605839639b2234d0c7222a4114302442f809239a426d90e904aa11a4232842f19650b9e1738cc88e87032c3b380848e6712447df472f8d221efa388c547205d1c0e30d8ae68da718fc63d46718ce2005a366c64108ba14947c986990b9a3b9c4cb8b3a8cfb157c8a946718c8a38ba109c317042610822c2c585062519a635190f68c731ae48e18285200d183637886d08ab7156c29740b78df2313405b460b8aba32ca303c105124d180e35c85c9238637ac76e46018aea3cb22ffc561076a1b5a2fbc64522c117a63518c9a871b14141c6422b84561e922ecc5710fcd074635281d083fb03440fe459f80aa3e74132458997ba2f943258be2872b01ec02d80c7236d04961ca8ab7024a413a2c2cdcf1a0e1596070800e8a4f15dc29644e98b6a1f9225cc2e905010e5e1cb8c7089670d3c34986d2890b0a0c33944838d5205c223fc217080d11ae33e85d8886f2be4216cadb0a962b120fec1fd0f4d1026313862515f1101e18b842087b707140fd43d78dde3dba034c06912850f56013802b1e1a342423543b980a630ca1bec3cd14d90dde074873286e7139c84e4363875215c4094852f0d3a143c2888fac86bb0cb43cd8de486ab03cc0c942e38096027211ec23d05c6157c5ca42e3847a15dc171855f16550be61cb904e85c70b8c11e857105f2157c87a8ba885f3157c5df42e39d6208f611e85711772149c2a08af317221ab43f1905f0c52188c5f08bcd0f4a2f5a11ec577047a0b8c4a88cdc85c712b42b8857719ee235a11ec5710a82325c171823d159e29fc562423d847a15dc293854105f22c743148ea285f315dc37582f912a21b1217cc6230bc61724590423d8a4e15041aa82f91cfe2e7c2d084c720b6067c5d18b770f4a1ab482e823c86ab15c426284c70892020c5d889210ae22b6473842f98a4e1bac2a08a7f05f218e431485bd0bc62e2217cc4c705f219dc36242f98b42067c7f342e3916a15dc440889f095a15c44548a7f112d0016002870305c618a43118bc285c71c0c5e785d30e0619a2138c02b055d061601e80c9033e42640c2422787522272110c63d0dea3faa0e8c6f51add073631f8253172d069e28786de8323179c34d8354830f117c02c417f865a0e540928352826f094477040f98dc6106a062c57f172502f619a8b0e816f1be468740b38c7e191427e40b181c61402054c64b0c421982053c6d9225e0fca044c6430bd101d62a38ce480cf0b2c21f88d2805f24e40b840218c52177200ac6e50dc6291c271400f85da428a006c0d106b9002e1af8773212e3b22003c2e118b500162cf8a110b4e2bd2000c00b1c7e42ec0038359001638fc17c8d7f000202cc00a80c51c8200147248e510e3632ac2f68e4b0fe23fda003c0071c6e0be46bf8001002a031400780bd0162390416880051c8a3924728849900ea00343868bf71c7100361e281988017000400a80b704e1001600082d11c8a0b4c72982cf1c7e409c3934001802a038400080051c96002c80f4005800e38dc17c84e70009002e0038e37002a0be427580e1000b008472740018112002c0008e3f000a02c472080071c6e005406282f91afe016c857802f000600dc01a8ba11c8e38f41ac8136800b01f471c83c522b5000600580071c6e005406282f91afe016c00683f900021c3438980670eaa38ec0e28fc1048601f40d34001802a031417c8d7f21860224000800480cf1024721400d8016001c71b8015001a019c0024089802a001c71b8067838a10da002c0b11c82001c71b8015018a0be46bf805b04861e1c85788d90e1a4454002807514b611dc033400d800e38dc00a80c505f235fc03e80a91c7219c484a400b800e38dc00a80c505f235fc72281d101f2260400a80c505f2)) (q (ReplayFast.packedGroup 6 0x1f04475823d0ecd037e1cf827d0d7a45241c28981028a194c06180df00f23e625a0c39f04fa1af419c8c28804b0e7c695827d1a5a1af419c83cb189201dc23a86df168231e419a80249893415c7cc4c298d4e0cb45ba9149071611d40a28c289193069c50b8d6b024e11d436f842b1681047608e802c86bb1af413e839f06721a9c5ba835c86730ce44644c3387be0e646e14c29814e2d0463c86de982309d4124829c96eb095c0bf44078dd614b210dc21b080d02de1d780b692c70ebc5fb43ad875e0eb2473c57b11cd24fe6c489628fcb0cac57c43639a5218f43f2432b93a62dd41958ae506c6003c1d789650b0a374447843638d5e3c5c49f432b98220df461489d3144e21f4536832b20822b6a195ca6d10fa3f7c2a0840106560d8c0ce90eb12c921be70b886e9087210c5554c2993be2dba608cc111c3e2dd2613c211193a10541108e589823274c5138fd314d906ee04c857b03752fde37c90fe96eb2be4204c40916e9277e4ef8ab48c03150442880b7842a02dc300440995ca102457b476b8aea08440dc876b02e921c6438886e86fb2fdc1be89b8941f103c364437d97ee0df45074bf7944e0f344e94be992be2f5e6e888e88da71b4c00b4bcf92b636d44ab4bc995a636d455e4bc58aba0d8a5cec43f020a3a42007c129001d2dd675486c6967304a468c4ae9817613f2571c301061a030a163c1bf009e0b1a570c43f17312b462bf859c95771fec59f4ab79b6a2b02552ce9712b5293e4d982771db9069e34c81a6949315e430581230aba08442dd8101037116a656885a921b921c643d854710e11fde3fb8ae88ff31fdc3fc4a458fee3302092c7f7024910e63fb84388ec31fdc3b048bf8fee22fa08bc7f7022d15963fb856494831fdc83f40b78fee02da366c7f70d9916163fb858481bf1fdc06f43638fee0d8a1eac7f707a911d63fb847486bb1fdc1ae4a2d8fee412a209c7f7082525363fb894c862b1fdc18a4a2b8fee42221b6c7f706d928a63fb8ab6944b1fdc57042038fee080a1f0c7f707c1233e3fb88ce921b1fdc486412f8fee04ba0d6c7f7035923ae3fb88ea943f1fdc5f4433b8fee0cea50ec7f71a11286e3fb8d5894331fdc83e43ad8fee0eb2181c7f7060527be3fb8c4893ab1fdc85f43098fee0c22061c7f7018500b63fb802c93671fdc7ee49318d4e0882497c32f075235da48ac86521d608d408280651bce4042484c10b20a1239e3fb8099202236bc0de48dd925e289246dcc9915a1232e0be8ccc90c308fc235485f99ea1b1a42acd9315790f5e31f83d69087151c55d47118e222b02419cab310862b8a413c845047e21d2408c4c515391f8e4e1895710e2362455247df822a1f763fb89148b37115c29341198fee04ac08c4483884a114212fc25f0c86247223fc3a70df243ea0c3c6f921e1028e37a866880cb026432282ca808f028c037402182422782007c3af0d4a35c466280210d3a1a5c34983330a8215740078be9008e0194413817103da1682007c0210abe15746b8869d075e413c5e287d908fe061c3ee800f04bb0974312862b15c909765e8862915ed003e23f83af178a413c010855f0aba35c434e87d9030e1f7466282572242097400784830c4e2c9c224859a8fbb00841d7904f207a0c646838dcf040e05ac498829e8b37157c49a90191175003e00783af224200842af8cc504ae35c434e87d904ba15743ee447f875e448466282571ae21a743ec825d0042157c2ae800f08fe166c3eecbaf170e22b46508b9c8b3700842af8cc51ae21a743ec8235090643bc59544838042157c57c447f998a095c1d791211ae21a743ec825d209e11fc35686af13de270c4ea88cb1f62215223fce8d0041085e1d7847e830f00145ba8319167205ac14f4021825235c434e852f0aee285c010406992121534473402585ca2042010c4f900331f9459c400f82520e9c00783ad0aba45b2007cd710d2620cc199869d025233141d3903d030e003c7738059032e448412c8257014200645278a25145e218c51e8a4511be11242bf80831d0200047fd8e5a803304a46628259074e35c434e800f0a62150402c8187207a08d400c8021004a287c50c86250afe288c2cd81ed167100963148f7f1475008681e82350d3a04a402c85310a820964010869d0a6215043f18a188033286c52086290031008600c87e3147500663f1885f1451003e1d38129224204a46628055074e40f46b88333178a003c010802d00320092010c129198a015421f8d710d3a0e9c81e87d908b628b412e88dd20322182007c129198a015421f8187074e40f46b8869310660ccc34e8bc5001e237c3ef802d0fb20974517901910c5003e0948cc500aa0e9c81e8d7106662f140108025001e152c50c40258fba00b2007c3a7207a04a4662904f1ae2008402a8069046a00944d986af08621b14511861b1672373c5108217001e389a12ec129074e413c2bc80d5041e06fc8158482804310fc11a8020830f0e9c81e81291ae21a4c4198cc5046a0ccc5e288271496061c02a8a1d005a116c5248629087e17720c3c3a7207a35c434e81290666209c66286931066292c50e8187005a1f64515823504ba34bc524885f8892008212ec3a7207a209c0948cc51ae21a743498833149628740c38ae906663b9c42f86eb005a1f6451588db0142020c12e85251491) (q (ReplayFast.packedGroup 6 0x24f2189c54d0aaa2df2129c2591c5501a60348ad902ee1a9403485330ae21bd445080190626103c300824704a626cc00c862914a20fbc2ae81031ad610ac44782930d92128424a8e0a911f29441f78f75092a238a300c1770c7e0c3c27b84f10ae2157442a8601003e3142300d0170c0217141de88d48c030b2c08b8cad0a690c4e0bb85710c7e1a94189915909ee389402289ef0bb114ce0348ad90479149e06c8cad013a14cc0b38526897b12f45cf406982ee01a430088838f4a118c31d88258a4a212420340698c0205dc2e48e9d117a15542a686c10f4a10fc05f8069111e4064582418f831e3eea11ec23d08d118060bb84690c02215411e46018c5211a42a6849b047a242c2788629160e406444844699fbe18a400c8b1082ef11a456c8601156a05dc78586018c0211a412c8601075211a4759843f06ae041429185210a0e16da3f1c2591639180641288830a8e255c441854708d2180441287e30032235c4e1832310ca0d1c11a81051d6623f610890e91939235e36088511032005c7e988dc9107209400c88831d311f8e00c88d70a8e1f8a412c8fd003205dc3158553104923f62a9888388d2220c7ed48d79d3224dc441c2351105180647e854108d21b0446b8601130a02dc70d49859b762612300c0190c01261675991c30dd6190421f855317e20414358817d130a43a44dd49858d82005c66688dc8c031b041d7860091af23f42a98469003225942a988d7046a2586653886510a5235e759843f1b62235a47ec8fd12a700645b749379fbe214c0858e231b0d23f60bb862b08d2172400c8f09087e111c4fc8fdf13b5220e4a98eb282ef11a456c84691e9209640bb86c108d225847a482350f4a10fc05f80190f9613c449b854d11fa220c80c8afa82ef11a47a4825908d23d244b0823502ed258650484690f4a254e21f8f08926f2704432895492070304664446988d222f2480c54d0aa62cc2475c6a7099204841138697184d238e1f78a511eed22f600c8a0e90e31bd433948458aa62b9457989bd11e11e163b38dd111c6362441e4767926e214c4e489c11be22312398ca530c46288a384c8e30c46240236fc45913f118c61868e928afb013402881be8a231724803842b1db90dd6150837505350d4e3208630866f0cdc30f8ea6866f258431189a4832309640c8402586a6144429640198e6218ac30f8709004a006422d878515d9006601280190e121cc430f862b15da1a8c2e4827d1dca069c36f90330bc615f464788c3066e007c37580c30fee0b840b381651f31144628785110a9d1cc600c87310c462bda398c01917b61c2400c80250b92069c48186df08b6337481947098e121cc43158ab48e131cc430f87091d1e333c5c647098032009435e85c904fa3b948038c8f0e121b7a398c01916d200646c98b928e1310ac4fc84fc8bcf0964770454f84b6092c01644f5a386212412d802c880f26cc08143538bce17ac34c84068323179c0c885cb0b9a047213fcc8f0a01040e08b8a1680ef006c23180770e1100660128019020618ec2928487109226cc3c28e8f022e3374398422b917a254c80c884480ef149435185e30d321a5434780768207009400c86c1017e08ac278827f0c7608d4081835309ea2a7c6538ab50c462d7a27ac6c110e2188c2a9888686a70094115876684ff009400c822b09e21bd431d85eb041a012413f867316e20a6a13fc0250c760c1c18d85eb00321b0405f84f1041a012408188b501860e7c0a2827e84571af43d285c904fa08ac22c8edc84ff08240b841779fb625fa0a1c985169d040e4248393065a09647ff85e506a6172c08e8aca8033009431d88490a9e1b0405f839f003213d429284871366045c475802d0286040c0bb854104fd05de0ba817700f2302a13fc27f0ecd13d636084f492632b4c43b8aad1b32257a464c5531df9098e518905282ff098c0bf47af95fa0aaa21cc5250bc61a642e684388e1317ac2f2846306291946016831508b23e4a318c5eb08b228722a7c0250d8218ec1b884f584fe1f2c3b343818afe2eda1b8c52508ba2e842f185cd022d0bfe27a80c284ff1b0401280bf0c761e947a4863100aa172435e83710a4a3b74475827f0a9e00b44d981170ca20bfa1b8c0550b921af43518f0d08ce34742b187cb0856401c14387091e0e1ebc1c0837102ed18c601287a50b92116436f40258c6200943b048558ae21a9437a8123042215745248b99114243a40df4631804a18c23e0c6d912611e6642a8aac857b1aac6dc8681068e150428182bc8ecf3a3c36443df87be375a3b0cae50ca7188c5e346318c3618a457642a980560aa207cc6f701f219ca1dfc3bf15a902ae0558630830306047f3454f8d4a26cc4a6413187d20fac061411d8262047212ec5770a1e26cc08b845f0a69037e37586e50ce501de3b08532804b097401287991681009612e87990ece009412e879900ee150406f846994121f0206fc39f04fa1af419c88c8804b09743cc807704fa1af41cf80df07960094624855d02d605640b28e0d071626043298a570f8233fc08584690a9d1e661cc83191f32037c3cc807907ca030a5a0cb411853259431489a28f832ad43148b5880ef01dc3b3ca6d0c522a3203bc25d0d8201dc21b823d8aaa18a4744407781be0f2c1cf86c10d7a09f40128c490ac605940ac80770716) (ReplayFast.packedGroup 6 0x4bc03b80690106145c21b86af00321b042048ae711d22a743648541004a08cc56442b980ee01a404184371792187c2a5412f80ee020c00c86c1081202dc081c64106e1020e0418077016e01a44af861b12ba121c31d884913661494081808300ee2f3a041c077016e01a436080830af202fc09782b906462bb42e182bc857300644e4861b139508ae19191130a063972041c083065601dc0bbc06915da186c572412f80d21c0c56f4083810602dc097857102ee397434c8865046a29c2097c12f02ee020c432823514e217343d74177816e020c31d8525090e21244d98103003201dc0bb412f8456020e041861b00d21d82041c077016e01a400c8ae711d221dc15c863b01062a740978541159210e4119c4ad087e36f2097c07700d200647ef89ca81070064034807704560ae203bc6230c5601a400c8077140a1abc364854d171501de05b808310aa02dc041857900d208f431d852500ee1b3409785411092233a097c57900ee14943118019109200b408d87f7087e3f7c50189d91c6a27d2041c083065604ba041c0b7025e08cc04142bf8ae23972119c63b0ae201dc4124083825e188c034822b0106126c2aa88a31236406458a4083816e04bc0348fdf010508ae31d8371016d020e31d86230032216450188d106e2276404184c7095a27d2097c0690c52194a05bc22b016e04bc30f8af6825f01a457640b7845602dc03486c1025e08cc15f8aad0c3602fc55542bf8d8202fc03480190d820afc1a1861b1392236c7ef43439a4e2b4a097c0b7045601a40978aad0c360cac555412f816e08cc097432b8c7e249a119c6f50c7e01a418787290ce504be05b863f045601a4498861b061e04bc2d4422b816e01a4314862b0c4608ac5e18b5d0c8609542a985eb087e2d7428e8505171508ae05b80690d820cac1158232865718fc311862906860cac4938b50868718fc3118629124e267a195c63f124e154c311862919da22aa119c63f0c4618a45a8830f04aa01941658093041908ae05f855308d104be651825511b102de03480b7025e08cc00b822b1e9a0cdc4af8aa30c3618ec4ae422b845604bc034832b0a66151c55e861f15810cae05b8233002e15d409786d900d21bd43348f03016e1b6411980170aea1bd4334884504550ae64e58be915b908ce115812f065604bc0348233086e14cc6c48516846704bc11586c300322ad41a187670f0a362443a422b825e01a41158db912bd08ae097806904563f7c21b422b816e1b64034822b002e15d411986f50cd21d82115c12f00d200646dc89cb155a362443b412f816e01a4314862b0c4604bc2a9849b0aaa2d443848b5d16921a8c31d84f10faa2bfc80c8886825f188c0348019128201a4097862b0032188c7ef8a04825f188c31480b70db201a400c812f0dea08ac2ba866905710c4e22389d6825f188c05b8069003204bc7ef89e2825f3f7c00b812e816f10b4189880d016e0cae4aa854712ad02de2a08069065610dc39883230a6632a428b80b71032187c31a8a68903318d4533451790ee187c43c432b8d860064360832b017e2ad41a1c961046a3cac538843f0b7a2fc428b83430d01203618989528e631cc430f8a20886f00644e5861f139d0c4e2168069003218ac31183130aa6126c4bb87091466278c5ae84f115fe406444386351c3e29da115c0691fbe188c00c822a885b01a400c86c1085a0cac4068e1b10a223744d684370c6a206470f85331b0a154430f8ad28c6b0c8c7e844378d82386c00c8851064621bc49883bb1952187c2e183cd156218d421b8818901b10b44a94533955a187c55844378c9238c2216c0690c462324189c62300d2006418989410c4618ac03480191fbe278c5028fdb1e1208d421f8f2a8627188c314801905733f7c4ff422b93c604be676885880d304bc56c806882ef271c6da89c280d300640bb8069025e274c35786c1081218fc19586d903a210dc364412f80d205dc00c86c106261024115880d04b204ba115c17704562f1403483130d8205dc00c84091cbe220c357842d0d9108ae15c8069003205dc18986c1081208ac7548532857301a400c817706261b042048e5f111e23144e789b910a626fc17a8083057108ae034817700321b0418984091cbe08ac441c9cd118a214c44189be825f04bc759454b95ae3f7c2a58ac0911f05dc03480190d820c4c204811d101b01a4189889102ee223c35780190d821024299c6c90a8214cc2b880248a6701a40bb857112ca05dc03480190d820c4c204845b08c61724406422b80d205dc189853300321b042048e5f0b923acc8e1843f08c6116c375880d0455224644786af0d9222440348533846a14ca448c06902ee006436083130812172475991c308c6116c3758aa5101b203472e488f80d2223a441c083098e12b44e2431386263d2412c806902ee0c4c7a48235111e220c299488f8032274a299c865179d0c4e1898177178a01a4572801900d2223c4e9431380d20064360832b02ee0c4c2998ae5207e01a4447c8f11ba230a2299c01913d90c4e4a980698c5218ac03483130a66153456c8b8486270c4c0bb860100d205dc314862b0a6615345c28e5f09362c244879019112520363488a4e8c03157409188fd17310c4e034862b062614ce31580690a65089e12c8226823b0644406906508b60cc408e45338032)))) (q (q (ReplayFast.packedGroup 6 0xe9c07f8177099606bc2b1840e869b03fc0bb81af04b210c45e58b8f16c6369c578430596c6111c59141af874e1cdc88281650d263f3a0bbc3a501fe0d84292847f0432161c08287d702ee377c810829d0662135425c417781fe0d8429287d7074a11fc10c858717ee0c140bb823504b20a0c1a68b3f0ad20e2c0d786a71206185a1c5cb3f020a3e3c0a7838b0d7a131c28b84bf087a2bc2263cbdf087a2d8225fc517087a12fa1b0c3a501fe132c26383611bbe40841ab82a1053a0cc408283050502135604784d486c303fc26584c70ac6096459f8360898f0e9407f86f3220a44a47c68df50d260d3c124854b05de2bcc2638be089ab144c5c7440f967e3e3a1fbc52316c50d861d28f8e81ff03fc1d3840f08620d3c638835706620574047813f06c212e414c413f874e10c41ab8c710e4a05742fa8165004a1b041828f8f0f961be423f813f07ed10c61d380250d820a445fb8b20881f03fc1d3843118e213540d78541081d13561d38c71004a1b043e584d48863096407f8235074e009430d8f8f21be10c230dc25101fe1b042b1902908fd185e1b281ad0c8d04fe0f4813f1f69182e32b89808c031af48a445f5817602e406d83f706c116a656789b715b5161e1a8837f02e115463428af68a970a7c25c841a83ff03340ff4547900a472a10dc6f9043503160628bbc885b272c30c89c881ff10b42928af90a4a03fc4cb8b6a81ff149423f83a717ee08645b588bb01fe0414299cdf30a3d14961d38bf70df22f642b084b3052206ba216c525085a2be45f284f90fc62dac6378bd2885b0e9c2b187cb085914961d385250e6d03160628ba68a4b1bcc1d385250d260d440b080b10841149637983a70da1145e5ad882916a510b62c4842c8a2741445b144cb89962afc557854315a9132e2658d8d0a8a2dea265cc53169503fe4f0835701fe43cc61b44bf897e2f2a263c6670c4e18845e044bf8896121e67e85d688bb0fec3b98ec28653369422e85770c822a0c25f804d0fee0ca452340938246024a234c475129910f68a286c48873158c79d44379b4a117419482610fed0236181808d018510c64808842822f0a9408b425d865209747754093842215d40df80932022182c2ae9157173104b63568232823704b408d8314885b19547c8440f811e23ea16ec2dd05010cf61ad84350a59073619781cc831f0cf40c744098db21b4a1eac39318210eee35686b484631a2c11843878b961b7a1bfc37f10050dc628787d886db016c8ce435d81de1d321a1c1cf0b0d0cde22384c4857f00741ea42bd81a241a214bc4eb0a25094e37a88a0801f0e94129800e84bf18fc0e840918c8a02445ff4143887a1a4430940a780ca0c04158408f811e04dc11e408f814e172412c808f238619041d48e2b1eaa0d5c565842b200e09ec2fa8f490cad029e0a1823d0d7a0cb413e83930716029c1c881490805029e053823c8287009412f83a9052e1af4196827d07160af41c8800f029e3e3c6ef823502850af60538296828700940a190df0d7d0a5e12f893b0465097e12f86bd065a09f41c983870796029c6ef8c33001e08d415c82bc814f0cb435e839304fa0e1c1c581e5014e1c9468c916702960a5a053c393209e092419686bd04fa0e1c1c581e5014e0ce45ba880b06ba287c23a8b0f086a3a2c5fd861685730afc4ef425f8d821024207802504be0ae400782bf0d89097e81f825f057f15342a98b368573103c364854d0aa60ae45e28b36857b009421886c50cf21ab41dd8a3a857329844f6854d0aaa3f4c51c422b87522434115425f804a1b1211ec025081e1b1a119c0250d8d0356017857b01a900be1d7820f005d03561078b0302e2027c81582170dca0352115ca29004e1f72113c2c5202507361d487df13c106be1d4821908fe1ed40f28c92832310fc6d84179843205ea0bbc30b12c5050e5aa8547170904be0bd80f102f104ae0c6802c823b050c2a88ab88233024c0e640f986320a8414f82c905d60ba407c40ff81fe07846b483508107439c0df40778106095c124807681070d3c1ab812b121901de08c890d06a101a66648724804b1b04034802500ee00140bb806900ee00943608005044e04bc30f8077010601a401284370d82001412c811d14d23f4c3f58730823b020c01280690d8201dc0029065023a1a6c29981af0e2104be034808300ee145c57388e903222a740978dc08323020c03b8069004a1b0400282591dd211743cc408380d201dc3608005004a020c0bbc3a904bd020e0348077004a1b0400282270c5601dc311806912521b040028025116205dc5d98083178a2d72041c62b00ee188c03480250d8200140418b1f0aa63ca20bbc62b0c46020c58f84cb20322d7421f8190810718ac00c8623140a0964774845d1bba2d7203bc025010601dc0bb40b784a20c3c38d83a9053101de05b8077178a009205bc077004a08f431d8525090e24341b64077804a01dc041c25914e21a6c1b6407780ee188c314806916a22c642a984470a3a14145c1407789e218f411e80250f922124328833306d900960348083066e02dc03b80190d821024012864304aa17ac22e843f1dda1a6421b822b0c3e2adc15f8ad684572b9c54e8811025f12b45644025816e009430082b8804b02dc15c857100d201dc0418337086e009430f822b15dd009605b82b90ae2) (ReplayFast.packedGroup 6 0x470c36d85c90d4209f4803878b0856153a1d5c57b095d0ea645789a302162d621d2c503020a285a1cec905021621021cdc6e308410e5e478823f12c90e4e8118c1509c50e1613a8bdc86fb157c39f41278abe340a028c05104c90306060865a80af025c093845f00ad0d3e0b5816520210d3670281151cf10cee850841c83a70cec0e98ebc8677072c0e78ed486734534303912c86673e7c2fc8f44865f0ef470e412581b6049419780191d3e2e22197c0db024a0cbc5928e2115c90cbe06d8b89024b0054092832f162e36d4586432f824a0cbc2b8823d00320ccc365885f173a29e2199c0191d3e25a2197c015024a08f400c885f065e0ccc53c810b0d8e1ab457d433392ce364c4b4432f908e21fc7638a78824b0054197823d024a006442f8a79087e041419986c70d961ab42a085350a6215c434e8b811d1e225c4968dd48667006442f844d118d0cbe11e80191b521b1a092c125047a00646cb86c6865b0ebc2c2431386323982184c3b503990be6287859a81ab0ebc06a42df8d422cba0c2c1c303090abe2a08ae084b30c241f0841a81b7089c56c823d024a089c1cf8f49192209f4772829d01b60c12124c73b077d089e01283e2828b22d40b9411b8d32046c77341438df20e6c87d4125824a08f4012839919220f8a09bc6bd04fa1444759412581c63a1a090c33b0af2233c4d989730059023e04785551d2d04563858c24818b28fc1be847714a9023e4c1854d12b50236026822680d318fc0464021975e22b40fa8a8a802b1a9c00a80210db20cbc19983930d7a09f4704904f1dc203c41248a2d0fba049463c81428043005400783a906660cb435e827d1c1218045ba8339028a0fcc23a82ed0c1d005601083ab1bea0054199839d1bde1aec8a18397020a08d425986d50caa150403482b120a2147c28387b1105e2e7a034c58b1f2e03147ca401580420eac6fa834d0d4e0ccc09b832d0d7601a40948b75022a376436a86db02ca0ee41ea801480d3008417c8332804300841998137069a01a43e0801706660e4c01081371dc20924827832f074901a6010832f0992023c01083330bce04dc77082350726413c082832f001e1e840be903f00d20484189406980420ccc7708249026e0d341b1806907d206b2034c02106660e4c82781371dc209240348279070a052c1a74121880612fc0d28bbb10522ed2010c021087a041423f8259011e0abc3e58121097e14cc25e42af89e20d3213aca9b15f109660478259066604dc1c98275055d096611a825905bd131e6e684e2897f222c44a9009114d12f659a8b4319422d32090ca35147a4024525401582420052010c3a910160082259c6bb0c190d361d48021069a37bc5ec84f8869b023c23f84b3046a09641a644b984ae20ca259c3a91dc2008223fc129087b0ea4827802088072e1c5ab9009175d0c4e54b8a8b06262a3a1fbc4f10ac50f362a68b76811f023c1e6427584ea298c14c43cd866600641f143a59d160d541b1c0c105550cce1d4802086632bc455084ad15990c4e2798a9284e314bc34887fe8463151444541cd8abe212a0ccc2570662188c18941219b9a00b205bc9b3142d029e47687b480ef051c0b84021839a01dc4758021065e35e40e64021804201dc0e681210ac21daa010c0210caa003c11e83ef06c500860e68021039a35e403b81cd0aea0ccc090889d042206e48158171050e2604461819880ef073401081cd00ee029c1388d77046202da128cfa51f42126470940a789f20734015827104a2029a1c8c5f10bde3d0a1b0c5230a3214721a8ca4d15120f344fe41438b9e050a182c2e1063d0ac65b48db716c908ae1828bb6839b08ac0e68029125e0cbc00782b08663188c3148b5085630d440608068845708ac6bb869b1dda08ac1588d7704a20e441b080910d26413428042b1845609441c88d77066244841d284b30dc60ac405d80c105c633c21d2c22b04a244846bb823107ed0d862b08360872308ac1288e2b047a2f4c89081050fca2dac225840284af0e441d28b568457095c138822a886301e427e440f95761772201cdf30a41095e12b90aa87ef059419882dd85420b7414e43a78b5216621d2c44708962c6a1c8c44908962c021c5ca31028d0d8e4bc85891ef50d8637884b286af030405c831e86a3064c4f8434f932211cc14f42df97ca2f8c5e985a721bd031616f80c483a7074c77d434d97c62cac5b5878117a50b7e16f83050c3212f2182cba30afe2e3216fcbb70c322ec210bcbbf175215fc5ca41af81c6315427e418786ca13e207fc8e5100a3c842a3400f842e06bc1d2821701fe003c0c382911139003e07f800f02420e9410b80ff07220d5c1a882910666083c20c908102e9085e07f82df0de6085a16fc2df01fe003c37c8216801f003c2b142df81fe04844524217841e048416f40ff801e03fa103c57709c505de0bb85f10be63e2a0bbcf370bde3d0207fc0ff074e081c0bb83a70dee0a445fb8421083615941b1420781fe37841d38319053e0ba420182070dee085c06142df874e161c20e417786ae0574683413f89ae119207fc17701fe0e9c0d782df0fae2fdc148834f06ae0ccc08281651f1e04fc59f835315e20c141fb42df82ee06bc1d380ff0996158c1a6902106ae05741b0891d0dc6107421082df051604fc3058f8f17be2bc43108bd486c3)) (q (ReplayFast.packedGroup 6 0x378c01b80cd00de1c3c38987590eaa120c3ab84c1087103c600180f11cd6047c3008ec4823f012c79d80a71e6a123c2ee40f180963cec0538f35091e047c0258f3b014e3cd424780030296378c3df870d0f061eb479e8cd501e104060f08f32814f012c79d800305f216542988c151e6e01846568e6b00f63fd479c84e50202048c6f187bf018e0fc438687130a6e14ec3aa8f3d1d8a16ac0f38f05014e1d5c77a8d69018604c4166852f1e65048e0808c151e6e012c79d814b023f17747624101982a3cdc02580ef8be23cea029c0150265013e6568e6a80970be4025804f01de3cd402985290856285456585730c820e4a077c0ef05f205946f1804f1cd600c406385950b6a16bc2d28f051e7a07240808f39023e3bd409181ff07f2000c6748ceb06aa078479983fb1e5e31541ab41238ea6443c612411f833e1352080d023009503be159853105f2000c0b28de3009e39ac018859519d216d42d785a50b663c1479e80b303922bac8b0819f1dea03cc0cb404f85f214c400182e320d619146748ceb06c9012e79b82f902ca378c2d28f3d029e13d47624003809e3cd40018e6b03663c140d88ef503860be40cd85950096378c066811e8097000c73581b11dea012c0cd82f90a6233a467581651e76052c76280ef013e105427e40ef81de16546748ceb09a6137c79c90031e7a159c29c84e70685013e001804f1cd500f63cf83648007048c77a81011e0a000c6f1803d1e6a0be42ba853119d233ac09c8f3b0a5216cc1b284d908ca19a427e4139818e066c2ca8531182a3cdc24b87bf0c2e1c4a091c1011e0a000c6f18031018e00f479a82f9033616543ab87530ea2443c86390fd0f7e021c26081230a8e3cea091c2f90a5216945658f3d029e10ac7628f3701de105a080c03d1e6a066c17c81ab1dea179c0e585ab0b6a3cf479d83c30e7a42cc75c85671fea3ce2001c03d1e6a000c051cc151e6d000e01e8f3502963b140cd82f90b2a04040ae8f0507b61d4487e8753218e0714091853102ca3cec2ba8ceb0a7604e400180870982119405184fc807b0be401e8101819211f201ec2f9007a3cec1bf8ec502ca066c2ca8de30b6a3c1408083da86ff00f4305411f83f604063038752807b1094762803d020203c677a82f90b2a12743df87130eaa1d5c0a48f04807b1094762819b01e23cdc247803d0982130c25d8f38807b00f430681018296378a078c1ab1e0a109476280f1007a066c17c85950a6233a467584810982021c38f875503f607240e38f3d1e6640ac1bf83830262047c4ac8c79020211a2240c1ab1e0a00f40cd82f90b2a14c424080870e3e185e3aa81fb038e29047994425884a14ec79b82f9007a066c2ca8617010e1c7c3aa83db08fb08447824425807a066c23e87890e3e10940438f370c2f1304240c4c3204a3ce223ec19b05f2165480d87550c0a0f6c77a81ab1e091096212848f090211f42f684ed0e523d02306c7bf018e3192305c14f1e75180607880151a09179e0a48ec488730b8c73542f985f210e40b08f0488730be40b28de308723cd4300854f158a10e479a860b084a179a305c2f902ca378c21c8f35006e0334037870f0eb21504082905108a1181e887913d1e7d180629885f5898213ea21cc43905f30be479d87cb0a623ebc280443985f2158c7d5814f1d8a05946f184391e6e3cf427acf3f0a7a1264562443980a60be46748ceb142a13d42fa8ffd0b9203d435c87cb087117d600a8c7289eb044c17c8053142a10ac233864109ea0d6a2f3cf37084e408c79c42f985f216e629884fa88470ad408a43f1892e0fc43df42f989820be40b084231e090be617c85770b72052c80b8f3b1e6e179c2f8c4951e7d179e7628f3b1e6e177629d8ac48b7314c46748ceb0b71108e28a81650a52378c79a854f019a00dc037870f0eb2120c2288f370846405a2e8c2b3056a116c79144199e5e3c14799841910cd173e3fa8ef48b37068c62f8b328b0f056476245859bc63cdc2b4c4991e7d153e24f8f3e8a8f128479f453390ba3bd2298c0dd01c60a7a271c1c9038e3cf48568f3288c331b463586ec87571a8c1d544598caa3e5a0dec8cb0379025604a846109c50d4e1c3854f06a5100e22c80990af6190c12a8bed0806263c8b1445988b2172c732452f838e090a292c5711dad0ce620081ed0671148655386ec8a3303346034517847a25e2289c85b0216279a18ac175009f013c26d8cad21d2044c0918465062a3bb226ac42709860dcc54a808687cf13ec20a8e9487cb0f944af861912b90f963138621133d0e66237839905160a440bb8f271e7e1f6c7cb43999c0e17bc702421b8ace0d0a0a1c14307ce0f941cc821b01850e761ce88c089971b1c3568ac4899308d425fcfd90d8d03e607c873702d6266a25ec6b91cad0df61da837c84c30984126802c895f039c4f5447f8a8240ba23ac06100fe13943c342af90be0abc36542ad802e0ab222dc45b0aea1bd44f286d90cd210f4108857c88b7005c4f2443d845200541324421875e3f921c4c2b90711107685e87830a7a13ac7db841680a30144150441b9e6e13ac79e44078b1619542a885a91f29100e5f6802d04c20d4a1f1c6991b0226ca1f0c5710aba101c4d9845b0a59013604d801b009a0d4a1eacbe30ba22f721dfc63b10921f241c3802c87731aec36886e3226e) (q (ReplayFast.packedGroup 6 0x3b140cfc1591bc5060e0ae8f050272408c078415d82963cd409c80031d36055476280e704da3cf48118f370836105c29e87450f1a311c2488f3e829b105c29e87450f1a311a0a5c139204606ca09cc139210a39aa09ccf3b00063a6c040803902723c1406481a302963cf40a68ef51fea3cd428d815d1d8a22642ca858e82bb335464e858e829b04e4782814b1e7a000c74d81a31e7605740f3814d0e6a072a0a6c753036104e679d80031d3604e46f180c7029a3bd40d0819e829b04e4253814d1e7a16ac2c74139a04604e479b8f3b02a23b142478f3f1e6e000c74d81ed0a6214ec0c18f3d03ba074c3dd87f902ed074e28d87890eb616742ab41839ab640743d6414b80063a6c79d80c90392068c2cb81fb1fea1d4c79a90e30f5a052a0a6cde3018e053479c417980063a6c0ec81df0b9e3c120a6cf3b1bc614c40a684fb00063a6c019853119d233ac26084d3099e13342688e6b1e6a1274037860d0e1a066c0d181a10ede42f47828ef51ab629146058ec5059a0fe42088c951e660edc0ea83d8829b3cec0018e9b1bc600cc2ca814d0982134c2668c3109e239ac79a849d0a3601bc57b8d670e1e1c4c0bc87590eb6297c22a855905ea1894333414d9e76000c74d8de30066430c38687831fea3cd43d690251e6d04f679f814d1bc604f414e414d8566000c298804903060a6416d81d3063e0864782814d057e26420e9c2db09e219bc7608465077a02da0c1c183201e012479f82b305223cbc21e85e110e23d0432f859520523ccc01281fd08fa22da0c1c2b305ce165415980031d3614c414c8a1b0cda001c74a820907f213041008f04827b0214057c4990145021e05780871e7d02be79182b51e5e0204001853105b602bc33784f1027a0a7442a8049041a1192057c2db05660c7c4dd887c810f000c74d8039010a3c8c7a080871e5e02bc05882db05663c8c33782ad027b0acc00a8ec1104d02be0018e9b007202147918f41010e3cbc05780031d3600e40428f231e82021c0588f2e815f0c3c18382ad1079021e15a82d30cbe1d0a042c0031d3600e409e8de305223cbc0428f4105a6197c3a18af70ba221f2042c13d1bc60a4479780cb00063a6c01c80870e32021415982e6810f04f46f18087182a2b1479b804b1e7a078c2c94087816a04f46f182911e5e032c11a80031d3600e477a80e9010e0acc12380850e42074c3b6865d05f602bc0c183b7165a1ca2043c0031d3602d43c1813d1bc60a4479780cb046a00e40408ce919d607e426084d709b2021c33581d380063a6c01c8ef501d21c7439a810d0e3e1d5429885010b2a1d5c782872b02a244740e9818283f30054116829100aa000c2988431065e13ec31d824b07c2119c7d4842b1e723cdc68f804b1e7a3fec4f781b7083104f60018e9b007214c403580c70c1a1efc3d184c10e1a1c4c15987830eaa449c797813d082619b418290cd03820fe410581f91e0904f67a08ff51e7204f479b842b1c2a3ff209ec42902790a5e0a88ec48367133407884e91e0906160018e9b034600e476280e7038a04040c28735021e14540d984c10b5a008c38c85950a861e3c79d856322d61fc479b872d091607fe377910c83673b1408081c500063a6c0f681ab1e6a130c01185950b7106ae7628003182a05d479b8cd3191106160018e9b03460324298871d0ea616b41ed84c1188104060e280031d3603242988b330b361cf42ca90fd0bea16b203dc4c1094e133426981b31e6a39ac38e871f21fa01ec06490c70eaa061477a9023020106160018e9b01d21d5c0c28a7f0c0a161a080c10103c61c12099cb331d89040679b806100063a6c2988f3d08360724025917913320b3476281df018503c679b853119d233ac07881011bc6334c27e84fb1e7a04cc7358043013e10542c6410181e23cdc0018e9b0a6203340e1870d0e261e0c3aa81010336068c73587fd0139040629891811e6a073c27f8f3f0e663d0433684e303563cbc06181490201073e2ca85a503f6072479e41c38006264c74d40f19e6e07b40018e9b01e2378c01980cd03861d4c887806f1fea44c20e1c1ed1e6e03c46f180cd00063a6c77a81c3033a14c462081fa81e33bd4001853119a613ec79e85af01e239ac02181b90139072e0018e9b033a03a479d8c03027106ce0018e9b0982134c2d68e6a836314c40d88a1b1e5d06c60e18531018606ac7a0814b038601f403084ed001906ae17082ed1e5e0524799419f86ee04e20aec1ed000632020a5d0231e6d0526068880e8267165429881331e0a16d4522814903aa0b9479941499e760a5c09ccff51e6904ce03d84eb00c2000c74d8531039203240d18c0703f60b343a980c3218e077c762853d133103c60018e9b007201ec27580610b2a073c0d080f11e7616d478280c90eae2bac603875105660b348598489076e0aa425b40f180063a6c0748ff51e6a029e3d686331805014e29889ef1e7a000c74d85651e0a290406881c91dea06742b381fb1d0a1eaa025c5370a7a161c79d400381e23cdc80b80f11e6e029c025800305f210d46b5805282473cec08fc49b1e7d03de01b88fe81e3029c79a804b1e76000c17c8595091e03c428a85710a5a03dc08f8ec50a763aac3cb90bd083a18142998f3c823f0be407880a70096145479a8f3b091e000c2ca8531029232347828ef50296) (ReplayFast.packedGroup 6 0x10c01e40a580b2028c0528ec502b2029a056c4c30045029e2ca805300f63ce400484e7039201fc6f1805b0a32066c64640a5814601642d785b30b2a014c0018e9b009e3cd4020807b1e72002427381c900fe14c467480e71132072c6a4819b1cd614f479b90170052007c0cb809d0bee026a02cc53100b21402025d13102b2012c099405d8146013c79a807b1e72002427380031d3603346f181591d8a3cfc0738491029901660278f3500f63ce40018e9b19d233ac02c81df14623b1407381cb1cd6137402e80d118aa3cba02ec0031d36039c02e84c100a601ec79c804f1e6a109c00484e7039201fc6a491790a7a1e4479b84b5202e15fc1b88b4e80b3014c0278f3500f63ce400484e7039201fc0528059015a02bc0538de300b6181c3c340a7814e39ac32e80a300a601ec79c800909ce072403f858d02b2448c17f8ec505660c0402e90711e5d02be06881f103e63cbc18c8a72815b02940278059110a02b406881f71e5e0c6443440ad809e028c0d9805300f63ce479a80031d36010400484e7039201fc3c38735021e03940c940a78146014c0278f3500f63ce400484e7039201fc0018e9b0192130c0d9818280b33cd403d8f3900063a6c2988fe30326016400d80e5013a048a052c0a3009e002400180a7014a3b9c59e840902b21bbc397823d042d029e02980031d36013c79a804100f63ce400484e7039201fc6f180cd23310296051853119d613ec15d8562814701ec79c804f1e6a00240018e9b1e76028c77a8149014a047c56240a583be33a4675853720563cdc80b848b086a02f483340a381d206742b38c03010b20ac3d54053809e3cd4004807b1e72000c74d8531059a014c0428de3010e3cdc80b848b0186028c79d8149230e1cfc28d81df1dea159c2db8b42814702146f180530a62021c79b9017003e0b34061807b1e7233a4675815901463bd40c281e11cd63ccc16882d91e5e3d0401e82d6814702146f1800902b23b14052807b1e72013c79a842700063a6c0ce856706ba1eac3c980b506e61d3c26081cf0b71021e0258008810b013c79a854f00d60b34001800903da14c4061817100f63ce40ef8dc702f1014e0278f3500a6378c2a78ac480a7014c76280851e5e0b340278f3500063a6c04380e91dea077c3ce8f37158a123c056408780a63b140428f2f059a013c79a800900063a6c0438f4105b23ccc0f2879d1e6e028c05380ad82b23cea051c0031d36066c0d18f511cd5021e03d8f390012139c0018e9b08260b5c0ef85951dea067410d40858a620b441698f3318763d02029c0ad059a01ec79c804f1e6a109c0018e9b008200240e4807f01ce2ccc61080851bc6040473580871e5e014c14c82c308b6448a043c21f05820aaa029c07b1e7214c416882d31e663d0402985950a01021680d87130385013e0428ec500063a6c00480871666431c3a9804f014602941ed85950a62040473584db09f5028e00480851d8a021c0018e9b01ce01ec79c84e7039207b403f8ce919d6352420580c9019a3cbc7358de30086136c87483150f3e0c3c0c340878a7a028a042c085010e378c0578f3e810f028c0ac8f3b0be202160428f3b010e3bd407881df033e01ec79c800900063a6c298805b00660334037870d026a0b3406140f18012000c74d8ec501e2378c01980cd00de1c3420e80a281e3021c0f6807b1e72061473584db03562b12043c0851e76002403d8f3900063a6c07485670fea1eac6f1874b218e056476284170145021602780090392000c74d853119d233ac2a0859701e2378c04281fb019239ac65684db085e43a41f38086810b33ac3a890fd010a32b42988ce909b6000c74d80090392013c2cb80f11bc643a41f38541085e021e5718298810b07b400185411d360024027859702ea39ac43680f7036e077c04280031d3621b40278f23010e09a42098f2e81ef04f443940f1806623fc888882c809f000c74d819b0346013a004cf3d01e201ec79c800909ca3cdc07b8f3b00063a6c60a8f350a3605240f3848b202e1cfc01491871e7e2acc00c81468293000c0f681748247072c73540f79e76305408f8f34801300247a080f11e7a07b400185310ff2079c0ba400982963ccc0e3807b1e7201fc0018e9b0c920b640048f3501ee39ac01c80c9034605740918c151e6e0184214879b195e0e643a781491e5d048e02d812282bb002479a80f11e7630542f88f368247422c47f40f780123cd479e853119d233ac87484db0166400c27d400982963ccc16c81c701e23cec03d8f3900fe000c74d843f0a3603dc6f1815d00ba002476281cb1cd6048c0e984c10b1a2e643f441d380f63ce421380031d360104228877f0116043c0cd819d191a3bd2091c0f10245072e261883082bb03c479d811f02b9060e78e917882bb01ec79c807f01e23cec0a58f33038e0b6407b8de300063a6c28d843f1e7a057406480d11cd63cbc021879f1e7e0a443f38f230bd614d42ea415d80f63ce403f81c705b203dc6f1842700063a6c28d80410f0e32bc3be874f08a213042618e6b008616340cd8149214e3cba07bc05b093a033484580f682973cf40f48531143102160428f3e82731e9c15e876481e3445c79e407ba046060c735815d1e0a000c74d81a302963cd4020813901e2130403d8de3226218320c1c4d3030506ce02e81b180b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c3aa81fb19ae1c3485e8471056600e40368071027a13ac2c18b33026604ec1ac87271de640ac761413d8392068c4c987130eaa335c38690bd08e200e403681ed072a0f4c2578145027a3cc47688379205504f609e82b308e5051675d815b131104ee0a2813b19f63bca0a2cf311da208bc1bc8822827704ec09ec15b08b904ee1178809104618241e3837906f631dc4ac41339ed2056c766400d80fa07240d18993007201b4887805b09de003409d8394825f07240d18471007201b4099812e82770b641ff413385e20acc1ff82d508e6000a097c07d0392068c06489930e261d540fd80392332160c562412d8de63f946be816b1f1a44a4379830b0ec6152c139829e80830414020412b842e3d3c5ee41298b52162c7e38fc3004a0cc2091c02500ff023c365407d903e01f403f856f0a1a205a08fc63b0fa9047611482ca82033d7c7ba83fb1e1d03e66308c630dd903de1dd8b94817702ec280405f80be3ab2078c35b1ffa461a06dc8b302162d7a05bc6190c3a2bda047c23d0572023c2a08025025a03c406d8235097e262c094817f049e02da078c2b9011e15040128b911712451c86f843f046a2bd459c810514f2262a047c11d01e2041400a802514f2023a078c541004a207407c8101046a09240789147087e0abc07b4101802a2074080899c81f3005440e899d0a82009407c4101804a12fa07cc4c901b503de618812481e33a2457240efa23a2932074d12d033a4532006c1c909de003206dc94301b502562bd809481cb174c20740d18d5e08ca066c12b1d15030657289d3017b02f46f783a107722f6420340bd95f2006426540b38c76212412a8835195a458a057cbf1087e3adc1a540ab97da398c1eb40a78a0a3592052c23f0691028e1ad8ffd0b963e4a04ec577086d022e314885e810f0ed47bc40858d721bbc368863b0f4a18e4215860280e7307c037cd6309263552031cb2903510166098823c80133764004401d8c760164278801d0aba34e40398063008a41e405540638d46007431d836480b300742ae86950c761a8c27b85af0109007603780630dea007c02c85bb003600742b8857500e613c40438f2b159605cc0bd839f028e0cac1b1408784b601ba03dca0b0bc901be31d807b0bc613c437a806300b216ec2b88f0d00de083203dc0630dea01642dd857509e215c431d820d00e61a3c2e585cd0b92177c81c835b01fe01ec00a839f047a2744559893f10f501ee097802c80e7018c27880590c761a8c37a80730bca3cac34a869b0d1e012463a8571113501ce31d86f5109201be12a884c80c7169431d86f50b2601bc05f884b1a6a1b3c147806280df13c425d859300de18ec37a84f10d4607a406080450ce6168c0d7406f89e218ec42485a5002a12ec02c8f490f4a164c0f481e7008a01bc0e888b502e901be12d801505260f840a24063818219ca02ec513128d016631d84f110ae18ec35186f5200a0164031840d0ce50166351863b0dea13c42d8852080a705dc4da404b95322efc0fa88ba808f0b2c04b82a5005901062bd8099037900f6015801f04c900ce1d887c301f1002616482eb0909000e0048f050066000c023403380963cd4020854f1bc5000e0018e9b0082378c019807300f63ce4029803d202e00a40258f35084e0024782870d0f1e0dcc77a81d7032608442d44053807a405c00f804b1e6a01ec79c853119d233ac26084c3013a39aa025cc15007901060048f0502d600f460a80091e0a0a5c02580031d363cec79a851b00f63ce4213804100123c142988f3f1b36126c0298e6b098611443bc877f217a022c6ad88211e7a3bd40ee88130e561bdc12c819480a7163461880251565012e0018e9b1e763cd428d807b1e72109c02080091e0a14c40cd815104223b1427d80e70982043c39c877b1e7e126c228403d80123c1401e81511e6e378c2b480031d3600cc025807b1e723d1c79b404b80123c1401e81d91e6e014c79d85371e7a164479b80531e7614dc0258f3c80a7002478281550079012e00485ab1e0900f679b80091e0a3b1401e804b0a7605ac79d404b807a3b1403d8f391e6e012c68f80091e0a05ac077404f878a4352025c0031d361e2480d813b0c0a3c641ac8ef5196e3cca01ecec51e6e01ec79c80031d36378c019804b0b0a00f468f404b9d8a3cdc29e853b1e7a3cec004826d1e09011e7fd8f3c807b1e243c6901b0e2e011c4cc40098146014c0278f350012072403d8f3900063a6c02c803d1cd6032426185ad015a1c7438c857f218e04d459981b0807b028c029804f0012072403d8f3900063a6c01e8f3700ba11d403790c7009500f601e8515014a028a037c05300063a6c0278f35008200240e4807b1e72017423a90e3221e01ba02cc03d0a2a028c029807b1e72013c79a842700063a6c020800909ce07240538e6b014a3cdc02e847500b2438c8878791096a111c037c06f1a3e021c6f140a58a6233a467580a4814f109c26185ad152a12d2052d017003e029404e84dd0109027605284fb09fa233404e40a589be02cc69d408586ca1bb428086ef0ac50166029807b1e72002427381c900fe018402e9178807b000c74d804f1e6a0104004807b1e7200f477a80e9033a159c042810e807b028c0278f350012072403d8f3900063a6c6748ceb00b216540568e6b014a03340688de31e5e) (ReplayFast.packedGroup 6 0x1ec0428af7011b00cc00c40858cba00641d887c30aa2116203dcf8d00332be400c8af901a2274a034c325068e333488e810502fa08d46d58bdd23863acc37586410d61014e00a8058809b154c05a400989c2131a003c007003a162a003c6ef010a122c0038009076a1f143478a7105223e1c6f7863b010a21241da82dd00120074042822b0916014a003c63b109200241838def010a0a0437780a300f6062400483191bde18ec37780a300f60a3c05586d10d1a1a441488849060e0214140831b00d21b0400e86a30ba61974046804d000e05840628e2f043a063c1df40ab83b624ca026c6a3036a0132046c009052218ec42483071bde0214140831900d21b0400e85d30cba023405583ef018a001a055c00900d201ec18c801d0d46047c13140a39a6a0a3c805407b80f61bbc3e2868f14e208d40048015003a37bc237863b10920c1c042828120c2028c43289d3140e11dc4f940a396763d3c4d3407f8a4629f203dc3b500f5001e237800680f7073405183bf0c7600744248009063237bc23786ef0da21a3c03d8a7105220c1c0428281063601a436085d30cba027c059800780fe001c12880d7045602aa03fc5a900fd02ce00486ef0da21a3c034801d002a0c646f78f9314e20a440e680a3010a03144b788b5071605c2055ce0f09323e8a051c6ef0da21a3c7c9902d00120c1c37786d10d1e29c414882ff028207ac079817080131bbc00e800901ba13ec3e2868d0d1e3e4c26b86688013002460a87a50145002631d86ef1ece0ed4377829f00120a8203fce7b1c1e1ddc7d14069815600540274059809e02fc059404f80b2013c3218a6b106a0c3c12a82a3059601a465640598d363bb2027ceed0656013c2e58bed02322892027c69b0b921a3c34c83110db22fb400e86430d461ca44ac80e70dca1bbc02c830301720fa409882ff01b2037416585df009e01fc07f81290a5a1f2a05cc23d01d5016639480b907d60164075c71b0255039e2e487290c863dba03fc24d0ac60f8c073811700fd035e1c88332811b023406b90e70bd5039e287848c81930a941f1407f9272098200cc01900fd02d62aa8b4e8153198c53d4053850619b4029407d80fa04e2053c07d2331022e03e90a880eb01f4380407180fa090a02fc07d0fa500e603e87a88027443437191c280232b3c01c805f175201d40088b9f00e22e9c0098ba301522e92009c3b522522b645428fd51231004602f8ba900260df40088b448027029c009808b1509004e02f8ba913ee2f645cd80390022004c5a2843f1b2202d2053cba300be2ea41da8015132a00e41918011168a157c0538b76816b1edc44f40a788ee3e1486c80f08117017c5d48d7d0abe2ddc6d38b4480eb017c5d483b500ea2e7c313861d174e07fc5d1407580be2ea45bb83b5007201c45d38621174644341be85c90dc62d1405385e280e32ddc1da8309209a2d1434785051aca3e4a02fc03900be00642b6405f8d9600e62a083cd17520ed436b8b9b0a922dda009c011168a004c4fb805f0cfa1bbc01c405f81162ea2009c359002608f45d4401380222d140098039974e0df42df8ba2802700441848b448023004401c823500262b3c2258015132a08fc48c830f076a3ebc2ff86310542150427d834f1856227a01cc03900272ea40098b1300ea2dda01cc011002a37bc4ca886513ed004e0098b9b047a0064521401389e200465d38acf0c4e453c5d2400d8022017c00681c9034603244c987130eaa07ec2ca870f21fa16b42608cd708e200e4036839505e20ffc03880e70b2a004a008c9930e1e43f40e481a301921c4c3aa81fb0b5a11c401c806d0022017c00685950982335c846870d217a016c2c184e716660cdc08880b50026016c0d18471039200e403689930e1a1c3c84690fd0b5a0324389875503f600442738337022202d402f800d0b2a1304073c9a91ec9004e4d48132802301f400681c9034603244c987130eaa07ec38790fd0b5a335c38a87750e0e423438690b508e200e4036810f021a0444009801101ce03b4075851d21f23ad4261824502760ffc1788637233213ac2c1812f06d60d9c3598a5a825f42d4135812e8277321415b412f825e04ec364862f0bf904ee33a86ab0c5e17ea097c62d0b8e1b2c35b8680821f07240d180c913261c4c3aa812f00be003438790fd0b5a335c84687590e1a11c401c806d00b602d41ff80710276446415b8237021d04ee262813505aa04cc765815b05123d5a099cf7102b63b4a087c10f00260424229410f80fa04cc08740b580fa03240d18039056a0bc405a8345026a042419384c50267110c37e405f80fa00340e481a30192264c38790fd0b5a42343868471007201b402d805f056a0bc409a80b5066e18dc2628443026604341b68327068904ce0848015135502d6087811101d60d1202fc1c9034611c401c806d07f20acc02f812f000e3d8c24c849f1ebe30547ae405f8072068c0e4806d08e20ffc1fc82b3000e017a038c1c9034603244c987130eaa07ec38690bd007201b459987730b060f4c1ca405f80be01f40e481a30192264c389875503f61c3405a803900da12243d583cf0b02466202fc07d0346264c38790fd0b5a1304389875519ae0724064870d00b601c416a805f106e04d4275813302b63da48128f6c82673b3c8128ecc80e307240d180c91326)) (q (ReplayFast.packedGroup 6 0xa6c27e80d900db1b9c00c806c810300d4005801905420a6c00c86e702ce01ac27e80d900db0b2c239406b8d42026c00785410d4a009430a8ef908e6404428f80ad0a3900e61758658806b002c01a8c1f19c635cc03980aa806b00d40368c1f0136002c00c8d1b19c6332c1508d7b02b60b4c2778039191500d601a8c1f001600641ba800f00321a8c3528d1b19c60a6c393806b08ca136c2608423189d01b635086a51aea00ee2d28562806b307c040803b00160064150816d0032346c6a280350a821ba437086a10d4a1b9c353841f1996071c1fd816700da11840cd86cb10d5026e35086a50b6a158a040c00b19c500ee040800b001e026c6b9800f00321a8c35280ab1802302460782d100c2123c6068465099a136c2608c1317ce139401d80cb056a1d7c0e381d517ea1cac60d40ab801e006435186a5093a125c6a58d0d08ca136c26084231889026e5fc8cdb092e337a026c00f0d4a01344774081983e35cc039c00f182a031202ac23f129d002e00580551e02020414286a10d061a1c309807317ba1954046ccf31f7901ce040800b050a1a0c34380551e02184c113400b801e01cc040800f011a002c60f80c501821a1c34182850136183c245409b806e056c64580718032346c68082cf019e016c1cf816d075e20dc8618ccb1a8a1c340e2881b00e235d427390231ad9002e0468081001e006435186a1093e001424d809b050a17b460b8bfd02b62fbc1cf894902da0ebc5f58bf50016071460482ed01562d1c1fa40ad88962682055c6a30d4e165480b9023007a304c05682c317cd02360408c0d1aaa026c1d7808c81371a8c34386830d420014142860e811b003c0628d4f050a056c63f80191a1633bc167800f018a353c02d80cf073e25240b6883718ce32fc69b899310361c346a89023026a3532040c081180a348c02a8d311e023494042c499001d02066028d3100f7127c007401f80d6003a00cc6e90d461b9c353801905c2007c03d9017011a1e743368e950726020414e82c50079020603d80190dd21b9c33682e10f3a3a541c980e3075e0b04182407b803e020400c86a30d0e1a0c35086130cda001200fc07b003d020603d80b4803301ec00c801f85160a2460240198102122c040801f001e1a8c3508019000a33cc1878bdd0c52248a00cc0b3003201ec0128c1e8033020403d86a117ba122c00c40818d0e1a0c3078e290dce01ec37486a30d421a941458c1f004a45ec1c984650972303203dc07b0dce1ba40428393058201ec37386e9010a0e4c80b80810d461a9c01e809a810b3abc00786a30d4a1194062801f0d420c3c0558085120a0e3448840ab803e003c35186a10d4a23cc47c88f51bb623da051cd2309b630f203dc01f001e1a8c352806b08ca130403d84db022a313a03dc6a30d4a1194260801f001e126426d8115188901ae035806f816e01ba00fc00f0d461a1c34186a50d4e0acc00f803d052237b41418edd06b601ca00fc2b3014602340559017182a122c00f809b17ce303400786a10d4a307c24d8c170ac6263403d83af1809026e0559017003e122c60a80e3001e1a8435280b9018a03042b185a50b6a034424f8c4f1aea026c66540d18d4a1a8400780c50182158c2da85a501c6310c65f8d510137026c4c681c903361d2403d40c589423c7a060cd4f017b127c6b940b9806e00d466c40ab811a003c05590e900e701cc05bc0b70882303a05bc49109323032055cc4f188a12645f3408d85160a5405586830d0e184c35186a1011a34c2055c28b0d0e1a0c2458fd70c1d028e15980ab0172003c35186870d061a8435280b70146352c24f849b181e357414585630c2600142788198817302ac6b180b785b6405c01582aa8157003c05584990926028c6aa40ab815602d660f80b3852a34c2055c00f092a124423780810dd21a8c34386830d421a9435380a3181a33646a7828b0ac605942da861319de319c0df8cbf0be6068c41f40a385b61a9415f82aa811b00140128bdd0cda33ca042c23d004a3c4203dc3570d0e1a0c0718413128a0c7a00ccbfd181e17e4611400f803217fc007807b024e006203dc00f002a0234572808501461fbc4ce8ac7169e0d6403d8019074209f439f80030a82088c3e790cf04de113c222810900ea1d72051c00f010a00641d0873f0a820e9a046c0bd001f006404287c314da005400c800f15ee12f4042400f92ca274c1918345010a2594046887d0146003c57289d3122a0e5a051c65d09f1003e4e98323010a003c6c7408d93a60c8c00c8ca906fa2ad2042caed00f702144e986b300f62bcc2e1801512ca00640af850312ea2ad42828ac480f721f404289d300f62b940468af7003200544b28d8906122ad2046c4f315e501ee03d8af30032001c04289d30d6621f42e1832321d61a0465481050a062ad4194855b09f102161ac80c10bda00646f78af7016e1544330407b802a2592007c01512ca003c53686eb00321b7403d8ae51ce62bdc37185e911e20214051887d011a3f4c51340a3803238642ff8ada811b01ec57280190dc61b7437585e90bfe005a042c0c100f701ec4788aa90dc6021203dc64500321b743758d4100f613e2042cdd9003101ee2ff8018801f01ec0078019010a1f0c1d8808d15ee04b4051864115ca10b41f280b717ad028e03d808d00320ec480784f8810b) (q (ReplayFast.packedGroup 6 0x2972078c123172903b60918bbe81d7048c50640e782462daa072c123145d036609188de81af048c51a40d58246218a069c1231175034609188c0819f048c44a40cd8246081476c8bd28197048c5f140c98c3a003a062c1f501832b4400840838246005418c80bd061602bc0418bd3047e2dac007844b01c902be09189348107048c18c8b6b010616242e48015015e02f2041c123063216243248ee5002a02f41858317020a042c45d820f0106096c14880d48107470c75986eb0c82020a05ec123136102460328091061e1402035c45700d502e61798cc2816f111c00740b58a8a003a059cd43001d02b637c8215084102ae34b8a1080d7117c0904049866a1b640648f06808301245b58041020a042c6c188ba80831b640208b6b177e40245ca40418c8a15cc035400980824532000c001001102a600087f281470004129409b800210ea047c0010ce10236000822081030004219407d80023daa039c0010fa901c60008aa280df000407a406d80022282035c00122b1016e0008c5480ab000434f404d93620c9452e4049802a26c2021cd61072500f62ec81e70aba0ebc880403b8c42003a01bc23f08d900d6224800e804b062c10181ba804743ac1d287948043064461c401f8896003a00cc1f50b39002e08d85cb0b9a118c06640018032000400586a30d421a94010801f0046012450a8e29051a023c0468bdc80470084000800b0d461a1c34186a1004a008c00240258042002c007801900021a1c3418d55091e358c2458023851a183a010c00f0032008469284951a610086007801900aa348c24d8d308033000400c86e10dce19cc010800b02b2000400586a30d0e1a0c35080228043000400586a30d0e1a0c3508021003e008e6b980050c1e0a34695401f8002007a010c0210002002c00c86e10dce19cc06e86fe8043008400080190dce1b84339800b0dd205bc0b485bb0e590086011800b004205d400080190dce1b84339800b01ba1a8c34386830d4234c4002860f00d613f2011c00b02ca34aa010c16b1a55000601286a10d4a2dac011800b006a1b9c00c800105960ebc1cf828d01a60acc0b1815702de016c00780250dd21a8c37086a10d4a02dc6638d13190e33e41af8d3f13de0fb42dd8edb0042185471640358526002a000c00b004605bc00780250d461a843528001006a2494482844b016e00ec6a7403580b6002c01181630dd2000489181b9075e0e7c02180d3013e05bc00780250c921a843528037006a00f402680b709e23be40548b66807b0fb401e4037801e337c01b8ce31e2613c42a28ef88003002c011816302de016c00780250dd21a8435281bf00de00040368cb1186a337c0d182311e2501b6005802302c6016c37481bf004a01b40b7806f001e1a8435286a7047e0e7c1d7897d109e253c61683ed016e00f2000c01918b2317415a800080df003c35086a50d4e24141ce8c690a8a244202dc02302d2002a01ec0191a7e344c1fd8cc6804b0094007803d0046002c0b78d72807b1534789403b8d461a9478d40239a62008c350800f0d4a00ec6928495015900ee01186a1001e1a9402a8d23093602b2011c6a30dce1ba400580dd007613f4260800f0b2a1a1c34186e10d4234c4002803d1a46028c0248f011a4a184c24a82eb1a56030c0b2809b038203e40118cb8807b1a8401d86a31a62001400580dd09fa003c00c86e90dce1a9c2488d250c120a6480b8393058600f201dc6a30d421a94278800f1a621194691802504ad007e00c8f148017007c037805b001613c401d401f803e01cc02d406f987e007a02dc01f0a82003c02d8c0d0166307a02dc01f00161a8c35086a508ca13c43e5401f803e01f460b401f80de007c03e8c151a9d007e007800b003e13c43dc80bc803f007c88b805a80df01bc01dc00f0d461a94232803b1b3901be038806f001d01f6352803b803e1a8401d40718982006435186a50d4e01c468684db188a045415982b50b3e336a038c00b09e21a9400784990f6635ca00fc00b0d461a843528081001e007c0388d9d08ca13c43e58d5d09320b7a02dc6a30d4a119402d800e80e3007c0078081182a016e06280c0806f30fc66f401f8d4a1a8c00f86a100160fdc232401f815605b405a800f0102002c00f849f0f72332c35286a30d42003c27882570b2a127c249803700321b8437386731ac6056c645852b033604941428070803f1a8435283f70d421a942b1801f00b6139c8128d4c80b705b465f801f09ee0064685805b0cba02e46ab807d1a6e0bb406181e1193e408c6a6856714ca059c63340b980321b843738bac816b02046ba80191a2e003c35186a50932127c6af8d511f7210ac2328c4b1bda130405a40b78a8a3c4a05ac42319c102ae040800b0d421a9405587cb0016020405586a10d4a02b62b18d2a81571a8c35284f108ca003c691849f1a61020660d808117de02ac60b85391e2502ae35086a50ac602ac352800b0d42158c27886a308ca303425c800f0a8211bc01284a48157002c35186a509e2003c23280b7183d020660286e90dc21a84352815b02a6305c2dd87ca80ab1a9435184650dd21b9c02a406d8d461a8435289a116ad01567dc8392806b1a8c35086a700aa2a2a005c081006a002c00c800f053602ac05980ad09b601b2059c49b093e305a056cc0d0942353a055c00b0032) (ReplayFast.packedGroup 6 0x5cc01d800e805704bc243400d887e1492001c3a317b21aec0938dd90dde000c702800d1f1205e47c084f90982136c0588f6300563c9c0188f6300563c9c14f825504f23322018c3fd01520a7c19a915a805739e415a834c801b376437786e50dc62f6401140039bb21bbc37286e31a0615045ec812707463e345a385910006008c6fe8f8709f201ec7be84cd1f06139c26d8e77018e00c42608c2f01623c3c7af81c9014e003408a82f100fd008e02184f880072f646ec86ef09f213041d18b470b22340c0ba80851bf6380c26d84cd1b1637fc0118003171a00ac29e87f11b660bf40a781550e4636842d68dca800717bc2f98e070072000a015c3811719008e237827f16e500860088023004a1b64024817d004200ac046804101a603fc07681a5019e0112020c0230db200ac046805a805701240be80cb100203d2010c015004a02f402080bd0042048c06585c100461b6412f802b0212016454040498196008c027802102461b643de918f017a012412f802b012d01260118025009e1ef405e83c9064201141a34041808a0492011c04901ee010406580eb002a03c401280ff01a6008409180bd0046031407640498042009409180ff01a603e4065835914ea36ac0a5864d0c9e09f473383cb07fe100417b81ef00be0e7c0014041802a00840918025017a039c022801f17e1008605180210a2a014c0204021804a034c01080e68083039c00a80bd01f2032c1a08041009202266d5815e8083037c01280bd01a6039c075832301e2032c0928865020a08d404e80f50022010428684ad0b7a3f9c04481a119a1037e01280bd01be034a092d0eb01d5019e1a0813100ce219208bd0eb0682011202ec34100ba045c0088507028a147a06bc235047e2c740914045808a039a06acf7302f23dd205fc035226902863fd80ca8137032c05081b8812b12ac091407381aa042c06b40178aea005c03980ed15861662039c57901cd005e2ba8150801700b400b80110016039c2838005019603ac00a80bd10ca0c8c11a9113031100b605f8004802f0cd400b83c90796064c6e28198802f00540be8017005a0e1c002402d831a062c0be800b01ce004401280050db201cc1d580bf07661bec65d84a7012a00b415381ac80e705f400a8017804a01cc36c80170136032c008800b01ce141c0c98fe7025204b40c78124801700140ce8235004a179434d800a833b1b640ce809b030d0676002812b032603fc7e680f8833708fc051419981f20dbc07f4005830e005405e8123032608fc00280cd01ea00d42364071825e11aa002c193024600140758dd10145001619a801500e21b6404d8193024602f407f80f910c237441b780051b3e03aa0cbc2f5025e199a066c6e3004a03320cac3c902fa20040084193804a02ba0c7c2f52232048c0c7819182be36ac065418f9b923f320c3c025002d04262868187095a15ac1ee857f0211061e1ee8130800315ec04c8645054a1b640dd857d078e000451240978b8232f4256809680d7000445f4025804a061c008818b030a048c06585c1031e01aa0c3c025030a048c00880cb0b82061c035418f854606b2020c0f101ee31f2012c169011e009437d8f53008106160088c390196100c21f81848313470c0af40258546009417f4187842206ea050c17d1255027e0508213013d050e00f8122807b02f4057823f030d00be88d803d005e005402240ab803e40ba022c0bd0216034a01ec03d01cd00be08289bb015a15d410a81b9005e1a34842804503c244fc3a080aa805f050c08289bb0aea02b404d84df0d5200ba0c3c2b7015d00f62ec8105007a164a0abc5c10bb6451c0978156830b38d407a4183902a14020bfc15f0192048a0bdc0ed0afe03c2007c4a3001d05e6249800e82ef125400741758922003a0b9c477001d04e62a4800e825f189c00740ab8db202aa029c00700a504ae00380be812b190404a40df9b1203aa067c1052285028e00a80bc812f04ac4b8813080cf04b411f812e80b70054015404f861e0f14033805b07960cb402781bb012d013e07a800f002a013c091844901963b8c31f88d30595025e07680ff2082034a035d0d701e9019e187801d0246028c0658eef01bd016e0ed80e114310166076806b07f2011e0a8800f008e15242cc40479502006609c8019019d00ae02c80cb024601ac2bb86d90c7e05442c5831100ce025c656805b02e6009c0158229008d05ce2bb89b30a5a15042cc80ec80cf15dc36c863f040e016c033406b8c7e15e40b4809902e61b642c583110e8e016c08e806a82e705a40b6c0f302d7002405e4169819603c400881510a1a3fbc07a416790c2048a031c1f500c5048e0918bd28083048c020404d82460132034c12300d10176091805c81ef048c07b416582460e72025c1230095057e0918bdc82bb048c1c2415b82460f520abc1230d11054e091827482a3048c10b414d824629620a5c1230b110526091886a828b048c778414182461f3209ec123107104ee0918a3c8273048c5bf41358246284a099c123150d04c609189dc825f048c47c412d824625aa095c123161504a60918a6e824b048c59341218246229a08fc123129d046e09189468233048c4be41178246279a088c1231209043e091891e821b048c4704109824627ea07fc123153103e60918be481eb048c59540f38246)))) (q (q (ReplayFast.packedGroup 6 0x25fc019843f004a00544d18037800a442434789f8806b446c0024033800a35f42a08015205e262a012c005004a00c66f78032805b00140ff848b1f11009600280150032446c4ce8025008625fa012c015003225ec00f8005003200544bd8987004311fc6be401d9f1a001200ccd110009005e00286b9221a14447004011968e30bc03b400d800a1b943e8400b82723e12004cb8d161a02fc5c44005801a03b400a8005002e002c01680090042034c07980bd0aba097407a80410a0600440c080ca802f00140c2800a801b002c0028185005a1654023400b802a00b407f8011000a002c00e812b02f6005c002812b003a0062005c00d015e03e400580f101ea0dbc1e5850d01963f9c0be8ae90639005e002801d01da034c09c83c0801b005c002400b800a03cc005801d01e205ec095850d22d2034a005c0f3000a02f47e9911d01d608d409b8044800b00b4006800b01e203b409c8015017a16840258005183a03ca005c037004a05fc091812f005a008428b800b006a016c07c400b801603d2012c031001a00440bd80250246175c07880ed027214fa018c00b009900360188009001a00dc00583cb154e097a01bc0af0196028c005812301ea00d43f64031801a002442a8037002a00c405e4037802a02f4091803d005a0084005803f00ce00d401b403f824600f4004857102ce05fc0d384b0807b00b401080ae801b00b40068021000a00fc027400d802a0034029803d00924472029c04f024603440cb89ae807b002c09180d901ca053401a919e801b002405e80930016013c09180d3020e04f407a80f301f200d488e8053017200f411d824107a2004425484c4801700b4005800d01e203b402580c0801b028c008800b001a00b401080d3129603ca018c04f01a6014c079400d802a02f406584f1015e048c11f800902ae00341a5400b8016028a012c025000a028c0188057068205b202bc169001200940498031804a001407980af012a028a012c015005a03fc0698025017a00c402c805680b719ec11a80a080b300b4010911d00a608d428b867b02b9015e012802d004203ca018c02d004a00840278015017a034c0798123005a11bc07880f90172014c1e5851707a20e7c7ac803080a703a4200404f805a03fa020c951001100fe00a80d30246010407c403180c2057c2d3847b08f200fa012c0250062048a026c0f5006a048a018c0f5009200d40184049815e066c09140318142048a012c049004a00c4024c177024604bc01680f909e2012c2d080ec807f11ac11d8241007a041c045403188de00b4010815302be00c41e58517073e3d62018c46f02a6057c00480311ef20acc260803f009238440bc81151cfa32b47cd40498aee05bc0b18270807f0acc2bb84c104ee0a341428e1100ae04544d985271cf900c6016802102460fbc5b6827d07e6184446180cb044a19ea006c105001900b600483ad01e200440bd80ed02721662012c0150246032c05e804921bd005e08180098146002406983410059002601f802501e600fc004803f0062197400b80ad09f100fe00b803f12c60bbc0418665006100fe07380ed007e01342e480171bee2fcc082804f04b6014c2f1843f205e03c2029c20f075e1b8c3758641013e06fa027c20f075e470c75986eb0c820b1c1cd404d832200c2022c14b02b500fe026803100e2048a018c031075e005a018c04f007e011405182350061013e07c8017008a028c1ef8f17022e0172022c0171c3e03e201fc01701f23c5c00b80f91756048c00a803f02320cb4088823f0f96158c792403f81f2005c5d58123003e01143e5902f007d011607c8f17002d00fe07c80171756048c00f832d1c3e005418c852302ca0d8428e8487007e08fc11c86770cfe1424285817f028201d414c83130e7a099c1b4811a808737dc015c01f005500f617b81f10809005e00b803d01a5010605e80a5015d00f600a802d81ce03c405e83891211005e00b802d008203fc07380f5008602bc065836f079600f40798335032900f607f8043015e032c17a8015017a00f403481228087032c021812315b20222021c12f1075002e0218123009244740054043802a05ac0054041802a002c0b58015005a02bc05e819101fe035c7e6400b801603ca01cc03b1f1100b601680f88017033400540178072002c06681870146005c07380f5024a0844082809a807303fc28b80f30146005c19c402d807200b407380f1205e150c076403981ce005405e802d007236c48a680d3020a232c3b44039803a00b40798db1000a034a016c0150072047c016810d004204d402081492299010600a8039005a0434010811f14fa013c0298128805b00e400a811f087e01040168135008a4472020c015007229f40a48a8120120104099403981ce028c01c802d0086013c07a80538c7e10fc22681230bd63bdc079404f8806050a021c0150072010c016804f008203ba027c43f046a3cac026c123009308fc0574043815e16540c3843f0086011611a823f1e56048a021c04d068900e602180e7009210fc0578015008a02f401c80d2809301040734045802a2674090810f1be2329c09182351e55010e0738021002a02f4021804500e6402409d4045802a02f48a680150089010e0108015017a010c022914c80872934020c01d028500e6085806280634474039834a801f) (ReplayFast.packedGroup 5 0xc403184f90032018c01880bb000a008c000830d0a01000604c8041006e1b9436d86e300160054032811d007240440008113067e01aa01cc16111cd008e0318031017600945a38041006e1b94371802300ae030c00a80dd01c201440b8402581c600e200cc0630016150400a804d00322f4402980248033013c026800b0a82006401a85a103ea22ba029c01f117230ac4d740198016150401580191119013e018800c809b00bc00540499f023df40428dfa808f03546fc4031808a002e029804d008e00c4026803d02e60124026803d008e122c005800c809b0164026804e80b3011c245805900b604043f08177122d016e071804e80b3012402d8c2e80af01042e2400f80ae007c02c4005801e060a001c0030009001e00380048027004c002406383fe0012030c4b30009017e886800480bb4134002405b9096001202cc00f14a1015e0078a3680a7340c002404f9b360012026c00f1029012e007838e80931b5c00240478e7e0012022c5610009010e35d800480831ae4002403f8dde001201ec00f150100ee0078a7c8073003c18f40378da2001201ac00f151900c60078a90805f157c00240258032222200ec3b500090036002800d0dde001c5d8801d01921f1c5db401d800a00341848005003a00340038bb1169e007c00a899d0dde37bc4fe8dd1124201b41da813f1f0100760078005001a37bc1a883ef010d003600a8bbd001a00745de8b4f004a00bc21f8eff080619044909137176e00ec0078bbd1512198c3258bb8805f2d3c5c080b5205d00965a78bbd1762007c0979147177100764ce88a9003a00640858bf3016a2e02006c0050abe2e041be83b5176e00340b98038801b00347fe833c803b00141be8bb7177a00ec5cb8bb88033003c59b8019003a2d3a010c17301923e2200ec1390f6e29f200cc5ff0009003e00283b1001e008400f80b7087e00bc00c801d002a00941d4900917110096002801d004a35f42a080371102242458640218062006401e802116be00ec1588660804300c401a400f801e0064010803116d100d600c8b68801f00640108b37000a008400c803d1afa15040078b5e804300d400e88970042001201ac005004a35f42a08c2a805f00fc01a8031005e10fc01b84f8805f001401a8019169e00bc60c8d7c807f001401a8019169e00bc6be8541007d00c60188004807f02cc291801f16f100be017801d004a00645a7810b115100ce6d08ea1010a3a9200ec20f1c3e007401a84f8803b001470f911b168e0014379911b011e007419d4025804a005400c803312fd009600a8019004a02dc4bf4025802a00944b6403d8f860012012c0150032)) (q (ReplayFast.packedGroup 4 0x2d7c06d801f001a0122007c0050002002c0ac814f00c6122c019802f000e00545c48bc7075205cc0068f891bfa01ec024400d8002002c0a78155205606dc0028159005e018c00380151f4e119416e9011100d00160058045168e02ec006800513aa0a7a006c001001a0ba4025400d801600040a78045000a0044000800b001a010401b86db005e0014013801b005203ec07e8dd3010201542e487710092003c023400d80160004022800d028e009c05d8280801b002c0228b46800b00040ac800a8003004c000800700620034020805f0b92005c36d8004801b003403c80010062001c280400d8002004c12a8007006202ec006401380020064009884905ba001c018872c8033000401880070c8213e2006c0250ec5001613d828709f22d1c1a9806f145605c2000c03500460004005800517120324006803f005e002659b89f3003e002c2a08dd11a66244c004807d1856225a006c541005e2cdc0158b92800b002c017800b0a82001450080ab13d10016018802302e6006401a800d000a2d640648dd1120e03040fa888d005a2da44148235012213e2002c0350a0a0c8c011800522262f3201ac00b0a8200544d1802f12fe02ac4c540238002002c2a08bc7005e2d7c0558b8c803300f40058541006a00bc055803a800b002c2a080aa8003) (q (ReplayFast.packedGroup 1 0x10c02e872d000600060028063000e00fc0058015091600bc007800101920084004898a8003003c0028001001605640a78063091600cc0178015134e) (ReplayFast.packedGroup 0 0x7400080610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33707 : (runProg 6 (evenMask 217) (s33707,get4 s33707 0) p33707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h100 h103 h104 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4554 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R (R Z5498 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5986,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,(R Z6844 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z247,(R (R Z5011 u63 63) u127 127),Z247,Z247⟩,⟨Z969,(R (R (R Z5624 u63 63) u107 107) u127 127),Z969,Z969⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7013,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z431 65),Z5272,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5715,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6442 u116 116),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3319,Z7404,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z5382 u107 107) u109 109),Z609,Z609⟩,⟨Z1381,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1381,Z1381⟩,⟨Z2403,Z6714,Z2403,Z2403⟩,⟨Z3641,(R (R Z7746 u28 28) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4650,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5527 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u94 94),(R Z6024 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2672,Z6863,Z2672,Z2672⟩⟩,⟨⟨(R Z298 u69 69),Z5036,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5661 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5297 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,(R (R Z5746 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6536 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7484 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z657,Z5406,Z657,Z657⟩,⟨(R u84 Z1429 84),(R Z5829 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6738 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3757,Z7781,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z884,(R Z5560 u109 109),Z884,Z884⟩,⟨Z1713,Z6068,Z1713,Z1713⟩,⟨(R u126 Z2815 126),Z6890,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z5206,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1105 85),(R (R Z5677 u100 100) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨Z3071,(R Z7200 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z520 76),Z5322,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,(R Z5765 u109 109),Z1288,Z1288⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z5444 u100 100),Z705,Z705⟩,⟨(R u85 Z1484 85),(R Z5853 u117 117),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u57 Z2512 57),Z6772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4098,(R Z7832 u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R Z5589 u100 100) u107 107),Z909,Z909⟩,⟨Z1757,(R Z6130 u28 28),Z1757,Z1757⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6936 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5245,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5695 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z6390,Z1969,Z1969⟩,⟨(R u126 Z3200 126),(R Z7276 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5360 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1359,(R Z5783 u117 117),Z1359,Z1359⟩,⟨(R u76 Z2287 76),Z6644,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1581,Z1581⟩,⟨Z2605,(R Z6804 u116 116),Z2605,Z2605⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4590 u107 107) u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1638,Z5994,Z1638,Z1638⟩,⟨Z2658,Z6848,Z2658,Z2658⟩⟩,⟨⟨Z270,Z5018,Z270,Z270⟩,⟨(R u84 Z1001 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6224,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),(R Z7020 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,(R Z5278 u107 107),Z450,Z450⟩,⟨Z1217,(R Z5722 u107 107),Z1217,Z1217⟩,⟨(R u57 Z2091 57),Z6500,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,(R Z7421 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z626,(R Z5388 u107 107),Z626,Z626⟩,⟨Z1390,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨(R Z2426 u63 63),Z6720,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3647,(R (R Z7752 u28 28) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5533 u107 107),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z6868,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5041 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5665 u100 100),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1873,Z6280,Z1873,Z1873⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z482 76),Z5304,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1245 57),(R (R Z5751 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2177,(R Z6548 u28 28),Z2177,Z2177⟩,⟨Z3385,Z7548,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5413 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2488 104),Z6744,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4946,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z5566,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨Z2825,Z6894,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z5212,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R (R Z5682 u100 100) u109 109),Z1121,Z1121⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6340,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7225 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5326 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5769,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2247,Z6600,Z2247,Z2247⟩,⟨Z3443,Z7609,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R Z5448 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1496 u94 94),(R Z5857 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2535 121),Z6782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4266 u100 100),(R Z7851 u116 116),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z5595 u100 100),Z928,Z928⟩,⟨(R Z1761 u100 100),Z6154,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u104 Z2907 104),(R Z6944 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5253 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5699 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z7297 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5364 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5787 u63 63) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2313,Z6652,Z2313,Z2313⟩,⟨Z3547,Z7714,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5472 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5956,Z1590,Z1590⟩,⟨Z2611,Z6812,Z2611,Z2611⟩,(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4610 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R Z5517 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1642,Z6004,Z1642,Z1642⟩,⟨(R Z2662 u116 116),(R Z6854 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z289,(R Z5023 u107 107),Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R Z5646 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,Z6234,Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z7051 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z466 u12 12),(R Z5283 u107 107),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1222,(R Z5730 u109 109),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7449 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5393 u109 109) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1421,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1421,Z1421⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6725,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3663,(R Z7765 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z854 65) 85),Z5544,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u65 Z1695 65),Z6042,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,(R Z6879 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),Z5048,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z5669 u100 100),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨Z1885,Z6294,Z1885,Z1885⟩,⟨(R u57 Z3032 57),(R Z7156 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,Z5310,Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5755 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R (R Z6562 u28 28) u116 116),Z2186,Z2186⟩,⟨Z3412,Z7584,Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R Z5417 u63 63) u127 127),Z683,Z683⟩,⟨(R u84 Z1438 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2495 104),Z6751,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3868,(R Z7813 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4951 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z5576 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,Z6100,Z1734,Z1734⟩,⟨Z2837,(R Z6899 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),Z5217,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5687 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1953 104),Z6352,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z3119 u116 116),Z7244,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5351 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1337 u94 94),Z5774,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z6618,Z2254,Z2254⟩,⟨Z3470,(R Z7616 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),(R Z5452 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R (R Z5861 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6786,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4318⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4993 u100 100) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z5607 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,Z6176,Z1767,Z1767⟩,⟨(R u104 Z2924 104),(R Z6969 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R (R Z5703 u100 100) u117 117),Z1184,Z1184⟩,⟨(R u104 Z2070 104),Z6420,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3302 126),(R Z7305 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5374 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z6672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,Z7729,Z3609,Z3609⟩⟩,⟨⟨Z772,(R Z5479 u107 107),Z772,Z772⟩,⟨(R Z1602 u127 127),Z5964,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2620,Z6832,Z2620,Z2620⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4626 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R (R Z5523 u100 100) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1653 u94 94),Z6016,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2667,Z6859,Z2667,Z2667⟩⟩,⟨⟨Z293,(R Z5030 u109 109),Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5652 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R u121 Z2961 121),Z7088,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R (R (R Z5291 u63 63) u109 109) u127 127),Z472,Z472⟩,⟨(R u84 Z1226 84),Z5738,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2145,Z6524,Z2145,Z2145⟩,⟨Z3372,Z7461,Z3372,Z3372⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5399 u117 117),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u84 Z1425 84),(R (R Z5819 u109 109) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6731,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3729,Z7769,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4729 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z871,(R Z5552 u107 107),Z871,Z871⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6885,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5055 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5673 u100 100) u107 107),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6310 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7172 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),Z5316,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5761 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6572,Z2196,Z2196⟩,⟨Z3420,(R Z7591 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z701 u94 94),(R Z5431 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1459,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R u104 Z2500 104),Z6760,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3955,Z7827,Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z88,Z4961,Z88,Z88⟩,⟨(R u84 Z905 84),Z5584,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z6114,Z1744,Z1744⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6922 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5221 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1149 7),(R Z5691 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1962 104),Z6370,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7268,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5355 u100 100) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,(R (R Z5778 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2268 u12 12),Z6628,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3489,(R Z7630 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),Z5459,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u63 63),Z5866,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6792,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4350⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4999 u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z948 84),(R Z5613 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,Z6192,Z1779,Z1779⟩,⟨(R u57 Z2941 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6434,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3306 126),(R Z7355 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z597 76),(R Z5378 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1375,(R Z5796 u107 107),Z1375,Z1375⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,(R (R Z7739 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z779 u12 12),(R Z5490 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4562,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R Z5499 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5988,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2655,(R Z6845 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z267,(R Z5012 u107 107),Z267,Z267⟩,⟨(R u84 Z997 84),(R Z5626 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1790,Z6208,Z1790,Z1790⟩,⟨(R u121 Z2949 121),(R Z7014 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z5273 u117 117),Z436,Z436⟩,⟨Z1212,(R (R Z5716 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2083,(R Z6444 u116 116),Z2083,Z2083⟩,⟨Z3321,(R Z7409 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z5383 u107 107),Z620,Z620⟩,⟨Z1386,(R Z5802 u107 107),Z1386,Z1386⟩,⟨Z2406,Z6715,Z2406,Z2406⟩,⟨Z3642,(R Z7748 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z5529 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨Z2674,Z6865,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),Z5037,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 Z1051 85),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R (R Z1839 u40 40) u164 164),Z6266,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z5298,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5748 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6538 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7491 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z663,(R (R Z5407 u63 63) u127 127),Z663,Z663⟩,⟨(R u76 Z1430 76),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2482 104),Z6740,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3765,(R Z7794 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4936 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5562 u109 109) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1717,Z6070,Z1717,Z1717⟩,⟨(R u126 Z2816 126),(R Z6891 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z5207 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u85 Z1108 85),(R (R Z5678 u100 100) u107 107),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨Z3079,Z7216,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z522 76),(R Z5323 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1296,(R Z5766 u109 109),Z1296,Z1296⟩,⟨Z2243,Z6592,Z2243,Z2243⟩,⟨Z3428,Z7598,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5445 u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5854,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4102,Z7837,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4977,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z5591 u100 100),Z910,Z910⟩,⟨Z1758,(R Z6132 u28 28),Z1758,Z1758⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6938,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5248 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5696 u100 100),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z1975,(R Z6394 u116 116),Z1975,Z1975⟩,⟨(R u126 Z3201 126),(R Z7288 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5361 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1360,(R Z5784 u117 117),Z1360,Z1360⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6646 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3505,(R (R Z7695 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z5468,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1582,Z1582⟩,⟨(R Z2607 u116 116),(R Z6808 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4594 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R Z5507 u63 63) u127 127),Z794,Z794⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨Z2659,Z6849,Z2659,Z2659⟩⟩,⟨⟨Z271,Z5019,Z271,Z271⟩,⟨(R u84 Z1002 84),Z5641,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6226 u116 116),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2953 121),Z7021,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R Z5279 u107 107),Z459,Z459⟩,⟨(R u84 Z1219 84),(R Z5723 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2093 57),Z6502,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z7437,Z3326,Z3326⟩⟩,⟨⟨Z628,(R (R (R Z5389 u63 63) u107 107) u127 127),Z628,Z628⟩,⟨Z1391,(R Z5808 u107 107),Z1391,Z1391⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R Z6721 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3649,(R Z7753 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4682,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5535,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6036,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6870,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z309 7),Z5042,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R Z5666 u100 100),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨Z1876,Z6284,Z1876,Z1876⟩,⟨(R u57 Z3020 57),(R Z7150 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R (R Z5306 u63 63) u127 127),Z483,Z483⟩,⟨(R u57 Z1248 57),(R (R Z5752 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z6554 u28 28),Z2180,Z2180⟩,⟨Z3386,(R Z7550 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R (R Z5414 u63 63) u117 117) u127 127),Z679,Z679⟩,⟨(R u84 Z1435 84),Z5838,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2489 104),Z6745,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3850,(R Z7801 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z5570,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1726,Z6090,Z1726,Z1726⟩,⟨Z2826,Z6895,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R Z5213 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),(R (R Z5684 u100 100) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6342 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7226,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z574 76),Z5334,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5770 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2248,Z6602,Z2248,Z2248⟩,⟨Z3445,(R Z7610 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R Z5449 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5858 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6783 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4302,(R Z7852 u116 116),Z4302,Z4302⟩⟩⟩,⟨⟨⟨Z141,Z4989,Z141,Z141⟩,⟨(R Z938 u20 20),(R Z5596 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1762 u100 100),(R Z6162 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u104 Z2912 104),(R Z6961 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5254 u100 100) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5700 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),Z7299,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5371,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5788 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6664,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3548,(R Z7716 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z754,(R (R Z5473 u107 107) u109 109),Z754,Z754⟩,⟨Z1591,Z5958,Z1591,Z1591⟩,⟨(R Z2612 u116 116),Z6814,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4614 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,Z5519,Z798,Z798⟩,⟨Z1649,Z6006,Z1649,Z1649⟩,⟨(R Z2663 u116 116),Z6855,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z290,(R Z5026 u107 107),Z290,Z290⟩,⟨(R u84 Z1010 84),(R Z5648 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z6236,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1223,Z1223⟩,⟨(R (R Z2131 u107 107) u109 109),Z6518,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3355,(R (R Z7451 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5395 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u84 Z1422 84),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),Z6727,(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3666,(R (R Z7766 u28 28) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4706 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z856 65) 85),Z5546,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u65 Z1698 65),Z6044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6881 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5050 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5670 u100 100),Z1076,Z1076⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u57 Z3033 57),(R Z7161 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,(R (R Z5311 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1271 121),(R (R Z5757 u107 107) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R (R Z6564 u28 28) u116 116),Z2187,Z2187⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z5419 u100 100),Z689,Z689⟩,⟨(R u76 Z1439 76),Z5844,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2497 104),(R Z6754 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3931,(R Z7815 u116 116),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4954 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),Z5578,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1736,Z6104,Z1736,Z1736⟩,⟨Z2858,Z6900,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),(R Z5218 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5688 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1954 104),Z6360,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3120,Z7247,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z578 76),(R Z5352 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1338,(R Z5775 u117 117),Z1338,Z1338⟩,⟨Z2256,Z6620,Z2256,Z2256⟩,⟨Z3471,(R Z7621 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R (R Z5862 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,Z4319⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4995 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z944 84),Z5610,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,Z6180,Z1768,Z1768⟩,⟨(R Z2926 u116 116),Z6985,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z5258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1191,Z1191⟩,⟨(R u104 Z2071 104),Z6422,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3303 126),Z7321,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z594 76),Z5375,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1370,(R (R Z5793 u107 107) u109 109),Z1370,Z1370⟩,⟨(R u126 Z2388 126),(R Z6694 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z773,(R (R (R Z5480 u63 63) u107 107) u127 127),Z773,Z773⟩,⟨(R Z1603 u127 127),Z5968,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,Z6833,Z2623,Z2623⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4642 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R (R Z5524 u100 100) u109 109),Z804,Z804⟩,⟨(R Z1654 u94 94),Z6018,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2668,Z6860,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5032 u109 109) u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5654 u100 100) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1832,(R Z6256 u28 28),Z1832,Z1832⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,Z5293,Z473,Z473⟩,⟨(R u84 Z1227 84),Z5741,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2151,(R Z6526 u116 116),Z2151,Z2151⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z652,Z5401,Z652,Z652⟩,⟨(R u76 Z1426 76),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6732,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3752,(R Z7774 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,(R Z5553 u107 107),Z873,Z873⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z6886,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5056 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5674 u100 100) u107 107),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6312 u28 28),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z7177,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u12 12),Z5317,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5762 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,⟨Z3422,(R Z7593 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z702 u94 94),Z5437,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z5850,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2503,Z6761,Z2503,Z2503⟩,⟨Z4062,(R Z7828 u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5585 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z6120,Z1746,Z1746⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6924,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z5228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 Z1963 104),Z6374,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3195 126),(R Z7270 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5356 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1352,(R Z5779 u117 117),Z1352,Z1352⟩,⟨Z2280,Z6632,Z2280,Z2280⟩,⟨Z3498,Z7631,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z5461,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u63 63),(R (R Z5867 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6798,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5615,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,(R Z6196 u28 28),Z1782,Z1782⟩,⟨(R u57 Z2945 57),Z7006,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5267 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R Z5708 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6436,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R Z3315 u127 127),(R Z7359 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z598 76),Z5379,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1376,(R (R Z5798 u107 107) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2394 126),(R Z6710 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,(R Z7740 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z780 u12 12),Z5492,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z5976,Z1614,Z1614⟩,⟨(R Z2636 u179 179),(R Z6840 u28 28),(R Z2636 u179 179),(R Z2636 u179 179)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z5500,Z788,Z788⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R (R Z6846 u28 28) u116 116),Z2656,Z2656⟩⟩,⟨⟨Z268,Z5014,Z268,Z268⟩,⟨(R u84 Z998 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6212,Z1791,Z1791⟩,⟨(R u121 Z2950 121),Z7016,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,Z5275,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5718 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),Z6446,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R Z7413 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z5384 u107 107),Z621,Z621⟩,⟨Z1388,(R Z5804 u107 107),Z1388,Z1388⟩,⟨Z2412,Z6716,Z2412,Z2412⟩,⟨Z3644,(R Z7750 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4669 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z5530 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),Z6028,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z6866,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z305 7),(R Z5038 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u85 Z1054 85),(R (R Z5663 u100 100) u107 107),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R Z1843 u40 40) u164 164),Z6268,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z5301,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z6542 u28 28),Z2164,Z2164⟩,⟨Z3382,(R Z7527 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5409,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2485 104),Z6741,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3799,(R Z7796 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4940 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R Z5564 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1720,Z6074,Z1720,Z1720⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z5210 u100 100),Z334,Z334⟩,⟨Z1114,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1114,Z1114⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6328,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7217 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z525 76),Z5324,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,(R Z6594 u116 116),Z2244,Z2244⟩,⟨Z3430,(R Z7603 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5446 u100 100) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u85 Z1487 85),Z5855,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2524 57),Z6775,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4246,(R Z7838 u116 116),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4978 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z5592 u100 100),Z915,Z915⟩,⟨(R Z1759 u100 100),Z6136,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6939,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z387,(R (R Z5249 u100 100) u107 107),Z387,Z387⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1990 7),Z6400,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7290 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1361,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1361,Z1361⟩,⟨Z2308,(R Z6648 u116 116),Z2308,Z2308⟩,⟨Z3545,(R Z7696 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z5469 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R (R Z5872 u63 63) u127 127),Z1584,Z1584⟩,⟨(R Z2608 u116 116),Z6810,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z5508 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨(R Z2660 u116 116),Z6852,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z287,(R (R Z5020 u63 63) u127 127),Z287,Z287⟩,⟨(R u84 Z1004 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6228 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2954 121),(R Z7032 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5281 u107 107) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z7442 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z631,(R Z5390 u109 109),Z631,Z631⟩,⟨Z1392,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),Z6723,(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3651,(R Z7763 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4686,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z5536,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z6038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u20 20),(R Z6872 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z312 7),Z5045,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R Z5667 u100 100),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨Z1879,(R Z6288 u116 116),Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7154,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R Z5308 u117 117),Z484,Z484⟩,⟨(R u121 Z1265 121),(R (R Z5753 u107 107) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2183,(R Z6556 u28 28),Z2183,Z2183⟩,⟨Z3388,(R Z7562 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z680,Z5415,Z680,Z680⟩,⟨(R u76 Z1436 76),(R Z5839 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2490,(R Z6746 u116 116),Z2490,Z2490⟩,⟨Z3854,Z7802,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4948 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5571 u63 63) u127 127),Z897,Z897⟩,⟨Z1729,Z6092,Z1729,Z1729⟩,⟨Z2828,Z6897,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),(R Z5214 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R Z5685 u100 100) u109 109),Z1129,Z1129⟩,⟨(R u104 Z1951 104),(R Z6344 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3116,Z7241,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z575 76),(R Z5336 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1322,Z5772,Z1322,Z1322⟩,⟨Z2250,Z6606,Z2250,Z2250⟩,⟨Z3446,Z7614,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5450 u100 100) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6784,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4305⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4990 u63 63) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1764 u100 100),(R Z6164 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2914 104),Z6963,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5255 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6416,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7300,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5372 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5789 u107 107) u109 109),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6666 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3550,Z7719,Z3550,Z3550⟩⟩,⟨⟨Z758,(R Z5474 u107 107),Z758,Z758⟩,⟨Z1600,Z5960,Z1600,Z1600⟩,⟨Z2613,(R Z6816 u116 116),Z2613,Z2613⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,(R (R Z5520 u63 63) u127 127),Z800,Z800⟩,⟨Z1650,Z6008,Z1650,Z1650⟩,⟨(R Z2664 u116 116),Z6856,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z291,(R Z5027 u107 107),Z291,Z291⟩,⟨(R u84 Z1013 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1826,Z6240,Z1826,Z1826⟩,⟨(R u121 Z2958 121),(R Z7072 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5285 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1224,Z5733,Z1224,Z1224⟩,⟨Z2136,Z6520,Z2136,Z2136⟩,⟨Z3357,Z7454,Z3357,Z3357⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u76 Z1423 76),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2454,Z6728,Z2454,Z2454⟩,⟨Z3670,(R Z7767 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4707 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5549,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z6883 u116 116),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1088,Z1088⟩,⟨Z1893,Z6300,Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z7168 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R Z5312 u63 63) u127 127),Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z5759 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2188,(R Z6568 u28 28),Z2188,Z2188⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z693,Z5426,Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5845,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u104 Z2498 104),Z6756,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3935,Z7819,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4957 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5580 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1738,Z6108,Z1738,Z1738⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6910,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z5219,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R Z6364 u28 28),Z1957,Z1957⟩,⟨(R Z3121 u116 116),(R Z7254 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5353 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1339 u94 94),Z5776,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,(R Z6622 u116 116),Z2259,Z2259⟩,⟨Z3472,(R Z7628 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z5455 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,(R Z5864 u117 117),Z1564,Z1564⟩,⟨Z2576,Z6790,Z2576,Z2576⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4996 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z945 84),Z5611,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z6184,Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5262,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R Z5705 u100 100),Z1197,Z1197⟩,⟨(R u104 Z2072 104),Z6424,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3304 126),(R Z7322 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z595 76),Z5376,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1372,(R (R Z5794 u107 107) u109 109),Z1372,Z1372⟩,⟨(R u126 Z2390 126),(R Z6702 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,(R Z7734 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z774,(R Z5483 u109 109),Z774,Z774⟩,⟨(R Z1604 u127 127),Z5970,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2626,Z6835,Z2626,Z2626⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z5525 u100 100),Z808,Z808⟩,⟨(R Z1655 u94 94),Z6020,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2669,(R Z6861 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R Z295 u69 69),(R Z5034 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5658 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1833,Z6260,Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z7105 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R Z5294 u117 117),Z476,Z476⟩,⟨Z1228,(R (R Z5742 u63 63) u127 127),Z1228,Z1228⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6528 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3375,Z7470,Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z5402 u63 63) u127 127),Z653,Z653⟩,⟨Z1427,(R Z5826 u109 109),Z1427,Z1427⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6733,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3754,Z7778,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4925 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R Z5557 u107 107),Z881,Z881⟩,⟨Z1706,(R Z6062 u28 28),Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z6887,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5196 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5675 u100 100) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6316,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7178 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5319 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5763 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,⟨Z3424,(R Z7594 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5442 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5851 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z6762 u116 116),Z2507,Z2507⟩,⟨(R Z4086 u107 107),(R Z7830 u116 116),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R (R Z5586 u63 63) u127 127),Z907,Z907⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨Z2878,Z6925,Z2878,Z2878⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5229,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1161 71),(R Z5693 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1965 104),Z6380,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3197 126),Z7274,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5357 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1353,Z5780,Z1353,Z1353⟩,⟨(R u76 Z2281 76),Z6638,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,(R Z7689 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z5462,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u63 63),(R (R Z5868 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6799,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5616 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z6200,Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R Z7007 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5268 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,Z5710,Z1206,Z1206⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6438,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩,⟨⟨Z599,Z5380,Z599,Z599⟩,⟨Z1377,(R Z5799 u107 107),Z1377,Z1377⟩,⟨Z2401,(R Z6712 u116 116),Z2401,Z2401⟩,⟨Z3635,(R Z7741 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z782,(R (R Z5493 u63 63) u127 127),Z782,Z782⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5978,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2638 u179 179),(R Z6841 u28 28),(R Z2638 u179 179),(R Z2638 u179 179)⟩,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R (R Z5502 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1637,(R Z5992 u28 28),Z1637,Z1637⟩,⟨Z2657,(R Z6847 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z269,Z5016,Z269,Z269⟩,⟨(R u84 Z999 84),Z5636,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6218,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),Z7018,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z446,(R (R Z5276 u63 63) u127 127),Z446,Z446⟩,⟨(R u84 Z1215 84),(R Z5719 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2089 57),Z6448,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7416,Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z5387 u107 107),Z625,Z625⟩,⟨Z1389,(R Z5805 u107 107),Z1389,Z1389⟩,⟨Z2423,Z6718,Z2423,Z2423⟩,⟨Z3645,(R Z7751 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4670 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z6867 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z306 7),Z5040,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 Z1060 85),(R (R Z5664 u100 100) u109 109),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7145,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5302 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),Z5750,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2173,(R Z6544 u28 28),Z2173,Z2173⟩,⟨Z3384,(R (R Z7529 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5411 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1432 76),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2487,Z6742,Z2487,Z2487⟩,⟨Z3800,Z7797,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4941,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1723,Z6076,Z1723,Z1723⟩,⟨(R Z2821 u117 117),Z6893,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z5211,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R (R Z5680 u100 100) u109 109),Z1118,Z1118⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6334,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7220,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z545 u107 107),Z5325,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5768,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R Z6596 u116 116),Z2245,Z2245⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z5447 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u85 Z1490 85),(R (R Z5856 u63 63) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2530,Z6780,Z2530,Z2530⟩,⟨Z4254,(R Z7849 u116 116),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5593 u100 100),Z917,Z917⟩,⟨(R Z1760 u100 100),Z6138,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6943,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5251 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5698 u100 100) u117 117),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R Z7292 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5363,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5786,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2310,Z6650,Z2310,Z2310⟩,⟨Z3546,(R Z7710 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),Z5471,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z5954,Z1585,Z1585⟩,⟨(R Z2610 u116 116),Z6811,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4603 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z5509 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1641,Z6002,Z1641,Z1641⟩,⟨(R Z2661 u116 116),Z6853,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z288,(R Z5022 u107 107),Z288,Z288⟩,⟨(R u84 Z1007 84),Z5645,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1820,Z6232,Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z7034 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5282 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1221 84),(R (R Z5728 u109 109) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7446 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z637,(R Z5391 u109 109),Z637,Z637⟩,⟨Z1393,(R (R Z5812 u107 107) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6724,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3661,(R (R Z7764 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4689 u63 63) u127 127),Z35,Z35⟩,⟨(R u85 (R u65 Z849 65) 85),Z5540,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u20 20),Z6878,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5046 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R Z5668 u100 100) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨Z1883,Z6292,Z1883,Z1883⟩,⟨(R u57 Z3022 57),Z7155,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R (R (R Z5309 u63 63) u117 117) u127 127),Z485,Z485⟩,⟨(R u121 Z1268 121),(R Z5754 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,(R Z6560 u28 28),Z2185,Z2185⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z682,(R (R Z5416 u63 63) u127 127),Z682,Z682⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5841,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2491 104),Z6749,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3866,Z7812,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4950,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z5575,Z899,Z899⟩,⟨Z1732,(R Z6094 u116 116),Z1732,Z1732⟩,⟨Z2829,Z6898,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z5215,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1952 104),Z6348,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z3118 u116 116),Z7242,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z576 76),Z5350,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1336 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2253,Z6614,Z2253,Z2253⟩,⟨Z3469,Z7615,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z5451 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,Z5860,Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6785,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4306⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4992 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z941 u20 20),Z5606,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u104 Z2920 104),Z6964,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5256 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5702 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3301 126),Z7303,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5373 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5791 u107 107) u109 109),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6668 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3606,(R Z7728 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z761,(R Z5475 u107 107),Z761,Z761⟩,⟨(R Z1601 u127 127),Z5962,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2619,Z6831,Z2619,Z2619⟩,(R Z4485 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),(R Z5522 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1651,Z6014,Z1651,Z1651⟩,⟨Z2665,Z6857,Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R (R Z5028 u63 63) u107 107) u127 127),Z292,Z292⟩,⟨(R u84 Z1017 84),Z5650,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R u121 Z2960 121),Z7078,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5290 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2140,Z6522,Z2140,Z2140⟩,⟨Z3359,(R Z7459 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5397,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1424,(R Z5817 u109 109),Z1424,Z1424⟩,⟨Z2461,(R Z6729 u116 116),Z2461,Z2461⟩,⟨Z3725,(R (R Z7768 u28 28) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R (R Z5550 u63 63) u127 127),Z869,Z869⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6884,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z5054,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R Z5672 u100 100) u107 107) u109 109),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6308,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R Z3043 u63 63),(R Z7170 u116 116),(R Z3043 u63 63),(R Z3043 u63 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5315 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6570,Z2194,Z2194⟩,⟨Z3417,(R Z7590 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5430 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R (R Z5846 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2499,Z6757,Z2499,Z2499⟩,⟨(R Z3939 u107 107),(R Z7821 u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z87,Z4960,Z87,Z87⟩,⟨(R u84 Z904 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z6112,Z1743,Z1743⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6915 u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z5220,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5690 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1961 104),Z6368,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3123 u116 116),Z7265,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5354 u100 100) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1340 u94 94),Z5777,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2264 u12 12),Z6626,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3488,Z7629,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z733 71),Z5457,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1574,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1574,Z1574⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6791 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4330⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4997 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z947 84),Z5612,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z6994 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5264 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1202,Z1202⟩,⟨(R u104 Z2076 104),Z6428,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3305 126),Z7349,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z596 76),Z5377,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1373,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1373,Z1373⟩,⟨(R u126 Z2391 126),(R Z6704 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7737 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z778,(R (R (R Z5487 u63 63) u109 109) u127 127),Z778,Z778⟩,⟨(R Z1605 u127 127),Z5972,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2631,(R Z6837 u116 116),Z2631,Z2631⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5526 u100 100),Z811,Z811⟩,⟨(R Z1656 u94 94),(R Z6022 u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2671,Z6862,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5659 u100 100) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1834,Z6262,Z1834,Z1834⟩,⟨(R u121 Z2964 121),(R Z7126 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z477 76),Z5296,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1232,Z5744,Z1232,Z1232⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6532,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3376,(R Z7472 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6735,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z3756,(R Z7780 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4932,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R (R (R Z5558 u63 63) u107 107) u127 127),Z882,Z882⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6888,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5200 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1103 85),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6318,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7195,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z519,Z5320,Z519,Z519⟩,⟨Z1282,(R (R Z5764 u109 109) u117 117),Z1282,Z1282⟩,⟨(R Z2210 u171 171),Z6586,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3425,(R (R Z7595 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u94 94),(R Z5443 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5852 u63 63) u127 127),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z6764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4090 u109 109),Z7831,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z5588 u100 100),Z908,Z908⟩,⟨Z1756,Z6128,Z1756,Z1756⟩,⟨Z2885,Z6935,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z368 71),Z5233,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5694 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1966 104),Z6386,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3198 126),Z7275,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5358 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R (R Z5782 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z6642,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,(R Z7690 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5463 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R Z5869 u117 117),Z1580,Z1580⟩,⟨Z2596,Z6800,Z2596,Z2596⟩,Z4414⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5002,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5618 u107 107),Z958,Z958⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z7009,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z5270,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5712,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6440,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3318,Z7379,Z3318,Z3318⟩⟩,⟨⟨Z606,(R (R Z5381 u63 63) u127 127),Z606,Z606⟩,⟨Z1379,(R Z5800 u107 107),Z1379,Z1379⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,⟨Z3637,(R Z7744 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z783 u12 12),Z5494,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5980,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z6842 u28 28),Z2651,Z2651⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33707 ok33707)
