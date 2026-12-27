import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8486340029205837201436) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1117018060370149476) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 7674728328156437577760) (lf 1007735) (lf 1007735))) (node (node (lf 9887797112474236461066) (lf 9060728872) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103365502861452) (lf 100061329932340) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728659) (lf 7305649320498383061004) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 127555698212902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 123153758814219) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 100060390490166) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 7305658332095684329492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 127556906319946) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638235) (lf 1032256) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161584323) (lf 1026932871938015296) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7453376400973216923670) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 1138823) (lf 425995) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 8486421093999130017820) (lf 30239321546787) (lf 30239321546787)) (node (lf 936861435992506508) (lf 972885279906660420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 7674593222366639472676) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647199) (lf 100064618414134) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 112155286831156) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 891813890684928012) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 1044957170481479718) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 12482723880) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 8043699250522946633782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555735073) (lf 7674728321559367811092) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 8191246185913173721150) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 15033172054) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 136347898544192) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526599) (lf 1044923084815204378) (lf 131407143526599) (lf 131407143526599)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 123151745187880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 7305577262904345001996) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 7305766427282834440228) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 5771886603) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 112155958018100) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1044946173620207628) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 1044939578966261808) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 704564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548445) (lf 102259413745722) (lf 1548445) (lf 1548445)) (node (lf 141302345375905) (lf 6272586621870053474326) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 8191327254005001420868) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 136354877866086) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 123153758814280) (lf 126457193447558) (lf 126457193447558)) (node (lf 16644907236) (lf 7453376403172240179226) (lf 16644907236) (lf 16644907236)) (lf 3260783))) (node (node (node (lf 1188989886728896516) (lf 981870490002604060) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11745452195) (lf 1008918473160097832) (lf 11745452195) (lf 11745452195)) (node (lf 53331750363153) (lf 6272586616372495335436) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303956054201) (lf 1044953871812329508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879587985) (lf 1026932871938015243) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1026943867054456884) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 7305604288900155785236) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 972881985465417790) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 112162668904506) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192414) (lf 102263037804602) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859779) (lf 7305703369191469744150) (lf 1859779) (lf 1859779)) (node (lf 3457353) (lf 8191327260602071187536) (lf 3457353) (lf 3457353))) (node (node (lf 123156108132508) (lf 1008892084880834588) (lf 123156108132508) (lf 123156108132508)) (node (lf 50032947060803) (lf 1026940568519524438) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523735119) (lf 1044926383752790048) (lf 8523735119) (lf 8523735119)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 981870486714056732) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 936830094205911060) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7969885240535582031904) (lf 1007715) (lf 1007715))) (node (node (lf 10537246853) (lf 4295393291) (lf 10537246853) (lf 10537246853)) (node (lf 3288719399) (lf 1035927976698888244) (lf 3288719399) (lf 3288719399)) (node (lf 14564352149) (lf 8191102043237306908684) (lf 14564352149) (lf 14564352149)) (node (lf 17249018081) (lf 7674728331454972461094) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1026920777310011446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 1044926382947483668) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 999917876880851032) (lf 3457321) (lf 3457321))) (node (node (lf 88521223348365) (lf 15033172040) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 125351037157440) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 1044943975268007958) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227993))) (node (node (node (lf 1204363) (lf 12483387450) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 8265123215508996046876) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 936859781019861066) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7231916400593078714404) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 1008906378532012043) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 125351036977204) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 127555697999884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7453376411968333201450) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044239291965458) (lf 704552) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 103916399583387) (lf 918834387998048310) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600452128) (lf 7969885233938512265236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424567) (lf 1044949475510583358) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 1117004865827602504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 7305658335394219212826) (lf 135805189808295) (lf 135805189808295)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 100059853537320) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 8191020978444014092300) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 7969876235535350530084) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 123151745286155) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 1035940071326974004) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961290) (lf 8781650055176219508748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178773) (lf 8191237171017337569328) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 15435874356) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 1026922976333267002) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564843680) (lf 828750302432985110) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522881) (lf 1044946177512521798) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749213) (lf 85766202261532) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 136347898544200) (lf 48933166964805) (lf 48933166964805)) (node (lf 15235375275) (lf 8191291202118238208026) (lf 15235375275) (lf 15235375275)) (lf 3408241))) (node (node (node (lf 106507) (lf 85770362912779) (lf 106507) (lf 106507)) (node (lf 12685025451) (lf 123151745466408) (lf 12685025451) (lf 12685025451)) (node (lf 123159329751244) (lf 7305604284502109274124) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153058410315055288) (lf 828759099599880230) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1204243) (lf 123151745466379) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1035953265466703924) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 7231844334202947633172) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 891820490707484740) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521691) (lf 125356808634426) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 1008908579568877626) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426148) (lf 882806692101259286) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 1044957173836922968) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 6863008536317934354460) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 1026943867054456918) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7969786161343779700768) (lf 16040911023) (lf 16040911023)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 85770363207708) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114947084) (lf 936831193717538838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 8191291205416773091360) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 119855827861556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 918836583665713204) (lf 4228243499) (lf 4228243499)) (node (lf 14497235092) (lf 7453250294686092181516) (lf 14497235092) (lf 14497235092)) (node (lf 3195139) (lf 7674737338654227218470) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 119857237147676) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644513974) (lf 100061330079798) (lf 16644513974) (lf 16644513974)) (node (lf 123160269373598) (lf 7969786154746709934100) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260715) (lf 130857454469230) (lf 3260715) (lf 3260715))) (node (node (lf 720662262378037388) (lf 1032264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 1026940568519524416) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 1044949472826228758) (lf 128108608643271) (lf 128108608643271)) (lf 3391835))) (node (node (node (lf 1597587) (lf 589835) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109426215) (lf 981870489130188828) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 855785095276511268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 918836583665713163) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 112155286896692) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882121) (lf 8191237151226128269324) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 891813893100847152) (lf 3178765) (lf 3178765))) (node (node (lf 100065692762246) (lf 15435874344) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816351084699) (lf 8265123229802647207990) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490649) (lf 8191264177221939052564) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440955) (lf 7674737355146901635140) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 14630764634) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 125351037157448) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 8191120065332397817882) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 85765396856843) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 918836583665713192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 828744804203675660) (lf 16040845519) (lf 16040845519)) (node (lf 141303956300009) (lf 7969885242734605287460) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 401425) (lf 5771952139) (lf 401425) (lf 401425)) (node (lf 12550824099) (lf 123151745466420) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 828744804740546580) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 8191246178216592326704) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 12214337590) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 1026922976333332538) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 7305649325995941199894) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 8191327255104513048646) (lf 3227973) (lf 3227973))) (node (node (lf 10625612834976808796176) (lf 1035913683047612444) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973286983) (lf 8486484170782192386124) (lf 5973286983) (lf 5973286983)) (node (lf 15168258218) (lf 7305649331493499338784) (lf 15168258218) (lf 15168258218)) (lf 3539313))) (node (node (node (lf 1155211) (lf 9060286504) (lf 1155211) (lf 1155211)) (node (lf 12684976269) (lf 1026940568519524392) (lf 12684976269) (lf 12684976269)) (node (lf 123159329751184) (lf 1044919785340747788) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007707) (lf 1044931881713664038) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 9329164374) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 837769591081353270) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1044923084412551188) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 999906881764573252) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521685) (lf 589888) (lf 51129505521685) (lf 51129505521685)) (node (lf 1441187619047604256) (lf 1116994970625966138) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474425541) (lf 999900282413105174) (lf 128108474425541) (lf 128108474425541)) (lf 3440973)) (node (node (lf 2886000675) (lf 8043600157037493141532) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 136347898544214) (lf 13758980291) (lf 13758980291)) (node (lf 7449747505) (lf 936849888300892192) (lf 7449747505) (lf 7449747505)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1026906483658915868) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 101166210785318) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1044957170078826528) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 125351036878859) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 1035930175722176564) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 828759097855049740) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 1243022085866012676) (lf 136349911810076) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2031801) (lf 1035927976699035702) (lf 2031801) (lf 2031801)) (node (lf 1843297) (lf 972878684514615316) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 8191237178713918963774) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413179532) (lf 125358016593996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 97926681079912863791333380) (lf 123153758814272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 828750302701420570) (lf 131407277777063) (lf 131407277777063)) (lf 3539291))) (node (node (node (lf 106501) (lf 14630871130) (lf 106501) (lf 106501)) (node (lf 127005875298467) (lf 102258474123304) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 972878685588357156) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 102263037575179) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 125351037042740) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248486510664) (lf 8191246158425383026700) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293453) (lf 127555698294832) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 12482723892) (lf 32437673631771) (lf 32437673631771)) (node (lf 846779546229620890) (lf 1008906380545622070) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345490593) (lf 1044949472692011028) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244351) (lf 1044946177378304068) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 15033417824) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854519879) (lf 1008926169741606984) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136355080093924) (lf 7674701303260138422298) (lf 136355080093924) (lf 136355080093924)) (lf 3506533))) (node (node (node (lf 1630343) (lf 85766739034123) (lf 1630343) (lf 1630343)) (node (lf 1433771) (lf 119852807749672) (lf 1433771) (lf 1433771)) (node (lf 53331750395977) (lf 7674521151578461880332) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 7969903257133114802212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 9060728904) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 1026940568519524404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 7969669061156398088212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 1044953872617635888) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 136351656640566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 8412634134196832010298) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 1044949476315889738) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 85766202359836) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 7231871362397781671968) (lf 7315693645) (lf 7315693645)) (lf 3506547))) (node (node (node (lf 1155085) (lf 119852807553035) (lf 1155085) (lf 1155085)) (node (lf 12684927117) (lf 837769590141796404) (lf 12684927117) (lf 12684927117)) (node (lf 5839151171) (lf 7231844329804901122060) (lf 5839151171) (lf 5839151171)) (node (lf 1711434936395595868) (lf 909828290939273254) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3422773267) (lf 1117012563684425818) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 7674584206371291693076) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 15033172032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 125351037042752) (lf 5033730115) (lf 5033730115)) (node (lf 127558718603460) (lf 7674728322658879438870) (lf 127558718603460) (lf 127558718603460)) (lf 3211601)) (node (node (lf 11208532131) (lf 837755296893321244) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1008926171754922074) (lf 14698504387) (lf 14698504387)) (node (lf 202317387923504) (lf 7674701306558673305632) (lf 202317387923504) (lf 202317387923504)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 837755301054070812) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1117019159881777254) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7969876233336327274528) (lf 974947) (lf 974947))) (node (node (lf 10537279629) (lf 8456044555) (lf 10537279629) (lf 10537279629)) (node (lf 103365905514636) (lf 981884780365135924) (lf 103365905514636) (lf 103365905514636)) (node (lf 14698569923) (lf 1044925282898968588) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 1071957877524906022) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 125352782102539) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 100061330014262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 7674593213570546450452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 972891881070067792) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 13690830920) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1117004865827602496) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 7674737329858134196246) (lf 61029808365639) (lf 61029808365639)) (lf 3424599))) (node (node (node (lf 1204359) (lf 1138740) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 9150503880653881835548) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362968260748) (lf 999906877268279364) (lf 114362968260748) (lf 114362968260748)) (node (lf 991349) (lf 7969741127546529169444) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 100064886849590) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 5771886644) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 936849886958714892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7305703380186586021930) (lf 3383707) (lf 3383707))) (node (node (lf 1252030385236402194) (lf 524328) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11585104751532957843482) (lf 8265060179407863906358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287299617) (lf 8191237155624174780436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 1044943977952362558) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 15301640278) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 112155958018120) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 7305649328194964455450) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136347495333928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 7453151215494289850380) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7969849213937586257956) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 119852807749643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 981896874993221684) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 8781559983183671934988) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 7305793455477668479024) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 14630469684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 102260353269818) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 828747003898052630) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440961) (lf 1044953873959813188) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 15436071014) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250566) (lf 1035953265466703944) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040878283) (lf 7674737332057157451802) (lf 16040878283) (lf 16040878283)) (lf 3285391))) (node (node (node (lf 145140367032324) (lf 1008892087498440732) (lf 145140367032324) (lf 145140367032324)) (node (lf 12550791339) (lf 1026932871938015272) (lf 12550791339) (lf 12550791339)) (node (lf 101553310987325458780586000) (lf 828747003226963980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 8781623046772594769956) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027071633) (lf 1035940073810214988) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 1035951066443415604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 8191048004439824875540) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 999903583229689918) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 12482953274) (lf 1286173) (lf 1286173)) (node (lf 105015844126878) (lf 8412697184591615311930) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 7674638250666331865110) (lf 1859747) (lf 1859747)) (node (lf 3490121) (lf 1044953874765119568) (lf 3490121) (lf 3490121))) (node (node (lf 1008894837821505680) (lf 1026906483658752028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 1035947767908483158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735087) (lf 828759099197227040) (lf 8523735087) (lf 8523735087)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 1105931) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1008892084880932892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140365) (lf 936830094608564244) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007667) (lf 1044943975939096608) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 9060286516) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 100064014286900) (lf 4228259887) (lf 4228259887)) (node (lf 14161584277) (lf 828755799320117260) (lf 14161584277) (lf 14161584277)) (node (lf 17249009888) (lf 7969876236634862157862) (lf 17249009888) (lf 17249009888))) (node (node (lf 14161240211) (lf 10469507100) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1116992771199598646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 7305703368091958116372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 127557845844056) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638229) (lf 15301640264) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161633475) (lf 136347495612480) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 7674755344256643710998) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277145))) (node (node (node (lf 1335435) (lf 1105984) (lf 1335435) (lf 1335435)) (node (lf 10846928735012546469922) (lf 8412697168098940895260) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436465227) (lf 999913474338046032) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 7305703376888051138596) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 102258876825611) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 126450682822708) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 7305766414088694906892) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7674737340853250474026) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 14630469672) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 1026920777310191670) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738332016672) (lf 8191246162823429537812) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 8191327250706466537534) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 112158642372680) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7010528444612839030810) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1106046) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 981884780365135912) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 1044916486805815308) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 1044942876695887908) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473613) (lf 125351036977163) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 5903633724897170210836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 7453376415266868084784) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 16643981364) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211743) (lf 1116994970222854202) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214162190496) (lf 7305631311597431685142) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793629) (lf 981870486713860124) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899528773) (lf 112158642454604) (lf 4899528773) (lf 4899528773)) (node (lf 15973761226) (lf 1044949473094664218) (lf 15973761226) (lf 15973761226)) (lf 3441009))) (node (node (node (lf 221195) (lf 100059182333963) (lf 221195) (lf 221195)) (node (lf 11879669901) (lf 136347495612456) (lf 11879669901) (lf 11879669901)) (node (lf 1008921229322190992) (lf 7453178237092054122508) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531562716496056) (lf 7305703377987562766374) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1543675923) (lf 125351037157387) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 7305631310497920057364) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 909834889216999492) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 8486529196882861523002) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604253569890156580) (lf 891813891356016662) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342667) (lf 1071984269159415896) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 819740898383806492) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 1035953265466703958) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 855785095008075808) (lf 131407076245678) (lf 131407076245678)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 918820090991411228) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939107644646129676) (lf 936833392740794394) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 1044949473497317408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 139275) (lf 119852807651339) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 981886979388424244) (lf 7449468971) (lf 7449468971)) (node (lf 118761350267028) (lf 7969759128750899150860) (lf 118761350267028) (lf 118761350267028)) (node (lf 3227907) (lf 7969885243834116915238) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (node (lf 16644513974) (lf 981884780365283382) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926708908190) (lf 855785094202769428) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7305793463174249873470) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228692) (lf 13690912844) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55530505183301) (lf 1035947767908483136) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 8191327228716233981974) (lf 128108608643239) (lf 128108608643239)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1138760) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109418018) (lf 8412724189696705167388) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 882806693040783396) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 102260353220619) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 5771952180) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769417) (lf 7453376395475658784780) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 936849889374634032) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 16643981352) (lf 100066162565254) (lf 100066162565254)) (node (lf 855787295844221098) (lf 8412697182392592056374) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025179297) (lf 1044946174157078548) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 126450683002952) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 7305703371390492999706) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 13221798021) (lf 13221798021)) (node (lf 1342097980609806346) (lf 981886979388424232) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1712209) (lf 7010438364923710062604) (lf 1712209) (lf 1712209)) (node (lf 141303956299993) (lf 8191246171619522560036) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 663569) (lf 9328836680) (lf 663569) (lf 663569)) (node (lf 12550824083) (lf 125351037157428) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 7231799298206673846292) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 1044943977012838448) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 12214403126) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 1116994970222919738) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 7674584207470803320854) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 1044953874094030918) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164884652048) (lf 85770363011100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852101) (lf 9150566957436944203852) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857051963562) (lf 7969732118148251156512) (lf 130857051963562) (lf 130857051963562)) (lf 3359091))) (node (node (node (lf 1269899) (lf 9328721960) (lf 1269899) (lf 1269899)) (node (lf 12685025445) (lf 1035947767908483112) (lf 12685025445) (lf 12685025445)) (node (lf 123159329734800) (lf 8781343810401557757964) (lf 123159329734800) (lf 123159329734800)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 7527109351664846848054) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 6125057704176870785044) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 127556503666756) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521677) (lf 13690830912) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926222913568) (lf 112155286896704) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425509) (lf 127555698081814) (lf 128108474425509) (lf 128108474425509)) (lf 3457357)) (node (node (lf 3422871587) (lf 8264961085922410414108) (lf 3422871587) (lf 3422871587)) (node (lf 14698520779) (lf 8412724223781565628506) (lf 14698520779) (lf 14698520779)) (node (lf 202317522370640) (lf 972878685319921696) (lf 202317522370640) (lf 202317522370640)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 8043699236229295472668) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 101166210834470) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 8456142859) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 1116994970222805044) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 7231916387398939181068) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 1044949473899970598) (lf 3449251) (lf 3449251))) (node (node (lf 10537312403) (lf 10470015004) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1116992771199664182) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 127555698065428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 7453376422963449479230) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 136353133035596) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1035953265466703936) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288199) (lf 7231844337501482516506) (lf 135805324288199) (lf 135805324288199)) (lf 3162463))) (node (node (node (lf 172037) (lf 15033491552) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 4295393320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 999900283352629284) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 9060286528) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 126450682888244) (lf 4362477585) (lf 4362477585)) (node (lf 12691900407449987498056) (lf 1044943974596919308) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326221) (lf 1071957878195994672) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 524340) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 8486529194683838267446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345441489) (lf 8191327227616722354196) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309887) (lf 7969930296323065118788) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511682) (lf 1026940568519524424) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638249700) (lf 8781505947684724785178) (lf 15638249700) (lf 15638249700)) (lf 3359079))) (node (node (node (lf 4899282961) (lf 918820090991050763) (lf 4899282961) (lf 4899282961)) (node (lf 12550758563) (lf 8456241192) (lf 12550758563) (lf 12550758563)) (node (lf 5436448841) (lf 7969669056758351577100) (lf 5436448841) (lf 5436448841)) (node (lf 136905775325369) (lf 7969930278730879074340) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 112155958018059) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 1035947767908483124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489244874) (lf 8191029990041315360788) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326231) (lf 882809992917844030) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 12214845494) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309471) (lf 9150503897146556252218) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892579) (lf 7305658333195195957270) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 8191327257303536304202) (lf 3260743) (lf 3260743))) (node (node (lf 123705863938193) (lf 85766739230748) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095364) (lf 9150611993433217990732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 7305658338692754096160) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 9887580933094851559428) (lf 123154362794024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103365905563812) (lf 100059853537332) (lf 103365905563812) (lf 103365905563812)) (node (lf 5839151123) (lf 7305631306099873546252) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 936849888703545382) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 119855223881739) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 1044925283435839508) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 127556637884486) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875768844) (lf 15301640256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 126450682888256) (lf 5033746499) (lf 5033746499)) (node (lf 127558718603428) (lf 7969876227838769135638) (lf 127558718603428) (lf 127558718603428)) (lf 3244369)) (node (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 7969849211738563002400) (lf 974965) (lf 974965)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 85766739329052) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140421) (lf 999876090942701580) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 8191237162221244547104) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 100059182432267) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1008906378532012084) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 7305766428382346068006) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 10469310492) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 981884780365217846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 7969741118750436147220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186389) (lf 704584) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 112158642372672) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 7969885235038023893014) (lf 61029808365607) (lf 61029808365607)) (lf 3490135))) (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 981870486714236956) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 999906877670932548) (lf 112713499443340) (lf 112713499443340)) (node (lf 958565) (lf 1044926384021225508) (lf 958565) (lf 958565))) (node (node (lf 9961593105864873607178) (lf 981884780365135883) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12819226795) (lf 119852807749684) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 972878683977744396) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 855785095679164458) (lf 3178761) (lf 3178761))) (node (node (lf 1252047977422446610) (lf 589864) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11585104749883086422042) (lf 8412634131997808754742) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517712) (lf 7453376399873705295892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 7969930293024530235454) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 16643981398) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 981896874993221704) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1044925283838492698) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 8456142888) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 7674512144379207122956) (lf 16040730831) (lf 16040730831)) (node (lf 136356019617974) (lf 1044939578160955428) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1187857) (lf 119856096297024) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 51133398278171) (lf 8191327223218675843084) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 7674728336952530599984) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 15033172020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 981886979388473402) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976446263456) (lf 7305604289999667413014) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473729) (lf 8781623064364780814404) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627843104918) (lf 16644030584) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 1117018059967332424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 1044943975536443418) (lf 16040878251) (lf 16040878251)) (lf 3309935))) (node (node (node (lf 145140367032336) (lf 1008892084880637963) (lf 145140367032336) (lf 145140367032336)) (node (lf 12550758563) (lf 1117004865827602472) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573325) (lf 7010456379322219577356) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315186392) (lf 1044957170347261988) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14027202705) (lf 112158642372619) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1117015860944044084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 1044919785877618708) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 127556101013566) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 119859250413626) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 9150566947541339553850) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 7969786155846221561878) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 8781623070961850581072) (lf 3162443) (lf 3162443))) (node (node (lf 123156108132496) (lf 1035913683047710748) (lf 123156108132496) (lf 123156108132496)) (node (lf 12175202411205714526218) (lf 1117012562409111638) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 7231916398394055458848) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1026906483658850332) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 972858891627593748) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 7674755349754201849888) (lf 811091) (lf 811091))) (node (node (lf 13758472325) (lf 112159514787892) (lf 13758472325) (lf 13758472325)) (node (lf 7449485359) (lf 102258876825652) (lf 7449485359) (lf 7449485359)) (node (lf 14564237461) (lf 7010528436916257636364) (lf 14564237461) (lf 14564237461)) (node (lf 3162371) (lf 8191237165519779430438) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 10469572636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 100064014368822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 7453277320681902964756) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 1071975470918910040) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 15435874376) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 8456421440) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 7969930271034297679894) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342681))) (node (node (node (lf 1597579) (lf 524299) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253730) (lf 8486484144393913319452) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7969786163542802956324) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 102263641669690) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 136347495432244) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 7453340366678639755276) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 855785096081817648) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 15033172008) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 1116992771199778870) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944727638820388896) (lf 1044943975133790228) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 1044953873557159998) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 119852807929928) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 7305676349792728727578) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1032203) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 100064014286888) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972615) (lf 8781316788803793485836) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 7453376408669798318116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 8456241163) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 112158642372660) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 6124994653782087483412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227925) (lf 7674737344151785357360) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1032244) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 102263037624378) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 7674566193072293806102) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 8191291226307494019142) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777233) (lf 1008892084880736284) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852103) (lf 8265123241897275113548) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 1044953871141240858) (lf 15973761194) (lf 15973761194)) (lf 3457393))) (node (node (node (lf 352267) (lf 102258474024971) (lf 352267) (lf 352267)) (node (lf 12684976293) (lf 8456421416) (lf 12684976293) (lf 12684976293)) (node (lf 114912791199888) (lf 7969687071156861091852) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153058409375531192) (lf 7674638259462424887334) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1812111379) (lf 136348502523990) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 125352782102580) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321693) (lf 7674566191972782178324) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 936856486981271620) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069845) (lf 136351925076026) (lf 51129237069845) (lf 51129237069845)) (node (lf 175926223028256) (lf 9150611983537613340730) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 936849887629803542) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437)) (node (node (lf 2885984291) (lf 819740898920677404) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 125352782102614) (lf 13893214411) (lf 13893214411)) (node (lf 7449976913) (lf 882806692772347936) (lf 7449976913) (lf 7449976913)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440800260) (lf 10470088732) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894275589) (lf 85767678918684) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939109294114897932) (lf 909815093511405600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 8191327234213792120864) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 119856096297012) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1008908577555300404) (lf 4228243495) (lf 4228243495)) (node (lf 14094467220) (lf 8191120057635816423436) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 8191246172719034187814) (lf 3260675) (lf 3260675))) (node (node (lf 10182836931262867980292) (lf 125354795368476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16644513974) (lf 1008906378532159542) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 891813891221798932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 7674728344649111994430) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228684) (lf 119860458373196) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55530505150469) (lf 1117012562409111616) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726957799) (lf 1044953870872805398) (lf 135805726957799) (lf 135805726957799)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1026906485403975708) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 891813892295540772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 981886979388424203) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 119852807815220) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054346977352) (lf 7674737324360576057356) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244301) (lf 972878686393663536) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 1032232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 9150566945342316298294) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490641) (lf 7969930269934786052116) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 8191246189211708604484) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512367419458) (lf 136347495612488) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9076870067985174806694) (lf 882806692369694746) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 1237127) (lf 837755296490422283) (lf 1237127) (lf 1237127)) (node (lf 1342104577880973322) (lf 1008908577555300392) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 53331750412361) (lf 7305586270103599759372) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956299961) (lf 1044943976207532068) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288604689) (lf 119852807815179) (lf 3288604689) (lf 3288604689)) (node (lf 837769598262853778) (lf 8456421428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 7305586274501646270484) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 7969930285327948841008) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 12214517814) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705567) (lf 102263037689914) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 7969732112650693017622) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 8781623065464292442182) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919820304) (lf 819740897712701468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436416069) (lf 8412724216084984234060) (lf 5436416069) (lf 5436416069)) (node (lf 893029) (lf 1044925284241145888) (lf 893029) (lf 893029)) (lf 3391859))) (node (node (node (lf 1400971) (lf 112159246352424) (lf 1400971) (lf 1400971)) (node (lf 11879620749) (lf 1117012562409111592) (lf 11879620749) (lf 11879620749)) (node (lf 1728595) (lf 6272613637970259607564) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 882806693175001126) (lf 1007725) (lf 1007725))) (node (node (lf 3422740499) (lf 1008926172627337306) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 837769592020877366) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 6493992585651732906004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 936857586492899398) (lf 3211553) (lf 3211553))) (node (node (lf 51129237020685) (lf 704576) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 5771952192) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7305766419586253045782) (lf 125909316706469) (lf 125909316706469)) (lf 3490125)) (node (node (lf 6644097059) (lf 8412535038512355262492) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 8486511200076538052698) (lf 13893198019) (lf 13893198019)) (node (lf 202317522370608) (lf 999900283084193824) (lf 202317522370608) (lf 202317522370608)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 8265060165114212745244) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 15570763899) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 7231871364596804927524) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 837769590141796363) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 102263037575220) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 7305703363693911605260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 426024) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 100064014434358) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1044939577087213588) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7674737351848366751806) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 13691240524) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1117018059967332416) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 7305631313796454940698) (lf 135805324288167) (lf 135805324288167)) (lf 3211615))) (node (node (node (lf 303109) (lf 15033171979) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 5771788328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 127555698196516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 4832362507) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 136347495497780) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950553) (lf 8781541968785162420236) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 589876) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548475) (lf 1026920779055136822) (lf 1548475) (lf 1548475)) (node (lf 123709622460577) (lf 1044953870738587668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 1117012562409111624) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355080093924) (lf 7305793443383040573466) (lf 136355080093924) (lf 136355080093924)) (lf 3424615))) (node (node (node (lf 145138219352068) (lf 85767678558219) (lf 145138219352068) (lf 145138219352068)) (node (lf 1400995) (lf 5771952168) (lf 1400995) (lf 1400995)) (node (lf 6510223437) (lf 8191029985643268849676) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185305) (lf 1044949473765752868) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11879456909) (lf 981896874993221643) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244826) (lf 828747003763834900) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162395) (lf 891817192172601406) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 12482773050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 981886979388653626) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 7674593214670058078230) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 1044953874362466378) (lf 3293511) (lf 3293511))) (node (node (lf 88521290514576) (lf 918820090991247388) (lf 88521290514576) (lf 88521290514576)) (node (lf 1663051) (lf 1026932873683042380) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 7674593220167616217120) (lf 8523735143) (lf 8523735143)) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 126453166161960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768433094796) (lf 100060390408244) (lf 96768433094796) (lf 96768433094796)) (node (lf 1794259) (lf 7969714092754625363980) (lf 1794259) (lf 1794259)) (node (lf 2097340) (lf 972878685722574886) (lf 2097340) (lf 2097340))) (node (node (lf 10403094675) (lf 1026943867054456843) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 9150422830154240180278) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 6494001592850987663380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 972888582535184458) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 15435874368) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 136347495497792) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 8191237156723686408214) (lf 125909249589412) (lf 125909249589412)) (lf 3342673)) (node (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 8191210140623480274976) (lf 958547) (lf 958547)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 918820090991345692) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162629) (lf 909808496441638932) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 1044942876427452448) (lf 974899) (lf 974899))) (node (node (lf 13758505101) (lf 102258474123275) (lf 13758505101) (lf 13758505101)) (node (lf 3288719403) (lf 1026920777309929524) (lf 3288719403) (lf 3288719403)) (node (lf 14564352197) (lf 7305658327697637818380) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544365527102) (lf 7305793449980110340134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 10469408796) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1008906378532094006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424395685918) (lf 8191102047635353419796) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 127557308973136) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 14630469704) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 119852807929920) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8191246163922941165590) (lf 61029808136231) (lf 61029808136231)) (lf 3178841))) (node (node (node (lf 1597575) (lf 12483354682) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 1026906483659030556) (lf 30239724199971) (lf 30239724199971)) (node (lf 114362968211596) (lf 936857581996605510) (lf 114362968211596) (lf 114362968211596)) (node (lf 958517) (lf 828759099465662500) (lf 958517) (lf 958517))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 123151745286196) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 999900281742016524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 127555698245674) (lf 3211529) (lf 3211529))) (node (node (lf 1252047979033116695) (lf 13690830888) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105016045559963) (lf 8486421108292781178934) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944728738600517664) (lf 7674737328758622568468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359031) (lf 8191291221909447508030) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 1032278) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 1035940071326974024) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 828753601236353050) (lf 131407143297191) (lf 131407143297191)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 16643981323) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 837769590141796392) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 7969660049559096819724) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7305793448880598712356) (lf 2039929) (lf 2039929))) (node (node (lf 139277) (lf 123154362794048) (lf 139277) (lf 139277)) (node (lf 3959873587) (lf 1026932871938015284) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1044957168736649228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7969876242132420296752) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 15301640244) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 1008908577555349562) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564909216) (lf 7674539171474529533974) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506497) (lf 1044957172494745668) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 837755296490520604) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 125352782102600) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 7674755346455666966554) (lf 16040681643) (lf 16040681643)) (lf 3375473))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 1138699) (lf 1138699)) (node (lf 11879669925) (lf 112158642372648) (lf 11879669925) (lf 11879669925)) (node (lf 123709085556881) (lf 7231817308207136849932) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315186360) (lf 828755801064947750) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 936845490254913676) (lf 119852807929867) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091763) (lf 123153758814260) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 828750302298767380) (lf 6241869901) (lf 6241869901)) (node (lf 3326235) (lf 1071961177267748926) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 123157785346106) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 981886981804605498) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418382426180) (lf 855785094336987158) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 1044957173300052048) (lf 3195211) (lf 3195211))) (node (node (lf 123156108116112) (lf 85770363109404) (lf 123156108116112) (lf 123156108116112)) (node (lf 12175256455500821782538) (lf 119855223881814) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911055) (lf 7305703374689027883040) (lf 16040911055) (lf 16040911055)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 100064618266635) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 1035913683047809052) (lf 29139809902627) (lf 29139809902627)) (node (lf 100344827939109294114947140) (lf 909809595953266710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 7969930276531855818784) (lf 811059) (lf 811059))) (node (node (lf 13758603405) (lf 5771788299) (lf 13758603405) (lf 13758603405)) (node (lf 3154468903) (lf 102259413696564) (lf 3154468903) (lf 3154468903)) (node (lf 14497235140) (lf 7305676342096147333132) (lf 14497235140) (lf 14497235140)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 10469687324) (lf 1220629) (lf 1220629)) (node (lf 1515702) (lf 918834384642572342) (lf 1515702) (lf 1515702)) (node (lf 1008928926708908190) (lf 7674638249566820237332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 127558248497246) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 16643981384) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1008926169741606976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 8191291199919214952470) (lf 131407277777123) (lf 131407277777123)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1105992) (lf 1335443) (lf 1335443)) (node (lf 10847144912192706764834) (lf 9150566931048665137180) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 1044931881579446308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 102259413696523) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8456241204) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8191210129628363997196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 882806693846089776) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 15301640232) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 100064014549046) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 7674755343157132083220) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 1044957172092092478) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 123151745466440) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 7674611231267590848538) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 85770966990876) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 102258876825640) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 6272568601973985820684) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144792) (lf 7674737337554715590692) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 270353) (lf 9060401224) (lf 270353) (lf 270353)) (node (lf 12282388627) (lf 119852807929908) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 6493929535256949604372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 7969885249331675054128) (lf 3326229) (lf 3326229))) (node (node (lf 120407060603027) (lf 102266795671606) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 102260353335354) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 7969714098252183502870) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 1044949476047454278) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 1026906483658653724) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416071) (lf 8412697194487219961932) (lf 5436416071) (lf 5436416071)) (node (lf 15973564586) (lf 828752502127362080) (lf 15973564586) (lf 15973564586)) (lf 3482023))) (node (node (node (lf 614411) (lf 102263909990440) (lf 614411) (lf 614411)) (node (lf 11476967565) (lf 1008926169741606952) (lf 11476967565) (lf 11476967565)) (node (lf 1008921229322190992) (lf 8191048000041778364428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040507) (lf 7969786164642314584102) (lf 1040507) (lf 1040507))) (node (node (lf 3422724115) (lf 8456421387) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 136347898544180) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 8191075026037589147668) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 972885284000301124) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 12483280954) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1026922978078392378) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382180388) (lf 972878684648833046) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391821)) (node (node (lf 3422855203) (lf 7527091322972686172188) (lf 3422855203) (lf 3422855203)) (node (lf 120410282221763) (lf 126452293746774) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449976881) (lf 891813892027105312) (lf 7449976881) (lf 7449976881)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 10469212171) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 981870486714122268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 936836691275677728) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1044953871543894048) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 123154631229492) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1026922976333217844) (lf 7449468967) (lf 7449468967)) (node (lf 14497120404) (lf 8781415867995595816972) (lf 14497120404) (lf 14497120404)) (node (lf 3318163) (lf 1044943976341749798) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 126454307012636) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16644513974) (lf 1026920777310076982) (lf 16644513974) (lf 16644513974)) (node (lf 122610177917086) (lf 936849887495585812) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 7969876249829001691198) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 123158993305676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953832472922519257092) (lf 119855223881792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 6272613645666841002010) (lf 131407277777095) (lf 131407277777095)) (lf 3490139))) (node (node (node (lf 1089541) (lf 1106006) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 100059182432296) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 936849888569327652) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 123151745351732) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956297302) (lf 7969885229540465754124) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3260685) (lf 999900284157935664) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 12214255668) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 981884782781349942) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025113761) (lf 8191291198819703324692) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162431) (lf 1044943978355015748) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 136354475212896) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347394) (lf 8456421448) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 136904835916005) (lf 936849887898239002) (lf 136904835916005) (lf 136904835916005)) (lf 3457381))) (node (node (node (lf 1368199) (lf 85766202163211) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 102263037575208) (lf 12550791339) (lf 12550791339)) (node (lf 5436465225) (lf 7453160222693544607756) (lf 5436465225) (lf 5436465225)) (node (lf 136905775456473) (lf 8781541981979301953572) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436088337) (lf 136348502523976) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 7674521155976508391444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1044925283570057238) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 1044957172628963398) (lf 3211591) (lf 3211591))) (node (node (lf 10625756967207516225552) (lf 837755296490618908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286981) (lf 8486511192379956658252) (lf 5973286981) (lf 5973286981)) (node (lf 893005) (lf 828753601639006240) (lf 893005) (lf 893005)) (lf 3424627))) (node (node (node (lf 1663115) (lf 9060401192) (lf 1663115) (lf 1663115)) (node (lf 12685025421) (lf 123153758814248) (lf 12685025421) (lf 12685025421)) (node (lf 6107619411) (lf 828750301761896460) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 891813892429758502) (lf 893021) (lf 893021))) (node (node (lf 5570224147) (lf 1026940568519524363) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 8043618185729653817398) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 7305649324896429572116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 972886383511928902) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875817996) (lf 14630469696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 119852807815232) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7305793441184017317910) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 3422904355) (lf 819740902544556060) (lf 3422904355) (lf 3422904355)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 202317522141232) (lf 127555698163744) (lf 202317522141232) (lf 202317522141232)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 1105972) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8412634117704157593628) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 936853183950094398) (lf 114362968260804) (lf 114362968260804)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 100059853537291) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 4832362548) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 855785093665898508) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 1044953871946547238) (lf 3514795) (lf 3514795))) (node (node (lf 85771907383428) (lf 12214255656) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 918834385313693750) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 7969885257028256448574) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 14630469718) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 125352782102592) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3244383))) (node (node (node (lf 565253) (lf 15301927012) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 119852807651368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 7231790286609372577804) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 1071957877390688292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 112155286831115) (lf 1695903) (lf 1695903)) (node (lf 11879694480) (lf 8456306740) (lf 11879694480) (lf 11879694480)) (node (lf 16644833497) (lf 8191264172823892541452) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 7969849220534656024624) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 13690830900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1116992771602710582) (lf 12685107357) (lf 12685107357)) (node (lf 141302345441441) (lf 1044957169273520148) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 1044949475913236548) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 15301853284) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 119855223881800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907238) (lf 1044942876024799258) (lf 16644907238) (lf 16644907238)) (lf 3457383))) (node (node (node (lf 145140366835716) (lf 981870486713761803) (lf 145140366835716) (lf 145140366835716)) (node (lf 1532075) (lf 981896874993221672) (lf 1532075) (lf 1532075)) (node (lf 6510223433) (lf 8781325796003048243212) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185273) (lf 8191327236412815376420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940557) (lf 1008918473160097803) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 119855223881780) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 7231817312605183361044) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 936853188446388286) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 12482838586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844192430) (lf 1026922976333447226) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 7969741119849947774998) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 1044957172897398858) (lf 3342663) (lf 3342663))) (node (node (lf 1008894837821505680) (lf 981870486713958428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 50033081294923) (lf 1117004866230616140) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 7969741125347505913888) (lf 7449927727) (lf 7449927727)) (lf 3408249))) (node (node (node (lf 9887797105876965343236) (lf 136348502523944) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103365905563788) (lf 918834384642424884) (lf 103365905563788) (lf 103365905563788)) (node (lf 1728707) (lf 1044923083875680268) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 999900283486847014) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 837769594705231926) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 828753600833699860) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 999910180299456586) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 16643981376) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 8456306752) (lf 13624713411) (lf 13624713411)) (node (lf 127558718357668) (lf 1044942875756363798) (lf 127558718357668) (lf 127558718357668)) (lf 3359063)) (node (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1117012562812010586) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 7305793446681575456800) (lf 958515) (lf 958515)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p35863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af605286bd0d821fac3ed86a50eb243a602f90e7800e0ed2872c057053a030a871c3d508c543760d3806b21b94386221852f0a25437e1708704a1bb03cc86dc2e120cd436601c807ea1af02bc15f50d58d521c3a869c42b06f643461e783b6a19b433405250cf8d3201ea866c6c10d520182363c6c70149432e16f823aa1931aa43bd50c78d7a0292862d01f04591f563f987d50c25430e1a48a46a18314f423850bf809e047a85ec247007a017238bc6a90e2d40ae067824905121c1682687a30e0a08ac00780052055413635686d920991bf637e8230a05f0054052902f0d211c4e3d18712a17703ec85b413180aa04c285cc0c108e142de02a81c1025d42c602a80fb21611d463ed8750a16b07ec13f50b380aa42c60d9812e8ebf1cf43af46998d32029235fc6bf014941d601d80cf02ca017c83a8114a15f422c1b950ada0d20742855c1f9206d42a6063807b00be429e35486b484a30c7412850a589ca11dc27984caa02f015c80b50a38376428614f8362a12702f4849509f80da0942840c623210142761a4836aa1370374846509990021cbe3f9872ea12f033c0cf81d10246425682286f68e231f0c388509381560afa848c6630631423e3be873d0d750ef602c844106fa0ef235cc7130f461ae2846c29d057d422e3f08742a1130a7411d50878c96421633c87df0fe61fc2841c3a10af91c263e78708a02f0a7480b50818c56192a83fc8010f231fcc3c8507d8b6e15ea7fec2b906d51f863f187e08d8b1b140524fcd8c4e0b1416c470b8e163f3415e472d9ffa1cb2342c63509ee1a1283dc2c505ad41e60dd8366a0ef0b1c1a983208ffb1ffc3fe9008a0eb1b2c3f686a6a0e7188c16283210e5a1ffc3ee864aa0e31114061506f88a2144a832c62720c9408602a81bf2041419616290648e1b094c052902f0e1941b63f5870aa0d707c42c382328e031f6c38050698dee1aa63ed86a882670154099505d84924172833c0a5208604a2832c2d71fd60c82831c7ff0e594186071853d03c9417e31382d7200e192a82ec03b00b91ace3f686b29f1b184c33c8f8d0fa51a8e3518684a08301b40f8905304a61bfc81ec7ed0e191bf682087008d331af43f586b08d2f1d7c05286990d8d1a3e37e87050d1e1a5c352875d2079416e36080a4a07b40f40305059814a0edc36090578fb61d6282ac7050f461d72829c1f1045941461bd84a30775413e079903ea09b01740018122a09701dc824c43f0185411e82180a4a07f40fc05250458fb61b52821c6d520831f6c360503f8d863f04091471b8d2e1c6a81ec007076d1b463f586d0a07700f4067903980ba406e052901b0d4940de154805705d608ea81ac7c30dc52fa61098be8a04f409c37e5033834a048a818c7eb0df91b7e3f686de8eab1fac3aa502f8fda1afa816c6f303a50576039815c8e0703ec09646d78dae1f0c381502b82460174814c6d1204f1fac35250258fda1b2a811c6970e094086176812ca03f1c1405286970d8905860398160a03b07c411541618206058280dc7eb0d79406602b82a9202f07e411d47cd900a17d434ec69d0f994056315868320273dfc324501180b20df41e0500f8d061a8e3fe86a30fdf1fbc33c500d80e605827c0c44d0a2d0d863158f8086bf0d8405e835e9fb302fc1b1472b8966117c7ec46a18d421caa7f5cfeb0e59081610182050c41402e0428426a01318ac7f74fe39fc61cb2803c7df0e3f1fcc38f469b8fc21a6c3a1836aa00b0abc1b550038c720ecc253500188fa12427f9c1c31fea0d8a294c6790a523fcc3f8469f8f5a1a7c3a3836c9fff3edc01a4ffd8d461cfa7fdc6370d093fe61b682e51fef1cfc393c7ff0e4d3fd606085149fe71fcc3d44ff1839e0db27f7c66f0d091c86390836d0d361d0a7f6c7fd1fd71ffc38e4fb985b219e47dc87208f1f1e3c3ff86e89fd304243104fe78f2e1ebc3994fe58ffe1e3a7f1c7ff0fb91f5e30987930fc61f5a3bfc7ff0efd3f863f187209fbf18547eec4bd0d1219927edc66f0d0217cc3fe87ff0f8d3f6632484738a4a1f843f187aa88d311a405784729faf18dc1a682e29fab11347d84fd381fe047a7d1c3851f4519b6344866c9fa3047c017821c9f9f1a242e04fcd8fd61c527e5c33d06713f2605580af0a1d1cde3f587369f8f02bc05f81de9f8b01641de4fc38eb63f063e186d6877f0efc7dfc5910b3618827dec0b5017600d27ddc6790f6a3ee63f187f49f6f07f40ff86209f6b016422383bc9f6711440614fb1836e143a7d7c63f0cd51e6e3f5879a83cf02a405b81e283c3079c05581e09f5b14dc7d5c44308e13ea607082be9f4f118c3aa87eb0eed3e9615085ea9f4701dc22383fa9f43150433e4f9f8a6a19f27cbc07706fe3e5a7cec4410a2301641be83be8a1b144405f850c9f3711042384f99836e14dc22185129f2f105c21f83fa9f2b11041de4f938cf20dac3f887f30e813e461a0867c9f1f132433c878f1f1b1ffc3f74f8b8c46192c2b48f898fbe1ece3f987b29f0f13942654f858202042c0c94f838c4618ac33785b50bb63e0632586831eff1f747bec7ff0ff93dee085815a9ef3188c259864e8c9b188c318864c9eef11fc24080349eeb19cc1638345063d3dce10082a304853dc6272867109e611dc2644f6d895a11647b64f6f8bae13ac20746498c4619227b6c3b307b5) (ReplayFast.packedGroup 6 0x5f40ac51c7819a010c204807ea38b05640ae810b09b5470e060846ca38314fc33e51bf837e04ba895c563225546f6260850ea37714bc8dcc4430a29168601880ff02020f142d085a50c4146de2608516a36b11f427051b387120e1c3105027a04e08b28d8c53d08d146be14f91a8831b06347d082bf0182023c23751ad88820f128d5c1eb217a409c11551a981ca0afa8d3c6a5234b10bc3b251a380aa06fc06151a18aee17028cfc02f023d467616f8132a33700e41ea840900be4666853807ca32f070409a51958aaa15e28c1c36306ca0cfc8c1510780aa441a8c9c0bd03b946461fe807ca31f0394236518d853e3ea28c5c29320b5078e29b81e2a3130c740d3813ea30f09dc185518586ca460e1658338a3030a7c15f517f853e070c8804fb383863eca8bec5eb22f7156c2e8517986ee0ed28bbc0311f8945d60e9807d22e71acc37a517188a2450a8b7c44d07893ece1568fb2a2db11341e1516b8aaa17428b4d0c908c5459e0df9054a2cb41a40e9516386fa45862268fc48d7300e406386b8a2bf0b1418f515d881201f28adc2d70e3e1d041b551598b2e0f1200ac1251f820052185c0db0615455e2bb86630b8145562708516a2a702b40558362a2a309e433e514f86fa3f128a6c2df0621452e01983a8a1cf1d9436386a50ebe439c03051498fc6045284ac51d0936074c84a8124a28f128c094502d8eca40b28a2c52f08e1450e15685ea8f0b1e140e9510f83e240c4836822b221e427a8a0c44f0a2144fe0b18116a1bb034414390dca27b00ec365513b86ee0eda89ccfa103c944de2ea87aea26b0ab41b14785a1a21bda309c7850c2544ce365805ea21f0b7c881c31b06b943b61be83a8a1c71c4c12950dd83da00f412990d500b91ae603d86b904a51c2e03681ed0e15436635a90d18d9a045a863c67907071d241b6438187060e0431050a983521d9283bc05d205240ca83ac2ad06c941ce3fa87ad0a4941963ba87f4a0ab03ec097430b9f4211c2181c3030c320c2a828d055076d1b0602b86c08e170a1c385469980d21a62351c66f0d4541063189072877f01641df469788661a5a81dc19f207509460368250a057034c871501580de43b27fdc29521b93f4621a90509f0f03b483a4f6f80d242a21b0c66f06c11ffe0278fd08ff7067c88747f980b2440a3fbc19f02491fce0cf902a8fe310b486847ed80d243623f5c28f20811f8e33990648fb719cc83b47cf8cde40523e2c66f1ff5134633884d0899b19c426644c98ce213222b5c6250ad515b6312856c827f01ac09f407f80d201fa129c06d04a505060358140828b01ac0a2407b80d201ea1f2c06f07c9050e035814287c701bc1f143e780de0f9a03ec06900f9020603480808f8711747b742db8c4e0b6a16cc62705b10b7631382dc85af189c16b43e980de0fa2325c6230c951a063378680863f19cc18f44cf8ce2133a265c67109951efe3388f86864b19cc19243238ce60c8a190c6730641193e311864e8d0719bc34146878cde1a1a12ac06d04a915be312856e8acf18942b345698c4a15a23dec7e30f791e0e3f187828e531f8c39447b58fc61ed23d7c7f30fe11dbe3f9876e8d271f6c34947898fb61e22366c7db0d991d963f590c68d1b1fac346474b8fd61d923a4c74b0e911cd63a587348e4b1d2c39246f18e961bc23d6c7af0f591e5e3d787968f0b1ebc3c247758f5e1dd23b1c7af0ec51bbe3d786ee8f771f3c3df47738f9e1dca3b0c7cf0ec11ede3e787b68d2b1ffc34a47a58ffe1eea39ec73d0f491e3639e878c8efb1cf43be47538e7a1d4a3d1c7a30f891e863e187a08f171f0c3c546f98f861be2348c7ed0d211d3e3f6874e8df71fb437d46798ff619e23fac7f90cf11fc63f886788fb31fdc33c47d38fea19e2309c7d90c251a563e98612802b1a5400a46938d260052348c69100291a363468014a15b033c8565131863a069c1488356a06703cc819512d833a44b2879c44121e5422602b9088a0f7189c83d50a58ce24292342c66f0d093f4e0278fd29f2b01647ca4fad81c63eb21fdc07707f508ee02b823a8487015c121423f80ae08fa11ec0570479090602b8240826b015409a409180e20242097c055025d3dee0398f7a82b701cc0ad415980e605620afc07302bd0f0602c83c0878701641e1512f870a3ed27b9c0571ee51c2e38582528d971a9c3f686cb022d42b6856805c8e070154381512d80d603b40b2813ea257158401a5129883a11b282ec0d120b904b602a81b30259449e14580d506d20af2892c0ad0bd5448e2bb83a8a243012408f511f836e14cc0ef511d8a6607821e2c0590789446e0db8516a233198c25f51178a6644560db8514a2273f1c28a4711867a0cda371c7110dc54446071846c8e771e8c39d476b8e7a1daa36ec7eb0db9443e0758122a21b0a04885c0dd057d442603981bd2201441e0d980c2a20b02ac05785168d8711342da40a58d860292881c0e50882030a880c0e521ff110c06146998d3201fa865c9e9069a27e236ac2a1057d1b0605286c10fb61b548658122a1fb0da40e850fb80da419a87cc7550d491a5e037869721a543de3e8874b0e920dca87ac6df0ead43ce02b859f078543c61fe846ca1df42540eb50ed86f60fa237ec6fd01494076147901ca1d71d5c3b3c7ed0ecd410e03a829b01851d6605290430249)) (q (ReplayFast.packedGroup 6 0x4dd68d48ed0919f015402c80bb015211c47b08d8f1e9a0f4424e88cea6e702ec05b8514a6e308cc36b8128904b02dc05481e48cb7196c33180bb016e02a423885151e09196e32d9371104a212c05d80b9016e20ac1b2834d0a2a3b8a9b8c0b9016e015c02a83030c820c2416583628d0f1774340465b9096196c343536f869a1f149b6c36b10831d2440446879056206402b8055061e1a1c1a18349061a0b2c413468780b2015c15c836b0e7e3df47f786870c66176c2d98840a4bf0d0492f536b82a2064a3d5cfe10f554da605c80a9057d4d9e420882f076620da9b2c0571cd2092c70d4e278492091c7135363849220629b0c05900ae4d7e2a985b0a6bb091c71a535b80b24d661248eb0a6af005c012821ca6ab02ec0548470a1d31aac3ad83cf21d147760d091dca6a70a24862468f8d1e08b27fcc1a5034e3fe29a8c61b0c3e082a9a7c10901fe064a9a6c2cb067a0cd29a5c1b9025d4d261bb83c907694d1e0f59345852e08b29a1c7510ed14d067de83c4a67f113c1e2533d8b3e4a9299dc0bf015e079299cc5e70ab616aa99bc41b266b0dfc1fd5333851a032c82d533189aa4032997c20504754cb619f867ca657131c0a25329834a03cc0945327835a1b12992c38d0c414c8e07f801d023d4c8605480a706fe014401a531f89ae3e8a98ec28f04654c6e0c19256a6330e9c027857ca62f0d040ca819901fa403298ac12f06194c4e02b823d0056030a3c7c7df0f66159a0bbc78f02ed4c3e2ec930ea62319042dd8664a61f0e4c2b3530d8c0e192a985c47d0a6e14f426e91c920014c260da927aa60f1f242fc530584da45aa981c3f308494c063ba87b8a5ff155412c85cca5fb1f643b98414a46f3f843da923705b14bee08d8198a5f313ac83287c2a5ef0d04047827ea5eb0d341b6517b80ee01d48bd52f38aca16ea978c2af0be94bbe73a83cb1ced4bb63da87caa5d7043c16d5027a04e0182974c4bd0cd14b9e22d85f29f1b153c3128f8ca5cb01dc03984dea5c71f7c32552e19efa1a0a96fc5eb0ba5339e2ed868299bb339c66e816718754b763ef871f1f994b6e16c92d98e4a1fa432452d78f6e1c8a1f0c2c305b10f7e1ef83e1205d4b56311835306c145f68be85cea5a71f7c38f907aa10f188c84352d180ee01cc8da52cf80e201cc0ca52cd80720172965c58f0c414b263ec869d0be54b1e3ec87b70acd4b1613f80b3014e0afa961c01900560872960c6730f5d4aee31892baa57f175c3fa52b9a5720b9295ec72525614aee172864925731a843f452b788e2108a95ac03900be429c3f652b38c4619243ef87b30f5e18242b452b18fd2192a957c2a3040208f2956d02902454aae14e92a48c1b180c30684a6a553081c1048620a54f01b414386c4a54b07e411e52a386820242950c515015611ba875c43306f60eec87583e8a53f07ac346529d886e0dec2c383baa53703cc3ac529980de10d43b2529783760cbc0ac52958c661a0a949c0e1252306d4061528f81c24a360db80c2a517113c1e15289888211b2943cdef1d623b740da829f06b949762ea925c8ffb1ff43ee52858bea4a0e34e87e4a3a347441da507fa0fe132a940c0e301b6311293fc039080201f28c8c4c707c504fe0d280f3027d078e063803903c614dc2358163232149f60238116a4f701d415280c2a2670f5c899527981d603cc61752778212403293ac6910d4d435686a909ea4e707c484f527180a649be2bb821ca4db014c01a526b8aba49a63218620a4cf0a1c0f68252a4cb06e40818134a48b111c9225047833e411c09352639fc21d0a930c3530c9a3dfc7f7525f811e066292ec54f0ad1496e3d287b0a4b31eb4403525781fa056292ac5d50fdd494e30d8578a4a3097c630524f854a0d92926c47d091d492e25e9000a49311442f5524781be11ba922c3850789490e0478282a4831a247c8523f8c4e1f6291ec41708d148ee3ec869d0bf148e6161872505ad48de307856689a313f4268523588fa1252919c349064548c62eb87d2a45f18ac2aa83f309b6172c2ed84f10d0148b6161834d05c948ae3988fe11f9948a612f8fcaa44f18ac311866f210d48963f0864aa44715542e552218106065290fc3f309b548763d48524a437054426e52198ab200d2266c4f50999485e3088324a42b18ac3245213854a0d8a208c45d0bae1042908c11d0929483e2ac8557006947c627691f0a41b11f426d520b82a2482623e84dca40f422c1b6520583b607640615203867a19f2900c25f0b9947fe3cb84cea3fb19e43008648a3f71fbc1629063064947e612f83328f2b1dcc3ca51f7858a0c928f9c06f00d247ca8fad0850c9147ce22e8410a3e301ac03491ef839e05da83cc2a5065e41e23aec75d20ae408c8f6d05b001608b28f5c06f086e1d928f4c07101b6030a8f3c04d01214796027821c83c7038c0f151e38d661d5a8f0c3b721f2018287fc1b701c643fa7e1c4a31fa23f0c09451df82de01ea8eec28b06d20d5a8edc55b0b95476614583690d8a1cec1ab51d78196100c021807ea3ab032c20180430d31474e01f83cb076e474687c805ea39f3b1c76783d71d853b1e1e583d11d8d47360dc810302b1472e26a8f7aa2e701ec8b981d2a1bb06ac17081228233092486e828f03e200ec82e80eb0d4a1a9c818906d204a407484f82e10fc604628e4c0fd0362) (q (ReplayFast.packedGroup 6 0x2a402c80571a963a4c68083d723563a1c9c98e969a9707cc9b4935509e202ec054805900aa00949bb8d8519aa35841eb91ab01a209241448d771b124ec47d0846d1aa2352c20b803d0346360402e92990d494dde0f9936926aa13c405d80a900b24ddc68591cf23563b4c9c9d27508d94dde144824901a207cc0d6870521be0b7c96b9376a70b192c80382d8a6ef01649c88f1e902310e40d684a310224dd6068824905121d943ac86a50006017296cc24910ed4b5e24d8876a4eb00949d88d36a35719ec7008546a28b126c41b4d2980b2451469483d91a4d45161e883cf1a69414e02c8f539ea60f441e78f029ea73bdc79ec3d91de93cd679b83d71ea53c661e583d11e853b261e883cf1ec5396e05c91a89c1f07c4862460da5ae15ba29ac28f20a514ae12391aa83e714ac30681f30a6a19f41a0860d0046005c08f4d938a82034402c80571c3e321c01e87ed214e01722a0c2af04924df229ac0b900b215046c98e0f0a6a4dd2707c05926d23b341ec8ece9b2702e41e783d110fe14d4440d3691da921fe9bb8f608a8302ec054805700aa0094068887f079e0f2c1e888810492383c7a08f611b263da49d8854108da397c70a83fd083a00f40cf83b11989383e05c80b700aa14e429a8e0f1b1a1fcc16f82e106ca3c92440ce9d0a6a3a6243fc05900ae21fc74a8535181121fe14482491cb6034443f81ab21bd21fe34488811ca221fa72dc05900aa36146c383d90a6a360a728c7fd2101380601180170316047a6bec33d02b10ec614481eb0d3201fc1d886b50e0208b269fc24526a534ee0cf81d69a6f10741414d318cfa008c00b8341023d348e4058845106e212c31790810fba3df43bf8fef0d02129c14a82e1086211ec81f41f38a5607cc1e584bd09564e920f9c60d0a5607cc29884ab0046005c25e8837108a18bc33e881f023e0cfc4138c25a5b23f320facdff079e38020f9c1f303ea0f3c2468c239e7a14f470241f580b207d20f9c05903e607d62468f3483e7033c255805700aa0f3c69184bd091a20dc40588451afa308c6128ef11d1a0ecc1d7862f093e19243ee81f303ea0a541448d2b9e3246bc7644d23891a3cf2683ceed0a5e3bc267cc2471c6d33be30382d899b71f7c38f83e09813016402b8e9307b23a4241fce5107b2393a41dcf4f07b23d4a295c52b10751836604805919b6349c1ec83d501a64e1467180591a5234b468a866300ae3404422880b074220dc41f862f0c921f7c3ee87b30efe1834253856b08f211ec01e81eb24ea42f2671c0591a5a4e1402b8d01004e005c1d48577273e33da66dc059181234ac05d80a926aa14bc29b8d2907ae347c41b84b1108a492c671912900b2338467581911cb63102604c0bb01520f3c1e88c091a7a34e48a28d3e981314ac604935519b533b6124887a99b70f2c1e78d2119b64d5c67c4cdb80ae340c123887a98130f2c1e883cf19b633bc68b8d350cc614cc67680cf1812302c02b8d031a2e015466b8837101621141d9849f094a0ebc32487dd03e607d414b82950f9e212a677c0bb016e14bc800851699c702ec05b80a9004640340ad833f2252066266dc05700aa34ec69b8d0719b6348c29e853b19de4ebc20b8d3119c64e4c24384daa75f02ec054846c9a6303cc0cf80cf07fa105c20e8d31189210cc6cec1671b39396e0b3881483eb067c3629023229a08ca0f9c1f503e61a52476c6490d2a1f72448c75b20ae3f0482d8009024914ae28c852a90eb17042df85530af914ae2959381097d14ae9d7887508be009447683d12766193c3ef87e70e3e1eb4295852509ca396c10693b105ba493444853b58ece1bfa9b9c54f0acd3d9614a90de9cb7033c05d80b90152015c2388e991cb600f412381eb00ba1a94818937300ae3a6402a8d8d05121fcc11682df1ec94ece47683d107964ebc43a845f270202ec0548057004a11c474c8f3b2762396c123887ea76315dc8f248eda70223b422f80bb015201649d953afa75e4ec29d9c4711e954ec69c088ed00b24e0425f8f52a75f4e041e583d1275e12fc7a153af87a221d422f80bb015212342388f6290eb117c05d80a910ea11c469c45b38e3e0b722d7c5b30c2a16ba43ac45f017602a402c887508e2349a43ac45f07960f449aa8d2110ea4e042e0487580ae340c9c083a10aee33e4123887f10ea193c2758472a75b3c2c9d5c3d11df54ea677a938987963bb29b2ce2726c94d5e2bb93569b3b01a401c807d0d6a1ac435490450eca0174111812298f705bc9c44c6998d236740b58c7a98d305bc0b28c68a74f1b4409153a5908a20dc317864f0fbe1f7438f877f103e0b6430884a6a74720343b253a18c561a029cfc24710314e761f985caa7370b8414a904691db12cc25688eca733023c2135397869240229cac37b07c54a6e0d2929aa72702dc011815b265a40329c8c0b9016e0d929c7c7df271b1c7c16b538b842641ea96ed2dd0c9d4e2686c807ca70f004c00291e0a6d70cfc9b553818cb64e04417538580b20f3c1ea8d1ea7070f3c1ea8ee8a703117c41d515b8586456a9bfc2b906e5474e1bb91d2a6fb016402b8e6d9c3e092c7354e2180ae38841258e6ca6f74b5c16b537986ee0e5a7b2c0b700b201546c68f4b05c2161c79290751ec94dce15f8ed48cb74dcc32d5377a3523b5a467c6a70e9e0e5a32dc65b119d) (ReplayFast.packedGroup 6 0x4da464e88630492437c65592970232323a22bc1f326d2115c43180a9002e02440cf83d5019e016420d8ec304921fcc86f82df27223c4a22bc863016e008c0cf81590636033c02c887b08ae213a43dc06d00de3aa4765832f0492437c78d486380b2008c1448295051e3af494b8ea2909f067c07580cf007601643b286bf207e1a9481e805d20ba1504110826f213e3a8a415c16502c6033c02c80a900ae015400b8c691b5235146de8091033e106c6e0936900de10ac6d98827a0ba0a2480d45499a0a07cc06780590152015c02a80170cf6213c2a4854b104e218c0b1816510f60f544158c691b5236f4048841b04e209e46e093691b5a368c037842b1a8a1504147903a90f7016465a8d151b85218e1a08814905712ac278805900ae015468a8c8718aa328465d819f0cc6348a413cd050cf6213c2a484f10a9607cc0b78815067e12f4413882b108a212c1a48e50909f34140f9803b021e3494431807902de34440c88d1f08be015c02c8e91109e34a412482731d99218e6828d2503e6043c02c887b032231a465a845f10c521ee692867b03e64544694845f10f609dc2a04d29819e00ec05c80b700b2015c02a8e911b06370c7278165048e213c83b833f05be0b841ae8f1c9a4b02dc01183411af9347e0cf8d1d819e45ca688c1f300b201546c18c5508be344268ac0b70046061c6be4d1182de0d044314d05817202dc02c80551a0a067c0ce81a11a8a35d4688832706c53446682819f00aa01640d18d871f3e4d52682c0bb015234142384d0da08a03ac3fd82210d25342e853905c8a83150402c937d1a13091c7154d0583e6342c6848d05021e02ec054881524be11b2684c1f3021e34340cc8d09102934360f980cf00761bdc35486f50d6602ec0548d0d1a2243c403e4d1180b202e402b8c8720ba46a464e4d0d816e016401181631afa31a2685c51903e6033c05b80590046074c0b18d0518d2056419e8d0983e634140b7805500b231547cf867d197214ec8a28cb69a0b058c05480170122107420c8d050152005c048841d021e0ec424b4d0582c60594067803b016e016402b8055004609c413c833d02b237046d18dad1b7a36a46a28379217a03ac67e86a69a0309dc1d84cf782de33da67ec06d03e21a4267bc0c900f933d68008d0499e71b343704ce3872248d266ac16f22e9334e30b849098f701040648c7a99a315e43b0c61b09290ec629d867c83e707cc1d880590ec2334429d8d111a623452668d3550ec31d841ea81f30762016477a90911e9d333e17087f29997459402e48138a7a4d523b0c1f310260ec402c8ee91a3e1d846658ccf1bfe38048e04ccf80b23ba479b86631e6212ac42293691056212c76185f106d21f3a665c05922323cda40fc5530af11d8640981f300b20ec42298ee909563cdc1ed86630ec221143f2864e83e707cc1d8881307960f3c39e84ab017602a402a8023002e35a46bc8cd31afe198c42284710c9e14ec3ef871f023e207c7e6932d104d204e1d88813091a07cc66a80bb015201541e7846d0e7a335a409c3b1091a204a43bc74906d5204e1fe81f319aa10e41d884f1016e015c6718d0b199606b425188771a72342420b841d0a7a14ec6998c4b19e219f403780c710264e6c6728d1d064e497c8e24ccd8ece0f9243bc3b119a207cc66a8ce31a16332c25181ad0872015c9b48877199a107420d8d031a1e34946974ccd80ae311461a8c39082e3494621487788720ff466581ad0cc64da46668417018e01a425181ad087217042df85770b02333c02b937519e6092c43b4ccf80ae33f46868cf51fa243e485e4ccd9a02343a665c3fd087202e402a8cd7083a14f46168ccb034633348d48cce999b0154063803900ae33dc6664d0b99c633540f980551a16128c9aa8cd69a17338c0f98cd50872015c02a935519ae340c0d68d0b188a106c69793691a1e349603793749a174d541fe8d0126d2343a680c0c70072015c6818cf785121a62671c3cf19ab33441d881f300b234a46bd8d2700b234b4685866300aa33540d6842f01a6015c6808ce31a4a416c38085c10aee33dc12381eb229a08aa671cce300b213c41fe8e931882106c9064e9380b2015466a8d0b035a10bc0698d9d80721a626cac1eb0455342e02b80591a020a249b48d0a9a4b02ec02c806900de310499b8d249af712341d84d4f8bba16226a5c5dd069a4a52694ccd107624d54688c4bd0631341605b8023201a0cfc0ad4813819e204a668c3b103e6016402a848d1a2a334439ec4a3106d141e36d873d0a0d33661e883d71dd1316e3178648902703cc6ce43b183e64da41d88d2900b2015462d8c0910260f646c18ecd09364b62409c059107630242788055004a3d2c7678d8507aa034c2178249051206b479993b1107e00f466c88251c12147c409903a99b302dc05480590a8a07740b18189196e01a48674c5b80ae01541e883cf1d3236344088ed487634da40f984f1017602a402a802526aa352c1e583d11a0a344466c8d651af636548d580d104924ec47d08d5508da353c01e83fd083a068c1d88c5a9a2307cc9b493551a960f2c1e88d051a22204476c4d1183e6352c251936926aa0f2c1e88d051d264b646884e93894613c405d80a9235611b493a92d91d8d341627880bb0152015c6828e8b1d3e46ac9c94d4b83e64da49aa84f10176)))) (q (q (ReplayFast.packedGroup 6 0x128c7b090010a1d0eb61b9852d0f5a1d1a185c10f092d089e30b861f0619088e16f836483c702ec05491288393072406780d1018e04641e783cb26d23acc7578c990616378a0e4c119079e016402b81c903c64ea473d8f07217a4d5c71b41e383e6072408c83cb0172015c0f18e7520ba46a475741e383e600ec0e4805d03c6396c9ab936483c702ec05481e31e02079e20b846c83c704640e481f300ae3a0482e8eb9217a38f402a8d7301d601649d6803b00ba01bc219837b03c61b4c4098df70ff6067c686822320b5078e02b8e8119fa099c75341c98d4a1b443538119079e07cc02a81c903c6089c8298d6d01d6079c29983711e09079e0f98119079e01546b680eb204a00ec08b816303cd089e0e481e302320f4405d80a900aa089c8608d6e844f04641e880bb0152430408c93550a6e1cf478441e38d4a1b4435381f3007604641e8810f00ae015440583ad044e37cc6b78e7d196e1fec0cf80eb1dfa10cc1bd81e2875b07cc02a880b0d4a1b443538119079e00ec02b8df11ada39ec3fd819f01d604941d683af03c7078c348422783e6015435386b302320f3c01d80bb0152115c23583fd083a150411384f10cb612fa2a0cd4919ee314222bc6ab0df207cc02a85190a7614bc33e82271a9235c40d181d302de05946288d151a85089e0f9880b0d4a1b4408c80eb044e37d41b8c1ad09460492113c1f301d61a9436886a70076046402b87f70ff6067c1d684a3075e1a4473f81e3844e1d920e4c6a50da204641e783cb07a207cc02a8eef1dda35a407581c90a7a341c6f684a30fed072608c83cb079e4d547764119817602a402c81190392078c1b8938308ad0dc602c81c906e23bea22bd0c11de90dc60f180590392015c73b8119002e00944098ef501a60dc435290bd24de38d21b8c1c903e6015402c8d6b01d604640f188131dea034c1b885331df206b42178541068614fc0e386d102460b7c22b9203250d115e02c80571cee092414493a286e3072402c81f3023201546b581e310263bd406980571cee0dc477c81ad085e4da47588457051241749d186a48a83015402c8d6b00ae39dc1818edd052a0b84407903e86e3072402c811900aa35ac0f188131dea12ac02b8e7709e24e0422f88ff0a820dc41a182e10606229a1b8c1c7118e0dc4845864e8a8301640e4811903c6204c77a845f00ae33b473b41e380aa01640e48d6b02323d4c77b93550a6e451477c41c9823207cc05d80a900b20154013801726d2218c43d81c91d9e35841ec8ecd1da6078c23583a90a6e15dc768854125ad078e02c830b193a031c02b8e6b07fa078c35390bd26ae38aa0f1c0c700761acc03f41c990f6218c08c81f30076016462a80eb03c607241858c0904920a2482e86a50d4e40c48129357107e07ac116858119420e842dd4ca18152005c89f80908393016405d80a9002e072441d846b25463e820f1cc5501a2043c05d80b70152016402b8cb5107632ec65b8e971e920a2482e86a50d4e1acc0f18ca11ead32de8008f96996b31540689369007601646828c090492417435386b30df64d5c41f8d11196a0f6465b4d1183d6009c00b807f07fa085c2b283a89a0b02ec054846d1a0a4d5c2a04d05882e0ff4068803b00ba1a9435386b326ae364c144807f1f5a016465c8cb3194306b494c4c5581a200ec02c805700aa356c6c2824907b2360c02e86a70d660c2c62a93af190f0ff403f430b817602a400b830b083a4a8a43dc1f302324da402c8863102621ec9ab85410cc600ec02a8c8701a6017435286d119424d8c6b080eb104a0c4c29982df1da206b40914ca180b2204c43d93570cc64da401d805700aa356c07580d30a82017435286d100aa016402b8d5b0626209416f8533024606b474a4c8782320164409936900ae3a449b18ecc90f74da443d880b104a14cc02c80571d2e3d3c7698f570512034c82e81ad234d21ee02c80551b11218e08c805910c63cd4409884e90c704640f9805910c620ac33184bf00b207cc08c8863105602dc054853f0cfa0d040ee4863821e204c24b484f9e6e0f547a7482b90560f641eb8f3090573ccc1ea8f4a839320ec20e8f348233016408c81c926d2379a2a4c6b500f5072608c805900ae4d8c6ed411983e600ec02c805700aa341408c93690392027c0cf81a11ad6356c6c18d6107b241741248d851b121a9435386632062409408b800f01de08ac95d8844839307cc02c805700aa15247488d831d9a072482e454983e6033c01d805900ae015422f81d30dee1aa4366882b20ba15246ad482b80b201546b0854981d6045a22bc05900ae4d6c73b41c981d644f208ccd0503e6033c05b805900ae0154011816302de059408c8e911b0632d46e1819f02b20c6c0e4827504d6393c75590bd03d60a3c86a41c9804602dc0ac831b00aa01646c180571d223b34431905d0492437c3528f1d20da4a5c9398eaa823307cc0b78163019e0164054805700aa005c1ea882b0232356c62a8d770122106c9b48d811ac2218c037842b20ba092435286ad0eca1c6c0e482bc8233008c0b180b703e60f54415815902de152468280590152015c00b8119181239dc6438e871d2e02449b4841b1cd63a3c037842b08ae09bc19785411c3e3a14145903a88af198c9b491a104f504660cf81f302c6008c1ea882b02ca05bc067805908ae) (ReplayFast.packedGroup 6 0x83416b4f198c4e47d2780d38f21010e0e1c188089db3056c8c24ed385960d6c1994ed18c6a1a8a767cfcb066606ec0ad4ecd9f7615a2765c2c3271d3b2625886489d8f10fc2384ec58c7e16d2761c1cf1365286609d8a189d7b01dc7bb848f09220dfc08d80349d5718d427e86a29d5349642924ea3817e0d9274fd2370fa53a761d192109d3303f408f4aeb8c4618945754db3868a36ca46bc01711ad3a5e1a68db290eb21d42bf4d6f8c5e35ba74ac1bb06c53a4e3c8921c9d2317546bc4e8f821e0b62746c6890cf93a2e85786489d1318dc1a686829d0f043c09b81969d0b3fac8af4e6d869242047f1915e9cd73f348039080871b0e341bf8578841308240fd857a9cb71a1c6d1cda31005393e7f686829c4306e4081815a9c3f038c2384e03a71e193a700c72107c136263378d8899df1ebc3e987df1fc233bc3254dff8b6e154c6f24de98a9e1754963481f8b6e207a343c6330d0d379e92e85f5048a162a6f2c63f0b5516ce2d987de9bc7007c10e4ddf817a07923fec7fd0c912db61a48b6c9bb718bc56a4dd99f8a16d26e0c34922bd36f6029842699b7336c3264db3a40e19326d6c3a51b53086c2be4da38fc242026c9cfe105b136462ee92949b1b083416e4d898f5e1f7c8404d8786921f8a6c2c5d50cf1222e00b888a9b030a6c15f4d7fa1321a0a6bec67323f535ee337862b23e935e6842864e9aef18bc8fa4d758c5618c45454d6f895e47d2665c0cf199535ae31b92609ad3014c8914d65834642526b1c6732081218e06488629a9f18cc6a74d6181a643a26afc0692665357606781d29ab7110c9504d53835a3f0a2d0c44f0b411a5e06986969937175464d484f88a6213a6a6cf191e6935260d4932a9a8b03348ae4d4381ca4a2269fc29f252534ce02091de89a311dc26844cd89ca1332698c5d723e534b6066919a84a30a441284d2b886e0fa2694c43320293496149906a9a4700e47b743618c460d8240ac42b1029144e0de85129a3f06f44074cf7808233da68ac103269534461a687c49a1b070c83a4d0b81be4a8a3f6c0c70fd9212e0de884a9a1306f48e54d0789ca13ac46e4d058b0e1a3a67ec15109bd33d626e861f067133b6035806d23ed335622882a70185331622e85249977043c24a4cb58cde19c447d4ca1821e0b7264ec1f90475326e109856899330a741204c7d805e006c10e46bd8d7a000400691d098db07e411f4c558baa159a628c61d0b61308e2aa857a981317e4941864e9807034434748ff8c3e0c22463d02900bd1a3e9c3868e914f07c498e48818c7218bc31a8c0290ff03940708544909f0f3c427487b8c86154c2d5483b9d9220ea425c10b266121160f58295045520de0de9256906b18841c088278abe00d2412c62b10f520561bc83ff07c5202e2cb933e8f1f15dc2e0826d0e7b197433e46fb8216136480645419cda092468445138892135c28944a58206408222bc56107e2172a1d7c25f04f507ce14e823c83c717642b341c98c5a153c3c7864a823317647c540bb8b0e4d1200bc055002e015c0e4811907a2357c1e78d8d1cb64d8c6b240178392046440a8017017602a423883cf00aa20946a64017902a01540e4811903e6015c01d83cf002e0ff40f193551aba31649b48cf71a16358a0f1c017017602a423883fd019e0f3c02a80bb016e015c0f18d5d08364da46c58d6300de10cc1bd828920ba1a943a5876507c6068c26085131b1d005e06783cf0076015405d80a900ae009c00b846b03c635746c883a90aca15dc6a9824703d642f410bc6a70df6085a0fac74b07c9078e02a83cb079e35e20e4c11900b2115c0e483cb079e078c25283af03ea14cc39e8c22875f04641e583cf0392078c02b8e8903e60ebc9b48ec4894b115c252811883c7115c409811908ae12940f9880b02320f2c0e4845701d602e402b85190a7614bc41380cf0e7a3a341d781e30a811cf639e8118904f015c7028dd9035a10e42518e5b26ea379240cc17f0121129643f84be8393115c0e4884b0cc6211441384ab023220dc25286490fca1a7440c86630b820e842bb8835275e175c2fc82af04923882425c4570232212c25e887e9097115c42584be90ff1cf49c0484b88ae12ac08c805900ae12f441b9367108a128c25285af0bb6212c43dd0130d01218e0208cd4907f07ac69f4827879e046240ac4bd06320722408c52f2379203e26b815a8ff7067c06a87588cb70b7c83c4541833e03ac2a090450dee074c0b791a91935078e06780b90152078c2a08fc10d5642f415f91511c5115061b890dd1a550ebe0cf80cf01d6417412482890d4a1aa436890310fee0ecc1d791ec88af04641e783d108ae220402b93631d31115e41b81f30232196c40583cb07a2015c1d784571d16396c7018ec7019e067c413445782320ebc1d9845703e603ac32d873d0a82202c1e880b900ae078c7cf87fb18fa377c06391a91bd2417412482890d4a40c43b2812104611fee0878cf5021e064440a816f02ca31b22a0c11907a20f2c0f9810f1e8232dc0f185408cb7115c08c81f301d6043c29b865b196e078c41b84a30a81196e22b853702320f2c1e880571d163d0472d88111d8d150608c83cf03e600ec1e880b900ae3da474e8cc51eb621fc034837b20ba1a9494f93571cbd115e05d80a908e204641e783d103e6043c05d80b7106e)) (q (ReplayFast.packedGroup 6 0x112c03b855515020fe467a8617090a00d402b80590172005c2f588d711b2228445683531f0533d61fc844b00ee155459685e90b2a188416a934f00464812596c44b00ee17ac05c8035029e137429c8645269e1882540c44b0aaa0fec018838b05aa18842ca86448f9f175c84340278682155412f85cd004e054467a8337055a070c8c14027804e155412f85cd0ba2112c54083fb07160dfc2bc83410cfa1a2c16dc65d091d009e2aa825f0b9a17442258a8107f60e2c1bf93ed0afa083401387cf00ee0f742ed83411d1a4fc4160915b274209d4150920503320654087813712960b6c38e8f7d1fca27142688b2d1d122e2a9d0ca810f9e155412f85d10b9a112c1fd837f0afa0e2c9f683411d1a4fc4160820d0bb609fc24a810f0306252c16d83370e3a0d0c7be89c527961a0a8adcbff172a2b7453a8b350572456a535cb8b057229aa521caad0572290a540c55504be174403b85cd0682023c6d692f707e20a041508219057e02a40708035029a06523e7c55504be17342e8844b00ee0f742ed834107f6009c1bf838b0afa08349f693e927e20b049f982af04ea0a849028199032a043c09b848f0956193c3ef871f0f220b6c9d093cf09a21f3c551834d15014f3e56a93e108ee133a9d0d3eb27de175c9e74da39b464e829f9c25f0aaa17342e8844b07f60e2c1bf93ed06824fc4160857d041a176c13f848f0956193c3ef871f092a043c0c182db066e0d0c1b0894ca7e30d047e58333029241d29f7ce0315bd4fb612f8341059649ac8a18332a7d7380c56153e98c8e1a2c90153e796fe12c45c653e5869a0d82306c60d05ad4f8e2e08f0aa7c32b342738adea7bf054427053dd88fe4f6e1cd848ea7b326bc273899aa7af02b40558364a7ab0a7c1b253d38c8616b29e8c34d06d54f3e9429214a79b114c2fc5387a70e1fba9e5c6350c6e2cb28f6c8410d0546ae0e391eca0ff18d427e847720fe1a02233c635201d11962338465018535be3118d6e904f46ac2b4455d8aba209a9e4c15106694f1e1cd84948ffb043c9e247b58c561ff22b6c7b51fc20b7416b810f0c1e15b424a53c58722125a9e1d08f08c54f063a586b091db18c44764e918c4a3a429dfd3870e394b8697087c6a77b18d423b84fd20fe3fba5fccb31069a2fe29ddc08b03314ee63da925ca76f04dc0c953b38ec61ee22b6c3910ad94ec66888fed9fda3f0a9d7c4f509ee267a87bd0f70bf14eb69c9836aa7534bb42fc53a5a4c60b629d1c2250b154e7e224850ea73705448da440f88b6103a9c9c69d0e894e4605f846a98130ae46044d7b8c4635ea749c4e51d2613229c7d0250ead4e1e7f284caa70301340cb534ba6961382927c339249e0cd29bec63317654dee0d19128a6ef1ebc4008680a6cf1f943dd858aa6cb0aac11d526985863ee28fec55324d147d68fe872505ae182c30391f4a6c70b0c31882e2a56f01c403b80a7016a4ada417c017105d008603980212639385e7b18e170a3e3da29add2d90665402e071900aa6af04bc1814ab188ba117c5585355897e123a9a5c4490a294d1649e84ad12814cce9998adf09e62b52999c4f709ea2b3a998c945095e2502995c1b5032535e63118d78a64b13ac2728ac2a63b0cd419b807525b14b6e0398075066d4b3e25784b313093c9e05380b103ca4b3a6fec989096226826fccdf91e4e148c6fe4df98a3a146c6fc4dfb9bf63c9428f8f2aa5b30b441698034a5af374c1b48e2c998b13ac66252bb8c6218bc5814fb98c4e3ee2951c4eb09ca2652950c193032e036c0f251fd8fd247f2590c4eb09ca2c8294fc0df08e14a6622e84eb20e54a4e2798e931ee14a1e2db866aa50717747ed52758956125a747c4750c223a3a939c617090e1992930d36d0d05495e27e93a0a4734a148404d8d821e363290ec5dd0be5486611c92118b6216b48fdc44f1f8947de27b84af10493a3e7478494a3e72cc42738b22a3df0e8440f51ed8f5e1d041b951cb806a0b4441a47938766353a3c1c7830f25364e6c986010c164b6a8decf8b0fbe183c9c651ab8c0e4dea2d9c5b30c9d469e23b84c897ff2cd45ca834d17fd466e20d8496a30b190c2af8620a2eb2b142738ad6a2e70e8c2135165a2ca27842748ad6a2cb139427689de9b27188c6c94be78c5618bc5f3515d8c5a18bc5f74a0b94121394505514d8c3a0cca8a2c47d091e400489fc37f1e3301441d44d939e321f4c3038d928b5f44bc2d7513d85960d64199512981aa20fa519ca3309d613b450f4a3397aa13bc5195123839e4bd288cd119158a13bc4f0511989d613b44ee50f1958e13bc4f150e988fa437e029804f09293dbe3138f6ea1ab0d347c950cf85961904310469b8d36192a239c473242942be165833aa14f0d348ad5007855e401a84ac21322b54216392908491db0b0c47650858c0e0b5a700c1cf1c013b660ad8ed9066d41ae62084a31891417627b86808b130ecc25886490fca1eec2c450538a9e18b47c55041858618ec34a457f8afe15ec1d29218a00b0d0c8025021859640563218308a02713643104ecb9d961932803c1c706e53fae316864a9f870b0c16b4fbb87164c927b7d2390cf13d6e02580909e370b0c78d4f4b839e431a79ac34d218d3cce157827a9e6310fc2a14e01869a38021b7c6f10e92073c19e8fcb066604dc1a191ef06de01e4157827e9e37) (q (ReplayFast.packedGroup 6 0x4292a1cc2c5064150de06781d120d2017aa1ac3cb1e7d3a3e30e861506111a5638f8673058a3a3c34a543389461fdaa18c2c7068a0b8a8fcc33d23f1379e2a785d51002200c40287b30f7a1a746f3542f8ec215f2a16d20104be4532a15c5a71be950a60478424875f0cf41d74d33819234ca698c4eb1a612d9e3378b6695d7189c57543df80de0f7a7fcc19d1ff147660d091d8831b037c0c6510f851e443a828c58720a202ea8e8c19f27d535861ea803f00bd1fde6b083cf1f821fdc008800323a1509e29292591fdd509627387d2a847038c8385207a40e192aa10c2a1251d4e969d293e68a4f073c2768526a83f13d43e2532580e201dc2125183a48a46b420f48a180e601c405380b11141008619f807300ea02c40599183004145d69929174a83b155c1cf8578a837187430a8306a8331b7c353494f8692253aa0bc1c306c516c632185b09617190c7bb8b0aa82b11f4240900ca827484c0da81bb032950462ac82190af5377e0568ddea81f06c48064b3f967e2e82a06c1b50321502e1238e72a2b700d40a6931c910322048ad540989ee41ca727c3491c9e41ea179c2f30c41501e16293f6a80b0c6477d529389ca4a4aa01c67315392d9e338867316cd50061cf847f09294ffe3038feea7fb01cc03a8338a7f719ec0cc4f419e823c5a9f6c07727d94fe60e18334a7ef0d241904f45a372137a7a0cf410cfe3d129fac34515154f860a793e0a7e70a6c15085cca72302ac9c853f180a615e26a2c0431a894fbe0dd900ca7db0dfc01a53eb81d604921c5c38b07f546fe18491bf060902e62aa80b88e431c8416b53e99d6a092473e522d8c6e48b294dc4a325352cfe5b88345167d4f9e1a4836c87df0fbc20f53cf87f2488a9d7c31d12414e860a584dca57318ac95c9214a727185c908536f8c862c2e7b5862095972b2c585536186922bc2967c03b00bd430e5268a57068a296a713ceb721862922577caef1c4e386a6fed2cf1bf94d3e1849317820e18827b5c2cd262d2bbe1258aee817302e42e64f2d9ed63cb433f8f68a62f0b3c01a5221888611aa75bc34d06a6293a438c01710e137d6155823c9ae311f4270818320012d2e73f8eb71ae21fcc6fa4b0b96960d4c585509989e2136a801c14f09c13fb61a48fef21320c8a780ceb91d5709247404ea788ee13f48014e939eee00d408d84909aff13c46d14d7d811e108a6bbc61f060933d61a48d7f06452f7e3138d7c95eb0d241a68af49797250c27e8940972f0d2418f4b85868a25ba5c1c2b914812d6e9d789a909fa26825a6c9b115fb13cc4d34aef9c4e39a2565c34d06922bf2556c14b09c12a06394880294cb19045324a6b81fe04043104a65859e0c12521c1b506c522860f281908d734b4c84045f78956380a16dcfed1d1102e62aa82db0af608642bc80530ba20dfc2fb844b00ee0d044508cf50cfa1a2c05c85550c7e17a49b08621006a03fc9a78109032e13740db91e8817317dc2aa85d105b615e42bd8053043222841bf8cf5089601dc2f580b9017a00d40a786b891b30ae49b748a186fe112c03b834107f64cdc97b82a1057e02a4070803524be03f40ca42db914217dc1a0857705b6207c345867c85b715542e8844b0bd6086c10c85f70aaa17442258077017202f415082db07f200d40a784850d73145426e42dba5ee15542e883fb07160d0413f857705b61ae246bc4f51d2522ee3318eec915b0d246c842db85b619f235cc68b22a117de2aa85d1089601dc01383410cfa228410c821b15021ae42fb857906fe0fec45686430bd24d8452148ad8af20dfc22583fb19ea01dc2f580b9006a053c26e85311d7917de2aa85d1089622840138a810d72086c10c820d0bb64f3c2fb85ea9117139c75545f786823a3403b85f71116235c45683f9148522b61fd838b24d60b0445d88ad05ae1c8c38f869d0e8217d41b585d716b60d245ef48ad915a2e2a45dc62714d622b415c82d714ea299439286710bae139c33c48ad97062df45d0845b0c6a4e82445c07711162ab41fc8a43002e236445d8b2d1159290e1a09205006a290c0a79220955b0fec1c5926b05820b5c39187250d3a1fa42fa864b2102175c3178bca953748140618083262d222e1a08077055e09fc041888b07f2290c00b88bb057221c2521d3e90185222e1fd838b24d60b0444582b905ae1c943f4864b210228f63178a6c91173c043138b85169a2e5c9f38b8d0bae19cc2738d768bef0d04746888b1536290c5568acb15de2af41a4845b06d64e4c2fb488b911601dc1a093cb1d4e0abc13f8083018628f41fc93e98296142c01a93e1890a1372753cea7155e2a842eb9238a797192c8408dda9d4f1f943f4869d0e9217d42eb836b159a0d245484a3da7960ae451e8a3f1d4e29129e5caaf2796368a9e7c3411d1a17a42df53cb954a13f455153a197062e5427e85d71fb54576325908122b9456e3168bee9d4f13f46d14b2d86920d82540c08f25ee0fcc15082bf0156076c98b48a186820a0413d80830da91ae6013835f068219f474685550ba2112c0b1821904360c44450857906fe0fec67a8b2d150217a411d8e811d4e3b9475c81f1052a09d435c8ca899eb112c03b8617090a00d405c93610bd52a061a085550ba2112c0138e8d0cfa086410d88a10af20dfc1fd8311165a16042f4823b1d023a9c12487ea9143) (ReplayFast.packedGroup 6 0x46cc7ca5565870a3e52ab1c24718760bbc61a526d870249b2ab0c057290e0174619803703f200fc01a8381187d557e0d5955d98760bbc616555b820604baaacd0b71859555e61695559a2a30baaa9c0ad015e17aaa98c1ad035254c461655518be230e2aa7d281079e092c01e9546aa9b04d4616554b8be23132aa4c5f11889551e0698060aa8b0bbc61d5543a8e255061758c3a9c1f01b4707553f986e41e461751bb8336068c8dd8c48aa7b14bc28a553b81b20a5c12483cf1a0954e68978c40a04f00040059026aa6f165c6255535867e0662a99d2af186d54c69328c2eaa5f066c099552d8b0e0ddc21d83baa59748aca1c4f3b8b2a4b2a678c3410106066266ec3cb079e3cea5ceccf119b92db65b68b9c970b2cf45cf834516dd2c265c28b0906a62d225c2c34d06922bea59fc94f170a26024a7c94f12b52b2e5658b3e968f193459e4b07960e0d4c5a3552b819e0742a94c33d2a3d34bea948d2f08063112a94c40907fe310aa15c44f2856169c01983c4aa1301b4a8452b5818e4ad2a93cccd0ef10eb627683acaa4b1d64448952380220ed2a90ce3d048e3a02a8fcfcb03760cca4a7c94f12a1547610683aeaa370d241a68af8aa3324b449181cf1209545e29780e3036e07929b0c10902b12e361a6936096c32d8459783451719545623b84a6a6fb18d49be55138b8e108aa88c3f30a19543e1a494ca9fc719347f18f74a64b0e84992550d8c56403a674cce91a21542e33d8f26aa130a4481f55079fce133aa82c6190c3a16aa7a5c4ed1e954e9616293a4a7fb0b2c9fe4ce180ea01cc1658fca98d331a46704c518c323142a81c3530d454b7e05a80b300ee01d496f550182ce074a388c07500e61c4287acfd121ea3522a7fc2bf04f953f692291ad08451d861d08761210553ee270947b09b5283e5088d91141d53e619e826b053e0ce40dd80c2a9ef19dca634a0b941613b42748b8ea63b0cf498e825b26b50fbe23e839b091e14ec1f7531d806a055c98e54f58aaa00c412f82d3240245ac7e5844b02ae0feaa79c07500ee45aa6d4c3a71b5153c612f833d075e0a04a77c0dd012153b62ac8219210547b61a491ed27cd53ae2ea85f4a9d3112c8a154e789e2487a7c4cf8924b94e369c6860f0ad5539626b8fb0a9c71764413422f83d6091c11749d3946a084c4e952bd8c624af47e14be98836479a534cbe914d14c062ec8415260215baa70c60f05ad537e3aa8786a9bb175441354dba1f2514aa6cc42d08c511be28c846ea9af10748f354d581c20a0aa69c0d31ac153460e1854696b718c49034b4d96b62d344dc54cf8ab61732a66c2130d714e8e31d93a29e670d147ba836b049e3ccaa65c6731f254d3e1828309037e4d3c09754c989c220dc26d48bb9e7e22ec79d514b803a452aa63c213104d53161068f8aa987154ca60c3a10af152fe33887d2a97b116c2fc54218742123a9fcc45128414ea69d4856e99fb0fcc67e4e7188a211248ed4e2f837a4fe2712ce250492091c7174e259c4a092c73841d58a3e0752a5dc0d1050e0292a5cc0330056009400e833f26b552de0fc91e48e2f521c12587168f0b03ac0cf8784a6870de41f29343073152d6028848ea95f0d4c163831ea027404c19c4d998c62192a678d4af19e23662a59c0fd02021372a58c5dd0c663f6aa11c075054e508aa57c16f1b3135de30b8d769a0b10ec68254ad818e0182a55c1a101ae1b1a6cdc441078533ae71e8eb9048a3a02674c84125e931e62a180e30a8d319e633816b02ca31e2633cc6702de366a670cce11881337e66f816719d13386675816719c1366663b816518c533c60b58d9899cb33c4625816719c936860b7816b1b41521e01e9486a95300f402f47198df21c62a53c241047a0bc410254a5807201eaa51c3d11ca952860798124a93f29ac08f549d9f6e4792a4dc0f3028109862f482610b99526688280c2a92f112426b9334a92b06ec19791c4a927112499a549186f6131c1f44d3d87a234f2a47c4c102b51c5e38b82bca91b0ba4178948b8b261882a44c3a90062047aa43c24b00b9521624e84b4a90700e402f5481815602fc236547f893a2612a3bc01b28ed51f61638320a8f706f40ac5479838204ca630c06d00d63182385cc3918661c2c61b547780620ea2877c19f21de048aa3ac945128213dc4a654738d12152a6fdcdf91bf541f62a9907ca8e30804151823aa5434a840d98192a8df003400990c4a6db364415c936ca8db25d40e7890ea8d726044dc81cf123551a615090d71f491a4e21e85e488f34114349847927d5519e1f984e0a37b0aac1204f318a123cc426d4827a37a180c41351bda37a192a476c62711d94ace2ea86252566180c3008ecca8cb11241fd479d8a06050436f879ca8c70fe426d546189d21eba6c4c62309de3622a2fc05327d9491e20c9246a8bb161c77d4c038512300a824c1b100e6038c824545b8b3e1442a2cc1412832017a9a4c4392691515e216849d2691515603a82a30185514e219837b07695146076819d0281513e28e81a31ab951360818d1ea26700ec8995147835a451aa25c0df087e1064048801f07f551262aa85cca87b50f43a0458d844a1632a23c62f184951162ad9200a5f3175c97c544390824f9a254c4eb0f5d11ee075847b0951510621d81eb20a150fe1ee85caa87b1cbca1c543b8276))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe2856c19f01d2000c93c956f215954ce0d586a901a655ac61b86a50eaa00240088765052a30d495785810b4e1fc4620542b8356034c95595770d4a1aa43aa86d1024600240089563189a50ac620842d0fe255ac2c09532aaef034c6b08c3f0702017c1e78c411896167c1e052ab8356034c0008007000600f40918c330db64114955875f0b021fc462085a7189a558e218829920b5555661e9527835630b40d39554a2d3009409742f3859e041c1795071854241c289cc0cf00bd449e1399138a1bb176c7d4829b299d231e149825291234abc61a419b91220ed2093d023114d00960128127188a449c62080bf07aa558a012c127188a00942158c43224e54e2012c127188a034c0128c35033601ac0008009185e06e40dd8c2d187a231c86e419b9896549c6188127188a034c8938c41004a30d405f9577189a165c2888c3f03360a541478c3d186e070c2e38c491ac234bc28f9168833702fc8938c412aee31342cb8511187e049c62280d30336416c3548d60aaef049c62280d3224e31040128c35033602fc14b905b0d523584ab15527824e31140698025186a066c0d981b1036a56a46165157aa4e118a893c025186a449c61681bf187a0a540cd81b9185e01ac0938c45036630c406b83cf085a416c82b95a722ae161cabb8c4ca2af1a3c1db824706ee30cc61d8c4b22ae30faabbc0bf017a55daad5c3c722f1569e0938c45224e30b40d98c310382312428f8c470a8a0f3424c8baea24f049c622842d004a30d40cd91271862035cad384a31892070c0de95a9987a30bc93c829505c201ac81f55a7824e31148938c31085a035c3fb5127824e31142168025186a06c40db81b5185e312461e80d309463fea3c6c6db0f1a12d285ec439224e3102093c025186a066c6258127187a06d40dd81c3186230bc62480cf00d642f46209127235e0ef461c8c3f0512092401f9038a24f10f421a8c4d0e2a310a85ec127187a06ec617806b036a30c406781c3189206fc6169279004a30d40cd843909460dc49ba929b1f8230e414786ab186e42f4422c26718651c561c2880a824f049c61681b31862033c0dc8c2f00d607046248025186a0a540cd80bf2b6e310421c87650e2a211461c8249224d211605e91a8824f009461a82e1017a21140938c31199e569a422c025186a02f436c9023108a0924ad3d1a9187121160128c3505c2066c7b28845203a0344ad1cc33186e566e1338c38aac7453c61f55438b8e310a9d7c417272140ee0689486824f06cc0d88c2d206630ba012c025017a566c61d40b78b3e08f2012cc2d004a30c40da8c3d036e31240d88c2f016e56e4626843d0532568c06895a8816f30c40da8c3d036230bc05b820304024ebc61b4025816e033c0938c4d2b7207e4619803d00ba1a9435686d10e36009461e91272b5100960cd81bb004a49e40924127ab62049c01e95a71865049e05b903b019e066c093805d00124ab2093c0b70336033c81d9077207230bc14c81bb187902de05e80b7254a56aa05bcc4b033602f42c085990b3e16746268c410876049c61681bf037206cc61e8c2f18620a6403580cf23a61afc61f903d016e08eca3881e904a230da05bc0b7016208e4ab182f9025649b4619412798961664626859f188210ecad78127189206dcaa155af815602f411d81f91866092cad6c2bf1871550ead68c30824f31042518c4d0b02066c16f81270db61d7cad783bb00b60034008903f05320a4caa18c3cab7302f4abe823ca75f0cec9d755b7a29e3f14adac387092956ce1e18c40ab370bbcacd55b1887610dc620912f188556be25183b8a0770b7ca388c37052601b405e823b03f230cc120903b189610ec2cf8c40ab5b569cad5cc33049656a68498c38ab4f312c06780bd03f24cf49528c410b021664626843b23a649c461f55a5a8e201b461b55a381e601ac0cd80bd0d81560e16f823aa67f30b42518c4904720aa40e18364804b55f41008c3703f230cc019802b004a4cfc62084a3093a312462384511f66070cac191172a7a039aad0c293189a0a1c61c957d2b0504d60df8134aa87550c61b559f85160a6461c8c4d01ca1114872559da8e230daacdc23b005e04c2accc0e1220d565621592a786f20f922f2c5812b2a31141518c3700da0a7461c82ab189a0a1495387650f461bcc2f280c1017a19fc62485150a3214dc618959786d2075aacac29d18720aacaa5559383560b849b8905b20ce1c040078232a6e300240059370ab230a1414e829f186a30f40f882e1265308cc36b9328ab1f0da43b286f30d8a1cec16f82ef23ba44c4616831b185e40fca9580e92add56360cf81a12b1330b417d8c3ca62f041498b558783da0a3c123822cab0703946229587018a039462280e11862560c61a80ad2b1a3104ac4823cab1b0384618819f00da039462280c5079e1fdc25194a918921a9435487652ad60a4c61e958ba2e23132ac4c033015e0f12ac3c42b085a561662192451881560e036819f051e091c295903b1eca0b7c2178431187a31246868c4cab03128caa6557faa823dccabec599189555ee0e185c722a955e60088013024a1b5c11655778b0217aaabac267186d55ce1e783d1188a14bc6235571863655be0b18158aadb06841458764aad701b4148905aaad310b421584311882310c6269537248954f6222953caacf) (ReplayFast.packedGroup 6 0xa401288110d7e3fec88e8767094630dc62487a30186171c621837b07d235262609104902308bc62080bb185a008c0148025085210b40619281199e30c20d3c0d10f8231340f98c35017630b40d2822f188203a401280c1055a0a9c61e8c3705c20c740d3911d028a10e42608d488f8307cc61a80bb185a06941178c410dce161c21d87c1102230e4068918905c254bc61e48118f8203041178c4103e630d42c380bb185a0694074802505360a7c61b8c3d03e2564418e82e12652127469291891892311c37f80d30dbe311440881448f8308bc62081f3186a161c05d8c2d01d2008c01480250f82524406280d304a2030c62282e1088610fc61e8c491886440c87a5491817630b40f98c3523120b8461e87c1291700941b25189845e310421d80bb185a0694373806b1aa703a481f47c1845e310421d81f3186a161c05d8c2d034a01ac37380e905be40fc128c22f188202ec61680e9004600a401280c501a6030c6228443087e31246a98c4283e700bc3e0825101a207cc61c4251826e1f048c4802f29160a8c154829d186e30f461c82512239522e3e095bea31308bc62080bb004600a40178025085210ec21c8c4d18920aac12180c3059e043424291049617550411d47c18f82034c0688c4518720a748d447c19896164c018801b004600a401787c118722c2c84447c1817630b46258599189a164c3e0822f188210ec0d286e700d603a4833849d188e128c6248e71004a17c428a852f188944761178c41017630b403581a501d21b9c833849d188e128c62486bf0dbe462418e816323b2447461847c185be51c42e6422f817630b4018822f035a4584624422f817630b41179491186a0b8461e948b0f82160416f86e7004a0d94a97c29f054a30e461b80d10492383aa48c7c10b3e312aa45c03108523f129ebcc3d24f630da8cec0bb185a008c014802522fe039461e90e505c230d28bbc5f12b1543761978c368f8300c41e0422f80620f048bb844d189202ec6168429035a110462280d30dce111c621806f0d8a408c2c08c4b0b3e30d44538231045e570c61b46e5a8b6312a36bc061000a08aa349c6d7114d0cee14e802f2b05094616f823e834f1b9438981f104a102ee05d81a7189a0aac61a833b054e30dc1508c390492407416f957c867702ec0d38c4d055630d40818c2f055a30f41538c37063a07c43739584834f069c0818c2f00d6041c08286e70d2630e43e0833b189643747df8c40a1bb10ec35f80cf21ba30c219dc0bb0d2630e414e8c35020630bc14f8c3d053630dc18e810506764674620858712d5467605d80c100620f123e0c103185e02ec3498c39053e30f414d8c37063a0a7461a81f10dce1f02349c693186a30ec177957ca0c31674a454693849200c43498431087631147ca8c408d2703440d38103185e01ac37380bb018200c40128fc51882161c8ce86fc834f02ec06080ad020630bc08381050dce00c40118029012a06a40ce81a7189230c461e8fb31a7e0aa46268c39186a09243498c411a0a54ecab9847118891a4e1df8c4a85db310c2c09244817700a401180250176030c3498c3d18760bb49eb4be386f656e436340bb8176551461a8103185e041c01280d30f4231146268441088610fc6208c4909c6310c2c384c701a2033c61c8c3120c2311c24c90dd17c502ee3498c3d017630ec176952e817710a40579545186a040c617806b0dce1b1482d86c72046415c3b587a3189a5244223843f188231142c387f1002602ec12495aca923040c617806b0dce10a4aa28c350d8e1dac3d18c43189a10a403586e70d8e1dac82d9057244652442638c49089a110c6208c450b0e0dec1db845b07c95246214803100360fa41f3837907fa0ea461f47a38852113c228844b18823124a488c428d27040c617806b0dce069c34987a10f4610a4227845108961b1c6208c4918861daca4847a38d26041c08287a31e76312aac2c6ff0f8340f484f47a38bd61a4a3d0c0230052009406280d3018611146224693820630bc0d39545186a1b9c07480230052009462687a3018a034c0618c450882110c6208c490b0e19fc3d087c10d251e860698c450886312421f8c43098e026481a87a1028214140b18519039a3f1c61847a3989a56f40818c2f00d61b9c0d39545186a561436287a30062571462495c70b0e0f0462055c78cfe1b9c34955c5ab0a00c48b78c4128f2551461a8587020630bc03586e7034e1b1481182df114e08cc37e8c3703d6570e12495c1ab3630caac2c43b086e5612adec0252b7a190c09955bd820e0414addc55b0c415516aa295ba8b53168c2d48620aafb009409946e7ab7a3134373957d0dce0a14adfc02f047956f63738285005e08ec14c8c3d2a821b9aaddc02f0475352628b8c488dcf30d41478c37052a30f4ade832f2b760a5c62680250dce3124abd84850a2d1b9e61a828f186e0a5c62685c718860a5461e95bd065e30bc18d80a301d200c42638d490dce1dac1f4837b23f63102adecc35004a0a5461e828f242630daaddcc35052a30f4142802506c60a5c626844b1886113c620837b08a231241478c37052a30f405180e906360cbc61784c71a921b9cadcc76b07d156de0d7952f05da30f2aabc1ad0352555aad7c12f185956a601983c0a6530a5c25185872651569e218843b086e31146208c4300ee)) (q (ReplayFast.packedGroup 6 0xa841568c35187204a66678c3c824f051461780bb185a1b9c0748023005200940f98c490442049c0948c4d06ce11440618223188a4a048848c310ff630e2111c22304a230c2111c22f1882090c61a83cf0052008c0948c4d03e631249fc8c390676300c2c080bb185a1b9c110812704460d9c87381ab22e230f219dc129189a090c61a81f31892008c014825118624fe41248c3884a3049c0f98c49044608841178c4101761fdc616412983e63124093822304420514617822f188202ec6168023025230e48848c4504a21fdc6184251824e04a47d48c38825308bc6208243186a161c0f98c49024e088c11080bb185a1b9c01180290492069c0cf8c3121fe54ec62241278442090c61a822f188202ec61686e704a2049c19d8c4d0b0e564c61e829f054a30e461b82490be214d462287070ebe4a74a968c431f2e30fa093c0c10442090c61a81f3189208bc62080bb185a03a404a80d301a2311461c919d05420a6c0948c4d186e1b642c38126867708841218c35017630b437380e9055a0a9c61e8c3703560b8487d42518442090c61a81f31892051461780bb185a1b9c07484d7188601bc128833b189a0ab461e81ab21b50cee0a28c2f03e6312426b8c43098208841218c35045e31042c390ea84a3030411081f3189202ec61680e9012a034c0688c451872467409486d30ece0942110c243186a07cc624822f188202ec6168025093a311c11080d301a2088c6228c39018214bc8ce82a10536143c6268c370b0e229c9da8250844308bc62080bb185a12746238243186a07cc6248023005208840cf8c310a660cec62683e921fe3114a9d8c3926764a3a1f4c0c1222d08861218c35045e31043608c3d04420a7c15282ad187230dc626806d03e2161c124935284431a4c1218c3507d20b7c3608c3d045e31040f98c49028a30bc37380250d7e40f435e86c7044241e41ae8c370636427a363c243186a051461786e71c1e41e461b46bd8b02161cac543e987d231341b386bc8d8302ec6168243186a1b9c07482e107d231341b3903e8d7b02ec61686e71aa50fa61f48243186a07cc6248145185e08bc62086e70046161c349905b0dfa415c3808249046630e40099109076e0f3c622469383e631240a28c2f004600a4012806f1886112426b949887d307cc6248145185e009406083e900de310c2f2c4d70a2d0fa61f48c39048630d4373905b0e02179462682a7186e092480e45e5845e31043738587049208c21f4c243186a08bc62086e705420a6c6268c370b0e01b480f88a6848707cc6248243054630dc03686e7053a30e406880bb185a0aa461e81ab0d8e1dac12880c1004a145a128c145185e08bc62084c109ae34a46214243817630b412181f31892088c37380e9005e094436081ab187a00bc585433b88a2445a17ec44929c909461178c41079e07cc6248145185e00c4012806f0002310c02f844909ae0fec357850f07fa1df428c8462848707cc6248223028a30bc1178c41017630b437380e9004600a40178025188a43fc2218c31033e090c24e8c470a5e143c26b8c4300de1b02121c1f318920514617822f188202ec61686e701d21d6435e806f0796310c61f84d71f2d088e0118029004a031406980c3088631120f9c02f03e630d411182a92b0607cc61a8223055202ec61681ad045e31042518145185e042c08486e701d200bc8a386db0ebe0944833806d00de003461b8c430776160412185c905fa1882128c02f04a1088e0f98c35005e30f4111833b01a230e414e825184a2160411e433b987a08bc62080e9017630b411181ad09461b9c8338367189a19fc477422383e630d419d8c3901a20b7c05d8c2d035a00bc11f85e5047507ce05d8c2d03e60b841118c3c83e70fa461c822f188207cc62685870d2602ec61681ad09461b9c074825126e2419a111c3e9187208bc62081f3189a161c349802504451a4e1178c41017630b4074829b053e30dc61e82e10d26451a0f9c36707d230e415087a103e51d762c38249034d0fa606880bb185a06b41178c4109461b9c12481a70b0e31340f9836780da01bcaa18c3683e702ec61686e7035a08bc62084a301d21d620d3c75d28de0eea0a2c22f188202ec61686e700d606940f98c350f8230e440880d10b02051462484a308721b1c3af83bb00260924862414587d230f401487c11872069c011802501a23fec06181f3186a02ec1178c41185a051421692811862088c3f9414587d230f401487c11872069c011802501a23fec06180bb185a069403586e701d21afc36f910305be0d9c18d8d490289440e03581f3186a02ec61681a50f8230e406888110b021b9c12486fc87d31f0461c81f3186a02ec61682e107d11f063e08c4d03e630d405d8c2d034a01ac1178c410dce03a40118029004a0a843d08ffb01860394622842d253640fc62482df05c243d66868c3c9ff71f0462680bb185a0694035822f18821b9c214844b08a211143638c43189231143af837b09460f3c1da4811817630b40f98c3510220b8461e82df1872069ca4548119872069c0f98c35045e310405d8c2d004600a40128811085210b406192810fe630c2408cc3907d230f406887c1189a02ec61681a500d608bc62086e701d2419c25187a3a2e231221f4c1a701a21f0462681f3186a02ec61681a500d608bc62086e70046) (q (ReplayFast.packedGroup 6 0x167c01b429b8536311461c81a700b2009438d86c1086210ac6268c43054201dc06146c198721b0436a8c4c8d831b0461b828f05363114069873903e21b5a39ccc392302555238dc6c1186e07c41478c3b053631140698c39034e10a4226844f1892313436b95b7035a30b236bc06d0d8a1c4c46346c18d82091cae046c1853631140698c39034e0164360802518761b5c821959b08521134223844f186631246218c4d03d601bc9a3829720461ce486246d798760a6c62280d31872069c02c86c11896009461b806d051e14d438090230e361b5c0618429089a1b146248739ab6e4c9c61646d780ee1b5c43e471b986e01b406982a1053e313461e95552ac51b5e2c885970ba50a6e61c80251896069c220829b186a01648218c3703e211c400b8c4d0d821b5c37f903d118d1b5eac388a718660b7c1398c3b1d1a0c4214dc29d0b3e4c4a0d3c7c10e361b5c62087391886079c61f83cb18821b5c38d87391886079c61f8377002e313421d86c1076e1fcc82b91af0ff20afc61e8c310536033c0d347f98e360094123912718651ce6620871b002e313421d86d70d820dec39c80cf18621e841db8757207a0afc14d8c3703e2231a3f9c43b20a251040f8957518651e861e884710a7a311a39cc06f0e36005c6268297188210ec8d782bf0536555461b86c503e2438a38dc6d70e721c6c61b47398e72310c6208c450f421f068468c348f431b048698757207a07c436a88c718991ce66208c45085a034c36b8023004a01dc8728c350e3630dc15f86d5053e313461e95552ad61c04692873785be0b84aa6471b804a1c5e9b490428dcf51c480b82808daf030415f46c7879e551a360d08d186a160436a8c4d0b0e310492286c1188a350c7ce84248d83312c36a8c4d211a30d42c38c410b02491462186c1202230fa360c453086e00fc1ea8d2f25e64d0a10bc24703d600f410b9546840b081411e46bdaaba5602356c28d20b51a4e35681588a1f10b41e3913a8603310461a828901a610a401180250be23134225845118863124037837b079e555c362876520b6408c3529057076a560416f86d684a331342258c4308a2312403780d3085207e41008c33186e0a1c12886c50e26499a128d531016f06b40d79588806f312cad480b6805730ec01b8c39053a0a44036958d019e0b7c02b802505de09446168c450056411ca84927900e644243fc906a8057039414e80250852569c872802b189900de148824f00da563406782df00ae008c01282af0602092c61d8c4b1866563c0fc84290a1e00dc02f8693187e014c35e40378852015c0118037007e30fc35ed3ed28b6310c2198c408a1f0da4352850f0e6e1ab618d91dc8d270f2c85e8c411892167c8b6450f8046009435286ab0e6e1be4898952b2ade30ba180d58d05be30e40688023004a550461e83690a1e0c0461d82ef05e20ba46169561215a4ab2287cc3d186e01cc61790af063a21ba180d58d05be0344011831b0596477439c873b0d524134ab0830118590fa664c80e5188a0cee61d825185be0bbc17582f105d230b4a158c3c8487312c2cb8c4c824f10ec623828d01a20f440938c3700da090c61a82491a09090e62383d1215631b461e82ef185a12740d59524824f0a340688127255e0cea118c5550af904b601e828d01a234140308c350d4a015c836812c834f30dc0d0956a825b009414692671a0a30dca2a8c34824f0f446828890802f04b41118c391896111461d8017034e30d4124828901a2090c2c085971882049c62386630b8208c434783cb187e15dc61981eb045a40c435294868463008c85e8c4901325562093cc4b0b2e31042c0812d044630e42228017034e30d4124828918620344128806518061a9435690bd20621c6c15e8c4904620da40934243825a111489241a7815a16642f5412d888a312c012812d044630e41448c4b048630ec00b8c3101a21114011802507d2311c33184710b7e14bc2c085971892310485e81a3034e128cad743e99896088c61c8243002e30c4068844504a2019435586f901a21114012847110e621c428c80c3055a30f41b3c1a12b2d090e222802504850cee1248c34802f111401280e3002e090e124812d986a0aac2cc9312802f0d9c62380e301a2111400b833b186e1a94836812d186a0aac121436781c61114860433b888a0194128c3d707a230fc62085970a2104b601180252062407416f812d185a0b8461e82ad221d005e0718445004a01d41539423220e016400b8c2d1882204c623849d00ca43e4a2995428487009402b859928aa4a9461b9267186508be1be880a84470a848d442218a7a11aa0f9c02322d1051614e8b0a8253403461740bb81ca41c204ccc31013202ec9b48c38813300ac012809905424402015c0230056006401680771886312c2198c410b2e4d0205dc057025230d204ccc31187202ec04c80a1085204a461a8145187a0da40f982df0442146429790ef03ae17ac00186f70b4e16643548c411a7a44e2110c429004a14520f9cc3d06d202ec04c80a3193a1c5c6194145986204a461a8429004a14542978c4722e2169c2cc8c411a7a51fa094c7f3199e049e16f90f481770aac15681291869008e0128029004600c405d8c2d045e31040a28c2f024e10a421d8439086610b46268c491886311426b83fb1f32144c61884650556) (ReplayFast.packedGroup 6 0x407486e413d805607cc616819f18624a040d68c49001617c4121917680b300ac0f98c2d033e30c494081ad189203146b08065187e0f3c8b18c40800b00dc61c800303e630b401580c5015e1d9482d903926ea1a94380800500ca08b41d985812b6501560f98c2d00560314036806b013630dc617865b0e0900de001800b03e630b401580c501c230c40cf870505be00dc036806b2a7d00de0f98c2d00560384618819f01ca311406280af0eca40e4352803f00b20192001c1f3185a00ac06280af0492091c61c8c3301ca03846228c31033e00dc3b2905b0d4a415c6b0813d187e001c001903f044a1fc402a413d805603140578d6100be016661f83cf00ab453c620400b83e630b401580c5015e30f40d5800b187203946228059186a0b842958055186501660058c3900b230f4094d017186600f401583e903e630b40728c450356031484494711896080c61b859d2ad61aa4abb400b80b2002c1258249034e30cc0fc8c34801700ac06281f3185a30f40d5800b1eca30d2005c059001600f461981f9005602b411d400b83e630b461e81ab0056031481c8059187a07cc616802b015a01b4000800b186e04a461981fb034e04f435290310456327461a422b85c208aa0d3c02b015a092411d8c34827b00ac062805c825301640f98c2d187a092c0948c3505c221aa094d5a500b307cc6168c3d035600ac06280a900460b7c02c8c35025201b40378009186e310c100813d187e517c6198233188a03940d34233804601b461b820100de310c01580a928be30cc00482df03e630b40d580c50676069e0d38c3883cf14cc17e41a7824640a4a43413d8252002400082df03e630b40d5802b018a04f461c80e5188a0f54956805e827b04a40358c2f00da30dc00482df03e630b40d5802b0046009409e928118620da409190970db2058c39d8692827b312c12892ae82530b7c0f98c2d035600ac06280ad0eca416c35286f320ae41140d3833b025230e461f813d0496312c619933d254a31042c0850e834f07cc61681ab005603140118025188a4a040728c31187240cc1b491d9185e55c4a95412983e630b40d5802b018a1d9435280af0152029c0118453067630e40738c3b05d20bc40938c332a9e1b94620412783f249b202cc2df03e630b461e81ab005603140578f650a5609246198c3901ca311402ac0370eca416c81f86a50e02000c0078d6100be08cc61f83cf0b021444620403780da55d2015c02b0252311402a8c4100b200dc0f98c2d035606940d68c3d185e31240398fb32a9500ae0948c45024e01546208037005630d4144824901a2069c61f803f07aa4334813806f05d9069e02a8c4106fa01546208fc50252311402a8c41006e113caa5413d807e0f54aa3412980aa310415181a7188601546208441004a016414d81e724f630dc0158c3503e2049c01b82890492008c29a86ff207a1d9c84f831b08da0ff41f384c1027a04a214dc1a7188601bc02a8c410882049c02c8037005630d4144824901a200941558e0f05364f5a155c05518820a8e2c08d9a8537049c01b802b186a0a2412480d10046009439b86fc83cf30f40d781a118923eb461841a780aa54e2093d5b1189a0154620953725150156011802500aa0284093412d887e079a02ac02b186a0154622812d006e092414481a701a21a3c1e88c47004600948dd8c31025e30b40d68fad1891069e0118025024f04bc093412d8b0e005a093c055188a049c00bc0171899049e01b802b186a30b402a8c45051209240688d0508761d741e884a3188e312405bc52f1f5501561d58037005630d4144824901a20094a9d8301079e10b4626868f0b0202dc61b8075054e030c02a8c2d025a2034093412d8356069c61e40b7805630d401b8249051210b406883cf0d1e1604a9d8c4d07560c0401180b7187a0ab409681a7185a468c0398c2f035242dc62441a7835a1e8a096c02b186a01b421683cf006e0a2412480d1024f1d943528064816f00ac61a81f100da10b401b82890492034401180252a4e416c3808737045500ae01b80b705563134aa48c4b005643cc620402b816e0a8c1558c4d00560aa461e80c1006e034415781a7024e30cc385812d06d21e8461841a7849630cc093c1f924e100ae0d380b7054600dc157802b18da09f2015cc3f079600fc0d380b70556313421d82a3186e01b41548c3d050a00dc0158c310536092c6198c3b024e198c29e84be85370344aaf90cc834f02dc1558c4d08760a8c61b806d055230f414280c1006e03442c08593046e0a6c62181e7187e00fc1bb83cb034e478214dc3dd0ba5069e2c0843b01a2008c012824b186649c461f83cb076e415c097905b035630b205bc057006e034401281a7188a412c621806f0536310405b843306f6092c6258017186630ec62692a52156327417782e905e20a342c08593187a30b431081ab20b6415c1db83d10796311c2438c3e8537069c6228057004a1104061802d1896167c8d640b7834e311402b8025016e312422180c3088611c4ab98872816f069c62280370046009400b8c4d016e0a341bd843300de0344011802520b6415c14d8fd10d7a0eea14dc28d01a247ac3528581254a521c61940b7816e06b4aa641a7989600dc0d382518b32552a0d3c037055e0094aa8823d04a24c4a01bcc391896069c14d8c35053a)))) (q (q (ReplayFast.packedGroup 6 0x43762ea85d716b1436e2ea8812a1a3151c0d98c78a19717a48ed48ff82764efc7e6460d84261832154c2f1055223fa38cd09921950af606a82bd0e32075a84cd09914220d4c4f550cd818e4b3263ccc7903ba151a862d3f5153942f654687db14f542be1a4866f0fde1a8c831860727ed42b61a493ff27ed42ae1a2947ca1330d241a289f690fb187443e50979dbe3ab42f88ee6a11b0d249b650898632506a83cc5d513310a562e4862085230a541488e66a0ef0d046d4949ea0e30b9c1af506b841a361a5c2c16527cd2c265848b84826b041409a50698212057a253c47709fa129a833c3530f892cbe318862b165d3a860ce8ea08dfb00fc37e505d838654f2828c63520b941362ea94b0a08f01b4a5d4ff78c363fda821c433272940c61ff9594a05303946015027885a56aa130c55f04c1408e0639482a03f00e4a56501d887e491a80cc499269100b60b29450804300b401048818c8e220235ec17d0d7931860348c6082c306e40b0501781be535a79ac66f1e69402e07590d09fff0cfc8ad4ffb8c4e47d22c4c62f0b11376631f8dd89fef120c9c9402180320082440c62b1101104627584109f3b0b348c24bb986fa56d25d6cbad177e13dc5dc4f6da25e0ef42114f6581b6479a40cc0db10313b3e0278ffe9d430324a804e9b823e01449264e5d834a5282707c1ab0d89379e026837f08360ea266ec1bb24f523fe30b88fe905720ac1e88cdc9bc34e0c77a4d61897a1a242a1455d823a046c2ae4d53855209026a4c70d06490eb60e783ac9a7b0abc9e64d2fa7663db2694c4f7284d349627b863c9a1b0f7423e909899d317749644ce789ee540a667c5dd1615332e7d58443189b02ac28a4c4b836e444a31ec1cf19d116762eb859c8b1b18f41d9858c989317746f38686908318d41a4909d10823fba623c4bd0921311625e812f01f6041c2484c4389d204ec9c34c41a50a192a61fc10f276d30f6897841e9877154c8414c398bba0d8261ac62b0c9630d43f44c37857243da61ac74927a130ce2f7836a9863153c9d14c2f98f211b42a14c2d83920e447f587df0d2a1f72601c44508e12cfe2e885cb054f0a9c2f54b0ba5c217ca581c5dd024d1c36036870c929f03840f248a784ca082a448c4bd249921f618383090552081243bce67063a39ca439c4f1241121c625e866c90df3fdc171486b8c62421a422c1cf21ed204e10987fa902313c4343480d8bf21a7439147fb8c4e1f6433c87b70e4a53842b447f98a9a180c67385cc8fef04a43f9c61b28cd1f061a486848f4706640c8833f28291e860cf81d28c1b0b14306475d88fa0fcca6484948e7316648de473782b2057c0de84da8e3746cc7e2470b815a464a382c19f19951c0621c851d09320ed4a6f84b48dff0d141a98b7e8dfb0f5ca27906922711b9607691328dc710d48c846d9832a01240c946d7809e012c0cb46098fa618242b346d5867a097ca7a80271d9d1b0607e815a8d7b03f40d8815a8d5b01240484693a8d607846f9468f95ea2c0a32dc5d10502112c99b450b8a164e822e9c563025116e612f833d0501167622e85f28a6b189c7c9452b8a563754732851f1cb914ae29582471bc2147c750452b848e3a6a1f6c6091f150fa61a0819287cf13bc918433ba75a17d2180c031003e047a17ec07708924a32178c6170c3e0c1a177cdf50b990bb62ad85550b710bae68a8306824f17542a785f325da159a02bc057024d0b8635886a50fda116ca5642ab889a069a151c28f1c1d0a6e2ed944884d30aec9a94251857221da121c2e509361f12119d4af0fb6094c116c6e3028108aea67827b0bb64bc20f9c5db07ba488a0d3c1c30a29051612f85d0827b4c0c1cd80350ac60994094c3f30ba102a6054900b01c6517c21140a381160e8c212409f8c3a18541824099855a4a4202cc0d50d5901564a78b3f069a0d4c4ae402b83765032012c0d72349008e02693ec802f17ac22585d08017033ca19400587da476a001c00505be009461a81f3185a000c015800b202e30ccad0959c8017002c00180170055001600580030056001400bcc3901ce0a3400b4005804a30d400181f3185a00ac02a8c3d000a30dcad08c3303f20512002c055187a00140f98c2d001600ac0628023006e30bc83b803d1089015601580e5188a009461a800503e630b400180a3013e031414c92ab189a01743529533274d00de6789296804b30ec0f98c2d001600ac0628025186600f40018295187a0a2461c828f186e00140118269061e0b7c83b8c2f03324a5a012c003051230e41479574800b000c0028c3505120a3c12395a2800b000c051802b014e00940028c3d0516567c61c8c45067604a2002c00301460012005c0030056038461c828b187a0a1c61b828d189a0a24abf8c34800700ac001800b2ad24a02005c00300aa00ac073800b188600dca9c400b83e630b421b8435001501560018037188200ac05780ad004a0394ad38c45189a10ac621838522b2312a01bc1f3185a00ac216843b08723114940800b989a02646244005aa8207cc616802b018a02b411d8241203230cc1258c3918960394070859f188a30c4620933f0fed000e0018c35001630ec175830e800700dc61c8003001607cc616802b015a009402a8005034a06b40cf8c2f189230c494080590d4a40c409e8c412a76313468682df06c6) (ReplayFast.packedGroup 6 0x6a407981f104650c7e0b186ff16a22c6c3ef87dd0e5e1c9c5aa8b010c620b1ca3e831f05ca0b8c09b828f034a03cc0f8933904673944a3e85d5244e130c11953398c622afc5bf938516b6043c9d94b0196361f7c3978b1d14fa2c0473593b528712d5658d87dd0e4e3df437f88af15e22a3c5aa8b410baa0d84318882726c639446c88b5b0d3617849bd4bbb827613a45dd532b85724f426d9d32b011e50626b5c24f0ff119362ea922685470d4c163862b1efe19346d987df0fba1fa46b581a30e5e1c9c3a4843d295e0b8c84e80d505452eee3f790630fb5286650c8bba9637192c840863116392c0658e8b1b21162c025c6c5e70bd2030a37fcb8d0dfe2c02382c03d0e091bfe5c686ff168131fe2f39339088e476a5c6cc7f068a2e3458e53dba7b6476aa27c27f1f6e4782a20c4ed210d30b62a7862d0c4630b20bbc177099d49d61c8810f24e950f615783aea86b3ddc2485433a9663a6aa15c4e909de2e92a13c4e7142550962a68c54a84734141814b1593da13b458a51c393da13a4589519d815a470a654cefb19523c3c7838d73233a3bcaa0dc0af017e0772a0cd001092212049b5d36b032d4cae8008491092e120423f83a9265601349b5540f897e125a9cdd14527354ede27985289a7b34f49cc53ad821e401a995d2f10751401e92f900724852f161a093ac96a32d445e28b79162e4edc55c510da21a09ea950cd152541447630d861f223920be0dd932a84cb20bc1325285905e4a1266ac82f19a94a064179280a4f320bc93c4ecf905e3b3a8b4c82f22d11576417855c99bb20bc66e42fd905e0bf2825c82f2095008e4178022a4db20bc936540d905e517a04cc82f01314ffe41794f8a63b20bc98e536f905e4dba907c82f241d4d6e417935aa09320bc8244fff905e3ffa9f6c82f27d93a4e4178e9288cb20bc2324f6b905e3daa54dc82f15354b6641792d8a39720bc8e5457f905e15fa75ec82f1d7920d64178834a61320bc984528f905e4a3a93dc82f24f534fe4178d3ea3d320bc8f45205905e48127d9c82f1f6545fe417917ea20320bc88040c3905e030a01ac82f00693dde4178f76a7f3073c9bf51ab8fa63f847e183e1041a043c921925f055e46aa9fad12b24014f6e89785b4a7af471426f53d3905e023c92f9399285241240cb53cd86d6093c15792f6a77f0abca7553b7868a18c416293851ac62d6c9dac10f026e4ece0e383e8a75b023c1404f398baa2f7a6dfcf471e72131c6df52ed867a4bb28a6c25f229a05129d3c3a72632125209ec82f027a0e8c98153a3a7460cbca3353a387e604a42e7855b22e14e4e90f8cfd0c364e4a9d0c4510a294ca69949000a72b19bc4c8539387e604a4a4a84dea70f20bc93c946300694e062b88620a6eb1884895c82f22554dc615c833a8537093c14d469f8d3e14b29b5d40f03313e3e3388f8ea6d306c40be81dca6cf20bc03880351eee4f6a8cec4a3233902ee41791af04be05142e7861d2a5202ea6c0c0e11b014c5e11c93d2a1cb03948724d05a62e04ba14bc2971a094d86087938489930ffc26453538ce2421a9a4d227137d4d1e15c94ea99a73f7425e8cd2a6870d0413d4c9b8f661c7ca708c9aa68319c4a124da185863682921c3412485025604a805ea67f068c0e953298a664daa92dc54f0766315492d8d4ea627153c9b352c189d24b0219cd39d0c36487a132c61f24f2099419c52f180a24e02976c25f24520cdc30e82cb038641d49004de98c4a37a2973c47d1ef5213e42794351e9d4b8616382c5150933461d08cd0a5a744bc91152cd8bae4b9a956c55903f215ea955c4010fd9002e7878efb08723bec6fb8f07001635ca8c4d33323122b5a94ecca902de37da94dce190a463d9a0cdd525001a066a635c06900de31aa827c06b209d134e269844907154a5e09d93bca5230cf4199528d97162e8427e8b94965f18bc597508f88561004231908f00fd4a167bb8494a0b310ec82c410d82ba0432940c62124f3121424180349e1b3c342f88eb4a4e346a40609158a48f152c0db8542a46315548fad0cb167d478e0a2844b24014786025821ca3bb0abca8e4b718cde19cc5b851d983e20a3c12951bb805a506402e4c4d815e31328d9c56304ba17328d7c33d04be09fa8d2c4850219467681391e3238d335603a8cd4a15301ac8545193893639728c8c1bb065a4d82682c0c71a09426605580bf08e11c6638c90991405462657384fd15a1461627a84f3176d460696986489eff19347bf8e889edf19bc7b75177a2ee384c28d8e16a2ef147470b4f119e225174740516986be4b64927405d8076033c02e515b80da0a1c82d515981ca11c28a3cdfd131d323e0368069191d44ee12f944887070e0c6c8484b909620dc24851338c3218742d651318bae1fba893c54f261d44961f991daa23b1c6c2da511386822462887d4210c36420a87ac13721e9442612e8563041521be437836c9f1b17547c651078c4a17549605103849e0c8a3dfcaa513b204ec54643218e5e1e4419086110f7d43fe0de815c9fcf3f9c26650fba7e646a284ac2b921293686318938499df188c6774c7f971a2d52638cda118fe059463850f98692422a87bc54d0fa943d6a1e836ca1e745aca2490ef88960fea845c36d21164202875c5d70baa2f72873c23d255e0a7413e40298052047a871c24f299d)) (q (ReplayFast.packedGroup 6 0x15847168fbd0bd555161f885d0aa870624212534ba6961372aa0c67316dd54fe1f8916aaa7b4adc895553b888611b2997c29d265d54e61e2884eaa6f54dc1eb83d91e7d298622f845b14c154de7a183d51ec554b64c1845d1311265e22f845b132d549e897928b244537f66fe8f0aa28f51c439c9448934b26944d784fd138937f66fe914697572eac4994dfd9bfa54b266cccd92a4d461673b83cf1cf53ac600b85cc9d5f44bc2cb922287eb0fd42e54e6f9c5a3e9400b85611f7938b62e685cf00ee44aa711ce23048e09247164e239cde092c7114c77818e033c63b4bc19d620f2c7574bad8b361c6a50cca19175a46145e05533807600e40015531819e075aa97c4ab07ae0f448e7824b1c8d4e262218546a7073c1c1ea8ef29bc337849c19388aa5b26dc25689a49e7b0f4479e552b9e0e0f3c77d55279dde0f2c77b55259c6e091c73d551d89d6139c2778a28aa1324fc2738942a9af12c44d1548ba9ae13bca45550396b213bc4ff550193ce13a456f4a1d89d2139c50e542f897e40028f9c24b20712e16a038b851f993ffe7ff942e96432c848f954f9965e192a054c64b0fbe1f843d980a8a58b01d403892c499c7043c67154eb8ec20e84a768fff84364a12417cfff105e00d2a72c3451ff9538632385bea9af277427389de86971a2c7c841218696048417254c9868a42ac0b28b5aa97724f425889409327264c2588982a96b243c258890ca9630ae484e54ad849e52baa52c2131f85528692f9499a48636045e2520f8a424dfa8b4c11d0236483a417c14d105e45a2a4ad39927da35f269ecd3d24852a5654a8ae6a923035c3c253099eee096c9a84a1ba612286aa15c3b31df53b0e48a8ec312f54f1e1c3848e894f18d42534c498c66312298bc0c729490fb630083ec83ab035c0ea457f8aae15fa8a6c55f262d31ae2ea93728d2b0cf48a645578aae50aa17bc06b18d504d617b81348cb711fc9e344798c4e1a52121c635048503de07b84788c13196c2e640a98c4a1822042c08501510dbe276836ea7ff1144abd535b80e24ffa3cec1a90f39402e2ea8f8a8ceb00ec80543ed8cea0fb298ec0d52ad900960d18024a083189c82041d583460752388c71126394b6e96d935aa91713a456154879de63bec1e38f06a23b185c88e54838a2e31e2a3ed205032551be2458620a8c712c44ba545f89d2421aa2ecb2f210d516e2758ffaa8ab2f742778a34988719ec13d4bcf88ee13f46214a1f943e13bc5e7530989ca287283ac0fd1d3538be48a84ef133127ce0dd907482ab05544f984df0c3e38ba4f9c15509c11efe3df90bc93df27bc765911893df27bc27684ef164527be4f784eb13e53f2e1a0814d1ffe065c7e58193010614fc99d93089eb73d6c13d40218c8e00828e1d1c32001287e51584e7143d2f3e2748bcea8a318ac341542d9c4e1a0a0a9d27902a6138294bc39f1d2515d62ba9296a8570e742bc53bfa55e4efaa13c107060d507e025804f03314d7e2a9935f06fa48429dac39f27694f2693c84daa77f08f414e827aa76b154c1d38bc6a7670e842344a95952a0d24553452daa3214b449642efa55e0bba9bdd20f0af14ce611e8df525fd4ca648b81cf13694a5e2438620a4c706ec89a4f5b9eb609fa929c3a7241d493e1d09253284112a62ec84a8a4370bc410251c388fa532282cc5b104722f1a75fc47d0c41358e58c8034978f3ddc9b74bc385320a3475f4bbf80920a0a5d7c35906b6030a5d5c4b112512dee1be91fa96f314540de84e096ab186c2ae8490963709ec8f0827e963352d42484b178386030a58ac4fd272d23fe27488fe962713a43e94a7d89d24a5a50bd07b24c642724f6c5d7268123561bd905890d708e42d848598ab64dba36cc66f201d0fbe19e942c84d350aca138a16827b0c54785402182da04f4010899104d217544b890810fd21d243ee87271efa1f7c38f9395069a3a246888d4b10d6422c1b585db087a27b40d192bd07c24d8c0b88859225109a65bc834d06c2176c2ee9445178500864c583ef02c604f40b6908100421f7c3c8826916ee1b641a1833f04be453419b83dd026e13445ba4269a1021f747be8d111d1210f42ed834d0e4e18c42ea8d4b13da4af453e922d0d364d8ca63821111aa06b4134402182a20cfc84080210db20d0c12f83368db342043ee8f7d06c236442ed944516f500863ee8f7d02a2008419f8d1109e2486c30f93c9249e06d436c826494fb175484087dd1efa0d34a0f87270fbe1c7c31888270d360f84916908b042a0aec3c249eda88a2aea451c20d0b710fbe09e816d272a2f1c5bf85d516361f7c3f4871f0e922afc43592bd07c208340879007175613ac2738bc1177e4ca4905413d82da2c7458b88a30baa29f44f69227162a470c2778b0f07de006c046813c87df228c58c920306c20fbc1a1931c94fb2c5c58e816d14fa482c2788b191b4529f62ea8b1314fa420491388270fca139c106869d161e490c9df8b198bb61774a228b1896a353345594b0187f2172a50ccbad09ea13f45d7431f868208ce047819482db263c18f895f1432254c4c883531ca213c458d87df0e5e51f409b92090e3e0b1c31193950baa08cc913946102da0b6455a4a19978e2c5c55c83531ac6394409b8873143108ce1a982c70c622c6c96a8e510fbe1f742f1872f0e4e52bc3ed82e505c6) (q (ReplayFast.packedGroup 6 0x4a62673c63519cd36ce1a08db282ef13a40bb4fcb80924d9a170c03905c1054e05881529ef34b949c34f33a7464e4a78bc1a5209d3ade06092309cd717543064d298c6a34a26edc4f122ed2e7606e935a967350cc8004b29872211e251eca3d210d299ea638a669643097ca7894e11e2e006c00f9235163e1874ab09228963f05148f183fa963b18ac33787ce961f376c8434af9a25e476a1f6c3ed2a36421a578c5dd259921fe15f910510fd29de2a98da9073e29545ce93b494af4b4423e924d1f3a4ed252ad2d108fa4dba526d3ed27912926066908e8a1314241fb920c948f4e242a5440fa59a103c2ed943e94032794a038a009473269c2588990946f03047ec487d84720c32417c61b22d212523e1c61b10f91c162488b191d31167600d811d26d50d96311950c821b08c41cf94f3021a0e9c2aa83650f862e745e3436584620e7ca79810d074e3dac23e91fd0f8508d611a8eb0842f0fdc7e241dba44e2912086c10d042e08c40ed80270722188c1b2882f0e0a1f7c2ce86731cd6043c51b8a3916421eba51cc647285d28de31586770bae2c8c587872b09ee2c7a453c4eb24751c1657c8af10e0a3de22cecb390b3a2ca2417d0810c9e2ce42598b1c86cb35d41b2864a8e0b2bcc2ce8af886cb29fc2ce8a8483b7043432381db042e20bc05c824f1492291c51b8e6d14990a6e96c8e93006a12347e542178c62043432582310722009c10b90690fbe1cbc1b2829b14ee1674533436594aa16745284217821a0d0438290690c62191c013864b06ca085a188cda9252d085e3ee8f7d06be15541188c230aca0c448a38a571d6e50b42ed85cb1f463e5c10b4365821a02e412c8f33004e155411894f320d218c432587dd1efa0d0452b8eb7285a39442ed84f10b964f849c383f7004601441b24705821a0d04318864920d2058c33e80b9004e093c45382c306be1464323831114ae3adc7188ee1257214fc3828dea914f28ec7f18a38905f08c41d3839f29e60cfc453882f091a3a4a453c555114d0a6e96a829b295d2a6654e8a991a962a32879c647069541a608686470696076e6118231074e0e7c2aa914729e641a49f982bf06823ccc0ed808325f600d22cec7e50d3a1f7c3b7859ca0d30c545774ea58bb644ea558c45b15622ada751ce3904963ad24c2cabf08b62b3237fc5d715e5043611883a102191a3e1f9939d028a2cfc22880bf27ad182619e825f0c110af614583690579043608684ab046253841af8c230c8e1a3c188914720d211f480091c31d4644bc6b38edd093a1a3c1af86470b7e160437f824f2a9e261237fce731d4a1bfc3f55069821a08c4a708c23228e191c1888b2f0c961f747be868f06be191c37f8bab2ab92e7612e91b322d6179c1fd410d8c8e0c4411894e106be2e7411886470aaa43cc61185bf165e19243ee8f7d0fbe1cbc8a38311021a11f4a70835f091a4b7c8348f3b234a533c09b824f00aa1bfc1918920a0d3186483493daa1e7191c6118b2f0c921f747be9147062208c41cf85551b525384a798035236641a62ed8b2f06be502c76fc0550dfd0c4e76e83cf1dbd0436118839f21e608c4a70810d06be191c1898b9d80aa3b82086cb2f0c921f747be864704ba15546d48231073e53cc189848d006a3ddc59794e106be308c8a385bf021a186483493db0bb6502c57786ff29de36045ce410d891a0e7c79d922307f651e405f810ca9c353c402685b8a81750b449a48a785a2229a79ec60124491f0ea708c228b3b1f0c0f9859c9e67097405c4a5b810602245c68b00842f39cc76f8e311e7a085a52bc7e90e921f7c3978a4d14ae3ccc52d48a79846451c45349c989de272237fd40b1c611a3e34784b10dfd53fe03a8071014e02cca7f5557aaae24caab4c45d124d558e2ad93daaac354a40ad4bd58bae2f52517c5d70baa2e02511d561145e139c511556189de13a45e9555f9d5e1702422c2b9108937f618b8dfcaaaf24b425789289d170ae474553b988ca108a779d3b90fa537f625f8dfc99bf3bec1e58ef298cf0ab4aac4c01aaae150a5b6cb6d1801000e6338cdf000554ee2e685cf0ac20feaa96d229030616e278bd4f1009216e24cbc9972a5931e663c91052a763c5a363c03d0d8d31e661780bf18f155764af8985132225c458a8986aab33a54a0b84dc960338b403a912b160200d2aabd1051e2d2fae317862d17d5546e3018ecc9687114459f47f7a1561fdc7ba4b079686546c5834bf997f22e3a3fbc24f026e1fdaaaad145238543b62478b1921d9554627892058bb60ce21b2d20503310cce199951f06c9450692291410b9516962d285ca838b14bc29e81c508c9553e597864b0fbe1cbc25889a712aa52bc4b15549a41a2d32a3cd2df026602fc99a4f17a48e07742a54af58ac62bd2789cf1307ae5522789cf1307a23c5a96fd26528f248227ded2df09293b1e76384249d47473438181c109b92bd68958af500ea38b25ccd2e524f213725b4c0c11d452d8699d911696872da45cc834516712bd689585c501663ef2347cb610d1e0d4c57a8b42a6ef19bc9bb4f298cde19c459b4f239e520f3c7914b9d973a1c625edc5d70baa2f6a96fc61b25be3ddaaa6c6890cd141e62eb9078979b13b45e6554b8c7e12fa766c6251d99551e0189546a6534ca44be554987963c7aaa3c3f929f5333e3198cce9f7b) (ReplayFast.packedGroup 6 0x27ac1f98c7d043a44ac12e92f727e621fa4f5c08b1b79275632389d5062e27aa4eac12106821fdc8e0808f06820ec44ea49eb8c8e15949f149e984ba2f124f2cb8d000927763c28d7293ab109c246819892b7186c895814f28cd21ce5a185ca90a70fc401a4851811e0d04a4c8bc52486497c0ca825904ba46a407e82bf08464c8421347f78c8e15942e08dfc8c0705347164155867e180c30d81548fe74f847bc47d5887e387a3dfc11d27751c667bb93748c9b4bdc92181fb23c9180e1f993de82ab0fcc9ce8cfd02aa4e822f4c0331bc5131610692b285933f3461f94388487452ca3b802282d30fcc8e141398fee4e7439a85db10a104861218121027205a412192bd041a08b619e825f075e16e47f18071011a4b6496d8b69173905a6318864b0fba3df43f0862502d208b42ea89e315be5404a5f422d8c62192c3f487490fba3df412f85d5244e13a411693d1069a0abc3fc94c5075d08b655283f308fa48344e484f10ab61a1c555416993b2279c7448d4b0bb651144f241398242090c09c8169045a17544f18f29166e13a4a2e422d8486048409c8169045a189433790810fbe1fa43f0871f0e920b242ea87d3104e05c4106943d06e50b2616c82dd05820b1e10682b6845b2c344f1866f0c561754a2f8b0482d3090c4f589f710a6175412f9081104e3f8c3f4820d0e9228f209cc2430c4a35d454589d50c9619bc2ea87dd0fc21f4c7be84e913ba156c2f4412182d20b1c3188da10c961f7c3f4872f0e92048409c94c912de4bd40b8864c827318c432587df0fba1c9c6d092bd04220854312895d13021cbc6768673058618c41a98873295e1f6c9b182e50a9a476409c87d501ee1c3a090c6310c961fa43a487dd0e4e3df43ef872f257a084c6d082c304861c649b1822d059219cc3fb8f7521561fac2a78d91208204842628a068593280c42a8602845b18c432587dd1efa28444fc822d141d0b1e0b482c70fbe53e2163c9510f7e0b1c16487f3166e13a488347f3938e4202164cb6715fe2bdc2ea862b28bd0b1e3df872f0e3227a44fb89f1058e3944a1c85d509860b223dfd4f912a21fa43a482c70f7e271c4ad47bf8f66090c57f847d0eba27241c89424858f1cbc38f89510e3227a44fb836d06d639441b0915f20f6035415a81a30bc208443864169848635d432587df0fba1fa43f0872f1efa1c9c3a48a270f7e1fcc5b38a4f1eea42ac1a29431058e3fe41b6836b03e20a3c06a870d14a205a48834a5193ce17847444a4f8c4a2a4c4eb85d516251fce1f987f7153a4f945008a988f7f2abc54690bd0f7e21cc09b87f2944f35d432587dd1efa1f7c1218a7b151629e41a4939706c2441c27885db0672289a301cd4b0c0508b62ad8872824327f45128f75215650c409091d901da08b251ec5b9056e023496c4a3b9d12554468847bf8f7e2aba518c25f0665289e4ea84e91505281e4fb8a310c6217549a94a018bb6476a4fdc5db2889278e1f981450d2a186c79949dd9506276e23e89c9a73a487c2ed8d7e90e742043ef872f25aa52bc2ed824f0b9917a65418a890d0e11f4a7343ed84be51142f483328617170466f42438486076c10694dc848724fc0ed820d0bb2209c2ec81db041a0fb427789e703b608342ec90810fbe1ecc2b78393104e276a0edc10d03b626640ed810d13ba51544e4810d03b6277412184ef144e18bc32587e90e920c2c43949dd821a076c2eb9348848704340ed89bf048613bc58e4243821a076c4e489e3048604340ed8e2e8487076c08689f50586289c2eb8a350c4619bc6bd834d04861fba4e4c10d03b628342eb8d89173d21ce3ee8f7d0fbe1cbc4f18a2713fe501c58a9397026e21cc51542439efa1c9c12149c78fbe1fa438f872f0e922e12428c8091d11159e337954086170b2c15b42c98c461d043a18f3d0f5d076e0ed82c90baa299c56642c99642076c2ea82c9244e25cc84087e90e921f7c397871f127e53dc5c28a50859342043ee8f7d0fbe1ecc3158a0713ba2c844fd88511652315215bd1f9200a0eba134c343055e1a6a0edcb2103b617641858827298e0adc27784e7059230b41348567146228b47368349049e0d842ed94ce8acf1764a6382c909de0434aaa84ab0c9e1f7c3ee87b31efa159c4e988519cda0d246b5426989de0e441c98269249a48d4255810f288e2852164c4ef138d0ade2ec94c7244e02a46778391021e48d45b38a3c83b70c2c0ed85d913922804277948b10a2279c23e9081069243e43ef87e91ca20d84397874909e210f40d1909d09ba0adc15881370d7e4fdc919903d0592094a500c673244e2c3a0edc30b0bb227240ed84ef2916279c23e908106921f7c3f287e91ca20d84397869d0e9213c42ed909d09ba17c409b921d1402438c91941db8bb2076a4e4c9d71b122a72185c30b0bb2531c4ec8a8d09de19cc843862f15450c2e5278673139217640548d79072212ac51d830b19dd30c62ee8c3096b7093c5cb4603a57a0b0c9f2922d27a20d346888fd70bc206b48948b5a8153188c05486030c024b1a8bbc54f039248741e38d4ea2d715342074ac78baa2b1a3c9c54f0f2516262ee8588a2d32b2427789e499df33bc300860b27092b1e2eb8ac6a11f124458c9489091d41a623e95469437547450d41538036054a827c34127a528762728a1c9fc71584aa24fd98bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5e2218b16969f18b49898fea962300748cf4ab980da462a559c4c10a192a0643984da94bb04747bb48d38c46234a50ac63f250d234e33c9085210d23467428fcc8e7715546d6833d13c6097c90081452a7e4b6c96c94e9245254a41f68f7b10b11b1627e80208d234e54863457d8aaa009c12f82310c1204a4a7042e38c6e0b8c54087c485b7510c3e0402195662dd45db8021176617740108bb305b60d0c9b68a5c85b715f416d8691162115f62be8b4f00424df410686c5287a4982362c34d16220d0c348c57d153a2d3a2bec02126fa0b141a4857d1c9e1a0c106880110121cbc3a48b85172e427450a824f055e4d0a2bec0210bba2eca1f0c34315390bce2f48b1e80432dd41798bb7176200845a78ab314ba08561098b5a804315f458882f3176e2ec401085db0b0223445598e8910121d24401872910021c7c1a682db05860f84a52922d06d60db410882151fae067c8e880eb056a1b4cabc86908afb2a741a18a5d05e62ec42ea80210bb64dc2128c5f504a21f42179c6c50c86154c01088d315661cec2cc85b705de2ed455c85d7174636b45db90811f061f7c1a1871f153a2d3c83d820d0afa33a41ce830d060a4424179803495731cec2db8bb516a21f2c3f08ab896a300842ed8a5d0bea0ae45ba4ab9a1022eda39dc553282215e436288d327691b1658886c50b6e2ed46cc87df0e3e1cec1068fc315651cee36285b7217a2ed2362cb110aa600842bd85792822083455992bd176a18fc9b2935e80431b145da94cf288a093c5a78021162236643ef8bb70e5e52ba010c6c5176a0084a228b4f23662acc39d820d0d722eda39dc8d3276a08c2010c0210d8b2acc06c8bb7176229741099445169e2d6c5ba43578572429a06cd2d31bfd00865db8bb514ba2ec401085c105be42043f2869d01b2176c2ee8bb30ab6190c57c85aa81b3175446883611b4617cc2fa81af085e036414582b90d8a1cec5a8835694330f3c89d44278c4a189c55c420ba38211f430b820b03c21c2ca0d8689097a19a424b842722223e6423283a321a206d47bb887d861e187c30b887c884f12f4344847d1801082e213921b08fa058c1058497097a198c99d8f6d1f62378450c8ca71e0a34b4778420ba3ee470430f8487041640146c08d3f252236ca105d1f7238211fc7638f770752376410584171eda076486584648417109c23f861f0c36490499d820a9bb307ec97b420b8416166410085cc84173764a89820aa43711fc30f86172ace3f142268d6126753b1e8fb8487074611fc23e861b163e36ca213c6171fba078421386650cf650640cb8149129e46ba213c6171fba11f4243933b03c2387c1a084270cfa198476351f7a38216dc8fb8487232947de23f86170c3616dc90884810c3e125c02b907ca38301dc03a861b0ba12e163a487250e6a2e125a9cbc916fa0d245a951bf867a097c76c51a58436086401a5181861e190418c513baa66017a894c4f710813b9e4998921230224726cac6211f6e0424a064065819e019264fc06f0866416a122c289048a36521b2c66f06c90a5e7398edd193e0a5c7734d4daa6e46b46a64ef38baa3bca883d2290c3a05125adc2b9142d1fe63078b5b0ff1438e40487c0a1af27ac10e4d0baa4209cc7804a31867a155489d825f1b5a3f8c96d92d9055a28c2025c04b1a163e7a7d3c4091f4e143a177c5972515032e065915a846b4abc11a82eea1870834841d083021942f661d810ca0e710ac1ff902a865b0cb493b50698e962052820c6d10eaa128c21c952306e1377601f805f29a6033c6ee4ec1a8da2682713ce2721853916722824b1d81401606090d69bfb06646fe81969ff3253c05e8fa89f7751c464c827c9f433eec1fd4f6da676387a79ec6412a993cce5b483c09e53453c77b4ec99322270c1d989a69d8f14342348997169a3c12737c4450bd52c3630b8b0c8d8711443614e2f9cee10e473f428f8c5e3b220f8c1f1051e1c326b7c2811b020a0a2bfd411006a086c2bf49f784360e9c43a45598ab208642be44af8c3636a47bb44738cde35bc8fb84af0bda11ca154c2a913ed37f60d8894e9bc719c49db4dbda84e18826c4d2451b36404420f4d7f8c822f326bdc67109e63f626bac5551d6135ce1f994fa9a1b41cc68692f89ad715549ce4d2f89ee33f629292590d0d20be929882e866b11f42aa8ebf20d24e9c7b542eb85960bac19a4ce9873a0e947b54c3fa7e639ba254c625095130b627684e502812f3634492e897733b1c2344aff925a24a4498892515fe249a5cec64124360c0a5b4c30117712cde82a92a096530c0432d4b1390e64832587c11d25e21252586c61b0c3e4d3a1f8c3f128512a2631285d515112bfe1c98d2f224d2b7e9ee8e930746047424b4aa38cde502254ec2cb23f12a663378ce8951318e42ee8a88951b0f749494a8ba25e3db42124a8989ee4dda53dd351091d29e690f939d0252519c62681bd19a9286ea8e8a1a94cf11f49a54a51920a13a44954a1b943628745e64a4f971a173204cce2d0ba2112c04c4a2784ba1fca508c25b2971283e0de85e48b3b02242ce4a07847246fa501d4cf0ba2179c1c549f9816a3f124fbc36305e127561cd83f1083d21fe38f872f0591193609085650fee27542558341011e4b14428887f1f42497c0ca941f01fa44ac87d864c90ff21441a092c51afa) (ReplayFast.packedGroup 6 0x369a065c28706fe094c93381e91c3650343cf80cb035206b46d381031ab11e7e3548d6921a9140e8588d58881701a403d8e7b085e03140d1840b1abe416a233c5c71cf1102e0d186970bb601ec73d842f0ed603140578c191836357c3bd879f08c60ff4200840b081a102473c8e75266a171c26082910a0a119c28147f1891a39d234bc07b1cf610bc3b580c50d2e39e41bd840122ad1a5e74186971cd203843f886971cd203846eb81a300f639ec217876b018a02bc2ef85e31f4e39d46af877b0f3e118c28283fd09824cd26afc76b190f1aa481147f19bae01a403d8e7b0ed6009435290228d2f01ec2f88e7a801b018473b8e7f00f639ec06e8e69001a1a5c38ac5f11d051a5e73f8e7901b6375c0d180dd1cd201ec73d87151cce0a1c64386968e2b39e406e807b1cf61c5413786c795de1b1c70d471580f639ec3528755190e434a0b9c5c71d05003606d8dd703460374734807b1cf610bc3b580c50e2a118c2f883fd1d023a0c2e38e67050e456c00690570fe1003606e8e69018a00341bb86bf1cea40f402681728fe301ec73d80dd1cd217c474187f1190f1604aa9471581b6375c03d8e7b0ed6031484280dd1abd018673f8061219639e46438c8501ba1c547344c87990e39fa6afce69051a0a1c6af8e82990f01ec73d842f0ed6031405790d10d5e1df464350d18ed6408a865c07b1cf610bc3b590cb0ef61de4354876721a239a406e90231909434614690d0a1ab3aac80f50d19d023a0c03d8e7b045e40c473a50cb8ed601ec73d80c508c610041ff8c851cea0374734828d2195018603d8e7b1cfe018464280dd01b639a486885f10e2a3a0c7408e79045e41cc73a50d19bae01ec73d876b018a42163bd87770d520094000805e8e2b01ec73d85f11d061c54740406180f639ec73f842f0ed60314057806900c235640d687650eee321e2318409190d018603d8e7b1cfe10bc06280af015a029c8428dd72b3239a403090cda15234546d350cb9d0608bc740406180721dac03d8e7b018a1a943bb806108c617c475584091d0608bc73a50bd807201ec73d876b14914216034807b1cf639fc21780250ed601ec73d80c50eee118c200903ba25e39e27fbccff1017203c73c476b8ed602bc4058c87a29e39d2405c07b07aa39ea3c7c5f11cd11dae03d918488cb421435f417386fe171c1d48e670aee499c70d407b818a039406f80e31cd232146eb8069007201ec74181732076017c8668e1b08ca429c75593e90ed639dc9778ff70aee1e3c35985c11cce2edc1438e7908661afa3b5c07b1d06039473480df190a05cc86682ef1d5505ce03d8e8301c6375c06f8c85018a1a94353874b0d6605cc8538e7d0ed633fc6438e7f217a0ef473a8e810b2e202c92283751cf2100c21a83e4a17b12349774c87a14e39f401c852f190e11a2853c3d707a239d482ece81045e39da232c1a308ca39fc73e83d707a235766ae8e7482e7038c6eb908502e535768b18e76901f058c0b38da701fa203a0b9c0df190a01ec95a86ab0df2038c6eb8c1918360ff422984690bae14646ae817325913dc668f8da69abf171c733476b8d4e1aee3598d3288cb068c0d08e7f20ba39ca03dc0df190a00e40628f7100f64bbc02f807b1cee10ec6af8e7f01ca39a414680df190a01a40718dd7018a1a942328765033a369a03dc07b1cfa357c73f8f711cea039473480df190a02bc0558fc521c244bc1ba84c11cf210dc20183e30ed61aec8eb4d5f81c6375c0d180df190a10f40728e69051a3dc473a8d5f0d52408c977912f23aa39e203dcf711cea0394734828d01be321401c806901c6375c06283d722721a9403d8e7f087a068c3b2407b818a037c64280e31bae3dc473a803907ae44e435386b308ca369c0b3807a88cb1a9c35986a51ee239d40728e69051a037c642803900d2038c6eb80c508ca1d940cf8d5900fe100c73c944d02c64c5a843c32f1ccd119605580ad014e10ec21b8e771cf24c7c26b84651f913dc60728e69051a037c642803900d2038c6eb80c5077a39dc21d8f711cfa0f4489c86a50eca42160ce819f20d7369c801cd151ab13dc61de8e7708760394734828d01be321403480e31bae03147b886bf0d663fde6998f83891a33fa7b8c0e31bae068c73f852f18993d6e95693649d8f189492a4e038de6034429182b903ad37fe2ed80d8874b16dc1d2463b8c760d342ee926084670d0484090f906921f7c3f481c70e5e1d24119836b055e04dc88192f699d30b1432792dd1c0637fc3f44a27a4f2400c01a4485829e1214a3349e986820a0c13d8089144d0e96320881f0aa60e94674862125024ab47fb43f18c7e19921cecea902360e742aa8dad29e646944f48034873b0e741f84ea9a9e653aa743c0270e753a169f98f5a9b1b0d0c96d45358c4e431c29a8679038e0abc392925f1b1a490a727c15125da482a6ffc20d0e924eb26ecc341010653546784da39b46043c7e6871d0e3e418c3a093cd22bd368e047834124be065c0e390f49ae711f46b94d818692023c6c087410e3e1cbc7e68e87287136069f3909d038e0abc1199243026e41aa653c66f21a91e0e7b88783094d2ede20b8f97025a11a48a594772642492a5dac0cf20592ece565864d16112ec68bd8b8c974713dc754905096eb267422e89b896a3135ca3246e386f2100c37193c100f9)) (q (ReplayFast.packedGroup 6 0x3e6c97740cb819e00fc02f86a70e9e4de41cb8e7706ea3e52062cb4d1cfd029e053848d082e39f473c8fad0916136c73f86bd1b4e131c4d48987095a267a053ce1f087e550c7e34081877a39da03fc11f0202123a03dc44b00c3177c7414037a1663562011c48d1cea00e497783d5225e39ec7ca8d151cf20c046d381630dc500360308c8501ba39a40118e7f00fe375c0d1807b1cf6147c01b842f001a1dac06280ab0102399c1378aef00ca0af435286ab1ce61be419681d71b4e0ad485440818346147c217904722b61be435481d705720192030c0231cfe01fc6eb807b1cf6147c217876b018a029c23187790d6602040308cff00fe375c01b80ab02c6059c1dc40a780f639ec20480a71ce9018603d8e7b004639fc03f8dd70a3e10bc3b580c5008205bc0308e75014e4f0c03e40a7806e01ec73d80af07fa100499a8e7880ff029c35a80ab015a02bc8f48c85007200dc03d8e7b018a471c955807f1cea39e41fe9334814f02ac05680af23d2357c64240378046482401b816300f639ec0118e7f085e00340558109232205647398331035e399c0538c8501ba036c7348dd7208e147c1b486f92a61029e006803702c646447398109015605641988e67004639fc0d7807b1cf610bc0628d5f2ad500de01b8c850ed6348a030c4092786351201bc07b1cf6008c73f842f001a031406e80db1cd2375c01b81351ce60da414581d5219a1bca01bc07b1cf6008c73f80db1bae147c06e8e690ed603140578d590f421bdc37986a9208237740308e770be239d428885971d05008e006876b00f639ec06280a71bae039c0118e751bba00fc35286a70d561b7435986f90286369c01b8d45286e074c642851901ba3f2473484c106d2050473980f3019500de01b8c85014e375c0a18da702ca33fc024800d01fe041408f4143804639d43b5807b014e3774352874b020a003473d80ab0212056c68f8142806f008c73a876b00f6029c6ee86a50e9604146eb800d1cf602ac0b380371b4e39e4084815b09822052082c163004639d403d8e7b1a5a020c64240e78342067c73980cb826a356201bc16f0815008e0538dd7020a35640cf800d00f639ec06291631cee10b407380dd009a39a40fe86a922b6399c103803700de01ac73c8da70212008a01bc00d014e375c8b18e7701ce037473481051ab2067c03d8e7b085a031402681fd0d52456c733861f0156032c73980591d060cac9ff8109263600da0fec00d00f639ec363806103fa49ba065c0a71bae458c73b80e701ba39a403d8e7b085a04146ac819f06d24c7437980cb2a6104160068105216d029e1328e75014e02bc056928f1cd202ac8f48c85001a186430f876b00f639ec81186a520da0d1c1fe84011cf20dfc5a88da71a4605ac67f80ff00a200d476782071c36499c7334265815e02b405591e9190a1dac03d8e7b08124ad20a1c4c1102a39e2030c76b2046019464280dd1e0100361708c8500f639ec06e8e690e2a01ec73d80611cee10b41708c85056639d402681431cfa036c6eb80dd1cd200343b58367227201940008eab09aa099473944d583424c74701436780f639ec1708c85056639d402681431cfa036c6eb852301ba39a400680c50d561be4740826506ce39ca132c0af0156029c88281a72286152c79d867b226a135413242b3828639f41708c8501b6375c03d8e7b0a4600343b582b31bba119e357877d20e640ea170c2e1068f1dac95a431d885639e2170c0a7015e003405683471bae4a3c734807b1cf61c541fe800d00f639ec2008e79081239d41bf8b511b4e524c26980a7015e02b41a38dd7251e39a43b585c71cce0a1c18e82550e1e41b435482e121aa35a4577431d86360c746338e72868f00e40a18e7d001a1dac03d8e7b0a4644e435386ab0d5e1acc37c877d1d42369c2338e7509f20ff4200834689f31dac03d8e7b018a02ac67b807d08c633fc215880a88cf050c73e80390ed644e4357877d0d4e1acc03d8e7b0a46003405584091a8a41cc67b8ff68817203c67f43b98d82369a0a1c3b900c239dc00680af01ce445c6eb40e7990a00e403d8e7b085a1dac06281c71abe039c35a86e10dee1da43bd82af20461a942058e750286118c75083fd080210366d38347a92e39e20a1c06900f639ec21680c5183214642908fc90982119c200840d1cf2135c6d38167033a07440a18765068e532a233c0c5015633dc03e90431fed102e81186a70e9e00e4204937887730184006876b018a0acc73a83b900be00ec7c143b98d4a003403080db056639d46eb80dd1cd201ec73d8e77085a1dac2f88e831d020ee47399171090e3cea1dcc369117a4c72159c0db1bae0374734807b1cf639dc216876b018a00fc8e9805f0b021a94354874b0be23a0c8b88e73034255ac81884671ccd018600680af00c23a02065c519189901865d6916c801b02bc00680611cee3a0417783c3223a3efa030c07b1cf639fc22e80ab015a02bc03d8e7b0a3e375c8f48c8500720384734842f0ed603143f686b520ae1aa486a901f0d8e0acc34c84f9204e0ee473a85810aee16ea006ce7f00c239dc0068c850816375c06590bd1cf1032e34b807b1cf610bc3b580c50196118c3bc86b30fd9032e0708e6900d201ec73d842f0ed6031405583fd0812171c73a8e67050e032c81e87130d7e4c9c0d48d592ab6) (q (ReplayFast.packedGroup 6 0x39dc2208fc5019639dc0038065278d008e0658e77000e39d40328e7d004600c407f810101fa369c082803f009639ec0a180630d4a1b441038e5c8097008c0658e77000e39d402584310b423a0a082c10101fe00c40658e77000e39d40328e7d07a60622011c0071cea019473e83d703aa369c0828dd7000e39d401180a70a3203ec35586f91d4244846424105800e39d40328023014e00340ec8e7f0a7206dc29b8e7b020a063c0258c8508621ab4741915119aa29ec7e541d983aa369c0328e7d014e146424d878d23250756003806503aa493435e41d583aa39fc0328e7d0936001c73a80a70a32375c07d86ab0f1612d20eac00700ca008c684848e81f700fc89c40cb800e39d40328e7d0046029c28c83c9091e04040658d59093a52143c387550da24104a298e5d1cfe3dc473c40cb800e019424781011cea0ddc73e83c92162375c38090b71cfd001e0328e7d0046001c73b81d91cf6405c64280fb1cf2075406540fb800e39dc0328e7d07a2076473d8023202e32140038e7720461aac37c878b00ca39f401180a70a32521425a8d59093203ec8588e7f1a3e07f20ecc00703b107f66d38ea11bad076673b806503fa39f2003c007077a39ea003c007190a0df40c784011f6a39e20c7c0651cfa0f6495a400780ca39f4011800d0d5a405c20d83fd1cf639e421580d307b2063c3bd87790d521d9c02f800707c9063e01190171cf6003435680651cfa029c28c80d307b202820c4ce7b1d02050e22083be80cb050c73c912f00c9050e0a18e7b085606220a1c0a70046050c642803900ca146429e852f0a76375c73f81a31a3a480c0b38da7225e3e5407e83870e6d050e00680a700461ab40a18e1b007a063c73d853d0a5e10641d88dd71cfe39e413b8271019e068c21a806f1cd2399c14391f2831f003401186ad00ca114c2468c3c8287029c13c8143076239fc73d842f0311019673b80651cf610b40c4c04b0fe1050e298915080cb1fc4053853d1bae14bc73f81a3019e38bc73b8519079600fc02f86a50d561aa482086f91ab254c48b388311ce6416c1a789908097008c0538519020a534c864902a8047029c28c8163004632140c481831bae369c0ce804b1cea019473d80d703a601f637b86a929a501960258e75004632140c48dd70306369c0ce818f014e058c28c803f019e074c37b86a900be0f5c03e404b804632140c48dd70306369c0ce818f02c6029c03283bd1cee146406781d30dee1be4354804b1c3652a41e8807d876239f2025c41d04ea09bc0258e691cce38bc8234065804632140c48dd70306369c0ce80a70a32058c73d80d703a61bdc354818f00fa0194a548e1b1d1a09d48d08f0081430ff420d831d08c501f60ec8e7a8047029c0b18519004639d403e8dd7014239ec0a181d987b207620a1c0c72046050c3558e7f0df24cfa050c0231cea02840ecc48d1cf902860b183bd1cee0f44691407d804639d40b180a702fa07646d38503034a01f429b853d1cfe39f48c986d30dbe526c26084c71f2e39e203ec0c700d239ec03e8043085a10ac81d8e7680fb39ec06386b10d4a49fc8118e79225e4612021c1a50da21b743b29033027e0a141a882df06360d747394023818e029c0508e7d00463564021839102c614640068d2d1cf614f46eb87a10dee1bd435486b3204601f497783fd2511008e0508e7d014e058c28c80fb216e39fc6968e7b0a7a375c0d181d30dee1aa4011902281430b846ac80a11b4e029c28c83d720461aac37c8ea12162375a050c2e11ab203ec0b1800d037205f40c28dd7014239dc1e4832b0812100c73d8e7920961bf473f84d7201a098c89e87028657010c15e40a182fa375c1708d590086058c053851901420ff403e86b70df2074c0d091671ce502860be8dd70086058c0538519065601f435886b70e961be40e980a1034639fc98f92a71cf10cae20483471cf50b860218163014e1464170849d093639dc73f832b02fa375c3d086f50d6601f41fe8403263e39e2195cda701e6069422680a70086058c28c832b00fa1ac435b86dd0df205043d084c12236375a195c40320750b86053804302c60cac3ad86b705c2351403e8e771cf60d9e1fe834788820cc6006846c8657058c05385191f821be472e87a11b4e05f46eb42e186ee0f24021851928ae40641da8e7b1cfe028429b8d1d1bad0af681180c723310ace14280c280c7018c8118f012a4209d464240118eaa1b441da80110249050e06b803920461a9c35586b30df201f493f8ea107fa1032082c00d07fa10243568c84814f029c73d81051cfa0f640a18988840f126c1594143840e39dc0a1837d014e39ec0828e7d0a360ace8b08e7e84cb0144039817d01fa472c41b4143814e39ec0828e7d040e39dc73a924d0286119ca694207820a39f40538e7b03fb0f3401081d58932127473f90bb1ab1050e291851b1bae3f5473f410582860ff40824143814e39ec2468e7507aa00fca6986a70e9e4de41cb8e7706f240ea09ac3d5007e534c1ff8379119d041605389971cf5031628680c481bb537c25c40a7814e11a2065c3d10195036e1e8849d0197536c81140a787fa00340538dd7019639f406d84171cf203747cd8e7681bb00341e8837b0e023eac73f40db891e185c30f8101161a04c46ac8e7d2ace39dc66c947e819700342468e750196) (ReplayFast.packedGroup 6 0x7c64280131bae001c67f816f050e010473a804703aa0ff497782bc803f0cac0038cff0026375c03e8da702ca0674076806b00c601ec00f84191cf60ff40208e7500ee003460c8c1b01220a1406181c3018e39ca048c3c7085a0ddc06b80470eca416c817902d0d921d3482b8521022a0e6428782111de501f603d8a0f00c7007c20c8e7b008239d41e3842d0026375c06b83fd000e33fc73f807d0346147c0e9846302ca1dec6d3905700c6409a03dc01f083239ec0208e75078e10b40098dd701ae0ff40038cff08920fac73f807d0346147c0e9846302c605943bb8da7208238846ac401f8026375c0208e75000e33fc00681d51cf6035c00f80bf0852111c224844b1cee39fc03e8e830346147c0e9816302ca02446d3801b29a6474c0ad86a509821e6c2ee8504803f007c195403f8a6219f200fc1d51cf610b40208e7506ee01ec00f84f10026375c06b800719fe011c1ee8c191836534c8e986a50eaa1b748138639007e146429085131b4e01ac076819d02ca3e1c0a0912d0d1a469c23b82c50aa21f5a01fc1d51cf6010473a94d30d561be4216801f0026375c06b8077000e33fc006803f01860a1405385e51b4d029e035819d02ca2ed200fc0131bae075473d80d7001a39fc0d1851f00fa074c0b18091003e0fec0208007246901f6020807d1ce901ee0208e75078e0caa009c013001a029c642807b087e106411040c7853205cc148407b9cf60cac0208e7529a61a943aa86a901a6004c28780c71ab201640d98da700d601ec0d48e7f0892445a03dc42d00ee003482d828500f6030a063c42d002600dc0208e7529a61a9436886a901a600341b88e7f0a66144c17e8da7050a01ac0d2905a806f001c67f80e901d600da053c041014e44bc97740a7800e010467f80a71b4e05ac73a8047057a0ff410340a780d2004c0038cff00b2356407581e71cfe06b40539049050a44bc73b8e2f0946031c3ac40a7802601646ac81e71cfe001c67f80eb008239d473d832b078e10b4032c37109461b6c3af91788083004c0038cff008232148978e7704f239ec14380cd02de05ac6eb8da7230a44ec35280591ab241040f38e7e80b3040c8594041809a003420d809100263e440208e7b087e14ec2354041801a106c0268091000e33fc01d8163225e39dc1e780d300be1a9c81282e08027016473f80131b4e01046428e7d07ba00341a380a701a239ec734843f08320cc413a8e7707a2032c0b1846f00c9032e24c901703b639d406e901880b3001c0208c852336134c0038490802701dc00680cb1cfe112426b81bd0186004c0b18d1f02ba00bc08491f904ae0cf47d9829f25fe2c6a009c0591cf639f40208c85019639fc22484d7266e39d41e9800719fe011c0de800d00ee030c0a18d5901d649f436486cf20da1d543a994571cee3e8c1fe83970026063c87f817f1bae148ca48418f850a0c6c1318175a13e399a0a1c0cb1cfe06f426b844900ee00340818161232e2ebc9ab40cb80b239ec1ee80a781a60d1a02cc059000e400202cc041190a016473f8419087e39f4a2593371f460fec0bf8e751cee0dd46eb83c90e01016620c84d7037a2d44a2580310ac2061c80692011f3e41ba020c00719fe01e402080cb1bae03240b781431cfe01646d380a71ab21e1428c8512814f135c0ec944c80b3032c6eb81431cfe001c67f816f050e39f40c781c100b21b3405340598dee0162065ce7d225e39dc1e89023019607f46d340cb87ba0d3c73f84d71f320f741a78e7f09ae39f48978e7707a21124063800719fe39ec143816302ea51347d880cb1ab1066e7d68e7e81971274216800719fe003428c80cb1cfe135c17e853921fe0a140cd81ab0cfa0c9c73940cb893a10b40d6904101961ddc3c38463163a12ea0a1c00719fe39f406481a302de147414381d3196e1bdc73a905702850d3e06383468663001c20c8330868f39f473c800719fe00ec1a38e7b07b2146c217805f0d4a1aac35787550f161df423183fd06ba0d3c73a9019066239da1aec51b1cf2111c73b849909690d3e73e83471cf6146c1ec842f000e33fc01d805f0d5e1df423183fd20024cd21a3c00d025a39f40038cff007639d41eb805f0d4a1d540a1d01902850c760038cff007610fc2208e791cee0f4424c94db00bd0a1e0038cff050e0c72198d0011f450cae8978e76863b39ec066800719fe010418e8e7921b249fa18ece7b019a001c67f804100f244bc73b86cb14310b8608b800719fe0a1e07580ed20d509e620b81d483fb1a9c35981fc840f001c67f8da702d6031c0068e751a5a1b9473d8e7d087e08820fec00719fe05ac98b41d9aa6a05820eac43f0661029e0038cff02ca03b493e80a6820b33dc6424059801a412c21f800719fe1b8489680591cd21c5c14f887680b30674006904b03aa3a0c0828e73054a016473b83850b9a156c8d64059833a01ac21d805883ab0a841568e69020a39ca0c7c19d000e33fc0768d59019e19d437286e11cea05040c4c4c11f2d050eab28e76820b035487e40cb81d6128c2838370814f32dc73a4065800e33fc076843909321e742608f971cea40649c7927c80c7128c801403f800e33fc0e081b7037a35646eb8da702ca1e82011d4d3219241ca003c0a700ca001c0658e770046356401f924d216215140e08f808097187c38d403f8196)))) (q (q (ReplayFast.packedGroup 6 0x375c0038cff202e05fc6d381a5005a39a401d80d1002246c473e401187a2127402f80110d4900b60c69016804b0ff40098e79003e375c20083ff190a39d40268f651032058c6d380d3034a001c67f80eb1cee007c6eb80131cf2009436990450dbe327c0a08285098e39fc0db91e908a23a0c1468293010239a2012c453000e33fc07580131cf239dc219801f1bae01bc1b88e7f036e461401d805f00861a9200fc01f005a39ec28f80d7002639e421a81a300de001c67f8061004a416c35f902d0de6411481e816302ca05c40eb8da7014200b403e8c8500ba39d40268e7b0026007c2788c1918360df40388d5900f63a0c8a785f10bda02fc7348f93238a09ac13b8d8c80e300b403e8c8500ba39d40268071020638848e680350e220c6c19781e902e9018602e8e7500c2356404b80a116f63a0c14680911cd1028601691850d5200b473d80d7000e4b3c67f4097805a01f4642805d1cea0134038801f1cf6147c06b81a309e2004c0038cff0dee074c0eb816302ca0ad46d38e6904d609d40818e21149a4d4426d4061850a003403082bf1cd101ee0038cff01d6017473a807b003d0246016807d190a0a4c040c26b1ccd01860168e7b0be20184741407b86e24172030c00719fe03ac02e8e75003e00b473d851f01ae068c15a8e8103ae08bc37b8e77208a0dc202ec02d003e39ec28f8013004639e2016c00719fe017473a8047003e004c73c80611b4e03b40b284c7005a045a030c07b00ba39d400f81a3002639e40038cff0102146404b8c8500c203546808e6880c3020404880611ab1025e201886280c31464030800719fe017473a8047002639e400f8435034613c40378bb520b6058c3548e2100be136c97784831f29024603d80810a761464030800719fe017473a8047002639e400f8435034601bc07587850eb2058c2518e771f2a00c41c392030e6d020603080131cf2017473a8379000e33fc023801f086a068c037800d08d211c41fe8441019e416c3a892ef072d01ee73e805d1cea004c73c801f00de10d40d18061014d00b6679802c80c301740038e75003e018473b95b51f29018604b8285002639e421a91d30b0239bc030405d803e068c0038cff00f602446ac808123a241147e086f70d5602dc142809703a2028402e40b7803e02446ac8081000e33fc07580131cf210d40d1806f019e1d62040c4a30101024603d80131cf2007c21a81a300de033c05b8da700e606e474080c71cfa0ef40488e7709820dec710816101922ed464f84f320ae0eec2c085bf0cba4cb2064c073001a0a1406184451d060a6414990871ce5031e06780131cf2007c21a81a300de003428e831d05662ed2048c3bd1cee02dc6d38091002639e4067807b003e10d40d1806f176a1afc28c876720860ff42344091837201cc006828501861114741828d012102de067800719fe01ec0098e79003e10d40d1806f098e46ec01690350dba0294379828503a202861588091a35239a203dc00719fe058c0b790171909007e0098e791cfe007c2198e77016e458c73a401f80f63a0c00f8e7d214e024473981a1002639e4037800719fe00ec067913901961a9c14582910d6639a4050826b190902860038d3319fd01ee03d8c85000e33fc06480911ce60a640d080131cf201bc35d86be80f702dc73a801f1cfe0034050807b018d032e80d9138814302dc73a80911ce60a6400f8e7d1cfe003405080c79cf6110c80b841d06823e7c23540a18342004c73c806f001a035c29194ab205a1df40b180a123cd02de00f80072789029e1eb80cf203603ea048c01f1cfa39fc0098e79000e33fc00681c30122110c93d8e67014e39d4023837907ae033c07d86a50d4e1aa43a5874f072e100c64280711f663a0c55c8d2b033a067c2608da71ab205840818baf232d029e048801f1cfa029c1e88080814f033c0038cff007639fc04891390d4e1acc05391df1909029e35390250d4a41b435480cf000e33fc01d81c3001a110c93d8e67068601c480b8fb3162e45fc0b18e83050a39a44638ab904aa499c007819d2291024600f8e7d1cfe001c67f800d1cf601f464280711f663a0c01d83d922721a942f8906d1cd209ac13a8e671c3607b4463407b9cfa0f4c1e68d5c803f39fc00f807b230a39fc00680b680f739fc0038cff001a01ec01d80cf00be1a9c3598091088614bc23583fd083a0412048c00719fe39fc01d80cf00be1a9436e86d1002639e400f8e77086601bc03e8c85014e3564075819f02461d9404881bd0386369c73983512259029e73f807b00fa321402680710042007c73b80131cf210cc1bd800719fe00ec067805f0d4a1d541db8639095601bc0068c1918360704048819d01ce06846d38e73020649947d982ff1d060e042c1803503d21a3407780f10c2611ea048c071002639e4219837b0eaa0edc037800d0eca0a14061845100c101f60038cff02de0a1a03dc00d00f6110c048847080f7004c73c801f1cee10cc1bd8e75012201ec03e83b700de39ec06b84650b020a142ef92491d05024673a80131cf2146429780231cf501f60098e79003e39dc1bd84330eae415c3bd807b0a3214bc73d80d707fe118a03dc767002639e4006807b1cf6110c23583fd15660f8a03dc76715662052031c1f50d4901065bc850c803f11347e28387000e458c24a4013a25e) (ReplayFast.packedGroup 6 0x345c3318d34820b043425f910e82070ae4a5e40fb8bba48e2078d24b097a41d2073cf5f198e29247b340cd9c160f2c70340c78c4e011a040d2bd12a9018e2eb945a80bf41ec0234059892e4c6403f404d8aaa19f483b94ea808f011c4a580c7008e25344a5862b0c961f747be8059128e0e8443a839d120e013403189431282017c0f9925680c711f426e923521d23a6202fc941008e25344a5862b0c961f7c3c88943179613a48d3404d808e252c02c894729760e7448383a1129a18ac32587df0f2213c441285db2446035c1ee894309d2469c4a04047808e01344a2845f1279013648e804d128e011c229894d097a1a246b0924728e613c462489490c7e24f422d893f27ba017c031911b249611f4132946680c725344a3891d09e231244a48823015e279202fc82b249a3e02026c04708a6039c49e845f08b6251449f84bd1ac20e849ee916f1055011e4a689410c6a011c4a380cd01ce2514a3a80f11291011e48e894d008e25246248b03179651d41c88890808f018c2ea894d128218d4023894528ea4d147ed85db224a476c5468942808f018c48e85d5129a1a2449d8047057217e43e387d11efa1d2484e8ffd1272013402f894280c724f42b2894d00c60202078d34501df34bc33b928281970ae4a874081928a24fc27585d90c4a11644a093451545018e0318949128e25344a0893f127a449c3d887a50f25018e49d8947129a24fc48e80cb057224e41a4808100c5039e31f85b71fba24f48f7893f128a11649a284eb1282253406ecdff1745033634484bd019a252406dc5b707e1033641180cd27ba50848878481234903364a08635127e175c94184f1179630bc23e8f30810311f44a685d500b2252c2b284bd2496250431a80811616114ca3991c909c2519c8a2408180b2252c25e85650bb617744a49125228a476a031c93b12822f2c420404780b2252c25e893b0102011c03140818cde2532031c05912961754312805d8cf248ec3a4845306e6071ca394059929a01642ea90810fbe18ac3378625104612a43d79441127e13944838063128501664a680db1286191c2ea8625104219bc84087df0fd21d2449d80cd00ba016449c85e10bc63944845836b0f5e068c06a808102c640b206dc4c101ba036c3ef93ca81bb1754a8492271299036e32385d50c4a24ec4a680cd127208cc960890681af4c0c23e923500c2519a069c18528cd03364a5893b00b20d8484085db0fba51147be8d91129101764a5805d1275032e49e891d128e24ec15c85d90726116c9d4820d0b720ebc2ad80c9a7e6442a063c93d01921f9434e80c681930a3c4a040c7927e116c2eb85f9008e24ea062cbbd0d8a2f2205bd3f10af50286139867c812f3b841e88edc812b18cc31c8bf081233aec1258e3e810319dc84087df0e5e1ecc1a48b2d0bb63944278920503b60834904813727ee48cc307824f0ad25124878407da7ba358a03dcb8d288901c626c8f7a80cb15540a28219043653d41fc803480c711f424289db1d3a44aa030c04901fa060c08f405f89d24cb4483405986860d3402c405d86c24f941a18059869224dc54e8938809b0d0c02e804d126e0d3449d404d928218d4026894b08fa0162026c9410c6a0b2c1f9864100be186c2ad921f28ce13c468a804c80bf18d41f98129273a176c8288681128a13c4746832909bd017649c8349127501661f9921f28ce27242788d150c3a18542ad804d8d020c342ed92af0b9d011e15c891c806f014c1d4402d9e263d041e58f510cfe3d52012c2491d75008e33790da803f0d8484087e90e9230ca009c34d24c1004682a812f020e124a006cddb2536385a003c01f1bae00b473d800d000e066a006c02d1cf6008c0128e75003e375c00683d7218239f2003c02d1cf6008c0038cff003e375c00892cf2046034464291871cd1004601080131cf210d400880251cea0de4352874b07c613f44c84011805a39ec1b38010805b004c73c8025026a39d2011c0251cea00440098e790882113473d8e7f07aa534c01180210d4a13cc834402580220df47e291fb00220ef473d8e830f1e007c6eb80c11f5100460168025003e375c00881b3002639e400690b300b2041c88f81df1b4e39fc271853d098e46144c34025803e375c00881b3002639e40038cff02c600ec01690b3006e01640838da7004a14cc29e8e7f1cf646140d484c701a65162016c01f1bae00440d9800702662c342484025a6960312008cd591cee004c73c800719fe00ec0128011005a514a008c00719fe00446ac80eb002639e473b837b086646140238e7f06e233343694047803e3eb46eb4025808e00446ac8e77003e375c251849d1cfe39f40128fad230900960038cff0076004c73c8e7706f610cc0128e7b01a6018c02f40259cee007c6eb80131cf23e6401284c1083a410c6428c870ed1011e0038cff1ab203ac0098e791cee10cc00f8dd71cea4bbc03280471cfe12740db8e7d0a6601348dc8e7a809b004c09a8e78804b007c6eb8533001a4882008c00719fe356407580131cf239dc219801f1bae00341fe80251cf6004473a92ef00ca010c73f4047808e45e4016c75b0ebe3f04357809527d500466ac80251cf60ff473b8011005a3212021c537244100b60098e79005a036c73e402d803e46c46eb40119ab2009473d83fd002639e473b8433003e)) (q (ReplayFast.packedGroup 6 0x3f3c60e8e90842304140f7cbab1249018e03192031241018e0828933009a24bc0238673058a018c0548d7924ea3ee2082c923008e01344978625020a24b434489350cde480c49083491b4624145c28d84820b14640829519120a24d43378923009a24bc31285d51e963cd41a18349123e05d654e8920820b013449785d5126a19bc4918047020a24840ba853507c2247a082c66f008e0d2429a4063809a1754497404d926a013449289290632018c49885bf2a4e50aa031c04d126624945d5810500c6247a082c58112463dfc15185db288a2482031c04d1266018c54e83431d4a0d82031c04d126624945d589290c5e0842026c93500c61a244948635020a249c49284bd074250849ee924d103e460c30b892b126220ac02684fd08a64a0a082c92900c6175c1fe86350d1212f4492845b020a4a0c498863f0b6e3f72082c06309e213f42a18c2f125610fc9064063925224b449a84f70cde04140318925008e189c07789310aa616dca6081ee81df117c31a84f701dd07be7ec8926809b20742eb804d124d0416492892d095a24a2031d5571266011c4968105041a07bc031892683df24cc023864f0fbe1c7c0f74211808e24cc4908ee7184a08340878761021907be65083a1281d07662aa94c081f324a41fe858101f2049e25e8afe81f3153c07c8689126a17740ce892b249a0e4462a81270f62114c7be88110a850676273847709fa413434388010f661e442648c6a81f30ff42a786390bb2189449684eb2ad20844495867108ee13cc6f48de3038607649648ecd1f1a3e3c1ca80d5051a1e5c0f790a501f206741ef4211a49a0e445818934840f35bc9fd41fd8f5641ea0b8d4f302e107de39c8f5a83eb31b47dd41f3868216720f8c6150f85010e071804283db157c43540958c5a02520a9c02f02a507a60dd832c800b179c002403d807a47ca0f3c3a114ed078eaaf85be83bf19c45e741d989d64afa0ebc55b15e907562ac8ffe81e311f4078946683a70d243fc40658596019436a41d1839e0b6a0e1c45d114d056e63e815a835b256c53c415d867e3a3209cc2c31d1234447b78fd7087a068c41f412585720172065c55529e60514a068a3129e901c62eb869d0ee61edc987839322d5007e573801f150a18dc09c896725c22a5455381ad15c607447ba824f299e176c09288d90fd60b8a00fc139152a074457389670ce6007c0389119154e2b142eb81ad15c6032c5cb85ff0582181c0ae8a01201d032e09c8a9515ce259c00f807122322a9c56285d7035a2b8c1278a41299e0ae406585db0bf649820aec3dd035a2b8c321813915ce259c00f8071223227842ad8aa70c4211d40ae85db0b9a093c0cf847d15ad067e09d95072465057609c8a9512ce01c44f081ad15c6067c06080bf07ee179c1b1815d15ae04ec6dd419f803e11f41c54139803e01c488c81ad15c6156c56285d7067a48040a2825f23c62b9c2ed819f06ca2b9431f81390596433c809838a827306b4571855b2402176c553801f158a175c038911915ce067c1b28ae50cde051419e8897150a0fb409c82d31efa3b1c5708b210b6e0e348d2419f95ce2a9c1a6819f150901c600f8ac50bae2a9c0388ae1004e2adc52082b9297a1f443a48a951ff901c600f8ac50bae2a9c55b8ab10726070c57380710bf24ea43e487c7041a1ecc3978f7d0b72078c4b38a950ff1070e7c8868b00f2007c5628ab707262ac43128565035a2b8c2eb88970c7e2b9c33781c303a645d497e41d38112156c23e8ebf14aa3e7416783f9155a296a0e1cae7003e11a45628ab10bae06b45718aa7150a18dc1a68b0b0bb651148ed835f04863c5209cc9fb1d11007e0d68ae3154e225c573801f150a18dc09c8ae10aa6290415c932b00261d042ed872f1d0e1734a568966827317543128aa715ce007c542834d0c6e19bc0d68ae30386278409c8967288a278c2ed9165201d04e60d68ae30ab61754312866f154e2eec09c8ad6838706b4571855b0baa007c5428ae7154e070c127825f12ce52bc09c87351012462483341c3a99e4bdc2ed82af0f9a3a22038cb83154d007e57381ad15c62a9c44b819f003e2b940e185db00e22b5c1d28ae10baa2e0c19d407195ce067c00f8ae50386176c0d68ae30ab62a9c44b81d312ce097c16590cf1d0e48a40a2952915c201c42ea92f714820abc12841d38386176c0e88aa714820ae47fe92610e8a181c34e93f70bea04ec2ea89e1073a2b820e8c1d1154d070e0d68ae30ab62a9ca2291b30b9a4e744b3824f15ae070c0e8c72f0e823ff452041c3835a2b8c3218aa7112e0c8c5cb813702760b044f086210682023c52e8196803f06b4571855b154e007c7288361210213c42ed87df067251142e6872f15ae259c12783230986489a092ce8910021cbc85581a91eea200c394834d002650c48f682e501aa476407981f10e1e14048228124835b2b9c55381ad150a352c55b88030f7a1774568858d148106b65738aa71482067c9b641a18a9e17542ee8801100620143d987bd0d3a31ac6a783c70be5067e1a18a9d1529066e23e923526061d740c19466831f17545ea418d8ce219e439a90af27ee48cc27f81f70e1905d631391aa82e708342be417180ca15f20b5c53d1ed9050e6a681e1283614f4a9c41418aae15fa091d005212603948d4871722790456802918e820f) (q (ReplayFast.packedGroup 6 0x117c256852484872f445d280ef895a03ba0d6c5550b9a35d4aa98e8482d3011c031816912d225bc33790db00e2259c41484e509d613b44b28961121211f474e81ac82d301c44b3816912c213ac22e85d7008e189c09384ab12de2a8c4b1416982d247bc119416992d601c44b3896f02d225bc09384ab00e2259c0aa863308be4a0c33b8cfc824f049c4ae416989ee258a093c963008e189c038896712de19bc27b80630572055422f84ad1fb20eb409392711ec2258448495111af9049e76a8ccb1dad034e25681548143189489b407181a625a403883a101a625a411986890cfa055440f919504624c1403192450142257415c812681a701c4023805d0465031e25e86890cfa492c23e80d302d101c6119868912c201c42778f91121101c64b08155048625a42ec80c712de19bc03887d8848705544b080c712de19bc11985550bae116c12187d915321dcc34e896b081e0e4440f424392c2055422d85d704661a244b784e712ca12f42848c2f12c613c431a8fdb2506176c06c896a846725b4119896903df17540f7423382aa08cc3f2869d0fbe1e444b1896f0486258496685db24460f74128896509fa139c8d3425192da043411987e50d3a258496685db289207ec3ef896f15e225ac2aa87dd1efa1dbc41493cf21d22f1c12884f100aa4022128c961259a176c58085d70fe652cc484923509de0e44207424392da08cc3ee8f7d12de090c4b2847d245d090e4b6896304661f747be87df0f2225bc27e92570bb6488c1ee91a709d20e74484423392de42044b641ef83de011a117c631244908ae31183fd13da04347f08f1a844301fc24b42118d1212f4aaa8c7880bb018c34492030baa05543138f9100ba25d44ae8981121639ac0ef8391112225da02ec5d505720174735938b07aa203202ec2b90baa189c484896f097a19bc0b4805d09d225920d0c1a11b2107260e4804682ab011c009898f106605542ea85d71316260c743895f058a15546d6839d21063aa41d0820d0bee01fa0aac013131e05544c581efa98e018a0e1c555210505562aa8013131e430c0318013131e4af44a981550e86264435c895f12e20ae41f0836a82ab3f843f0930d05ad004e4b881551322018c15c834d0c6e18ec009836b131a176c3a0855b288a173439794ad12bd05564a980631322011c4b881c3131608540aa833d12bd070e4c88833038608345ad895f1d0e01920e1d07d0afa2634846895e82ab25c415c80470c4e4e542ea90db042a257c7468989038613942768983130e055448641c98426018a0d7d10f021905d62ec84eb102504e61f98041243d049e8e78663178104163d98213271903c6577806281af0144180811f1e3215c45354063809a018c40e80f10d1224b427684eb09ca2414493892b08fa035c24283f31d3a0e6ca9e8b130ba2289c31f92a881e3013403180f1124e13bc2758905248224b2078c04d00c604144968f9101e22942082c06309da3e4448240f988fa29e2026c04d125e018c33b8933020a24942558935242a1f9434e87bb01f245dc49841059266018c33b804d125e0414498854f0c5a414c7f581c9041a1f7c3ee839100c6011c23c924d091e125c4908a510c3e54b2082c93501f324cc0318677008e01344979081104e1f94106869d01f2249c0ed84e70682248c495822b1c9e093c736892081f30134023892f00c619dc4998827041a156c4ed885114a1018e026892f00c6249c2ec862501f224d43378679024e083448280471642248c5c2892081f30414255804d125e018c49385d9008e03e44998cef0ffa02a207cc04d024e08344978063124e176431280f91262248c49a866f22621ebc83187c90cde0d04026892f0bb2011c3129241125a070c157822b075e093c6e08920824f01344978063124e176402387fb0cde24d2082c929103601344978625008e018c49385d9126a049c33787af1002248c07c8139123e041408781af06860d240ba41af809a24bc2ec862511161a14495924b125904e633787af10021d043e98729069a329c1b682bb0271049e026892f12660c6474885c11839041649481270632049c082804d125e018c49385d9008e18940d78663181a1f4c9e29236835f0414669892d126a01344978063124e176431295691545049e082804d125e018c49385d90c4a24a409381af19a624d44968aa308b224920d7c04d125e018c49385d903de011a093c105009a24bc03189270bb2011c09381af03df364c49941af8c7e2f344928063124e116c026892f072604142ec8625125a11a46058d7b1a1a24aa093c04d125e16f40938d18820b01344978063124e1764023881d020a24cc0d780f9126215744928393246e1dc43e5840e835f04144998063124e013449781af097a1234492899708d20e4c45d41af809a24bc03189270602011c2ec8625124a3c641c98c211d3d0416026892f00c6249c2ec8d93008d018e0238923020a24cc031808f042233a449081af021e228c2d941af92460414499804d125e084432787e90e92018c262900680c704140f781af12420414499804700c64b720d7c923020a24cc026892f008e193416582110c9e1fa43a48063058e16ca031c923020a24cc026892f0c9e1fa43a487e70f5a018c48280470632206c0898925044224b4a8c852d1fe2149c1b9846108aa06bc14590388443) (ReplayFast.packedGroup 6 0x9ea062c0ad21710166a1083a10c36016204bc04711a205a202ec55b0b2e3e8c2e5403990764044a9b402d848e38ea010c67b1f220784a0d8095007212f419e80212386039c385911b005a01741d08c2e80bb19ec7c8802d00a2047c25e833d238630048be805d0b96476c2dd8fde80bb39bc2e2863f14d500b625e867b1f220cf42478221018a186c6d482108043039c33d8f9106020784a0d8095007212f4385833d038e025c0da81b7248e2ce4229944b07f63e5c24782210c3636b402791a904fa171c031802d0042109c4c585d5186e262c2ea8b7f140a2d040ef8b76805b54bc016804700ba26fa04bc0e70cf63e440f0941b012a00e425e870b067a07748f480e301c203bc0d78d7f0cd219b4063847d2ab24934aaa8e9b0c7e15dc017955326722bbc04b40ef80ee12f419e867b1f223004063847d2aaa3a6c58c8555005e03fc8c0928081cf19ec7c8941b012a00e433d8f9103c2311c30d84bd092e492c3858c011f2e405c2e5820b1cdd02565b48fc4807307dc33d8f910e16506c0f0833d038e00e404a80e70a6648345b3917d04da09c421181db1382288c2ad91db0bb603bc6d48aeb17b61f6434e814313364b345a94143a18e2e849468ed1171503be01c867b1f22506c38581f722fa09b404a82710846076c4e0855b04ba01d419e8f7702860e3c1188bc701dd050e33d8f9128361c2c0fb917d00ea0cf40f0809501ce00e413682710846076c4e091db0bb614cc9068a2316ce290c0a181e70632059c0aa41438846076c0e38aeb17b64b244cd845b16a61a445be40ef8e16290ca0d831702ce05b2073d1c31801025633d8f910e160cf452181f72836078429e930b2222520c59480b10366025406283a30b82039c18b81ca81cf039c8448b3e81cf156c82c40c5844202342124095a60a443a01cc1f70cf63e44385941b0b0217ac2e7827104da01d459f855505da153404a833d1486078401c91130c96076ca5a87df084a4ee421187b3072206dc29e8c551e5a28d201cc1f70cf63e44385941b0b0217ac2e7827100ea2cfc2aa85610c2a0cf452181e1007210949dc8423074606cc29e8319039900e60fb867b1f221c2ca0d85810bd6173c138826d167e1554575856105da186c0f08519067a071c888908f03b614cc5ed8b71241a288c3ec87f50f6e1bbc0778495021e05ec0a18039018a039a077c70b14860e449b980ef131507de33d8f91044a01dc385941b067a0c647d481f70b7e094c1188c3b021a3d9499a81e7228e09f423e95591596059c57785c7052d094e33d8f9104da08642bb9449095e07547e98f3a83ef19ec7c8941b0e16155403b8c23232a53041369111289254ac00b892503ce07dc68542258cf63e4438581e1067a1704112831904a6262c4928d0b043e4a9411e8e3d2366084c2ed8abd169e2aea129cefb2a560f2c1e8853d26163e5c7a142258b8208942e3867b1f221c2c19e8a43283607840e383191df63b9412982552222423ca9584ab0a6600844c58b53124a3c3c2508e8b145e531c54f42558cf63e44385833d14863b942ad8077283607841f98b291766446c0f68643178e16c43108b190746023417c853d1951094e33d8f910e160cf4521855b08fa12045018bb321660bc2112c55b0b9a16bc2d5864328e1059e0ed911102cd025e02a8097052d07360e58f6b060d072e0b68bb3012d06f68c08fdc835f12f4600416795960c4a09cc48108fe46940d740f9a9ae262a07acfcd12cd03be5b68f2281d30ae44bd40d985722832053c2251645004e83d8966801f13b427b86350cde146400983fd0bae117406c85dd0bc2178c0778fd90d461fbc3fa8ce70a5212b41aa90630eea073469880e908d2058c18d80a702ce37248e68d8f1c1e40fc389800f01ea094c19240e987fa058c18d8d5b189a03e428a8449089a03a40b380a7814e1052074c0e9027247346e388d51b8504e66c588d51b0503a624e903f1b8603a40ac40f987fa06f40e080f91a8e40fc00780f51a9103e60b1816502ce3c5c66b86ad18b103be00983fd0bae117406c85e30bc21464077850d1ab6130407c81cd039604e40d38515183e06f40e0835318263c5c6084139889211346148c2700de2f8a07cc51901de004c1fe8d5b08ba058c6258c1681df004c1fe845d0a3213dc2348c2a81b313dc31a8fda802713b427b86350cde004c06c86250baa02840ef86a30f520d24077852508be2ad486d892481df12b45bb40d98026036427684f71316117c2568d290a4a0d243d4879128762e42009c01301de0364276816309ee18d4337851907e603e4347861b243e519c09c813708a2173c1278fed155624c486d8b9a81f3156c07c40ef81b213b454480ef1315036600982550692090c27684f702aa117c07784ad174614943d487912876036212bc10f1d5103662ed80d91ad62e5206cc5db1ad603645c9425589da034c694825188be05520e8d43902ca3f32009c25103a2004a128c4ed03a22e045b98a2f0c4a117c06ec4ad1545004e12884ed02c6004c5b9845f095a0372128c99b048713b427b8472802713dc1218ba71cb6004c5d4424384aa13b4121831b09ee18d4337872b08be03bc2568d2911c6270429283530f522c9c0508641066a2f62121c2550a32286c128824284ab28840778a1284a313dc09d943b20fe1e442ee87a9174e))))) (q (q (q (ReplayFast.packedGroup 6 0xde015800900f6000401b809b068231840a1806900da498c646817f25ee424c0a2417f80da01a46308161189e32547d18c8f028f128c04c4145a01a00c407e8fa924be0fea0a1c2a104fd026e0008c6100120d0404d90a304fd026e034800100da325c0158c95001201ec0498c8c806f00ac004807b000201a42e380370c8218fc1af8843248a3dcc05d828f02c2026a01bc00900f6171c01b9213017649dc37d8294817700ac004807b000201ac0348c6f18e6024c6324037805600242e38001068201ac0348037282602ec6378c73032e319433f810f028902ee1a084572366000403381b1028e066401a804f10a1026e0a7814a806f00ac004807b000201a47d1933507f63e8401880bb02c24fbc0a58099029e301462e8cb91962050c24f80370136232201bc06f1a0e05443d38525006e239447d84071f1d053e04c8069012632f42518c5e829701a46578cab18a6128c47488ef09ea239a05dc02b001201ec000806b00d231bc639809318ca41c463140938cfe026448084f311f500ae03d850c801301ec000802b0176024c9cf8008812701ac034806d02924942004c00100d601a4036925100564cb4000816301260024034806d02960cbc97b8c951916253c252866118ea313c6b28c92829728440a6800100560d04996814b273252544f58051040d052e05d8417044a46ba05dc0670176108a015c14f029601ec00081830056097c63081e902fe3e848d7864127a905fe000834102fd060e000807b029e16e401383ef0b860bca0bfd33b0331053e000806900de01b412f8c90829701ec00085b903be009c8f2414591720276143889a813724041a48966813323044778349116501ee000834100ce11f403d814b029e026426d83f907ee026c23e809909b60d0403d814f015a027424a8dfd1bb207dca06409d88fa136c1fc8341023a3de40eb825d05023ac431f8ece81370d040f280c30332047410881d727e502661a0807b029e052c23e8c4d0a26010422881e52366066408e8b0080f7065490481b714cd00364558ced11110006047809301360274035806f00da01ec0068001006e232446f88f312ce175c2739233031a1ccc2fe91fe806f01ac037806900da341c0a8876d0822063c45f400d920200dc47240018682003403d8cb501060224047814511be175c04788df11e6139c04180890682058c049800100ce01ac036922904be187416582d31c5a0cdc8f188a90132007c15691a31b2e49a43c28d40828b019c035806d2452441c12f861d05a640747168daf066e02647d98d970a3e36c203dc00d011e01ec0bf808f00d601b47278145030606746d78db904de09ac152941713d10676035806d08ba239445892330e6a20243e088da8307023c0c1845d11ca0d244584183868201ac33e8db70cbe372a0bfd01d27223d120a2c06b00da22fc45584eb0bae2f7c444407b801a02247278901236a2324033806b00da259c91983490e6a2024456884307f2156c03d8b9924f213c49b79067115101ee035806d04ba09846d5941724110036006807b0296053c041808903ae172c2e8825d19aa1fca03dc00d02fe060c047816300d601bc034806d00f605840a28d0702a21db420888bf11ca063e45888dd1fce48ca0a8c06b00da418c0a888c311f648cc45a4151a0c63f94035806f00da1334267921711710516049800101360274035806f1192237c48088f312ce175c273818d182a303c3c28c0680f70034044814d03ae051201bc06b00de01a447d88ef08221e54852400d839a3e44289901d02fe022403d803709b21fcc7db86510ca6003201bc1cd04de02e40c18089011e077c1378067006e210c31f855b1406365494240378b023ef41bf803680f7073413780b90a26020c044808f0126026c04e806700d6232446f8901031e23f4312815111e6139c0c68967029201ec421819d11d10546464806b00da4f840a884d90fe638b44b38fb70bb618a467a41cd9f22144c0c18089011e019c035806d052e0a440e688c911be24040c788fd12ce19bc31292330e6a19e427381f311e612548a587f28523020c044808f1c9e05240a6825f075e01ec0ef81d7187d07360338f91052e144c80e817f0682379c0e68033006215841fc8385201a0a642e382a3277e16ec42782908547379432f865d04a90a668498c42839b019c7c88513203a02240478299188607343f9900507f50736041808f039a46cc0a583f717623e9214cc17f01120d0412e826b04b2172401a8e951f0a042431086510c8218fc32a86531ee633ac7138dfa852f022405c8231184609741bf865d1d250a462958924851f3224664858719710a2e919889a850f48ac676428589da13ac42d42798b3237d213bc2751bce50342dc427584be1a5488389f30b9d07ce30d848108fa11fc0ef8b1f03e600d2139cf75286253943f54029a3660d044f4941f0fe5006600c802881eb03d400f40b380ea01dc05980b522f909c60ef821c84cb0df478c42559ea60552129c08f17724e62112c0e51771084608e811b00c207dc0b6420ba89e09ea0fbd0b50505077e01981cd8ac607320d9c0750365073612e81b28397437c10e41b580ee214a0d9c5cd21de17420d7cde102a905ee7809383124905b601a8f27023d059e0fc91e08287317424e8cb881df29ac85f40e79a121c12070d4711932) (ReplayFast.packedGroup 6 0x182c82f40018002005201ec0010079038600080f6818f000441f40a58002029204dc00120b5024e1d18f7680f7554c7378445025a47d2037d14f017e04ba036cc6d01c101aea6789c080d302b40578a9a80cf39ac53a400b92fe019c00580470c4e4f644d786711336175c3d787c9009a0ae4a5e898e8017002c0b489c5008e0d246d1834900ce26bc338804712322e1409d84e91b0e4b2c04c820d021e1d844de400b909201b42b2806b265a0cfc03389af008e097c04792f7178a083403484e5136e27144d28a8b2762256454e8ed302460c648c68fcf18fa40140978517001501a60338069135d01ae424806b00db3a1c4de406b80ce26bc48c84e900d319c402390db1265019e4e280470cde01a44de806b1232175403382330c4e278c4cd84ef0fa611f42b6820d164101ae0338e4f046501a6033823310923a1c03381710465019e4998349008e019c4cd8b5b26da085410689c1187626f2033c5d706920ae47fe87450d3a0036a5e8154801314ec25e848907420ec48ca85bf1f223f4c79d826d299d000600080090fbe024a004c00901260002004c067001a1f747be825f00120004447889b0c5e01a41a1834d153a2212033c00d0e5e0024035806d0516221a006c06701361cbc006820d00de01ec1d0823080df026c033800d0e5e33b4063400d87fa1cbc67680010f221c7c3d9806b00de0b7416b810f0c1e1844303800d00f615ac7c583910cee066c26788b480cf026c3978ced00021c7c03388b102320b5c7e1860f05822274a7188b300f615540868da904323ddc8fe88431172162445741198e5e33b404d8001041a043403d80c7842621b204dc0090fd21d2438f806704be026c7f18a3d067a278c00480bb04be083416e82d7021e0b0491491f92a3e0d0c1b681c724be056a04dc71f000202ec3ee8f7d00ce026c72781db041a43a416b860f0582181c91491f902ae0d0c9fa85db28a2240c08c88e4813700243f487490e3e026c10682b70c3e0b0430e82d90c1232ea04dc71f000202ec3c882d70c1e1844303900b00d601bc470809b11ed02ee2be820d05ba0b5c08782c11d5202760b886d48137139c26740938c960004315862f11dd01ee44c8ced116d01a63418d910bb6533c421403784be3a1c0d6400d9d5222c2004c037000201a43ee8f7d119a003454e834306c23644004400d80d21f7c397800c80d30004325862f118100de444889f0002019c01b88cb045e1cc40068a31117e05c411588c2806f000444f863100d601bc090864d0c9622fc3ef872f0f22003472788c309ce133c23b88c080571cb484e4001909a01ec41e80010056024c01b88c309d200ac46188470d1201ac46084bd20fe036c2ee8842806f211c049800100d601bc034806d013613a404e80372466067c39984750dde05e40878c46806f211c3448036813700ac43c802b108e1a2425e920301b622d48468842812700ac035806d0126230c47b809b067a224c45a92330e623f849c588788127024c0004037806e19f204ec06b00de11dc274806d033e4ef483f83430bb60fbc0b44093908e01ac03780931d1a0cf400688c10e661e5c268409389d201ac03680930f321cd4919809b067a01c2049c06b00de01b4268809b006e223c79c88ea806f0cf44594001800201ec432802b0002217c0498797006d024e035806f09a2217201bc8470d121ccc901803680f7000440b802b00d601bc034807b11f623340e7817708ee23ba03dc02b00d601bc41691f10dd23f94266889309da05443758fe10de200ac65a86270cf20004033807b0e76026447b407b80ce237459085d9041a23dc7e18065114900ae049802b108e233403d8689120247c40e786ef0e8e4dfc441407b805601ec90188b881373a34423409380560004434407b800200ac434802b108e01ec480924b021e027203dc02b119a47c4374906319da226c015c00100f6024c42b802b13c622ac00788c08057024c03d800110ae13b433788bf1a62175c3b9802a812701ac036807b012647c4374906324663df437687730de213b433788470002019c03780690822026404d89e3147622dc44e8555074a1a3a04dc8b102e2238204cc6251b09024e03d866f000201bc034809313c605c4142885b10ce18942ec90650821024e000807b10aa00dc42e873521c501ee423800100d601a403d885711921a2490188ab111233b439986ef2496031c08788bf09de05e203dc66f108e000403d833d13c605c474688df11fa176443284ef0c4a01ac03780690fb219e43b986f10826338c0bc407b908e000403d885512ce221c313866f00d601a406388b10bae13bc3fa86ef02f2043c925407b80d601b4919872f0e820d247fe881a806f0004035806d10aa48cc42b402ba47e2222004c9fb1085000642392410136000401b82f700d201bc0368c91001200ac656915319b900ae037803700d2000404c8cc300f600240158093197d0266000806900de00dc00482f724c632b404d807b02c2315c0158cbf0132128c65980bb00d201bc03682a7192102ee034806f0b2e330204dc07b0012000401b802b00d201bc06082f702c2315c65f8e95195a026c22781471965026e0378069197e024c66140378056002403d800100d200dc06080bf0896111c1b1809b0176058493b86fb0b921884320863f0296210c7b9814f051d)) (q (ReplayFast.packedGroup 6 0x4eaa026c01d02461f9434e87090fbe1ecc000804d00b22a9456d8a3f0c86156c15c93470baa17e412685db0ade114c10f85cb0b6a0e449cc8fa280b3537400e404d803a3e24091401d9362016400e8bd3009a2ff42ec8067166a18dc5f281550726116c92d89c1288a176c5ff8b0a80cf016400e804d11f2000404181f30b72437c138405996ca2b7400e8bd3009a2ff42ec81550726183453a404d8002009c53a8add16ca0b140008b95017226c415c824f00562e5a00ec01d17fa0e74000401d809a1f242ea89b100020074a148d3d2732114c2f985db00b246cc12c904f009e046c0da401d872200745b2806715b90076000801d011e16e202cc5db0bba01aa00ec001067e1f242ea89b100b2007400d89eb283e022c36b805308a602140a484250be6412c2ed85dd04c601aa02cc7c90baa23e4000808f04be46bc7f182af25b217d491485db0c05013656e818f14e9005622d815480030054000800b008e25dc4888839009a26ac02c85d7132a3a1c0318071057226c450b814d041a032a02cc04712ee000400a800b00b2189c3448063097a480c5b3812480b301344d58001002a002c48884ef097a01644ca404d92ee0054000800b13621a240238063042a480c0b44015802a048409187df0c8e011c0c7804c802b011c488800117ce26ac00a93251d5253b4257810f284212ac6128e8700e100560ed820d132a13bc00a4099868a1a7a000c9b1135202640008b451412003c5c340999352000404c89df03062a4a04cc001135202644fe89b1144a02748944099813226c40e784ed0c4e19bc050811302220582089c18d16c904462eb8349138e4e94088908b04ae2f4a088d08117f902860e780a105b60b141a4814d0e4208345f080cba0fa26b2050ca5302aa0ae422f83ad0956049a04cc1cf09da189c2ea89b116ce058486d8a52800302640cb800114de007c5c780a117e62fe484a40a1803e02840b98fc281432e3c38f874117f23ff2000c9b10cde02842768197027202640cc800114b2436c5c880370b6e41f440f9411019500061618637039e0d347008d25224618f41c1886f0e42044c08887430e7e13ec0f587291efa48b474480010bc6091cabc4199954a28fc8c488d8832f028404c8a83160a2cc452593f90e821c7c0c780bb166504e605080990272065c5418b0516622cd49fc81210e822ccc38f80ba832f04e4050819901b2065c0a1801e832f36643f48749032e4fe45524199827202845ca8add17ee4fe43a0871f031e02ec5fe41398142026409c8aa5172a2c140cbc14301b104e64d88a4b14ea29bc1a681cf21150286504809913e2277c4e589b1069a0d5c84a820d0afa28aa04cc0991539027615c89ca81330264514835b06b20d0c4ef8627141221844d882cb245202748df8f7b1456006c01885d510b228b431985dd07062c2c29086d8813326c433782cb013223145058a9d06860d641ad9229013a46fc7bd8b91003600c40508859100236445c94099953a02640cc8bf30baa23d40cb862713620b2c16f834306b20d6c91491bf1ef6006c018885917ea18cc2ee81a102721b620ccc09911ea0b2c04e409985960264670809c8133338419e81cf09da26c433782cb153a48a412f834306b20d6c1b78ed907063dec04c801b006221645fd4197936219bc1658895003e2a948b2809d04be2b641b78098831f084c64d418d84862d720c1cacf001e26c20a5cb0518622e4a06cc2df01b204844bd40d981b20b7c090814b03b6083495e8aec829718c497180d905be04845768a350c621c7c3978fc3041a08b45848b6f03a2481a06cc34d05be048431886230c960d8472887df0fd21f843a4836b029603644e7414b89e2176c1a6866f0bde0f9c7fe814b14c60ce4538417f867a097c91483370c3a0d0c90085db06c105e612f833d066e08b42dc829103b505de05f947c82e309649f9827e82c30d24863415b8baa0ae464d90db0e821f2490785f8806f02cc19e80368273153c2ee8677252a0e0c19d8ccf1002200c40280d5027214843d987bd0e0e4dcc6a7877d080a53620a6c8ad170a2022041c08301122a741658baf2452478c0a6912a82af123492f4151a1f2071c1a482c880eb01d403b85d0813b3a1c04e414f9eba3da42638dcc829719c4a30414783b6083438f86230f5e2b1c83d90dc802b175c00a413d8c8e04f2009c013003d05160de8870818f3a24688843d069a0b0c3a487250d420dac1b68fc31fae03540d180c682870b0c31892bd041a04349b08760827318cc2ee854f0f6e1eec92e82450b1503be6f083b119b10196a79855321060864106806502461f7c38f84af0aa6190c9da86210c3e0b04975849480cb154c8418065264a154c6d48219073a3aa41808bc680cb019456a8abf159a2abc4c28a450962175c6044065a9e603bc2a990830c86048c3ef872f0c8e36a410c806503ce12bc0ea8bc70af21884247907706020c6475782c1076202e46f0824f153e2e5c54740ef803e03bc99885532106048c3f387ad0c8e086409c8cc5111a12bc9da93548273007c3239333097e295a077c5532106190c1ce80ef1d5104b609187e90e9228fc15c909d153a2a4a091d0810c9618bc56a812317da1754a638a6c8247192c31690810c5e2fbc478864f0956079c09c848e8233298449240f78b7e530200ac8d30c02) (q (ReplayFast.packedGroup 6 0x4c0480b8de709ce35c4000409ba29638d40aa805b055e15042cc90371cae39042e0828d0c8e52042348bb7188a14647268d51086e06ac04d80a50f121be425b849b1ca63eb46e883691a7503566cd83bd1c96350c2cf8e2904923872065cef11dd6131c6da40c79c8e0f4472440bb9056055205cc3811e3102ce8a7911d091d02060c2867c807f0ba46284029a0aa04bc24084948013191c18b8081016600742aa94f3001200fc01481550436086425780b9006202ec7e9949f018e15dc2df85950b9a09b47df80ee818f4654246813c81771464a798155092a50d42bb8d1b007602ec897952b2902405c29e81331bee31dc94e89dc81770554911930523f6032a05cc21b234a047ca004081805205542588047041a0202059c01d02aa02cc00e8029001200fc10689ef0c9e1f7c38f80471d963fec83d80bb0dfd02ce25980470286255a054c1552706337c03fc441012901760aa93831f2a337a004c03f0052007432383a1232a0c542aa81550b7e27dc754807f293e552c2cd80091bc101165458441253d00fe00e855529e600fc014864702aa0d0410c81f3062a011405c826728e201748ca81e301dd01762bb8f0100c5011625f831126a900fe1ce801c8053070c00ec0290baa00fc01480c721021f743938f7d0fbe1cbc38f87e90c56193402e8121068202cc4c9804514fe209c0a8820d003a2bca022c045008d00fe0aa8029018e42043ef87b30fba3df4397864d00ba04843fb930f0152000401f81d302d102a61c984e70151031e014864d0c46031c0008a390c9e1f842ea93411339031e01481210fee193401f835f0c8e0c5c02e80c71dca3f3c7c840c7a18a1754a638e2680bb191c014812100ba1fdc326803f06be0c5c7c88fcf00aa3b9201fc33f241600fc9cd405d80520484063864d0c8e0c5c08d87f702aa077ca31805d04ea09dc897830a80bb02cc0f9811d0236075c0ef834102aa0b54310864501aa123c1d8805d290e44bc2d2405d82aa01746f040d5891a4fb47858f3b0b95032e1d8952a818f055401487f72576048432394630c9a19243ef872f1f220d040ef80b303e6124424a853f28ee064c13b813712a208cc3ed8980805325ec0aa802901b227d45438b3d018e2bec4e380cb2429031e06c8b2b01b22cf433789f50c4612c462d87df0fc21e4413a83e702fe0f74592813713c61344000402982aa0d0407c80dd0fbe1f7438f872f1efa1dfc0148a87167a2cac0a88afb1c9e0004753925713f62cea014cb2f0682192c3ef87dd0fd23df43a480d5240e071c063836b055e03840148aed10fe2dba014c7c506c213c427e85db00520002070cad310fe2d7a063c64b0fba3df4727800101c22bb40638ad281c34af48ee869a81ab0d0c584834d23f22bb430f82d105a6368413b8cba818f13f43e2404599b63b2c02282c30e9219bc74b8f7f069a1ed495c80c727a23f5c21e828d0346161411480d50136038447640dda42a2d1a065c4b1165502de1368eb0813b1904333407b8002032c04e8209289215548ca914102aa01eca95409d88fa02742aa80b7232a4fb4540409d81ba11f48ca85552282027206ec555016e308ca7983f31ad604a40fd92791686487a065c555016e308ca798001282249e4065800507e604a40a0921f1d6e054c13793b90081032ea798555016e504493c9195019600c406e9161042e136a06ed4f30aaa02dca089279232a032c04ec0a10cf611a404e853b29661242065c1550cf600d47bc837d013a54aa050d52b02a902767cf8d5a81170f0480893c6800300044bb4085873e0e9c7b540718cba3e42000c001008d01ae0c782b9260d019e04185b8801b084c0ad4001801a00041a089b100ce19bc4ca839d011e36044d5816902ba26a42dc820d02b6018a033c3fd13620004313800d248226a4951899f0bae016622e80dd02a9013684087e90e921f747be87df0e5e501c73690f9272e427459681a90526035421e870c803b0ebc1348178801b0074026800d149629643188a3f045e200c4d88d4b018e4ac2006c01d001a013402c8b051b321f7c38f801d00020e74013810d041a019a02cc9b105720074006804d000242043f48749213a01640138af680b30ae461a801c801b013402c8001001a0d04962801d009a19345f3864b13621f7c3f287dd0fd21cbc3dd8f7d0e4e1d240358b0514b230c40a580710ab6176c1b092d506862d14179817880d70ae45258e891a96176c1398084801b0074026806b17ce1754620864b0bb61fa43a489b101f601c484e800d010b294ca228a72801b00742ea89b101f62f9c62085db298e0034a228ada801b00745f3864b0fca1fa43a4909d0baa1a74326800d16ad01c600e89b114b22e4ca228b45299a2a92035c04d00b32ccc00e8d990fd21f747be8b33172226c46a580c715b10136026801d02461fa43a48059172229c415c836b06862a745b1834913610166000801d02461f7c38f839d004e0434106805900cf2a9483d8b4480b3007409187df0e3e00041ce810d041a019c15c805880cf28fc83d8a5280b3007409187e90e920dac1a18001073a016409689b080b30074086820d02461f7c38f907b046501362b285c1009a0834000885106824b147c881f30d1600040aa83410aca007409187df063201641d88f0708b60f54561810514bd01660aa8f0b21da) (ReplayFast.packedGroup 6 0x5c07b8e71008105065598f04827b3bbc0778ef682730224a8a4131817a3fd2079d4d10241032e39b807c80b7033406540578c7e3cec8309562805f0e6c1d185b70c7e19f474692c50cbe197402b8491005e00d407f8c7d1f7e4184078927104a900be01792a91f6e20d45e2932280af19f432e865f258a3a341d1863f0c3e1204049805700b64c24503835f1dbe018a02dd2c50126122c13081fb0b6e083400b8ab30902187c31f8a0702620ccc6d9835f02d20154031804703c21f8c6f58d131ace3b8477180f302ca016c6b24057a58a015c1008237221904ce58d81f9188504b6897841f008b011423441298c3a18642d6844f18a1049e78c848e824b372c7b384c71eb1048e06c808d1de901967088e0d098e367a005c4e509ea01941908605001501de03b807c8243151c52391b680bf20bc257805e814703f4a47409ba56e026c1a0839d0242087486b87bf0faa028a090d2b70136023c1a082d104b607dc0ff94b92a3e40148ac93d51a7e4e64867848b24bd0436709810981d2382a070c0e100fa0424a3d410581a62e8a081c017092103ee0748f0681ef005c07040ef87960552074c3cf02a903661e88154819b0f540aa405b80b60552064c3d702a902361ec815481130ecc0aa408389824032000c4dd000101f6270800080eb0fcc000406987f20002033c2cf1b7900f6068803c80cb132c3cc87970e6a201c856405f8622123a02ecdef0cc63822026c0cd02a900e601c8154806f3edc0e5401d803e4b2c4b3400b90023fba002c0050015005e23e800080130b2c3104005800a220432587df0e3e002400b839d003a043200bc01d03de0024002806322ba1f7c3f287e90e3e1cbc34e874900fa005c01b8001009a43ac5ee8b9f02060552026c01d000a018c0f7804d16d643745a482b901f501360048341000a07bc83d8151041a2e6c5178e5b01f613c415789e8806f00148ae87dd1efa1f8400e81ef0c4603a44f68bdd17b222b45c040178682023c428801718fa0874029804f01de4daa00bc563236609740b88016804f51c411f8d5329710076004833f000a009c00e93fd1c9e097c0338083227a31f48d78eb128d240148d481d713d654ea013c02700130014026803700ba076c106800902461f7c38f805e80bb001432385bf03b2013600481230fbe1c7c0f7800500ba01942b38069009a2e6c5a48b8920f6083403a81da809b048c0f7800517d6017402689c716d62d7c03a8b592a061f3a03ac0050c8e05542de8d8907665012026c1230fbe1c7c02e806303de27fc83d820f009901a60f789be80cb002409187e90e9207bc0318a9d068601947fe8b9e80cb002454e8343067a097c09187e90e9207bc00283610bb646cc58d82af06d630e45cd405d83de0174576800515d2002409187e90e92018c61c8343153a01f202ec6470aaa002409187dd1efa1f7c002803701ee01742eb80d922d213bc4f389d9115a275a02ecac9159a2a444568aa0800b0014032801c800b07bc032808d00ba0b2c8bd80050ace0b3c16081230fbe1cbc38f87e10ab601d400080e9020a2b1c16b82d9041a043c0ed834101924dac127825901120c947b5813702ee01a2082c00102461f747be87df0e5e1c7c3f081ef0c461ebc9a08a1f17ba2e041a0810481d307bc3118b5921ba4d02034d17b00d2156c54d8b8d07e901d6032808d00ba0b2c8bd8005059e0b34160861f02461fa43a487df0e3e018c03e82d7041a076c7c8850b14b601d203ec1ef15da2aa4a588a9680eb0d0416b82d9041a043c1034005811a156c03a805d059a0b3c30f807d02aa01940e580050596018c32385c102420c6442895211ae6057c04a82f905ea0714a95408d811a156c03a805d059e0b3430f8647097e01f2046c05d059601940f781230fbe02342b390f3028d023603281ef0c8e0d2c519405d8ab6190c31081230fca1c24032806303de191c8bd805d000a120423f85c10e3648440f685ab043e1c64049808d22e6109487d85c704fa0834074824c80bb45ec2ad86430c42019432384811d7e11fc08881df03b649b42e0805c8243156c03a80ad017a0964527406580ca0022086c10d041a017e323805f0465044e6a68154822311f423f861b036607ca064c27b01920a02082cb1502a22b02072d235000101a605580688137490c901833d178a096c56f809b27320ec4072825281370e6c04d40ef81de4c0c046821c80bb0c6402e40f9a58653fa077c25d0ba5038626d800081bb482400040d98c461ebc913940281ab274c4f340c7810a15d2015c02b280d02960fb90d70505026e1d1829a810f001454e91af010e2eba03cc2130136398403c8dd50a7a12fc05284172a2e552473240798426026c7308079018e38f40528318818f1074641848d19f631ec07580ed1aae34546d2409b82aa084c1de94a280f3026c10985d902aa0e4c2b787b70fca01e41e8864f07fa002c052c4bd08d1026e0aa807907a2016c10983fd072603542b280c71cc204547118e39229609e481b8e631786390c97985c10b0205541e8948108d22edc62285191cb235540d591eb193e1bcc82b8fd11cbe3eb46e992d72a6101e60aa821307fa0e4c2ec856f0f721d8c06a84530aca391c72a83db229604547158541014a01e404d90e6814b17640aa83930ade1ee43b1845307b612ac2b28e471902)))) (q (q (ReplayFast.packedGroup 6 0x4969968362814700ec187806d230200c4848848d091205840518097005e03fc0948f910129028e897926b0e3618848b080b5017e03dc2ae80a3024903fe17485a8806300c40ae806d0076460404b802f0062049c2dd812709160c3c0288571073e1884a798f6a806300ec036909101fe45b41e0924500620e241be8387061e0f0c0b180f7017e020c09240ff807642440af848d1e7d025e0c6803b00da025c187811d2302061c0bb92470096122c7ce80ff2b75025e01d811d0116025c0bb80bb230216ec028857102a2062ca4f40ff80a203ec30e80ff05960ba436193ed23924552025c0bb091e1134025415d811602ea017c03b023e01c47b180d901923d3c79f916302ba01a2002c02f0009017602e80048137026c002409d813a00120a2c1450009067e83e800481b7036c002419d976e00120cdcd7f0009066650a8004832f3cf40024193973a00120c3cd61000906067ee800482ef51cc002416f94ca00120b6d2730009058e867800482973b140024143903e00120a0c66d000904fe7d78004824f1994002411f8cbe001208ec6890009046e32c8004822f195c00241098caa0012083c641000903ee31f800481db16dc00240eb8cce0012067c66b00090266334800480f7197400240718cc20012036c0051a72041c03680d91a4d01b603690111a7201b42cf8d03229e4014687824900c501b60028d39020e0324690405f802e049c08140579216003c4bc403b80763c0c02b805f00763c0c06490111dd9017e002803b1e0618fc7d78a150cd2018c33d80c901b23bb477a837d0b3e001c67c8053005e0ea202bc0d91de900ee002806d00be3bd425e80571a2e12ac038865d007601ec0e381e102c603ac04489b512fa030c6db80ed022e1b2436886dd019e35b40d29033027e30b404c40cf819e0782075c1e102c6345c01d80c31b6e03b408b86c90da239746b680cf86824a82061c1810cf901ee002806d00be3bd425e8df100f6058c7608089265101ee0028df100ae01b402f8ef5097a01ec1f48005097a01b402f8ef51be201ec02b80c300e219740c3867c818737c40678d170076328c0b7807b032234546b680eb022e1b342a4407b9d82022448b407180da017c07d8ef480db3c1c002806d090e18fc25e80570956011c2db8063006e03e471b8cf90496084c0038eb312f626cc8498ff9200a0a741d680c319e22452036c005097a015c07280e70281015e783800500c6015c32b848900be16dc2cf949d2a49017e002912f097a45b4aa48f0480af12340d740018002001400b805f00f62c64247810300e601a43ff811f004203fc4dc81e128d6060c036805700e101ee00284bd03c251ac03d80e506020354897916101ed035600284ab009a198c02e80ef1bd901ee00284bd28d607844dc84ab002e018c034806d0c7e00dc038866300ba373c07480d5130205dc4df407180c604246ea824b01aa0eb44c0406d80da3b24705406d80da001202fc00500be12ac25e81e128d601c403493b3021a16dc0364071800a207c799804d00db3b2402e405f802e01cc081848f00be00840c1869280d3458c0a5405f800a0c3c8c08b11091a0e8406b93b5028a11a401c4001800a0004081806300be3e44330807b000a040c7c886610ca60d0400b80e5188e00dca5082072a42452c6f38143277d017e002834100021cf40814001800a017c0388005023a005c02f848d031e0d0408d807300c63e44329866126f6005c01b8193000254840b692af00d2050a02fc005002e01cc08d806100be063c1a0811d00da2b7c75e846901ee00e4020863f18fd01b600280630066064c31f8641230201b478090051f4a0f1478889c28327005c01b819280bf504402f4061800a005c247818f0682046c0398f910ca2018402f857703274aa40004061802e063c1a0811d006e00049548ebd028616ea000d10d050204c40308000831f4904002418d897a00120c1c9a701a626e20bfd41b036e46da0bcc34914f905de2ea884482e731c46724003800603bc63441719c6a03bc719402d9566018c073802c82cb049407b415b82b6058679f815f81de3d3a0aec0e71ecd04966df80cd0249056e06680e91e6d0556002863f0b6e4d7c40f40e781ce2bf44dc40e789fa039a0a9c2b91301053677080d901923b748088eda824338c41258eac81e73bec780927101f503c60be81e081cf13d44d040b79e9a03647b04097800a199431f80388043001425e868902a20cf401094730a8e13c407380b701e2048405e80f3092e0884247810f009e012423a91a904fa093c0238169012e23fc48d8349121503ce0028689097a0544010854728e6039c05b80f1024207040798417029a185c30d80930cd221f4439414d800a0e846238b110396001462383a3023e03fc08783a1097a0084a399017082e1a242a380e701e2048405e833d029a3f7402b91a9262209f41278055012d053600286150c7e21ca078c005002e01f4a108bb7091d02de0028151097a1a24010854728e6054c0a690172902467400b81032202423c58c8b11023e155406d8a6b016e0514873865901e1054e00284bd091e005c00284bd004205320a8ce8d00090536002868928e65204090407783fa1492039c07300ed052e89780f68293008433e41478c6a3fbc27884fd01b900ae420802b09e213f409b80dc8287) (q (ReplayFast.packedGroup 6 0x1760028003020e0be438d80a1035e121c8304055809e014c2c985a30141014e00181071a09013e04b80028053009c00a8029004901161ce804e805300140298003020e0c1ca82912f008a35f405c402780520d040128003002a009c2228107000a11c4234909902d6156c06f867d00ce4fec0ca848d010601d421240298682000c00a810700520c14166816f1aee027c18180551e4e00ec0128d052126055401b8b0f15de00d44ea8118805300a40124055804a000c00a805503720c0c014c599005101560128003002a041c02a858f0b32508a02ac01500aa02640014055804a00a62d380a0804f000c08382ea802b0054012800324e2009ca8580c521320d8c0438468802b000c0128029013a028433d82ab00aa01740329015204244cc0949263002901960df8b3680bb0bd42d440558052028401280330b4e2be2019cb0d000500a60298004804f031484c8124804b00942b28027005216ec05083c3078203048028033047a05ea014d011004e00942b285bb0141009e00280250aca000c0838d9b02d611a40628e6f004e123420e84870b7649c401b8205013a346c94e8ceb1e224fec4e840278006031484c81070052064c0f88363059608d41844025804a000c08394f30aaa549c11a8b0d269e002404281af213203140148363032500964dd89a3137e26cc04484f700c6009477c912f2022366c77f8ef1026a00ea012c003020e2acc098916d002e081401b935d000d008e7a48f57098e371200ad12f229e0592001c0630046009400f80150006067c10689b912f20d5c4ab4003804e008c001800500aa3fe405b815727310156013803b0046000c4cb804f8682023c05240278046005407d800308d249c484c80c51eda009c921831f0136505401b402781da067c64e8f00804b000c0118063000a094401d9271018a014c7808eb90496327471e40158006008c0278469007600540038d53193246f40138024809f013c031405380f63e42027c0030046013c7b98c9925ed013e0028f91011e0e7403d952101e617a4a7e4025807609445839096802b00540298251014e2f5a001c003000a008c0f08025015a02bc12083c300aa123406881af01aa49c4a8c8aef1e02013c2b98117293d01560018025015a090405783c30046018c02e80b8804b000c0118063004a3dcc6a98c9918da08fc090820325220152012c0250172196c1e0806300bb03cc75485ba804b00140f08301091a033c1e081af01aa49c42388445004a5462001c02301f603240aa8003000a055407d80b900ba00dc30d8487025a052c60181ae80bb018c0028aef2a420afc03d829f24063b7a001c00503c202bc068804700c602e432d8fc501e601ec0018391090e00dc57792710076012c90180651d85000e05780050172196c7e280470156078407281af01aa125433880df1d864b9c001805d1225034600281e1060212343ff8fc5035e03549388aef2a31033e0028b11091a08ec05680c1012a11c40d740c9a8e203242cc85930b99032601180b9019251c407d80eb0cf6033c9388132819f008c05c80c9019e04b40d740cf81f603ac33d9471000a121c997820a8193154c07694c0817311a405bc9970075008e0c68005800a008a04cc303012f05bc0974005832e03240024025804a4ca2011c0cf01a2040401d80970b76047404c86170046508408a4023819e040401d8d9b0172025c08e80d10b763e4480b8577016e2bbc141833d06be008a068c141012d033e07d8099023a042c064d00524e200ec04680c8816f02dc06794712136034407d81990132059c62140d1819e08fc8de91b2819f02dc84d80d0816f04f408381970132033c05b867b258a04fc957859f000a424c80290e5024504fe962828104fe424c802829d21ca4cf4091413da8e207d407d8199013219ec3738132817302e409e410b81f6026408e800481a3065c0024025800e00942c39358800b001404bc097020200ea04bc0b71b3611a405c83a10b76036477d4005816e00140228096800b03ec04c867b027e066405b80b9000a023401d8d3708d1014e08c8469007500162f48053000a0ea205bc0b701f604fc04c867b01a2042c786803b08d20114002813c82174014938803b019303a479480c881a302dc09f85971dee034411180e90075034605b813f0b2e3bdc2cc800703323ad4144813d01d2034401d8445213211a470f819d23720ff420e8df31dfa3c2465281a30866367205bc10b200a49c405b803a8217018c9f48ea3254a040405680c108e200ea080c0c901d240440468ef6819302340668eee817303640648ee8816f023406680e91dde144477b40b582163fa2051c34900ae25d204bc08d007501b604b808d00d9025e78e80d91e4901b60748f1e80cb39ac0b4405d801a242a025c08d01d20172024c0b7006302340748f50805f13cc27e89b88047389c0a64011807646040368097005e00c4051801100a2049c011858f1f22527a011c03b00da00c41879181012e00bc05181270022122ca468f9d00a2036c01193dd009216448a780b5178d0126018855b0295008e05c82650c3a0ba40a540118076460409380db0176123c02585970b3e44bc0808017223a02fc99d80110442523c024806508425464761946b008e287401140118076460409380bb0b3e165c247911d018202fc1878011044e) (ReplayFast.packedGroup 6 0xc5598e11001a00ec0468e14801b001c0008027020e008c093816d01ce007c3138967058a2acc4dc800b229e003451b897506923cba005cf6701d23d5a001c0070002007c3138967058a2acc4dc810700463b04a8c802f0006002c093816d001a003c99480891ead003e083803f2b75003625584770c6a19c408383ab229e404402884a7089e16b487b878080170e447608ab3004600ec0168f3301b639ac7614003800e041c001803b044200b42478f33012a006c30f859f017e28dc98a40039ece03347a340018a32003c001803b00022acc019800b00723864128800c80731464073400d89ca1464760946b020a176c2ee91db2651002e28c803b09560f74897800b03120434760946b08ee1e0c07488d6801744bc002912f07ba12ac28c845301aa4a4c7604009891a06440048de68003008c7c880030076003407b912f0016003c0b4800100c6043428c8ec10072015a006c00b000e005c001803b001e14640838ff3026200c4086803328d6011ca8c866f008201f406580e11a2a02d4186804f0aa60032020c5190016000c01d800f002e00c408680332a323b04a358005091a313428981690072242c5f4817280730ae4894403380463e42018c44d225e0102005c5191996037428c801101fa002c84c8158802303dc91e80e480170374011808080071464011800308a649c40058011002e040c2478b190072005606e867d030a3a62008c519156613940b4804700c6039c76b824b00ed002e00180070046041c093851901a64d140c1816912ea0d24008800b0276243c6d18468802300544ba4003800e008c0838127001e146400180d3268a060c0b4897500220056081810f00c23b049d240118a32060c0b480d312ea0d240838ab301ce37e40248033146e1c6a001c0070046041c093800f0006030405780bf146e018c008801501b6014c15f859f0b22388c6828227006d0046003800f0006008c0838127002e040c247810f00d20044025851f0092112403e80430cf9000e02a8023020e049c28c801700e6040c2478b19021e01a4008804b0a3e00c40d38131008242ec1bf8f6b061a000c02740558046041c093801500a6167c17780b280a714645598058802b1464559808b00b1003e28c800f267644541e18053002a015402cc0e70091015628c8f6c80a7146400380631eda00ec0f0800f26760f0c6ef8107000a123424388a1009e3fe471280c7006d01160f0802301860372021c0fd030a1cda012c00f011600940024039888646e49d78040806b2acc0178f2b01b23c82013c023031a152a011c007008a04740138023001e3db401c40238046009c0218035091d010e011811d00a64adc01393dd0746122c42c8043008a009c029924f0046122c01b867b023a00e49388d368047047402992b7004e4f74022924f0206125c2488ab30126186c2408055202200e484c819d083a1e8ca47802280ab01140219218806b047402992b7004e4f74022924f0cf6010c30d84810916044c09692110b5607b405d94b720522efc01a405380a6175408e804700c601545ba806b130101560298063008e0474337805512f205d44b9405580a6018c02385d5023a265c035405380a601544d14053808a0474013941d08d2014c8fd803903da02ec8bd93b480ab04744df804720f226644d9862709d60162029c045023a009ca0e84690072453443d814313f24ed2001d48d0005014607f8002807f00fc001404fa94e000a022c11f0005010e084800280774244001403385ce000a013c071000500960288027004a0e84019818b001e00ec02280390086062401140458006047c33e403b8006003c06e8fad0cfa047c01c40338006003ca0d91110072046c06b402782fa3a62012c00f004e0092016c187005e0122014c1e102fe061a013c0270916003c07184171f5a4da4014807c804f122c007913f211e05f403e8027008600a62dd8023829e03640114027801e00962dd8038801f000c007811f0291003e001800f028a07840388f90801f000c18780fb024e047499d81e11ff23db402280fb024e19ec9628b5502221244007848e802b040c07880dc801f000c083946f229e00fa006cec3001a436c276890a8013000c8488107232a308ca7980c6800f0c3c0014005800602ec848815a8007000c0cd8005004a03b40144005800a005400180071a2a087c17d934d02d200240e48915136626fc00789a28013001468a8063008e00540f0907b0e461c743848f7d049a054c0518deb028e3b02003c0330006001c0318005020e345401b802d15de037480290930a29001600a81e1004a000c08382df001200141819021202a3a3c1b190a123220ab42da82ab004d001605c8025000608e401d801501da2ca42cf8593000a01ec00481e101f2480c5e382a90746437c0b880d503923b0a01dc01503c2000c0128107000a00a46fb80a91d86121c0e480371c7900a6a6180b8801300540128029001202fc00a9099012a0282004d09303c2000c083800501da16642c9859f213206bc01d8391090e012c00480371d86011ca8c8169012217b43064029804a424c05e801503c2000c16f83032042505c0dd80279696039c06e4015802a000c01280270052015484c804f00a6164c04e867b166d015600181070076015405f812b0372070406e805d013e16d4897806f00b5))) (q (ReplayFast.packedGroup 4 0x49c002810f091a122407a871d0efe0034005800f9f220782006c003006601fa005c04d0046041c09384ab03023e44760800f005e18d409c932880130014000803b0012124401980190042259c00689b88013000c00480e30022004c00581dc802700240c780119eda000a006c9a112f205e448940098066000c00280091566110c8db800b81620082004c033000e041c001861f2ace00ec00280010046151c4b389b9213203141b189a1014600d2002c0070006005c002803b002a040c004807d00c2212a004c01700762c642478073020e0dfc20b8f6b2702017a002c007000600040838181137200144bc80dd026e041c0c08967069200740878010800b001c08381811996000e00080070006003401389671372006c0128005001613c47f989a112f218d40118107024e007c4b38017069221047f782af1002202438f872f170a004ca03820d026e391403e80091399002e0868027003e037400581370346018c4d089790a0200ac6c382b10079009600b912f006203da00dc001001a009c4dc89670006005c01d848f00d200547f9806d069225e200ac01700762c64081802300290036001800d00760094081400d800e041c0118181024e2d840224003800600cc0144003804e039c013803300062acc708800d019a3812006c0270066) (q (ReplayFast.packedGroup 2 0x8c9014001800a001c083800903022acc000801f0006008c005800d001e0044668807f002605b401b80151baa38640178a68802b3b0c03c951880272acc0268ec1005e3d5c0778f468023001c001810700120604234400fa4be11a2006c007020e00240c08023001d002e0008007020e00240c089b90046) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35863 : (runProg 6 (evenMask 217) (s35863,get4 s35863 0) p35863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h96 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4974,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5862 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z7463,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4186 u84 84) u127 127),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5318 u90 90) u107 107),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6952,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3232 u64 64),(R (R Z7595 u28 28) u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4671 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R (R Z5431 u96 96) u100 100),Z1387,Z1387⟩,⟨Z2418,Z7100,Z2418,Z2418⟩,⟨Z3501,(R (R Z7757 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z681,(R (R (R (R Z4837 u12 12) u76 76) u96 96) u127 127),Z681,Z681⟩,⟨(R u65 Z1694 65),(R Z5602 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7272,Z2613,Z2613⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,Z5007,Z919,Z919⟩,⟨(R Z1972 u110 110),Z6615,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7496,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4322 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R Z6994 u28 28),Z2206,Z2206⟩,⟨Z3339,(R Z7630 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z512,(R (R (R Z4754 u12 12) u76 76) u84 84),Z512,Z512⟩,⟨(R Z1470 u30 30),Z5456,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2469,Z7147,Z2469,Z2469⟩,⟨Z3566,Z7779,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1755 106),(R (R Z5652 u96 96) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2651,(R Z7305 u52 52),Z2651,Z2651⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4030 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5081 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z6894,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z7532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4435 u96 96) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5364 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2295,(R Z7025 u52 52),Z2295,Z2295⟩,⟨Z3385,(R Z7703 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z621,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z621,Z621⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5509 u96 96) u100 100),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2500,Z7176,Z2500,Z2500⟩,⟨Z3615,Z7812,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4896 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5692 u100 100) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7377,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4092,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u117 Z1062 117),(R Z5141 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2048,Z6920,Z2048,Z2048⟩,⟨Z3116,(R Z7562 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z368 71),Z4531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5397 u90 90),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z7061,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3445,(R Z7737 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z651,(R (R Z4815 u12 12) u76 76),Z651,Z651⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5558 u107 107) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7241,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3656,Z7843,Z3656,Z3656⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4945 u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1876,(R Z5790 u107 107),Z1876,Z1876⟩,⟨(R u56 Z2833 56),(R Z7421 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4983 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6149,Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z7470,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4263 u90 90) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1135 7),(R Z5322 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2166 106),Z6968,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3302 126),Z7607,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4737 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z5437 u96 96),Z1391,Z1391⟩,⟨Z2429,(R Z7105 u52 52),Z2429,Z2429⟩,⟨Z3512,(R Z7763 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z689,(R (R (R Z4842 u12 12) u76 76) u100 100),Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z5619 u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z7276 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3996 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z5029,Z932,Z932⟩,⟨Z1977,Z6653,Z1977,Z1977⟩,⟨Z3018,Z7514,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4343,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z6999 u28 28) u52 52),Z2212,Z2212⟩,⟨Z3353,Z7667,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1481,(R Z5463 u127 127),Z1481,Z1481⟩,⟨(R Z2478 u64 64),Z7154,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3575,(R Z7789 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R Z5661 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2659,Z7325,Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4044 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z976 4),(R (R Z5089 u84 84) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2018 71),Z6898,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7542,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4443 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),(R Z5368 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2316,Z7035,Z2316,Z2316⟩,⟨Z3412,Z7709,Z3412,Z3412⟩⟩,⟨⟨Z628,(R (R (R Z4794 u12 12) u76 76) u90 90),Z628,Z628⟩,⟨Z1557,(R Z5515 u96 96),Z1557,Z1557⟩,⟨(R Z2504 u110 110),(R Z7192 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3619,(R Z7821 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z761,(R (R Z4908 u84 84) u96 96),Z761,Z761⟩,⟨Z1820,(R (R Z5707 u100 100) u127 127),Z1820,Z1820⟩,⟨(R u117 Z2764 117),Z7389,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1104 86),(R (R Z5158 u84 84) u107 107),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6925,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3120 u122 122),(R Z7578 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z387,Z387⟩,⟨Z1369,(R Z5403 u90 90),Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z7074,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,(R Z7741 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z656,(R (R Z4820 u12 12) u76 76),Z656,Z656⟩,⟨Z1614,(R Z5571 u127 127),Z1614,Z1614⟩,⟨(R Z2582 u52 52),(R Z7249 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,(R Z7849 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z811,Z4952,Z811,Z811⟩,⟨(R Z1897 u53 53),(R Z5796 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),Z7440,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R Z4990 u96 96) u127 127),Z873,Z873⟩,⟨Z1948,Z6213,Z1948,Z1948⟩,⟨(R u57 Z2947 57),Z7480,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R Z4282 u90 90),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5329 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6976,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3319,Z7613,Z3319,Z3319⟩⟩,⟨⟨Z446,(R (R Z4743 u12 12) u76 76),Z446,Z446⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5445 u100 100) u107 107),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7124,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3522,(R (R Z7768 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,(R Z5626 u96 96),Z1712,Z1712⟩,⟨Z2642,(R Z7285 u52 52),Z2642,Z2642⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u3 3),(R Z5035 u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z7522 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4379,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5352 u90 90) u100 100),Z1187,Z1187⟩,⟨Z2250,Z7013,Z2250,Z2250⟩,⟨Z3372,(R Z7690 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1490,Z5481,Z1490,Z1490⟩,⟨Z2486,Z7160,Z2486,Z2486⟩,⟨Z3593,Z7798,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R (R Z5674 u100 100) u107 107),Z1771,Z1771⟩,⟨Z2663,Z7340,Z2663,Z2663⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4059 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5104 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2023 71),(R Z6907 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3102,Z7548,Z3102,Z3102⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4479 u100 100) u107 107),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,(R Z7043 u28 28),Z2321,Z2321⟩,⟨Z3422,Z7715,Z3422,Z3422⟩⟩,⟨⟨Z635,(R (R (R Z4800 u12 12) u76 76) u96 96),Z635,Z635⟩,⟨Z1564,(R Z5526 u100 100),Z1564,Z1564⟩,⟨(R u57 Z2522 57),Z7208,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,Z7827,Z3635,Z3635⟩⟩,⟨⟨(R Z779 u12 12),(R Z4916 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u4 Z1827 4),Z5727,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7404,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1110 86),(R Z5166 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6930 u52 52),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7586 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4620 u107 107) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1376,(R Z5419 u100 100),Z1376,Z1376⟩,⟨Z2401,(R Z7080 u52 52),Z2401,Z2401⟩,⟨Z3458,(R Z7745 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z665,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z665,Z665⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5586 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2589,(R Z7254 u28 28),Z2589,Z2589⟩,Z3674⟩,⟨⟨(R u1 Z823 1),Z4958,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1903 117),(R (R Z5816 u107 107) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2888 56),(R Z7448 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z897 86),(R Z4996 u100 100),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1954,(R Z6409 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7486 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5335 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6982 u28 28),Z2194,Z2194⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4749 u12 12) u76 76),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5449 u100 100),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2454,(R Z7133 u28 28),Z2454,Z2454⟩,⟨Z3548,Z7773,Z3548,Z3548⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4853 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1735,(R (R Z5637 u96 96) u127 127),Z1735,Z1735⟩,⟨Z2646,(R Z7297 u28 28),Z2646,Z2646⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4020 u12 12) u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R (R Z5074 u84 84) u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z7527 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4419 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),(R (R Z5357 u90 90) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7019,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3378,(R (R Z7695 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z602,(R (R (R Z4785 u12 12) u76 76) u90 90),Z602,Z602⟩,⟨(R Z1498 u125 125),(R Z5493 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2490,(R Z7165 u52 52),Z2490,Z2490⟩,⟨Z3609,(R Z7806 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u3 3),(R Z5680 u100 100),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7365,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4075 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5119 u84 84) u96 96),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2041,Z6912,Z2041,Z2041⟩,⟨Z3106,Z7553,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u100 100) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,Z7049,Z2339,Z2339⟩,⟨Z3428,(R Z7728 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R Z4811 u12 12) u76 76),Z646,Z646⟩,⟨Z1590,Z5536,Z1590,Z1590⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7835 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z788,(R (R Z4939 u90 90) u96 96),Z788,Z788⟩,⟨(R u4 Z1836 4),Z5738,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 Z2789 62),Z7415,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩⟩,⟨⟨⟨Z247,(R Z4159 u84 84),Z247,Z247⟩,⟨(R u86 Z1119 86),(R Z5313 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2097 57),Z6938,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7591 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4644,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1381,Z5424,Z1381,Z1381⟩,⟨Z2408,Z7090,Z2408,Z2408⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4831 u12 12) u76 76) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5592 u96 96) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7267,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),(R Z4966 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5822 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7456,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4978 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5868 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4187 u84 84) u127 127),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z5319 u90 90),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u121 Z2126 121),(R Z6957 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7596 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4691 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R (R Z5434 u96 96) u107 107),Z1388,Z1388⟩,⟨Z2423,Z7102,Z2423,Z2423⟩,⟨Z3503,(R Z7759 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z683,(R (R (R Z4838 u12 12) u76 76) u100 100),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z5606 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,Z7273,Z2625,Z2625⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5010,Z922,Z922⟩,⟨(R (R Z1974 u110 110) u118 118),Z6617,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7497,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4324 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z6996 u28 28),Z2207,Z2207⟩,⟨Z3341,Z7636,Z3341,Z3341⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1471 u30 30),Z5457,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2472,Z7149,Z2472,Z2472⟩,⟨Z3568,(R Z7780 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1756 106),(R (R Z5654 u100 100) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2655,Z7313,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4031 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5086 u84 84) u90 90),Z969,Z969⟩,⟨(R u71 Z2012 71),Z6895,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7535,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4439 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z5365 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,Z7026,Z2299,Z2299⟩,⟨Z3386,Z7705,Z3386,Z3386⟩⟩,⟨⟨Z623,(R (R (R Z4791 u12 12) u76 76) u90 90),Z623,Z623⟩,⟨Z1553,(R (R Z5512 u96 96) u107 107),Z1553,Z1553⟩,⟨(R Z2501 u110 110),(R Z7178 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3616,(R Z7813 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5693 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2757 117),Z7378,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z4094,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R u117 Z1064 117),(R Z5142 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2052,(R Z6922 u28 28),Z2052,Z2052⟩,⟨Z3117,Z7563,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z369 71),Z4536,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z5398 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z7065,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z7738 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R (R Z4817 u12 12) u76 76) u107 107),Z652,Z652⟩,⟨(R (R Z1603 u96 96) u127 127),Z5560,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7243,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3658,(R Z7844 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R Z808 u96 96),(R Z4946 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1893,(R Z5791 u107 107),Z1893,Z1893⟩,⟨(R u56 Z2834 56),(R Z7434 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3895 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z4984 u96 96),Z859,Z859⟩,⟨Z1939,Z6151,Z1939,Z1939⟩,⟨(R u57 Z2944 57),(R Z7472 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,(R (R Z4266 u90 90) u100 100),Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2171 106),(R Z6972 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7608,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5441 u96 96),Z1392,Z1392⟩,⟨Z2431,Z7121,Z2431,Z2431⟩,⟨Z3517,(R (R Z7764 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z690,(R (R (R Z4843 u12 12) u76 76) u100 100),Z690,Z690⟩,⟨(R u65 Z1703 65),(R (R Z5623 u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z7278,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3998 u12 12) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u3 3),Z5030,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1981 7),Z6677,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7515,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4371 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z7002,Z2242,Z2242⟩,⟨Z3355,Z7668,Z3355,Z3355⟩⟩,⟨⟨Z531,(R (R (R Z4760 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨Z1484,(R Z5475 u107 107),Z1484,Z1484⟩,⟨(R Z2479 u64 64),Z7155,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,Z7791,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4877 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R (R Z5662 u100 100) u127 127),Z1765,Z1765⟩,⟨Z2660,Z7334,Z2660,Z2660⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z982 4),(R Z5094 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2019 71),(R Z6899 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7544 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4447 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,Z7038,Z2318,Z2318⟩,⟨Z3413,Z7712,Z3413,Z3413⟩⟩,⟨⟨Z629,(R (R (R Z4797 u12 12) u76 76) u90 90),Z629,Z629⟩,⟨Z1559,(R Z5519 u96 96),Z1559,Z1559⟩,⟨(R Z2506 u110 110),Z7195,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3620,Z7823,Z3620,Z3620⟩⟩,⟨⟨Z762,(R Z4913 u84 84),Z762,Z762⟩,⟨(R u4 Z1822 4),(R (R Z5724 u107 107) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7390 u52 52),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1105 86),(R (R Z5163 u84 84) u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2078 u100 100),Z6926,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3121 u122 122),Z7581,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4599 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨(R u62 Z2362 62),Z7075,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,(R Z7742 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z657,(R (R Z4821 u12 12) u76 76),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),(R Z7250 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3670,(R Z7851 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R Z4953 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z5802 u107 107),Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7444 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z4991 u100 100),Z879,Z879⟩,⟨Z1949,Z6273,Z1949,Z1949⟩,⟨(R u57 Z2948 57),(R Z7481 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4283 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5332 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6978,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3321,Z7614,Z3321,Z3321⟩⟩,⟨⟨Z457,(R (R Z4744 u12 12) u76 76),Z457,Z457⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5446 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2451 u127 127),(R Z7128 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1724,(R Z5627 u96 96),Z1724,Z1724⟩,⟨Z2643,Z7287,Z2643,Z2643⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u3 3),Z5036,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7523 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4387 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2259,Z7016,Z2259,Z2259⟩,⟨Z3373,(R Z7692 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1495 u125 125),Z5482,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2487,(R Z7161 u52 52),Z2487,Z2487⟩,⟨Z3595,Z7799,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4883 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z5675 u100 100) u107 107),Z1773,Z1773⟩,⟨Z2664,Z7346,Z2664,Z2664⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5107 u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2030,Z6908,Z2030,Z2030⟩,⟨Z3103,Z7549,Z3103,Z3103⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4480 u100 100) u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z7045,Z2332,Z2332⟩,⟨Z3424,(R Z7716 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z638,(R (R (R Z4801 u12 12) u76 76) u100 100),Z638,Z638⟩,⟨Z1566,(R Z5530 u100 100),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z7210,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7828 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4920 u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1829,Z5730,Z1829,Z1829⟩,⟨(R (R u117 Z2771 117) u125 125),Z7407,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4144 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1113 86),(R Z5167 u84 84),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6931,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5420,Z1377,Z1377⟩,⟨Z2402,Z7082,Z2402,Z2402⟩,⟨Z3469,(R (R Z7746 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z667,(R (R (R Z4827 u12 12) u76 76) u96 96),Z667,Z667⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5587 u96 96) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R (R Z7255 u28 28) u52 52),Z2590,Z2590⟩,Z3675⟩,⟨⟨(R u1 Z825 1),Z4959,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1905 117),Z5817,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7449 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z909 86),Z5004,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1957,(R Z6411 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4311 u90 90) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5338 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6984,Z2196,Z2196⟩,⟨Z3333,(R Z7625 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1447,(R Z5452 u100 100),Z1447,Z1447⟩,⟨Z2459,(R (R Z7135 u28 28) u52 52),Z2459,Z2459⟩,⟨Z3550,Z7776,Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R Z4857 u12 12) u76 76),Z705,Z705⟩,⟨(R u106 Z1743 106),(R Z5638 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2647,Z7299,Z2647,Z2647⟩,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4022 u12 12) u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u84 84),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7528 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4422 u96 96) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1202 56),(R (R Z5358 u90 90) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2267 u12 12),(R Z7020 u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3380,(R Z7696 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z609,(R (R (R (R Z4786 u12 12) u76 76) u90 90) u96 96),Z609,Z609⟩,⟨(R Z1499 u125 125),Z5494,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2497,Z7167,Z2497,Z2497⟩,⟨Z3611,Z7808,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4889 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u3 3),(R Z5681 u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7369,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4079,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u86 Z1054 86),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u56 Z2042 56),Z6913,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3107,Z7557,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z362 71),(R Z4519 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),(R Z5392 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7050,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3430,(R Z7733 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R (R Z4812 u12 12) u76 76) u127 127),Z647,Z647⟩,⟨Z1591,Z5540,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7220,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,Z7837,Z3647,Z3647⟩⟩,⟨⟨Z799,(R (R Z4940 u90 90) u100 100),Z799,Z799⟩,⟨(R Z1839 u52 52),Z5741,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2825,Z7416,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4162 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z5314 u90 90) u96 96),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u57 Z2099 57),Z6939,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),(R Z7592 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4647 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨Z2411,(R Z7093 u52 52),Z2411,Z2411⟩,⟨Z3489,(R (R Z7752 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4832 u12 12) u76 76) u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5593 u96 96) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7268,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R u57 Z2933 57),Z7457,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4979 u96 96) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1935,Z6089,Z1935,Z1935⟩,⟨(R u57 Z2940 57),Z7465,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R Z4255 u90 90),Z288,Z288⟩,⟨Z1129,(R Z5320 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),Z7598,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5435 u96 96),Z1389,Z1389⟩,⟨Z2425,Z7103,Z2425,Z2425⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z684,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z684,Z684⟩,⟨(R u65 Z1698 65),(R (R Z5607 u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z7274,Z2626,Z2626⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z5021 u107 107),Z926,Z926⟩,⟨(R (R Z1975 u110 110) u118 118),Z6619,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7499 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4339,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R Z6997 u28 28),Z2209,Z2209⟩,⟨Z3351,(R Z7643 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1472 u30 30),Z5458,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2475 u64 64),Z7152,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,Z7787,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5655 u100 100),Z1757,Z1757⟩,⟨Z2656,(R Z7318 u52 52),Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4042 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R (R Z5087 u84 84) u90 90) u127 127),Z971,Z971⟩,⟨(R u71 Z2013 71),Z6896,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7537 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z334,(R Z4440 u96 96),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2302,Z7031,Z2302,Z2302⟩,⟨Z3388,Z7707,Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R (R Z4792 u12 12) u76 76) u90 90),Z625,Z625⟩,⟨Z1554,(R Z5513 u96 96),Z1554,Z1554⟩,⟨(R Z2502 u110 110),Z7181,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3617,Z7814,Z3617,Z3617⟩⟩,⟨⟨Z754,(R (R (R Z4903 u12 12) u76 76) u127 127),Z754,Z754⟩,⟨(R Z1817 u107 107),(R Z5696 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2758 117),(R Z7381 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3824⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z4095,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R u117 Z1067 117),(R Z5146 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2058,Z6923,Z2058,Z2058⟩,⟨(R Z3118 u122 122),(R Z7564 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4551 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5401 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),(R Z7066 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,(R (R Z7739 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4818 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1604 u96 96) u127 127),Z5564,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2560,Z7244,Z2560,Z2560⟩,⟨Z3661,Z7845,Z3661,Z3661⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4947 u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1894 u53 53),(R Z5794 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2851 u53 53),Z7436,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z4985 u96 96),Z864,Z864⟩,⟨Z1940,Z6155,Z1940,Z1940⟩,⟨(R u57 Z2945 57),Z7474,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4272 u90 90),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1139 7),(R (R Z5327 u90 90) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2177 106),Z6973,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3317,Z7609,Z3317,Z3317⟩⟩,⟨⟨Z436,(R (R (R Z4739 u12 12) u76 76) u100 100),Z436,Z436⟩,⟨Z1393,(R (R Z5442 u96 96) u127 127),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u127 127),Z7122,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3519,(R Z7765 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z692,(R (R (R Z4844 u12 12) u76 76) u100 100),Z692,Z692⟩,⟨(R u65 Z1704 65),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z7283,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3999 u12 12) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u3 3),Z5031,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7518,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4374 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z7003,Z2247,Z2247⟩,⟨Z3357,(R Z7688 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,(R Z5479 u107 107),Z1485,Z1485⟩,⟨(R Z2480 u64 64),(R Z7156 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R Z7792 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4878 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R (R Z5672 u100 100) u107 107),Z1767,Z1767⟩,⟨Z2661,Z7336,Z2661,Z2661⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5101 u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6900,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7546,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4467 u96 96) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5372 u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z7040,Z2319,Z2319⟩,⟨Z3415,Z7713,Z3415,Z3415⟩⟩,⟨⟨Z631,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z631,Z631⟩,⟨Z1560,(R (R Z5520 u96 96) u127 127),Z1560,Z1560⟩,⟨Z2507,Z7197,Z2507,Z2507⟩,⟨Z3632,Z7824,Z3632,Z3632⟩⟩,⟨⟨Z773,(R Z4914 u84 84),Z773,Z773⟩,⟨Z1823,Z5725,Z1823,Z1823⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7393 u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4135 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1107 86),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6928,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3123 u122 122),Z7583,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5407 u90 90) u127 127),Z1373,Z1373⟩,⟨(R u62 Z2364 62),Z7077,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3455,(R Z7743 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z659,(R (R Z4824 u12 12) u76 76),Z659,Z659⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5575,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z7252 u28 28),Z2585,Z2585⟩,Z3671⟩,⟨⟨(R u1 Z817 1),(R Z4954 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),(R (R Z5806 u107 107) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2881 56),(R Z7445 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z3974 u12 12) u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z884,(R (R Z4993 u100 100) u107 107),Z884,Z884⟩,⟨Z1950,Z6325,Z1950,Z1950⟩,⟨(R u121 Z2955 121),Z7483,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4284 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5333 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6979,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,Z7615,Z3323,Z3323⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4745 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5447 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7130 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3545,Z7771,Z3545,Z3545⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4851 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1731,(R Z5630 u96 96),Z1731,Z1731⟩,⟨Z2644,(R Z7288 u52 52),Z2644,Z2644⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z5046 u127 127),Z954,Z954⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z7524 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4391,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R (R Z5355 u90 90) u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7017,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3375,(R Z7693 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1496 u125 125),Z5486,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2488,Z7163,Z2488,Z2488⟩,⟨Z3596,Z7800,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4884 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u3 3),(R (R Z5678 u100 100) u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2665,(R Z7354 u28 28),Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5108 u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2035,Z6910,Z2035,Z2035⟩,⟨Z3104,(R Z7550 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z342 7),(R Z4483 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,Z7046,Z2334,Z2334⟩,⟨Z3425,Z7723,Z3425,Z3425⟩⟩,⟨⟨Z641,(R (R (R Z4804 u12 12) u76 76) u107 107),Z641,Z641⟩,⟨Z1569,(R (R Z5531 u100 100) u127 127),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7211,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,Z7829,Z3642,Z3642⟩⟩,⟨⟨Z782,(R Z4937 u90 90),Z782,Z782⟩,⟨(R u4 Z1831 4),Z5732,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7409 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4146 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1114 86),(R Z5170 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z7589 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4624,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,(R Z5422 u107 107),Z1378,Z1378⟩,⟨Z2404,Z7084,Z2404,Z2404⟩,⟨Z3470,(R Z7749 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z670,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z670,Z670⟩,⟨Z1659,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1659,Z1659⟩,⟨Z2596,Z7258,Z2596,Z2596⟩,Z3677⟩,⟨⟨(R u1 Z827 1),Z4960,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1909 117),Z5818,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7450 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5005,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R (R Z6563 u28 28) u52 52),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7493,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4315,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6985,Z2198,Z2198⟩,⟨Z3335,Z7627,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1461,(R (R Z5453 u100 100) u127 127),Z1461,Z1461⟩,⟨Z2461,(R Z7143 u52 52),Z2461,Z2461⟩,⟨Z3563,Z7777,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5641 u96 96),Z1744,Z1744⟩,⟨Z2648,Z7300,Z2648,Z2648⟩,Z3752⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4023 u12 12) u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4423 u96 96) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u22 22),(R (R Z5361 u90 90) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2280 106),Z7021,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3382,Z7698,Z3382,Z3382⟩⟩,⟨⟨Z615,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),Z615,Z615⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5498 u127 127),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2498,(R Z7168 u52 52),Z2498,Z2498⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4892 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5685 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7370,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3787⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z4087 u107 107),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u56 Z2044 56),Z6914,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3114,(R Z7559 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z363 71),Z4523,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3441,(R Z7734 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z649,(R (R (R Z4813 u12 12) u76 76) u96 96),Z649,Z649⟩,⟨(R Z1600 u96 96),(R Z5551 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2547 121),Z7222,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7838 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4941 u90 90),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1871,(R Z5742 u127 127),Z1871,Z1871⟩,⟨(R u56 Z2830 56),Z7418,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3858⟩⟩,⟨⟨⟨Z269,(R Z4172 u84 84),Z269,Z269⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z5315 u90 90) u100 100),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6942,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7593 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4651,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5429,Z1385,Z1385⟩,⟨Z2413,Z7096,Z2413,Z2413⟩,⟨Z3498,(R Z7755 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z679,(R (R (R Z4833 u12 12) u76 76) u96 96),Z679,Z679⟩,⟨(R u65 Z1689 65),(R (R Z5596 u96 96) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7269,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z7458,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4980 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1936,Z6145,Z1936,Z1936⟩,⟨(R u57 Z2941 57),(R Z7466 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4259 u90 90),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1132 7),(R Z5321 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2164 106),Z6964,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3235 u64 64),Z7605,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5436 u96 96),Z1390,Z1390⟩,⟨Z2426,Z7104,Z2426,Z2426⟩,⟨Z3506,(R (R Z7761 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨Z686,(R (R (R Z4841 u12 12) u76 76) u100 100),Z686,Z686⟩,⟨(R u65 Z1700 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7275,Z2632,Z2632⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3994 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R Z5023 u107 107),Z928,Z928⟩,⟨(R (R Z1976 u110 110) u118 118),Z6633,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5345 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R Z6998 u28 28),Z2210,Z2210⟩,⟨Z3352,(R (R Z7650 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1476,Z5459,Z1476,Z1476⟩,⟨(R Z2477 u64 64),Z7153,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3572,Z7788,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1758 106),(R Z5658 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2658,(R Z7322 u28 28),Z2658,Z2658⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4043 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z973 4),(R Z5088 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2016 71),Z6897,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7539,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4442 u96 96),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1248 57),(R Z5367 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z7034 u52 52),Z2310,Z2310⟩,⟨Z3390,Z7708,Z3390,Z3390⟩⟩,⟨⟨Z626,(R (R (R Z4793 u12 12) u76 76) u90 90),Z626,Z626⟩,⟨Z1555,(R Z5514 u96 96),Z1555,Z1555⟩,⟨(R Z2503 u110 110),Z7183,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3618,(R Z7815 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z758,(R Z4907 u84 84),Z758,Z758⟩,⟨Z1819,(R (R Z5697 u100 100) u127 127),Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z7383,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3826⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,⟨(R u86 Z1103 86),(R (R Z5147 u84 84) u127 127),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2071,Z6924,Z2071,Z2071⟩,⟨(R Z3119 u122 122),(R Z7568 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4591 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1368,(R (R Z5402 u90 90) u127 127),Z1368,Z1368⟩,⟨(R u62 Z2356 62),(R Z7072 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3449,(R Z7740 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4819 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1605 u127 127),(R Z5565 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2581 u52 52),(R Z7248 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,(R Z7846 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4951 u90 90) u127 127),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1895 u53 53),(R (R Z5795 u107 107) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2863 117),Z7437,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z4986 u96 96),Z866,Z866⟩,⟨Z1945,Z6209,Z1945,Z1945⟩,⟨(R u57 Z2946 57),Z7479,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4279 u90 90) u107 107),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1141 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6975,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R (R Z4742 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5443 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2449 u107 107),Z7123,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,(R (R Z7766 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z695,(R (R (R Z4847 u12 12) u76 76) u100 100),Z695,Z695⟩,⟨Z1706,(R Z5625 u96 96),Z1706,Z1706⟩,⟨Z2640,Z7284,Z2640,Z2640⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u3 3),Z5034,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z7520 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4375 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1182,Z1182⟩,⟨Z2248,Z7006,Z2248,Z2248⟩,⟨Z3359,(R Z7689 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5480 u107 107) u127 127),Z1487,Z1487⟩,⟨Z2485,Z7158,Z2485,Z2485⟩,⟨Z3591,(R Z7794 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4881 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R (R Z5673 u100 100) u107 107),Z1770,Z1770⟩,⟨Z2662,Z7338,Z2662,Z2662⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5102 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6905,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7547,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z7042,Z2320,Z2320⟩,⟨Z3420,Z7714,Z3420,Z3420⟩⟩,⟨⟨Z632,(R (R Z4799 u12 12) u76 76),Z632,Z632⟩,⟨Z1562,(R (R Z5523 u100 100) u107 107),Z1562,Z1562⟩,⟨(R u57 Z2509 57),Z7198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7825 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z774,(R Z4915 u84 84),Z774,Z774⟩,⟨(R u4 Z1825 4),Z5726,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7401 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1108 86),(R Z5165 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2080 u120 120),Z6929,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7584,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4619 u107 107) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,(R (R Z5417 u90 90) u127 127),Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z7079,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z7744 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z663,(R (R (R Z4825 u12 12) u76 76) u127 127),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5576 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2586 u52 52),(R Z7253 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3672⟩,⟨⟨(R u1 Z819 1),Z4955,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1902,(R (R Z5810 u107 107) u127 127),Z1902,Z1902⟩,⟨(R u56 Z2882 56),(R Z7446 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3975 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R Z4994 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1951,Z6329,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7484 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4288 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5334 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6981,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3326,(R Z7616 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4746 u12 12) u76 76),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5448 u100 100),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7132 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3547,Z7772,Z3547,Z3547⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4852 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1734 u42 42),(R (R Z5631 u96 96) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,Z7295,Z2645,Z2645⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R (R (R Z4014 u12 12) u76 76) u107 107),Z35,Z35⟩,⟨Z956,(R (R Z5073 u84 84) u90 90),Z956,Z956⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z7526 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R (R Z5356 u90 90) u100 100),Z1199,Z1199⟩,⟨(R (R Z2265 u12 12) u42 42),Z7018,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3376,(R Z7694 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z599,(R (R (R Z4784 u12 12) u76 76) u90 90),Z599,Z599⟩,⟨(R Z1497 u125 125),(R Z5487 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2489,Z7164,Z2489,Z2489⟩,⟨Z3606,(R Z7801 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4887 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u3 3),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2694,(R Z7357 u28 28),Z2694,Z2694⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4071 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1051 86),(R (R Z5114 u84 84) u127 127),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u56 Z2036 56),Z6911,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3105,Z7551,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z343 7),(R Z4506 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,Z7048,Z2336,Z2336⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z4806 u12 12) u76 76),Z644,Z644⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u121 Z2541 121),(R Z7213 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7830 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z783 u12 12),(R Z4938 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u4 Z1833 4),Z5733,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7413 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1116 86),(R (R Z5177 u84 84) u127 127),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2095 57),(R Z6936 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),(R Z7590 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4627,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,Z5423,Z1379,Z1379⟩,⟨Z2407,Z7088,Z2407,Z2407⟩,⟨Z3471,(R Z7750 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4830 u12 12) u76 76) u96 96),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z5590 u96 96) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7265,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R u1 Z828 1),(R Z4965 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z7451 u28 28) u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5006,Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z6581,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7494,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4319 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z6992 u28 28),Z2204,Z2204⟩,⟨Z3337,(R Z7628 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5455 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2463,Z7145,Z2463,Z2463⟩,⟨Z3564,Z7778,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1746 106),(R (R Z5642 u96 96) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z7302,Z2649,Z2649⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4026 u12 12) u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u84 84),(R (R Z5080 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z6893,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7530 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4427 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7024,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3384,Z7701,Z3384,Z3384⟩⟩,⟨⟨Z620,(R (R (R Z4788 u12 12) u76 76) u90 90),Z620,Z620⟩,⟨(R u126 Z1536 126),(R Z5508 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2499,(R Z7170 u52 52),Z2499,Z2499⟩,⟨Z3614,(R Z7810 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),(R (R Z5686 u100 100) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7375 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3789⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z4091,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5140 u84 84),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u56 Z2047 56),Z6916,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3115,Z7561,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z364 71),Z4527,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5396 u90 90) u127 127),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),Z7060,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,(R Z7736 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z650,(R (R (R Z4814 u12 12) u76 76) u100 100),Z650,Z650⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5553 u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z7223,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7840 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z806 u76 76),(R Z4944 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1873,(R Z5752 u127 127),Z1873,Z1873⟩,⟨(R u56 Z2832 56),Z7419,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3859⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4182 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5316 u90 90),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6944 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3231,(R Z7594 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5430 u127 127),Z1386,Z1386⟩,⟨Z2415,(R Z7097 u28 28),Z2415,Z2415⟩,⟨Z3500,(R Z7756 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z680,(R (R (R Z4836 u12 12) u76 76) u96 96),Z680,Z680⟩,⟨(R u65 Z1692 65),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7270 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),Z4973,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5837 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2937 57),Z7461,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35863 ok35863)
