import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s42989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 7305766418486741418004) (lf 57349)) (node (lf 55528357437477) (lf 8265006121918684200988) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 1116998268758032448) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801067) (lf 1130525564072607792) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 79174032212100) (lf 1035913685531148316) (lf 7674728324857902694426) (lf 79174032212100)) (node (lf 130303739076749) (lf 136347495383080) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 138003608412254) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1130534363252768862) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 8781505956480817807402) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 954857685714108460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 1130488178797658132) (lf 2040033) (lf 2040033)) (node (lf 17248821441) (lf 8560036922513145774088) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 8781695123058330501190) (lf 981871590588432522)) (node (lf 15235326147) (lf 1035927976698921014) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 1103478676735262756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 828752500785184780) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335429) (lf 3375473) (lf 6051225692985136201750) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 954848890023739420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 109958277136456) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 134705074077790) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740152582149) (lf 6711214091) (lf 7453250307880231714852) (lf 24740152582149)) (node (lf 7449600047) (lf 954875276826345512) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 1103478674856214536) (lf 123709085556937) (lf 123709085556937)) (node (lf 991351) (lf 6124985639985762959368) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 119855827861562) (lf 8781541988576371720240) (lf 12013707411)) (node (lf 32439015923739) (lf 109955995090996) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1103496267847827476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 909828288926007304) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651824268) (lf 85765799608348) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111747289283) (lf 981884781036519478) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1103512761596231716) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 7674755338759085572108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 936849887629803542) (lf 2483101701)) (node (lf 57727112224777) (lf 94561892663336) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386436) (lf 1008922871475208276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040902862) (lf 1130531062570352702) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 954857688331354156) (lf 8560199067492894195748) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 1035951066443415592) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 1103509461182251016) (lf 1728707) (lf 1728707)) (node (lf 17249018089) (lf 7231799291609604079624) (lf 17249018089) (lf 17249018089))) (node (node (lf 85771907383428) (lf 1035933476740448320) (lf 1044942878038360132) (lf 85771907383428)) (node (lf 105565935550622) (lf 981894675969933364) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338139) (lf 1103486372377247766) (lf 6510338139) (lf 6510338139)) (node (lf 3260687) (lf 8560181037701221892104) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 774704904928591900) (lf 14966579351) (lf 14966579351)) (node (lf 13893181639) (lf 981894675969933370) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1130517866820010022) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 8559964871516177481748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 8560226081394077073430) (lf 13221798021)) (node (lf 26941055131661) (lf 6711312424) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 126450951569508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657384043480219696) (lf 1103512763877933126) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1302667) (lf 116557561364532) (lf 1044936279760633894) (lf 1302667)) (node (lf 65424633159703) (lf 819749696892747820) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728711) (lf 134702523580428) (lf 1728711) (lf 1728711)) (node (lf 2007261) (lf 828752500516749320) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 112159514984524) (lf 7453376422963449479230) (lf 1269787)) (node (lf 9445602264933595545776) (lf 119853479051316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 765696606900404250) (lf 17248821457) (lf 17248821457)) (node (lf 3277089) (lf 828743704692031500) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077006856) (lf 1117015860944044090) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032777) (lf 1103509463463952426) (lf 8121032777) (lf 8121032777)) (node (lf 3244369) (lf 7305658332095684329492) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548869) (lf 3375461) (lf 7453367392674450538516) (lf 548869)) (node (lf 88253503491431971867082756) (lf 9150449837458353291292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355938164705535475754) (lf 1130534360165761072) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 109960827576454) (lf 94567060045864) (lf 8191264180520473935898) (lf 109960827576454)) (node (lf 8707709976289488486540) (lf 1008911876090232872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 666607519493423112) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 5534653800828964536328) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 100064887078966) (lf 8191264189316566958122) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 9150566939844758159404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 1130494775867523092) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 7010528434717234380808) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 126453166162020) (lf 8560289163674697580624) (lf 15944730714125)) (node (lf 15235375299) (lf 864791190724673590) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1103486373316771876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 828755799320117260) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3482023) (lf 828752501456273430) (lf 1335431)) (node (lf 100066766635142) (lf 8486484144393913319452) (lf 100066766635142) (lf 100066766635142)) (node (lf 927853687049044106) (lf 1117002666804592712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909419) (lf 138004280049768) (lf 909419) (lf 909419))) (node (node (lf 80999653353768227677749252) (lf 126453166161960) (lf 7453277329477995986980) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 1117004865827602472) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 1103486371437723656) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 7231790284410349322248) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 9328951354) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 1414162721943142426) (lf 7114014772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 1130531059751780372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 1071957875511640072) (lf 3211529) (lf 3211529))) (node (node (lf 516127) (lf 954848888546983964) (lf 516127) (lf 516127)) (node (lf 954875284611965122) (lf 1008906379203444790) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608413863) (lf 1103478676869480486) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211583) (lf 8560226075896518934540) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 8560145016600784257046) (lf 4630618117)) (node (lf 58827831877675) (lf 981879282806915112) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1008926170010091610) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 1103496271069052996) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 94567060504620) (lf 828755801064947750) (lf 253969)) (node (lf 12282388643) (lf 136347495727144) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 8191029983444245594120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 954873081494143048) (lf 999907981276201030) (lf 954848892909928580)) (node (lf 12819284126) (lf 1117002666804314164) (lf 12819284126) (lf 12819284126)) (node (lf 12913153249393756454942) (lf 1130512368188047382) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 8560199052099731406856) (lf 3227927) (lf 3227927))) (node (node (lf 794655) (lf 864776894657495068) (lf 794655) (lf 794655)) (node (lf 8486430125394151096454) (lf 1035940071326974010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1103512761730449446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 7010456383720266088468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 828753601236353050) (lf 319495)) (node (lf 26941055082509) (lf 864791188308672552) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 137997837049864) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130525565817438282) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 126452897726516) (lf 7453376409769309945894) (lf 1695903)) (node (lf 101717107957911) (lf 981879282807029804) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 1130511268005314572) (lf 1826967) (lf 1826967)) (node (lf 1810621) (lf 7674584199774221926408) (lf 1810621) (lf 1810621))) (node (node (lf 50029859659795) (lf 1035944469373550603) (lf 7674737355146901635140) (lf 50029859659795)) (node (lf 1153027620096901296) (lf 123152416636980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7453151215494289850380) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 819740901202378780) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 900825485301841984) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 138001058758704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 828759098391920660) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 7674737328758622568468) (lf 548875)) (node (lf 94569074278532) (lf 8265060165114212745244) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 954873078876897352) (lf 58829979623499) (lf 58829979623499)) (node (lf 893035) (lf 134703463465030) (lf 893035) (lf 893035))) (node (node (lf 221195) (lf 9328558120) (lf 6494001601647080685604) (lf 221195)) (node (lf 3288719399) (lf 1116998268757737512) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1130485978969063432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 6493884492663606050824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 100064887128118) (lf 891813893100847152) (lf 1204243)) (node (lf 136352328261814) (lf 1116987273641754668) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 134702523645972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 7010555456314998652936) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 126453166194790) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 900819988146356278) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 1103490771363348516) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424565) (lf 882806691430170636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3424627) (lf 7453232285785140805654) (lf 1597579)) (node (lf 26940786663461) (lf 8486511165991677591580) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1103490773108179006) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 136348502523944) (lf 882806693040783396) (lf 95118293082253)) (node (lf 106114751766673) (lf 116555346772008) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1103490769484300296) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8191020976244990836744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 9060565050) (lf 909831590682116158) (lf 1220629)) (node (lf 1564735) (lf 954868679756480564) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1103472078725873686) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 85769020833820) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 918839882200645690) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 1130507971215212582) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 6272568606372032331796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 8560172038198548529174) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 94565113888808) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301381) (lf 119853881786458) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944145) (lf 1103512763743715396) (lf 7449944145) (lf 7449944145))) (node (node (lf 385055) (lf 1116987274916986924) (lf 7674638259462424887334) (lf 385055)) (node (lf 1387172460461703188) (lf 819749693805723692) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1531287650685190164) (lf 1130488178260787212) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056429) (lf 7231817306008113594376) (lf 2056429) (lf 2056429))) (node (node (lf 10671546515) (lf 109960223293512) (lf 999910180299456586) (lf 10671546515)) (node (lf 106115691421881) (lf 112157300195380) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 1130517865746268182) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 8560289124092278980616) (lf 3195163) (lf 3195163))) (node (node (lf 6510092317) (lf 981870486713958428) (lf 6510092317) (lf 6510092317)) (node (lf 40136939708425) (lf 116555346772026) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 138001058709546) (lf 7047274569) (lf 7047274569)) (node (lf 3195211) (lf 6493992585651732906004) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 900805696709787676) (lf 7453277323980437848090) (lf 1368199)) (node (lf 97318390292645) (lf 105557411708968) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 137999716098084) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 1130534361910591562) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139277) (lf 136348502523956) (lf 8560226090190170095654) (lf 139277)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 1103496267310956556) (lf 14967005383) (lf 14967005383)) (node (lf 7986733119) (lf 6272640657369000624136) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590831888008332066826) (lf 1035947767908483083) (lf 8191291225207982391364) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 126450951569460) (lf 5033746499) (lf 5033746499)) (node (lf 126459072495778) (lf 1130514567479771162) (lf 126459072495778) (lf 126459072495778)) (node (lf 3326247) (lf 8781316788803793485836) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 954848888547131420) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 9150539929242110165056) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 1130511270421233712) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 855785094202769428) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 8560199058696801173524) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150566955237920948296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893005) (lf 138002266783818) (lf 893005) (lf 893005))) (node (node (lf 1269899) (lf 109955994943499) (lf 8191102056431446442020) (lf 1269899)) (node (lf 4228243499) (lf 1008916274136809512) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 1103473177297993736) (lf 5436448841) (lf 5436448841)) (node (lf 958517) (lf 7453115184498247565320) (lf 958517) (lf 958517))) (node (node (lf 3422773267) (lf 109960223064122) (lf 7453340386469849055280) (lf 3422773267)) (node (lf 16644571321) (lf 954863182198259764) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 1130511268542185492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 8781442887394336833544) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 136347495776267) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 918834386655871030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1130517866685792292) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 1044936278015803404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 855785094336987158) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1035913683316555804) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 112157300392012) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130514569895690302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479093893) (lf 819749699509993516) (lf 999900283352629284) (lf 112710479093893)) (node (lf 12886352016) (lf 1035947767908483112) (lf 12886352016) (lf 12886352016)) (node (lf 14698586323) (lf 1103496267042521096) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 6051207670890045292552) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 136348770959418) (lf 891820490707484740) (lf 5704687637)) (node (lf 4228341815) (lf 105560230330420) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1103478675795738646) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 8560172030501967134728) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 7084324429206577840156) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 105559827677242) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1130512369261789222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 7305586274501646270484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 7674755344256643710998) (lf 11074117765)) (node (lf 94569476931722) (lf 109955995041832) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 123152416669792) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 1130517868967493702) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187979) (lf 9328607284) (lf 891813892429758502) (lf 1187979)) (node (lf 34638307680295) (lf 981879282806980652) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803989) (lf 1130494775330652172) (lf 14832803989) (lf 14832803989)) (node (lf 2105581) (lf 8559982879317617229832) (lf 2105581) (lf 2105581))) (node (node (lf 188437) (lf 1117002668079775816) (lf 1044957171689521246) (lf 188437)) (node (lf 141300197744817) (lf 116554944118836) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 1103512760656707606) (lf 6510338129) (lf 6510338129)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207314882576) (lf 85769020932124) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 57729796874309) (lf 119853881704506) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 1103492970789290026) (lf 7047258185) (lf 7047258185)) (node (lf 3457357) (lf 8560027921910960783380) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899020805) (lf 981870490002604060) (lf 936849887898239002) (lf 4899020805)) (node (lf 97318390243469) (lf 123151745237032) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 138001460928574) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1103512764549021776) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 100064886734902) (lf 891813892698193962) (lf 3288473609)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843413) (lf 1103512759985618956) (lf 1843413) (lf 1843413)) (node (lf 210014640521278) (lf 7305658325498614562824) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 711654513434574986) (lf 1117012563415990362) (lf 7674755370644922777670) (lf 711654513434574986)) (node (lf 6644392003) (lf 900819985864540214) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280644) (lf 1130534358689366042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244331) (lf 7010456379322219577356) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 85769020981276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 1008911876358930496) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084331) (lf 1103492971191943216) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162463) (lf 936849887495585812) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7453340371076686266388) (lf 90117)) (node (lf 29139809902597) (lf 864776897073512476) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399305) (lf 1035933474525855808) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1103509463866605616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 8560172040397571784730) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 900825483422728232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 138004682154094) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1103512766159634536) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 954863185889493046) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 981879283478380588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040009) (lf 1103472078591655956) (lf 2040009) (lf 2040009)) (node (lf 141303889002688) (lf 8781397851398063046664) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286173) (lf 123154631311456) (lf 8191291228506517274698) (lf 1286173)) (node (lf 13624729795) (lf 100062672142390) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 7453223273088327909388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3408241) (lf 6272586621870053474326) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9150539909450900865052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 1117002666804543560) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 138003608961118) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957921293) (lf 9328951336) (lf 828759099465662500) (lf 24740957921293)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1130500272620437512) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 6493920521460625080328) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 119856096297018) (lf 7674755358550294872112) (lf 14161191059)) (node (lf 1414164371814629418) (lf 116553870164020) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 1130517865612050452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 936849886690279432) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8486484158687564480566) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 1130534359360454692) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 8191264172823892541452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1044936278686892054) (lf 4630585349)) (node (lf 57727649128457) (lf 864785690750451752) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531337228) (lf 9150593983432754987092) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958118) (lf 1130534361105285182) (lf 1958118) (lf 1958118))) (node (node (lf 7527046280383705464964) (lf 981879282806915079) (lf 8560226089090658467876) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1117015860944044072) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1130531058946473992) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 7305586267904576503816) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848892909928580) (lf 1116998268757737479) (lf 1071964475802632260) (lf 954848892909928580)) (node (lf 12886466742) (lf 1008916274136809524) (lf 12886466742) (lf 12886466742)) (node (lf 6510338127) (lf 1130507970141470742) (lf 6510338127) (lf 6510338127)) (node (lf 3293455) (lf 8781541966586139164680) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 109957874253882) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1130525563401519142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 6051225691885624573972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 85771235426332) (lf 8781695096670051434518) (lf 1105927)) (node (lf 24741897609229) (lf 7113965608) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1117019159478976612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 1130534361642156102) (lf 974965) (lf 974965))) (node (node (lf 1695883) (lf 119855827861556) (lf 1071957877524906022) (lf 1695883)) (node (lf 11437512784544503578662) (lf 819749697295401004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 138001058463756) (lf 1728663) (lf 1728663)) (node (lf 2007229) (lf 7010501413119470108680) (lf 2007229) (lf 2007229))) (node (node (lf 32437539397651) (lf 981901276059746388) (lf 7674755366246876266558) (lf 32437539397651)) (node (lf 1153027620231151800) (lf 119853881704500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1130496975293464602) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 7010429357724455305228) (lf 3178789) (lf 3178789))) (node (node (lf 3422904355) (lf 8043600157037493141532) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614661) (lf 7114358842) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032745) (lf 1130531061228175402) (lf 8121032745) (lf 8121032745)) (node (lf 3260753) (lf 7453232284685629177876) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 7674728321559367811092) (lf 548871)) (node (lf 88255274378863047984037892) (lf 8265042150715703230492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 918844281857867848) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 134702926594110) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 109960827576452) (lf 94560953106443) (lf 8560199061995336056858) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 105559827677224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1103463281693196296) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 5682227753418909384712) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 100062672109575) (lf 8560199070791429079082) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 1008900881242652716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475966664) (lf 1130496974890811412) (lf 136354475966664) (lf 136354475966664)) (node (lf 3219847) (lf 7305676339897124077576) (lf 3219847) (lf 3219847))) (node (node (lf 1946329101) (lf 7114358795) (lf 8781695128555888640080) (lf 1946329101)) (node (lf 8338874188302428700867) (lf 864791191127326774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130507971080994852) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3539313) (lf 7453223278585886048278) (lf 1597575)) (node (lf 126455045701766) (lf 981870487788011548) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982156300426) (lf 954875277900152908) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960527) (lf 138004682702958) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 9060565032) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 981901273039798312) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 1130507969201946632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 126450682773515) (lf 8781695110963702595632) (lf 12013756563)) (node (lf 12953559213) (lf 136347495383092) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1103512760522489876) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7305766411889671651336) (lf 3227913) (lf 3227913))) (node (node (lf 778271) (lf 981870486713860124) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 9150593966940080570422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 1130500274633703462) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 8781695091172493295628) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 7305793441184017317910) (lf 2483200005)) (node (lf 58827831894059) (lf 1008900880973791272) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 8486511200076538052698) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 1130517868833275972) (lf 16040902862) (lf 16040902862))) (node (node (lf 647185) (lf 1035922479140667403) (lf 7453250308979743342630) (lf 647185)) (node (lf 12282388627) (lf 126450951569448) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 1103463281961631756) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056411) (lf 8559964864919107715080) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747780) (lf 981894679258415176) (lf 1044943977549987910) (lf 116558702747780)) (node (lf 1581121) (lf 954875276826345524) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 1103492969447112726) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 8781559980984648679432) (lf 3277079) (lf 3277079))) (node (node (lf 237585) (lf 900805692213329948) (lf 237585) (lf 237585)) (node (lf 1646665) (lf 112157300195386) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1130534359494672422) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 7453178241490100633620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 7453232287984164061210) (lf 581639)) (node (lf 59926403915789) (lf 1008906378532012072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 137998105485324) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1103509465611436106) (lf 811091) (lf 811091))) (node (node (lf 927828394321723526) (lf 126450682724363) (lf 8560181054193896308774) (lf 927828394321723526)) (node (lf 105015777091751) (lf 94565114003500) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1103490769752735756) (lf 2023623) (lf 2023623)) (node (lf 9445858999802391134396) (lf 8191093033839028895752) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 8560181070686570725444) (lf 50031738740763)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1130511268944838682) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 864776894657544220) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 9150485886046581620800) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 1103486374122078256) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424597) (lf 7453277320681902964756) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 8560181044298291658772) (lf 286739)) (node (lf 11074289796) (lf 8486421093999130017820) (lf 11074289796) (lf 11074289796)) (node (lf 58829979639883) (lf 9150539933640156676168) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 138001998348358) (lf 7315742821) (lf 7315742821))) (node (node (lf 352267) (lf 9328607272) (lf 828753601907441700) (lf 352267)) (node (lf 4228259887) (lf 918844280247222312) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1130488177992351752) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 828739306377019400) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 909828291610361904) (lf 1543675923)) (node (lf 136352328261814) (lf 1035922479409578028) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 138001058529300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 7305703361494888349704) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 1117019160485757030) (lf 103914386137229) (lf 103914386137229)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1130512369127571492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 891813890684928012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7453250300183650320406) (lf 1335443)) (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1008918473428697164) (lf 44535388921925) (lf 44535388921925)) (node (lf 909391) (lf 1130512370872401982) (lf 909391) (lf 909391))) (node (node (lf 112710479126669) (lf 136348770959400) (lf 891813892295540772) (lf 112710479126669)) (node (lf 105564995944592) (lf 1117009263874179112) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 1130512367248523272) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 8559955857719852957704) (lf 2023655) (lf 2023655))) (node (node (lf 29139004465171) (lf 7114014731) (lf 936853188446388286) (lf 29139004465171)) (node (lf 35738356244535) (lf 981890277923356724) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1130493676490096662) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7453367386077380771848) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1116978477548240924) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965060) (lf 954868679756480570) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 135805726941351) (lf 1103489671985922086) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473729) (lf 6493929535256949604372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 7453376400973216923670) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1116987273641295912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 1117012562409193562) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 1130534361507938372) (lf 7449944113) (lf 7449944113))) (node (node (lf 647199) (lf 100064618266676) (lf 8560081975002093977638) (lf 647199)) (node (lf 11363716796102272647188) (lf 864785690750517292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916741) (lf 1103472078054785036) (lf 14295916741) (lf 14295916741)) (node (lf 2056413) (lf 7305604282303086018568) (lf 2056413) (lf 2056413))) (node (node (lf 12282159251) (lf 1035937874518523976) (lf 1044946176573243466) (lf 12282159251)) (node (lf 106115691421873) (lf 1117004865827602484) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070879) (lf 1130525562327777302) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 8781695088973470040072) (lf 3244315) (lf 3244315))) (node (node (lf 532497) (lf 1008892084880834588) (lf 532497) (lf 532497)) (node (lf 57729796874311) (lf 1008926169741606970) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274537) (lf 1130507971483648042) (lf 7047274537) (lf 7047274537)) (node (lf 3244363) (lf 828752501322055700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 954848888546885639) (lf 882806692369694746) (lf 1630343)) (node (lf 97318390292621) (lf 109955995090984) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 137999850315814) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 136347495333899) (lf 8560289140584953397286) (lf 3288473613)) (node (lf 135802102669463) (lf 864785693166534700) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161600663) (lf 1130517865075179532) (lf 14161600663) (lf 14161600663)) (node (lf 7449862207) (lf 6494001586253917896712) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590957989897477251082) (lf 1035947770391609434) (lf 8560226106682844512324) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 1117019159478976564) (lf 5570617411) (lf 5570617411)) (node (lf 59930430971973) (lf 1130517866014703642) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457321) (lf 7453160222693544607756) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 981870486714007580) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 8265123235300205346880) (lf 13490512009) (lf 13490512009)) (node (lf 136355080093896) (lf 1103490772168654896) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 882806691967041556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 8781559987581718446100) (lf 1106053)) (node (lf 56628540153895) (lf 8265096193911231774748) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 1008916274405441608) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 892973) (lf 114361558278224) (lf 892973) (lf 892973))) (node (node (lf 1400971) (lf 116557292929064) (lf 8560036937906308562980) (lf 1400971)) (node (lf 7449468971) (lf 109957874253864) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 109960491499578) (lf 8191210149419573297200) (lf 5570256915)) (node (lf 34638576115755) (lf 100062269456436) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224209946) (lf 1103490770289606676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3416479) (lf 855785093397463048) (lf 3416479) (lf 3416479))) (node (node (lf 990895282651873428) (lf 136348770959466) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 954863183272247350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 1103503965503078436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3449251) (lf 882806692101259286) (lf 1089541)) (node (lf 57727112241161) (lf 1116978477548781596) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1117004865827799116) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833839) (lf 1103496270666399806) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552835717) (lf 94567328596012) (lf 1044936279626416164) (lf 112711552835717)) (node (lf 1466419) (lf 119853881704488) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 6124994647185017716744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801187861) (lf 900825487650652224) (lf 909834889216999492) (lf 46732801187861)) (node (lf 4228341807) (lf 1116998268757737524) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1130500273559961622) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 7453376393276635529224) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 7822194192156302082076) (lf 12819095707) (lf 12819095707)) (node (lf 12027736542807803314182) (lf 105560230330426) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394278) (lf 1103492970520854566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 7453160227091591118868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 8191264178321450680342) (lf 13221601413)) (node (lf 11476942986) (lf 116553870114856) (lf 11476942986) (lf 11476942986)) (node (lf 8707854109071898132676) (lf 1117015860944076896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 1130525565549002822) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187975) (lf 105562444922932) (lf 909828290939273254) (lf 1187975)) (node (lf 30239992635415) (lf 1008900880973856812) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 1130496974353940492) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565))) (node (node (lf 1543675913) (lf 954875280517398604) (lf 1071984267011932264) (lf 1543675913)) (node (lf 106115557171377) (lf 1035944469373550644) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818512) (lf 1130534358420930582) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1116978477548339228) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1117012562409111610) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258153) (lf 1130514568553513002) (lf 7047258153) (lf 7047258153)) (node (lf 3490125) (lf 6494001592850987663380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134925950981) (lf 1008892087766876188) (lf 1044936278955327514) (lf 40134925950981)) (node (lf 130304007577765) (lf 6711361576) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 138001997799494) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130534362313244752) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 909828291207708714) (lf 5435957257)) (node (lf 105015642742935) (lf 900814490185564204) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745097) (lf 1130534357749841932) (lf 1745097) (lf 1745097)) (node (lf 210014103650366) (lf 7453232278088559411208) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 8191264204709729747014) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 918834384642457654) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1103473179177041956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260715) (lf 7453178237092054122508) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 1116978477548388380) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 8486511185782886891584) (lf 15638012101) (lf 15638012101)) (node (lf 59930565173291) (lf 1130514568956166192) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244383) (lf 999900282278887444) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 8560145015501272629268) (lf 155653)) (node (lf 55528894308389) (lf 8486367050803601473564) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 1116998268758081600) (lf 128107132035209) (lf 128107132035209)) (node (lf 58830516477995) (lf 1130531061630828592) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 900799099506311300) (lf 1116978478823964700) (lf 7453376403172240179226) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 954868679756480552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 1130534363923857512) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 981884783653765174) (lf 7453376411968333201450) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8486484153190006341676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 1130493676355878932) (lf 16711950549) (lf 16711950549)) (node (lf 3162371) (lf 6494019600652427411464) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 1117015861950873696) (lf 8560226109981379395658) (lf 1946378261)) (node (lf 14161600707) (lf 1116992771199549494) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3441009) (lf 7453178242589612261398) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8265123215508996046876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 1035937872572366920) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 127555697811560) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888517) (lf 126452897726504) (lf 7010555471708161441828) (lf 24740957888517)) (node (lf 35737416622125) (lf 112156897542184) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322191048) (lf 134702523547656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 828743704423596040) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 123151745236999) (lf 8191264192615101841456) (lf 10403111059)) (node (lf 1414164371814629402) (lf 119852807700532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 1130525562193559572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 999900281473581064) (lf 3383707) (lf 3383707))) (node (node (lf 253979) (lf 900805692213231644) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 981884781439172662) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288199) (lf 1103475378334548006) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 8560199054298754662412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1071957876451164182) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 900814488306286632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082885) (lf 116555346903124) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 1103490773510832196) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046286980976582794) (lf 981879286095626284) (lf 8560289139485441769508) (lf 7527046286980976582794)) (node (lf 3959840803) (lf 126450683117608) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 7453160220494521352200) (lf 17249018041) (lf 17249018041))) (node (node (lf 116558702747794) (lf 918844284206678088) (lf 909835988728627270) (lf 116558702747794)) (node (lf 12886466718) (lf 109957874253876) (lf 12886466718) (lf 12886466718)) (node (lf 6376087631) (lf 1130511268676403222) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 7674755336560062316552) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459926) (lf 819740897712701468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503777987) (lf 109958276907066) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 1103509463195516966) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 6272586620770541846548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 6493992588950267789338) (lf 73735)) (node (lf 59926403964965) (lf 136347495333928) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 136347495776356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 1103496271471706186) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 123154362794036) (lf 7453340380972290916390) (lf 1302663)) (node (lf 11437512784544503578646) (lf 9150404810258172526636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 1103486371706159116) (lf 1827015) (lf 1827015)) (node (lf 1941725) (lf 7305649318299359805448) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 1008922874092453972) (lf 8191264200311683235902) (lf 50029725442067)) (node (lf 1153027620231151792) (lf 1117012562409111604) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859683) (lf 1130500273828397082) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173))) (node (node (lf 6644129827) (lf 819740900799725596) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 136347495727162) (lf 13490512069) (lf 13490512069)) (node (lf 7047028777) (lf 1130534359763107882) (lf 7047028777) (lf 7047028777)) (node (lf 3342673) (lf 7674593213570546450452) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 8191237155624174780436) (lf 155659)) (node (lf 94569074278532) (lf 900805694092541980) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 918844282260521032) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355929156955920744490) (lf 138001461477438) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1138699) (lf 94567328481320) (lf 8781559990880253329434) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1035933474257109032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1130484879457419272) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 100064618692662) (lf 855785096081817648) (lf 14027202705)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1103478675661520916) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7453250292487068925960) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 136348770959460) (lf 8781695136252470034526) (lf 1279038238836817932)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1103489671851704356) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375413) (lf 828759097855049740) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3359091) (lf 8560027923010472411158) (lf 1204363)) (node (lf 1035927981061849222) (lf 9150566931048665137180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 9150539935839179931724) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960495) (lf 1103489673596534846) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 7113867275) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 1008922871206674472) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322158224) (lf 1103489669972656136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 126453166161978) (lf 882809992917844030) (lf 14161240211)) (node (lf 12953559197) (lf 900825483422728244) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 1130534358286712852) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 7453340364479616499720) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1008892084880736284) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 100062672486454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 134702523793446) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 7453367393773962166294) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 94564711235624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1008926170412744794) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976937) (lf 1130525565414785092) (lf 7449976937) (lf 7449976937))) (node (node (lf 385035) (lf 94567328989228) (lf 828759099599880230) (lf 385035)) (node (lf 100067571941522) (lf 1117019159478976552) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531287650685304852) (lf 1130484879725854732) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 25502318700) (lf 6051225685288554807304) (lf 25502318700) (lf 25502318700))) (node (node (lf 1237015) (lf 1008916276754251848) (lf 1071965575314260038) (lf 1237015)) (node (lf 4362592305) (lf 1008918473160097844) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195727) (lf 1130514567211335702) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 8191291192222633558024) (lf 3293463) (lf 3293463))) (node (node (lf 532509) (lf 918820090991247388) (lf 532509) (lf 532509)) (node (lf 44535120453701) (lf 981901273039798330) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 1103478677137915946) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408201) (lf 7674539170375017906196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122439) (lf 85771235573788) (lf 828755800259641370) (lf 1122439)) (node (lf 11068532859376786292772) (lf 100062269456424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 137998776573974) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1130531063375659082) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 9060565044) (lf 7674755353052736733222) (lf 1187857)) (node (lf 105015777091735) (lf 1116987273641410604) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 1130512367516958732) (lf 1630359) (lf 1630359)) (node (lf 7986864223) (lf 8560027915313891016712) (lf 7986864223) (lf 7986864223))) (node (node (lf 50031738707987) (lf 1117009265149542484) (lf 7674755369545411149892) (lf 50031738707987)) (node (lf 4765294659) (lf 7114358836) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130512368456482842) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 8191020978444014092300) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 900805692213379100) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 8265060184905422045248) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907238) (lf 1130507971886301232) (lf 16644907238) (lf 16644907238)) (node (lf 3490133) (lf 7674638249566820237332) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 7674755343157132083220) (lf 548883)) (node (lf 94569074278532) (lf 918820093004709916) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 981894676641169480) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 111063023394890) (lf 7315742765) (lf 7315742765))) (node (node (lf 614411) (lf 105562444922920) (lf 7453232293481722200100) (lf 614411)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 1103472077786349576) (lf 5436465225) (lf 5436465225)) (node (lf 958565) (lf 7010393326728413020168) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 936849889374634032) (lf 1812111379)) (node (lf 16644513974) (lf 1116987273641803820) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 1130507970007253012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 7453277314084833198088) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 1117019159478976523) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 8265060179407863906358) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 1130514568150859812) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506485) (lf 909828289194442764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3375481) (lf 828759098526138390) (lf 1597587)) (node (lf 57727112241189) (lf 85769021325340) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 8486511192379956658252) (lf 59928820162635) (lf 59928820162635)) (node (lf 909359) (lf 909831586185822270) (lf 909359) (lf 909359))) (node (node (lf 112711552868493) (lf 94567060111404) (lf 909828290805055524) (lf 112711552868493)) (node (lf 12886352044) (lf 1008926169741606952) (lf 12886352044) (lf 12886352044)) (node (lf 5704933395) (lf 1103492968507588616) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 8781316786604770230280) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 9329000506) (lf 1044939579503476798) (lf 3557007381)) (node (lf 4362592315) (lf 1008911876090232884) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 7674728314962298044424) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 774704901304713244) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 981890277923356730) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1130511269750145062) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 828744804740546580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 94569476931722) (lf 100059182432296) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 1035947768177016922) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 1130514570432561222) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 100064886702132) (lf 855785095410728998) (lf 647215)) (node (lf 1387172460461588500) (lf 900814488306352172) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916693) (lf 1130493675819008012) (lf 14295916693) (lf 14295916693)) (node (lf 2056381) (lf 7453178234893030866952) (lf 2056381) (lf 2056381))) (node (node (lf 12282224791) (lf 1035937874786959432) (lf 999913478834339920) (lf 12282224791)) (node (lf 106115691389105) (lf 981901273039798324) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 1103509462121775126) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083))) (node (node (lf 794641) (lf 85768618278940) (lf 794641) (lf 794641)) (node (lf 44535120453641) (lf 119853479051322) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 1130511270018580522) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260747) (lf 7453223277486374420500) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 891813891624452122) (lf 1122313)) (node (lf 130304007577771) (lf 116553870164008) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 138000118751274) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1103509466014089296) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 136348770959412) (lf 828759099868315690) (lf 5435957261)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 1130525561656688652) (lf 14966907031) (lf 14966907031)) (node (lf 210014640652382) (lf 828753600028393480) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590957989897410068490) (lf 119853881704455) (lf 8560289157077627813956) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 136347495776308) (lf 6644359235) (lf 6644359235)) (node (lf 57731139018789) (lf 1130525562596212762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1008892084880883740) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 981890278594658368) (lf 128106595147913) (lf 128106595147913)) (node (lf 16644907208) (lf 1130512369932877872) (lf 16644907208) (lf 16644907208)) (node (lf 3440987) (lf 891813891221798932) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 8560226080294565445652) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 954848889621086236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1008916274808094792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 134704134553680) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 123154362794024) (lf 6494019616045590200356) (lf 1663115)) (node (lf 4228243495) (lf 1035937872303685672) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 1103475376321282056) (lf 6510223433) (lf 6510223433)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 112159514787898) (lf 7453367408067613327408) (lf 10134659219)) (node (lf 34638576115739) (lf 100062672109620) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558295504352788506) (lf 1130512368053829652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 774704900767809564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 954863183674900534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643239) (lf 1130525563267301412) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522871) (lf 7453367388276404027404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3473785) (lf 891813891356016662) (lf 872488965)) (node (lf 26940786647049) (lf 94561490010152) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 1117004865827848268) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960527) (lf 1130517868430622782) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552966797) (lf 900814492802809900) (lf 7453340379872779288612) (lf 112711552966797)) (node (lf 3691421747) (lf 1117012562409111592) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1103503963624030216) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 6493929528659879837704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670547) (lf 105562445217856) (lf 936856486981271620) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 918844280247222324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 134702523662358) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 7674737322161552801800) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 8043555121041219354652) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 1116998268757737530) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8781695141208057757862) (lf 1130514568285077542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 7674521155976508391444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 8560199059796312801302) (lf 11074183301)) (node (lf 1417261) (lf 119852807651368) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1035951066711900256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 1103509465343000646) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1302673) (lf 109960223064116) (lf 936849888703545382) (lf 1302673)) (node (lf 34638307581975) (lf 94565113954348) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1103478675124649996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 6272631650169745866760) (lf 2105533) (lf 2105533))) (node (node (lf 188425) (lf 981896878281670732) (lf 7453367415764194721854) (lf 188425)) (node (lf 141300197695665) (lf 116555346772020) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321425) (lf 1130493676758532122) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 819740897981153308) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 123152013983802) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 1130517867088445482) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178833) (lf 828753600833699860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899282953) (lf 85771235917852) (lf 7453340374375221149722) (lf 4899282953)) (node (lf 130304007577741) (lf 126450682773544) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 138002266234954) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1103509466953613406) (lf 2056439) (lf 2056439))) (node (node (lf 401425) (lf 900819990360948790) (lf 1044936280029069354) (lf 401425)) (node (lf 135802505322647) (lf 918828889097732140) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040021) (lf 1103464382010146836) (lf 2040021) (lf 2040021)) (node (lf 17249018081) (lf 7674593206973476683784) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590655615114) (lf 123154362826848) (lf 8781560015069509140550) (lf 981871590655615114)) (node (lf 13624713411) (lf 981884780365168694) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 1130494776941264932) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309867) (lf 7674539165976971395084) (lf 3309867) (lf 3309867))) (node (node (lf 29139809902627) (lf 7822284264148849655836) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 59930564976683) (lf 1103496269726875696) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 1044936278552674324) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 7305793440084505690132) (lf 286725)) (node (lf 55528894341157) (lf 864776897476165660) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012041) (lf 7822338331533634011208) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164705535475786) (lf 1103512762401538096) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 109960357789828) (lf 94560953106439) (lf 7674755346455666966554) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 981890277923356712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 1008906381418037302) (lf 7674755355251759988778) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 981879283881033772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852233) (lf 1103473178103300116) (lf 16711852233) (lf 16711852233)) (node (lf 3187075) (lf 828755799051681800) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 126450683117579) (lf 8781650089261079969866) (lf 1946378253)) (node (lf 15235342531) (lf 8043645207327418089526) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 138001058660388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244337) (lf 7453232280287582666764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3457393) (lf 6493992586751244533782) (lf 1204359)) (node (lf 127005875298467) (lf 981870487385358364) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9150620998433449492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 134705745166440) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 126450682626059) (lf 7305703376888051138596) (lf 42334217805837)) (node (lf 3288719401) (lf 112157300195368) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 138001058430984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974951) (lf 7010429355525432049672) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 123154631229498) (lf 8560199074089963962416) (lf 12013723795)) (node (lf 1414164371814563866) (lf 123151745237044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 1103509461987557396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 1044936277747367944) (lf 3178761) (lf 3178761))) (node (node (lf 253975) (lf 918820090991149084) (lf 253975) (lf 253975)) (node (lf 117111747289221) (lf 1008906378800791606) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288167) (lf 1130496976098770982) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 8781559983183671934988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 7453340372176197894166) (lf 2483134469)) (node (lf 1400875) (lf 954857684640038952) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1117009263874310228) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958094) (lf 1130512371275055172) (lf 1958094) (lf 1958094))) (node (node (lf 7527046286980775231620) (lf 1008900883859898412) (lf 8781695104366632828964) (lf 7527046286980775231620)) (node (lf 3959840787) (lf 7114358824) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 7674521149379438624776) (lf 16712016057) (lf 16712016057))) (node (node (lf 116558232961156) (lf 954873081225707592) (lf 936857586492899398) (lf 116558232961156)) (node (lf 105565935550622) (lf 109958276907060) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087583) (lf 1103490770423824406) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 8191264170624869285896) (lf 3211543) (lf 3211543))) (node (node (lf 253981) (lf 85765799706652) (lf 253981) (lf 253981)) (node (lf 15503843527) (lf 1117002666804314170) (lf 15503843527) (lf 15503843527)) (node (lf 7047274597) (lf 1130531060959739942) (lf 7047274597) (lf 7047274597)) (node (lf 3260743) (lf 828747003763834900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 85770967089180) (lf 7453223280784909303834) (lf 188423)) (node (lf 59926403964941) (lf 100059450884136) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1117019159479009382) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130517869235929162) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 123154631229492) (lf 7453367402570055188518) (lf 1695879)) (node (lf 101717107957927) (lf 864785690750566444) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 1130507969470382092) (lf 2023647) (lf 2023647)) (node (lf 1941693) (lf 7453223270889304653832) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 1035944471588290644) (lf 8560199081786545356862) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 123152013983796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 138001058578458) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 126450951569466) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 134702523875376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 7453250299084138692628) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 7453376399873705295892) (lf 286731)) (node (lf 11544076450) (lf 9150485866255372320796) (lf 11544076450) (lf 11544076450)) (node (lf 50032947060803) (lf 9150503904843137646664) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 134703329247300) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 9060122664) (lf 8560226083593100328986) (lf 106507)) (node (lf 3288719403) (lf 105560230330408) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1103464381204840456) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248239752) (lf 100062672109579) (lf 882806693846089776) (lf 936845489248239752)) (node (lf 12886417590) (lf 94565114347564) (lf 12886417590) (lf 12886417590)) (node (lf 52232909905995) (lf 1130500273425743892) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 126450951569419) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 900819987743703094) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 1130511269615927332) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391797) (lf 7453277316283856453644) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3391859) (lf 828753600967917590) (lf 1335435)) (node (lf 126456052375686) (lf 1008892085149630492) (lf 126456052375686) (lf 126456052375686)) (node (lf 981897982089117834) (lf 981896875664425036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 909415) (lf 1130511271360757822) (lf 909415) (lf 909415))) (node (node (lf 81000834017453136398098442) (lf 9329000488) (lf 8781442902787499622436) (lf 81000834017453136398098442)) (node (lf 91880723694654925561987088) (lf 116554944118824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229187940496) (lf 1130511267736879112) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040055) (lf 7674512142180183867400) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 7114014727) (lf 891817192172601406) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 918839882200645684) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1130488178931875862) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 8560145008904202862600) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 85768618180636) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 1035927976967716918) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 127008828350631) (lf 138001058676774) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 6124994653782087483412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 7674728322658879438870) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 1103509465208782916) (lf 7449976881) (lf 7449976881))) (node (node (lf 253959) (lf 1116987273641295879) (lf 7453277330577507614758) (lf 253959)) (node (lf 1387172460461703204) (lf 136347495776296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308434414017740820) (lf 1130485979237498892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 828747002958528520) (lf 2105595) (lf 2105595))) (node (node (lf 10256632915856606773254) (lf 1008916277022687304) (lf 936859785516154954) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 112156897542196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1103496267982045206) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 8560226073697495678984) (lf 3162395) (lf 3162395))) (node (node (lf 794653) (lf 954848888547082268) (lf 794653) (lf 794653)) (node (lf 57729259987013) (lf 116554944118842) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 1130500274902138922) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 6125057704176870785044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 864776899690758172) (lf 7453250302382673575962) (lf 1237127)) (node (lf 11068532859376786292748) (lf 100062672109608) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 137999045009434) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1103512764146368586) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 9329000500) (lf 8191264187117543702566) (lf 1140957193)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1130514566540247052) (lf 2023575) (lf 2023575)) (node (lf 7986864191) (lf 8781388844198808289288) (lf 7986864191) (lf 7986864191))) (node (node (lf 85231410240267290920763402) (lf 1008926172627337306) (lf 8560199085085080240196) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 136347495727156) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1103492969715548186) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 8559955859918876213260) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 918820090991296540) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 954868680830386240) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249672) (lf 1103489672657010736) (lf 15638249672) (lf 15638249672)) (node (lf 3539285) (lf 8560081965106489327636) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 8191264177221939052564) (lf 548899)) (node (lf 11544076420) (lf 9150503880653881835548) (lf 11544076420) (lf 11544076420)) (node (lf 99739700883462732043010058) (lf 981894677043822664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 134703731900490) (lf 893029) (lf 893029))) (node (node (lf 1155211) (lf 109960223064104) (lf 7674593222366639472676) (lf 1155211)) (node (lf 3154468903) (lf 981894675969933352) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 7305541231908302716936) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 105562444922938) (lf 1044936280431722544) (lf 1812127763)) (node (lf 136352328261814) (lf 900819985864507444) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 1103489670777962516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 8560081958509419560968) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 1117019160754192486) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042086981) (lf 8486421108292781178934) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1103496268921569316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7453277321781414592534) (lf 1597603)) (node (lf 26940786663433) (lf 1116978477548732444) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960551) (lf 1103492972131467326) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 94567328546860) (lf 936849888569327652) (lf 95118293049477)) (node (lf 11879678096) (lf 119853479051304) (lf 11879678096) (lf 11879678096)) (node (lf 1745107) (lf 1130514566271811592) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 5682272789415183171592) (lf 2023607) (lf 2023607))) (node (node (lf 5704491029) (lf 136348502523962) (lf 1071961177267748926) (lf 5704491029)) (node (lf 4362592311) (lf 105559827677236) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130496975025029142) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 8191237149027105013768) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 774704901707366428) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 1008911876090232890) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805189808295) (lf 1103490771497566246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8560181045397803286550) (lf 10000375941)) (node (lf 11544125578) (lf 105557411659816) (lf 11544125578) (lf 11544125578)) (node (lf 121510062301325) (lf 1117012562409242714) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726417) (lf 1103496271203270726) (lf 7315726417) (lf 7315726417))) (node (node (lf 81605370723245044590002182) (lf 9060171828) (lf 882806693175001126) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 954857684640104492) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 1103473177566429196) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 7674539163777948139528) (lf 2105589) (lf 2105589))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 1044949475108126800) (lf 819742003734659206)) (node (lf 141300197744825) (lf 1008922871206674484) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467))) (node (node (lf 794689) (lf 1035913683047710748) (lf 794689) (lf 794689)) (node (lf 57729259986953) (lf 1035947767908483130) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 1130512369530224682) (lf 8121032805) (lf 8121032805)) (node (lf 3342667) (lf 7674584206371291693076) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751537157) (lf 954848892238331932) (lf 909828290133966874) (lf 2751537157)) (node (lf 95119232770189) (lf 119852807700520) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 138000521404464) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1130531063778312272) (lf 2007267) (lf 2007267))) (node (node (lf 139273) (lf 100059450884103) (lf 7453277332776530870314) (lf 139273)) (node (lf 105015642841239) (lf 864785693569187884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568218308758) (lf 1103509461450686476) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 210014640652350) (lf 7010510420318724866056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120407194837147) (lf 119856096428122) (lf 8781695121958818873412) (lf 120407194837147)) (node (lf 5570650179) (lf 864791188308705334) (lf 5570650179) (lf 5570650179)) (node (lf 59930162274341) (lf 1130531060154433562) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195179) (lf 828747003226963980) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 85768618328092) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 9150566950839874437184) (lf 14027399365) (lf 14027399365)) (node (lf 61030211084363) (lf 909823889604427824) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 909828289731313684) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8781587009179482718228) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8486457122796149047324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 138002669437008) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 9060515880) (lf 828755800930730020) (lf 1155085)) (node (lf 7449468967) (lf 1117002666804314152) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1130496974085505032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 116557292929082) (lf 7453376415266868084784) (lf 10403094675)) (node (lf 34638576050203) (lf 105557411708980) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130514567077117972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023))) (node (node (lf 8117414155484147122316) (lf 85765396955164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853827) (lf 8265123229802647207990) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726957799) (lf 1103509463061299236) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 7453376395475658784780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 909828289865531414) (lf 1409359877)) (node (lf 57727649128485) (lf 819749693805658152) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 981901273710936148) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1130525565012131902) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 918828891312324652) (lf 7674728330355460833316) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 123152013983784) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1130525561388253192) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 828744803935240200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108525670533) (lf 1035933474257109003) (lf 999906881764573252) (lf 117108525670533)) (node (lf 106115691372703) (lf 954873077803057204) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 138001058545686) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191246156226359771144) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 774704904525938716) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 918844280247222330) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 1103496269055787046) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 8191029990041315360788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 100064886702087) (lf 8781559988681230073878) (lf 13221666949)) (node (lf 26941055131685) (lf 123151745187880) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1117015860944126048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479536) (lf 1130531063107223622) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1695889) (lf 116557292929076) (lf 999900283486847014) (lf 1695889)) (node (lf 65425170161703) (lf 1116987273641361452) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827027) (lf 1130500272888872972) (lf 1827027) (lf 1827027)) (node (lf 2007277) (lf 6493992579054663139336) (lf 2007277) (lf 2007277))) (node (node (lf 172041) (lf 1008918476045942860) (lf 8560172060188781084734) (lf 172041)) (node (lf 869299194305118384) (lf 1117009263874179124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 1130494776270176282) (lf 15101305041) (lf 15101305041)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 7527091322972686172188) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 123152416636986) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 1130525563669954602) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211601) (lf 7010510426915794632724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047514123) (lf 8191210137324945391642) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 7114014760) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 138002668888144) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 1130531064717836382) (lf 2023651) (lf 2023651))) (node (node (lf 663569) (lf 918834388870463542) (lf 7453340383171314171946) (lf 663569)) (node (lf 135801968320663) (lf 9150503889449974857772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 1130485979774369812) (lf 1843401) (lf 1843401)) (node (lf 17249018049) (lf 8191102041038283653128) (lf 17249018049) (lf 17249018049))) (node (node (lf 981870491076804746) (lf 1035951068658057312) (lf 8560226107782356140102) (lf 981870491076804746)) (node (lf 14161584323) (lf 100062269489206) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1130496975964553252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 6493992581253686394892) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 8043645193033766928412) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 105560230625344) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 1130517867491098672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p42989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b406b873f0e1e1dac91d82d7249d4a2693d927101ee4a1e663804f238d493e9278342a50b2ba46d18dcb03ba49ec04b84a304ba1b5436882a3050a096c01992551af2024494280fd24b94a1693d809704b600a49388467245a03ac0e18e80a4bb0a4403480d7246e1cfc1a5870f06861dac16b821c95d349ec93884a304ba09dc13c80591bca3824049828f24ba03940d181c3037e3a046ad922d00ce03f406b873f0e1e1dac9428dcb15d248dc91d834b05ae0d0a574c23715d122264448766a50b49ec941c0592503079c109527f855e478410e527d90861d9a92ed27b094609e402c92710daa1b3c1a2836924ba471c663527ba4f6038493e527b894649e436a86d124f60a2c93e81bf1ab605740ac927ea4fb128c93e9278a4ff34b4663805d23d549f69278344a4f733ec251927901e248fc047825d0d9609c412d8da3006600dc02392551af2061c05487310e0e1d3c93d834501d2070c0df842f1d02356c73881170a2605c293dc4a3249e49e636a86d124ef0a241469273813649ca938c4a30daa1b4406c80dd068a0ac4938828924eb0a34939c1e904b549c625180dd068a0ac4704834b244e037c06c825d0daa1b3c36580b5020e040c2158e7b06d2331c738923f05d6019404a8dcb052208dc91951b788621b2c8f2844f0896398c7298e7b00d611ac1b683cd24da3a0424385550aae46da937c8430f8149b6235806b036249ae06b873f24d31c3c3e283b68fab1d44389c8450e79002e0b887510eaa1c2c389873d0faa035c00584168947128c71552678eaa207c3ea52218daa1b3c910523581ae48d43af52658d96498e04c817ca46348c40c3809719f5497e344867d00de01c418392288947128c036925e8947128c704926186aa0d1406e82b2894749346f284a304be368c1308cfb24b2497e663925da4ba06fc92d525d86920bb492dc15d1ab5496602c92578206020292ac1bb2425494e08e815695d30204663488990861c9a251cae91c560d5470488890946083c6d182311b9647ee175834895d30d14444c8890d962314461923f249a3794343867d01ba070c0df81bb1d02356c6bc811715d247ea928c8571059493e1aa8e2aa49b026c12b524b830e2192924c44b0855491638b876e91131b2c343867d038606fc92244a38d961a1c33e8a491112128c0e1924583763a046bc851323f739c48f284f68947128c1a24819809e02023c4c84b1031128e715834b14a2290444682571bca092c443888b0d96292491f83551c1248cc07e8e7b246e119c91684130f123a047388555094610aa444ca41111a22243658a490daa1b4c36781bf247235e40b3899d033a066c08e91fb248a0da4923c2ed02ad491608282b6a4871dbc06b87170e8547ee8fd8342a4731b2c91c420f841e008410b524187fa488a91fc1a30d9606940d38d791ab648f604c9238819f0344067923b83c2087291cc125030148de15780d70f0648d6421873aa4671b2c08082af0f061c1c39d80d708d211ac91547898d9603f415787830f121c1c389873b0ec2035c9168e810aaa155c0ec8183246205f46bc4ae99af248c491680910daa1b4c3658513160e2ba412589bd02e206740cd87510eaa015c061870b0e2610c439e87d5082e035c1b780ff1ca6115473d5231830606140c38d2d19f648be02b80bea45b1b2c23b84732457398c8f28e70a45303941a4522781ba0d22912c1e70451488e0368086904f136c0a3471f8e3e209a910c109243f0da41a25199a3321aea90ec023006e083290dc055235d486642a8725242f211c366521582120ada909c6cb242302640c0519d8d4246728fdc2ed1c551e760748344895f12742f084ae8e471c8c3ce51ef864a1e7c3d087250e361e3441a879b059e1af411a82e2907f47ec3cf41f183e207cc3484721865a47ba35fc4cd0fda1afc390883ea41f02cc232520d906a1c9442a920b8d421be2904c8370f1f212c3c7471d90721c743d8834ea40f1a8435f520583da00e2901c6a90df11e6642b8798a403156c8ffc7e9109620028fec85523f7215c3c651cd85a21e4636691cd0f2147e634986bea3ef126c2ad4831906219c23f5c83b0fd547d602e82108fe3215c3f851f390761e428f8c033006a15c28f7c53d016606728f6c32d0dd5200e37a865d10aa215c41044af8d76156c41c883b1005129625280df095d13c627a84f1025d47ae03691e9821202028f3c06d080e021a8f2c09d090a0e0c21751e3828200cc10951e18ece477e4218782a3bb0cac37551db80e61acc1e451d98f8e475e40f874aa3ab0f242d2c59b0b4a1a428e9c0e301ce00e28e8c6950b02473e366880d239b20ec42641ed83d607b434851cb8d8e142a8e4c48f01d5471e03680808ff3210c3fc51c58a6a11928e1c06d080a02128e0c481095946fe03691bd821202128ddc06d23730ffc04251b7876e46d624f87c110861f728d9ccb70a2632fa8d6c09d06fa46b21f1c47f00e60f8c1bd83c8a36301b423f83ef079146be036810b07f2020a8d6c44508fa109a8d5c6cd069e212442587aea35314f419786eaa34f14f437551a58a2e468e36687f12343215c423519f8d261af42bd88371017212c405519d8d7a466e37b9199906a465e42b8854a32b1a9435f51938c5618b406b519185860ccc19144418c32110235dc6930d75463e24c849d186d) (q (ReplayFast.packedGroup 6 0x399c73481072673070c0755337a6724cdc23a8479267e4d060ae8d4ca67f1b2c8f2933d82ba352299dc6cb1bb647946eb533981264cca99bc23701fa1c3c999c15d1a6d1c3e034829501ae1cfc387876b26652b2e3148acaa66b026c12b825b04ba076c92e53338c5e4b12998c6cb08564c0c218803d01554cbe0f0859304494cb6034923b0446164c6eb532b81ae4ca6953923aa64f20cc3b55325822e4a8a983d3071b294c8e3148a50a64308c411b8c96a63f09a41308d7e8e5720cc395531d82be324a98dc6cb196e479465952bba5764c560df930f85da0d2295dc00b25764c3c69a81a726294c6632a8dc0a577023404880931abe369c0dd92baa61f03b407c8c9b00da4c3a98ac00b1a6a019c2519311052a035c39f870f0f8a4c5298bc2d725454c56033931102ba056464d8d0900da014404383f307fa101c6dc8db51b8e0db42c283bea627180c6de53118d9611d423c8dbd23ca36e2951c06725454c3e07c80f31936206466c530d8202035a41fc2cf107e0c92985c8570f3d39de32a86531ced4c262c385931cbd4c1e12e825f249a376a982c0e906914c0e365809d23ca10ac676844b1cb1300e3178c02a603097c66a52ff9b7a164c72a4733908a1cca97ec2d724754bee3658d5f1ae2164c8f28d6ca34319c436691a110594be690c86f890ab1a4c90c920a8e4b1c9442a86f8a5ef465c40452f59cb213d473952f38af64946338925110114bc608392ef80b202fa976c09300d20784962824f25d71da4974c8450eed4a9e953876aa5cf01a49624b138c522c4a972c1a5030e035c05592e38e76210c39852e1812e013c05f52df8c522f9a96ec06f01064b6e36a86d3009e01440cf52d9807a1c5c03f821f0e4e005c38387c10771492623e9248a52f11d423c8e548e331f2c06b87190e891c5e3b3876f0e0e1c5c39387c9252d4b5e38792d58e7e035a969c6551bb94b4606b873b0e7e1c1c38787270f8a4a5e94b807ea59f035c1dc873f259b20cc3e252cb80d201ac6dc52c9852a19546e08e59258a11e43b787170f920ef2963c1db04b54b160f0821ea58737d4960c5932579492604b86cb24914afe36a86cf0d1219f4183836906854af61b883bea577484c95cc03304b54ade034821d2476076c12d8dcea56b1b2c23a8479256737ec8f28df4a563180c1b88513083948e604c9238a54b479472d521f8222045c92a8d628017128c005921f00e21b54367836906860d1417d80dd1a7e4a940ac808100a2344a8e1c05323854abe040805100a63412956c6551c3d4a3e05482af0e6621143c2528780a2020293dc09d08fa03aa90fd279249a01c436a86d30d960bac1a19227069208a41a580e101d2068c0e181bb004200dc0ed81e7033a10bc943921f1aca337c6c18dcf1c0237ec0c3851304c626f290fc067255a49ec90f825f04c2335293dc0671b2a4a3c93d52ad8daa1b4c0ce86cb19b635fc6b18ddb1bbe09a40c3851313794a1e0df80e1249a4a1c69b52ab90661d22954c629151d4a9e419873ea54b0574653400ba506002a951c0d70e7e4a863878749029d4a7e32a8cba8f171c5c3c5529d8caa35ca94dd2991aea06d46975299835a06c46a9529780120ee294ac6031a994a4e04880931ac54a3608080f91975002e36a86cf00160d141a482eb06d12ba66b281ad1a75002e06e81bf001601c4699815902ba341464b80570101002e0df80dd001634ec0ae8ca3009e1c6e03880808017128c04b928900161c6c0ef81bf034603a4038825f15d2025c36586551a7e387c033921f249238626f4c07115d30bac114471b80e208a41758dd080171b54368809725120a1425186cb004200cc01b92550e3637a406e80e90346070c06180bf085e10c40c1800b037e2ba2005c03324aa076c010807101260a6c946806700164a3c6b28e011bf6045c23d85130c06106c9338170a523207c3aa528f847a097c90f8081196d487e14d809308ea180c12787770e161cf407e80d68017360c6ae8d9d1b2a045c07e800a9bd301c41a482eb243e02046c38de9047a329a946c6d50da24a24142928706920bac17d8d3ea50f00cc92a80370d9603a40e181bf085e34ec6998d2f1a9a354c12f86030a262c1a574cae91a6d1c6e36a86d1012e4a2414284a30e360bac11388c3250e29f46e8521f8daa1b3c06e921ea50f18bc5654a7d849218dc53e48c394a218dc527471b8066495401b80210daa1b4404b9289050a086436583310686489c1a4834b018602fc07481a3038606fc2188183085e1c6c69d8d371aa634cc6978d4d052a024c07e847b0a26097c46192368e371b54368828500ce2ba493d86030e3629ba93dc29b012637ec6ca8e6904be03f423d92368e371b2c3018a5114fe2aec16186a905c61e6c38d87a1064a144c6ce825f1c012ba66e78d631bbe376c07e82950122045c005c47b0a26002a251c6d50da2128c93d809715d248fc943928b850a4a260f7825aa50f48fc9278e2aa4e3077c04984550896394c738804d06de0062927c35505d60d0a91fcae91b4649ec9388dcb247e08cc943523fa47e493a942c2d7069649fa8f0d1e1055d493e5748da31b960774034927b012e49c425192851c1209cc6f28093052e4a249278349068a0b5c1aa821d0ed620cc92f873f01d6119c06b524f894649ec1398de5052e024c03481c31d02) (ReplayFast.packedGroup 6 0x2da2563c6a90f361a4c56391ef0d7a20dc94fc84b0f424c8a8f7c5dd16d92b1e34982c323dd2ac6680815902be34bc6498053253d22b6156834e907320ec41c48ab8e86035a423cd692472350a3cdca7f0daa1b3c3cd8331066a0ce45478a6f06ca0d8c1868acf14c61a4c35082bf108e22ac16887970f6e210435e85d7158d22ae45586d50da619d43438131027204d40af8ab1136213740cd81a100b648e408280811921211e1868acf0d26298c456920926e91e6e95f8847115622bc36a86d30d964dec9be813102be1e6c1768d2f192206ec92a817d003e4d0a3cdca7f14de0b0c35482e50f36212c3d08324a6fb4df40df923905da055c08e8d00a6fb34bc9178cfea6f734fc9bcd2391acd1fa642587e8a6ef05646b3922f1a254dd634c815905a14afe53f92bf0f3e215c3c68a6302b24dce34c82bf05a1211e6b492391a86211c455815d02b232ac68a920782124a1a456c30d240e2b3a423c6d50d9e0d946f68a8f055637b407e8d692472350c0d386cb157622b436a86d114a24dcc6e98289051e4d3c68a8113257e1e9c42387b710ba4dd295fd2bf14fd4dd637b86fb0d52151495153739ad248e453f88af0d1219f412383270f4e1edc42e88470dee1aa4944830b14dd211e3cf8857108e31e432786cca6d710bc71c51df84b6374a5c5c34b17164daa3bac77523be0aba57bcaeb066a2bda9b8cb8b17754db69b68aeaa6df0d546b3536d86722b8a5c5c339066a2e2a9b5c33717054da696285830c814d9e0ae8c92a6cb0afc16753639c7211d472153618132095a9afc1bb069148e60dc9238a69f0264365811f031e05fa991c2c306720c9295fc325057e298a8d9c4830c8d221e44384a323664c8a956c693057e0c943cf8857106a1af2910cd630c0635c28d9c2a3110e002c25182171b5e08c411b82391b0e329c71491b301ba48828d9d1c32559221e10b935f110e36bc11882371b0e329c029934e948346cc6494887a49a4afc33e86890692085c9af830724724a4c92e834506961b2c5208a49110e191c23384890906123c2a39237020239cc73385131ae5151e0b585471ae94d7e95f834905f6190c33e86870b6a4d7627b9359891e191a95fc217054619f434380e9037e070c3259355257d4d4e24180eaa4bb0a3c1488da6a43f019c6ef921f036a053a445c3710031085e151888b257649749a9935905d64d6c64d823d1afa017410b535b80a24d3a9acc88b05464aec9abd34906914d4e98a867d0d0e4d4c03882eb069208bc0e193558b6a13da9a9cd3502b234229a8c10325c1497644582a3257649743658a490da61b3c0748483091e0d242b182eb149615046e1525d91160a8c32392baa45f047c92a51e181ba03849174b07960e33340c28cd0960f062c0c38d00907f1a6441f488b91164784583924d0daa1b4c33a8687269e007c027805100a6015492a9247033a137407e9351252608c492e53519a0a0564699525da49a49744ce8a47026e342a9a7c06d01024d2e06f864691174784583924d01fa222c00f92552526491c9a5925d046e4c84648805d269b0564646488b91164d34923c06f037e491a9a6d24d111649549498b0701fa47849a5925d042e4c829a5d333193d49760f0930724b9222e583888b269303a4323488b80662c1c07e91e1052201a41a2834b041a4c844459347a46e4c1e2338646a3c30a4492686d50da61b2c0d180c916260d241a282d705da0d2c6c78099242605f40198027003e047c0d0820d24ae4c848f080ce960f1c1c58393070346484c08f801f01321b2c0be806d0daa1b4c9a1d25703414c7e0d38d4ca60f01b40d19307003e491c6c7530780da4c1a94fc06d253d4c1e6c7929f85da489c040483f857e20fa583c70703461b2c73b8b0714a22bac11b932102d6324c9098033003e084273bc6290945363e0d381a51a5d2c4e0d181a5034e358c91c8d368e0f0a8c38348c3849e1c2e06b87130eed1c1e25192bb00d20a5400586850cfa03f438593431626025406b873b0e0e1cc494f85c31cee00ec027805300aa49e49269301118608c466a8d8f087202b2980d31f2602336a73bc70b094601b404080870216101c73b529f80da128c94f8081010e042c1fa8e76a53f128c94f83f507de39da94fc02300da002c342867d0112037406f9227068a0f2418685f50b752c4e38584a31626195494f4b1380da4aec00584a30da61b4436586850cfa170c9a38b13260e0274217842b00460df492b8464a60f195473351e780a6479a589c06d0da61b4436580df01c603a40408349068a008c027805300aa0c3493c84650bda10b4984930716254d1e005867d0d0a170c03684a30d96042c0408089003a008c0278053080a49e49848b13260e11f421753438d96119c237847508f611e494f8e5b1cb2070c99bc55d0aa94a7e03686cb23ca399c08583ef01111c2e25192bb262a4cdc385847508f24c6a385c4a325764c5499b80fd00d20a540059343193e024c06b870f0e7a1c2c3bb929f052a0aa40f080930d961a1433e824f0c0632dc98d91e50b26170c589529f83c2024c14a825d24f2093c3018cb724924a7a9a1c09b04ae096c12e927904ee00cc0ed932124aa49740488c92a66f03f411b93370136095c12d9279005200cc01b925526864cd4048934582ba34ba9a1c6cb08ce11bc23a847b085e))) (q (ReplayFast.packedGroup 6 0x4ef607485a30c9546f60ae91bca77711ec91652a7a54e088a9dcc6cb066a2df29dbc6f31bc94ed640f87aaa37b48e40dd91bd1a854ece1a5825d05654ec69ca8ccea75f1b2c23984771a9a47946a453ad88e6035a9d5cded05ba34ea9d4cb8b17751c4e00c80d70e261c229d3c7ff0ef94dee032815d1a7e4dec0d284e91c4613b4709847701ae1cfc41987c5077a160c2c986431c55360e6c192731b9d4e8e9d18d78a70b07a49c253a5885e36529d1c31f1bc94e862178dfa8f7b20cc3de539f83d20a229cec11d248d4e6e1fd83aaa7331eb43e5539786aa0ae29cac09704e6095a9c9d2e301ad4e4602c938f84ee07a4106538d908a4e2e39e80d68fab0c7c06b87d502dd4e266e7831f1bd94e1e04d9288a70b026c1388258a7070d541854de983ce37a29c0c31f02dd4dfe3958734a6fb0c7c126537580e248929b3c1bb06894d6e9b380d6a6471a4c9915355a426047c0d04b9181321b5436986cb003e017402c8b90a68b0cd41a7531d842e48e40be86890cfa4c740dd830b247206ec0de80e90cfa1a1c0ae88471aa61bcc6ad93550c954c7694082168f43212c3d0528b903e1dea940d213023e48e40ae815f19fd340602e82129443037415c479b848605745588d56842f05f43cd8a211aca085c64982371ace357c1779344842f28846b282171a0201b4028808102164d6c6b986551af1481e02e92809443085c6808a2123df01b49034a21992628849a24ba98de635d2510c2171a0204743cd86d50da628846af82331aba01740a0819d15c704149be4ab18d8e0c62510c17d05de359a498c7e5121f1eb439c490d8efa1ffc39b479f812e041413c92ee842f359c3cf8d5d042e04c44878c9300da2434029925701022c1c06e8a0713f20d1419a8d68921f085c0be879b0632056c69782ef0d8e357c11d8d768f3f085c0be879b0f3e359c18c890f192608cc6af82ef02b634ba487c1310da619d4343806d121a080c26e850700aa021a486c06d0daa1b4c0cf92db24ad1e7e10b817d0f362ca459c8d67066a0c646b482eb1abe08d43638d76842f05f43cd8d67061a057c649806d0f3e2dd410b8d5d23de35dc4868109080e0222486c6d50d9e24323cfc1310f3604d410b8d5d040a1e7a486cd650462357c485c2eb06c91e7e36a86d3033628d210bc15f1926359c0988ab10daa1b3c10b91eb06c9085e09886d50da619d4343806100b213740cf820316ba04dc4ec4203826a04e451041fd87a235aa0bec2170f3e0ce436786d5042e2e2c9b8833106ca05f449886d3033627a458381051a021e7c3cd890d263905f636786d5042e2e2c9b8833106ca24c43cf879b0da61b2c04c833903fa080c0de817d03420414485890d02ba3232485c79b042e1e7c498815903f9080e3cd82170f3e24c40fe83390406056469242038d962e94379854117524a2c0ac8d2c83fb0ce419d86cb174a48e40fe8203037a354c379854126ea356a101c6cf0daa2e2c9b8833125760d920fec6cb174a243c485923901321b3c36a8b8b26e20cc41b286d31a662c740fe820303fe2b8c8de817d2426068405e8035022209cc5cc842d1a6e3534127840f0efa006438ac7ff0e2946f691c91bca6fb09e415b46bd8d7a4dde366883710962122682c7930ee720a43b9490d921a1b4c33a86870102014c02a84dd175a2c745ce8205027234129b6c01f009e2e460d0817e9263085c3cf890d0f3624c404c9239269e047c90980e9037a2f7c5c8815d0daa1b44643937705ba326c9129289192e327c145826326d94dde65f86cb174a1bcc2a08cc726eb4a2c5d44b918cfa1a1c6a98c9100fa13dc19c86f31722356c1e1864aa46b48d40ec5367903e1d02486c339121924c610b8b8b26e20cc436a86cf126234bc0ae8c9300da0144040810906c94d0e363831497bf037407292869263085c037811d02ae03a40e08d750de6191c6bc479f8f3e24c46978bdf09d235d25efc9310d962f6410b853f0de615046bc8bdf25171b4c36791b30ac524c691c879f042e24c408f9213237b03a40de8d530de62f463238d5a92631e7c49884fd062a4dea498cbd124721e7c67f813916511afe34984b30d7d1e7e5c1821705ba24c45c5937106621e6c3cf8d67062a1b54367836502ba324c281810901111e7e49886cb17b21b54367879f023e484c06e81bd06c60c542818501178a02245ef807d0a8232fa3cfc79f12621b543678d091a260c541b2815d04523234010850323791e7e59486d50d9e04e45e884fd062a0d8a10bc79f042e211c6b48e0d2516056468a528b8d962f6408f9213037a38fc2a08bdf0a020c5210bc79f16521e6c49a8931042e4d7c36a86d31a02066c09a89f8842f1b54368922f1ace2b1c6b293431aba07fc11882172516357a9a1d22f158e3594913922500ba357c11b808119252b1e1aa83428f3f1e7c563934326be489c3658ba5121a4c541a48d2f038635d42a08ba909fe02249b353438f3e4ddc9bd479f958e2c7463c8ac70f360afc192879f10ae1e34167820517594c8e35086bca57f00cc00f8212a5770264365818102fa1b543698033003e047c106827903414a7e95d8daa8fe7212c3f94ac785861e6c563929f0d320c943cf87a710ae1edc3c6885d059e081463292030d9631442a0850118b14a7e5638b75257e480c94f8858a57f1b2c5b185410a02) (q (ReplayFast.packedGroup 6 0xd341568e431ba638346bf803703ce10bc1428e390c0629426bfc07b01ca08a417793d48f3701ec074864700161b3c36a836525524e1c60191bd0da248943cd8d791bca48b414281e700f603941148e2b05de496a3cdd1bd00f64e1c94981a301d2039407080650d9618cc91b823d0f3608a46bf9371006e079c30193a48f3746f403d93872526068c032863301ae1d0440f87ab05ae0cf43148217063e3744177879aa44b46f403d93872526068c0328e430c66489491b52a981d2191c15582a927c24aa472153e185520aac53882a9055603a432391bd00f64e1c95493a2a44b08f491293d582ba350a94bd2971cc611c473853c39c7e07046a153af8e76035a9a1d2491c7148b61a6831f15cd48966c58e0d05de4892601d3cd0526374a03dc0e90c8e01ea5e8d2931ac607846364639863e2f4a03dcbd1037e01ec2e5c5cb053e0a846d845cb9b960a74721407b81ee2f440df8639237a068c070806500f6372c6bc8e431d0248b404880d70e761cfc42188330e4e1d8c3b58c031bca096c12b81db03d209746d18233008231b410e807f04160b5c2e58e2b26863a12601d1bd1af202440d18065245a035c39e88450eee1d4407480dd01c21b2c18f81e1049a0974918816f02e6005400285131ce24794215842f1cc610c41be92e51ca633ec1e8924924da39ea03dc0f717a206fc31c91bd0d9601ec6e18e3f1aea300c6ef831f275e11d423c92a5a54a39a29d7cc031bbe07848de8d750122068c07480e100ca1b2c06b873d0e7e211441987770f8a094c3018e6923ca10bc72d836b06fa164c9e18e4c980746f46ba8091034603a407280e100ca1b2c12d803703b607a42178d9d1cd208cc020847518da035c2c185930e76396c42193b080f703dc5e881bf275e01ec60193d50de636c29ead3e127aa08dc1198d82a7c306fc37991dea7ab11ec0d18065012218bc6364c0397a206fc8de86f31ad101ee36786d517a206fc9d7836508f646f40d1809300f6357c6b48d6503c208dc1a68c02a75f11ec07b91bd034603a407080650d964ebc98e8d5f27aa4a4c6b1922101ae180c8f2842f0e7e4bec6b6836b06fa20cc6b587c527854f568de81a301d20394070806504b64e549c2803703b633446ae808f007a08cc06b8c6d0e76160c2c988431ada4ec639393e0a75f11ec07b81a300ca024406b807b0e76210c3988bd1037e1bcc04880e11ba6095c9ca825d27aa339a998c6f31ba501ee23d80f70346019404880d70e7e20cc3b587c50e7a21143e887770e76210c3988bd1037e03a407086cb275e4794215842f08620dac9d8837d092649249f2807b19da061c99853e5812236d466c8043030e02aa03dc09100ca164c96283b900f60f449728ce8a7632f4407086cb01d206fc23d81a300ca024406b873d108a1ddc3e893af085610c48f2873b10861f743798e3d1c6615641ea849ea75f024423d86cb0de636c48ef8c791c72144c3018bd9049e106c20e83210dda4fa2921c60317b12f4631c815d237a068c07080651a5e34d46a9809127ce4ebc5e88d3704b600dc0f48d3304664d246ad829f248631b407c80ef276234ea921c0e901ca160c2c985871a92355c1f883c898db490c10f4bd182ba03a45e8815d1a6a0a5c31c8d53275e4f9c8de8d2f012231b40d180650d964f946a685130c062f64376832101ee035c39e88450eee1f44127841b083a4fa6310837706f246829f2d1bd1a5e02440d180e901c2019436591e5085e35241b5837d0b2635141e883b90f8a20cc39f919381ee035a31cc15d237a1a2433e81c303820c2c6a18d2f1a6a18e411b82331a7634cc9c28d37063e4d246ad9193043618dc5c1519382ba070469a8639046e34ec9a491bd1a5e070c6a182331a664e1469b831f27ce024414e80f7034601948c9933f9ab61b2c342867d04a62f9c3bb85c3108a479439e8d4d08ea035a8c9c1c102ba4d243148d5a8c7305740e08d350386350c344867d061603a431c8b8b27722f449f391bd1a5e024414e80f7034601948c9876f0ffe1d0c06b841308f24cfc6a65193853a0cdc10e463982ba070469a93e7237a34bc04881c31a860a7407b86890cfa0c2c0d180e900ca1b2c8c9821f0b0618e43258d3b1ab6164c6a491e51a9a11d406b873b0e7a210c42287310eee4f9469b831f0c06094a31cd3e7237a34bc0488d4303461b5436782a306ca4dc49a48d5b0c72300a9f3c0e103b6078412d8d36a32701940ae81c10386350c8de8d2f01ee0244344867d0616068c07486d50d9e1dbc3ff874327ce0d949b8919317a14f9e0e0815d01ee46f469780911a6a070c6a1829d034601943b787ff0e86035c3b588330ef21cdc07493e51a6e078418f82530c7a2f429f2d1bd038234bc04880f701c2095c9ca825d27aa333a9f1c6031ba5300e14f806501f2035c39f88330ed6087c313858318054f861e483cb00fd20be425882f0ce14f7e10e874d8ede1ffc3a6814e94cf0cd453353dd83c20c7c9edc25d04994ee619b93b8970f1b2c5c3833917694f6602e81408c5718ac5d253d7863e0cf28efc0e103b607848ef53d5807a4f4e0c380a8a7a337949c28da2a79f192c70453cd85320a3c6f653cb81d211c423a8e5b1d024f262da864aa78f180c73453c5854237926bfd3871afe48960729224a7870f441dc53c18b0608aa9dfc34b0571) (ReplayFast.packedGroup 6 0x38cc08b9380881b34940e08cff269201ec9c3816327961e6c8de929301d203740328187081a11bc23a9303268110360c380d502ca059c915923119f611a4209840d04ba09e473d8bcb04a2368c9388779280320cc38653cba67611d46f24cff9a4a07040e1807b270e4f2c67f93e1a78a502a67fcd25237a01ec9c392930346019406b873d108a1ddc0b3818303821e6c8de807b270e4a4c0c2818702ba33fc667879f28094f6e0c18185030e3474676879f23c24f6c6c953cb82c601ec07493c92679349669293cb02ba354a9e5cd250d96144c95891e526814ac60b1933c9a4b01ec0b193a1270e33a48de92930346019436581bf1a8a0c7c14c80d71a4a1cf442287510eee4d240b7801304a64ac472d8e8123ca4f1a958c16325614e8607486cb0c8e4eec72d93cb1c5534960c1807b270e058c67481bf1a8a0a6418f91bd2526068c03286cb01ae1cf4422877726924e8472d8e8123ca06140c38e691a4a33d430191e104ba09429d0cd452563144c379922b8d9648aa6a2c6cb1c6638fc8f285131c7133a699d85131bbd058e8de807b270e4a4c0d1806526924f840b18d791ac6500414d80d682c733a49a4807b270e1b2c0b18d4517b24ac40e18dd31c86501c3018e38a5634ac49f5416382c64ac467493e1269246f403d93872526068c0328d452742035ca0693eaa7434ac4674879b237a01ec9c3929303461cf4422875102e2045c9d08d429a8b4ac467493e1269246f403d93872526068c0328d4501ae5024a06c1c32817374c14d8e42a81301ec9c391bd038a128c14d93329a8b33a46a2853f03864f9e0ae93c29a8b057495893e100f603a407280e10d96354c2898d4d085e4f9c1be8d44a56333a49f09349237a01ec9c39293034601940a681bf2786374c721829b01ae1cf442287d1280e4ac471c5407a37a01ec9c3929327c2068c0328ce92692390c6e9829b01ae03a407280e10d9635fe21793e706fa38ba0b1c1631afe06fc3cd807b249e34fe0ae8d3e9aff060c67493e126921e6c8de807b270e4a4c0d180651ba6390c14d8185030e035c68a8ce70e7a1e7c8f088451b16097438487771afd33a603d9349237a4e1c94993e1034601949e280d719d250069f0934900f646f407480e501c21b2c9fc842f27ce0df46b54ce980f64e1c9a4940119d246f403d938725264f840d1806526924f1406b873d108a1ddc3a8879b01ba0c7c0b78013049a4ff612e82b6a77f136c2854d19886210aa674d1bd00f64e1c94993e1034601949a493c501ae1cf442287770ea21e6c06e80e501c2060c9df8ce9160e4fbc18f93b302ea004c08a824d1a32097402d80bea7df06146854ce9a77e060c9f791bd00f64e1c94993e1034601949a493c501ae1cf442287770ea203740709407063e05d40c38015002633a4126825d017e4ff41ea8cf2a80f060c9f791bd00f64e1c94993e1034601949a493c501ae1cec42187dd01ba03846ee83d5030e336c02b80c1280710c40e7849ea77f01ec9c391bd25264d249e293e10346019406b873d108a1ddc0b3879b0e82207c3d593bf030e060ca0181c1280e06140ae8cfea80f46f403d938725260574a02cd37199e34cc8f093db83be4f6aa01d349237a059c0c18331038a06140c394031a5a1bcc6925403823a0504674c07b270e4d249e293e10f3646f494981a301ba039402f805719b64ecc67453bf80f64e1c9e281a301ba03940f393bea7df01ec9c3934927de50066f293f327e14fbe9a493ef27f246f403d938725264f840d18065278a035c39e88450eee0c7ca01824d04ba5002a01d34927de4fe418f91bd00f64e1c94993e1034601949e280d70e82207c3d5879b01ba03940ed9387278a4efe11482d7277e0cf2a00c79b27ff037415b53fda37a01ec9c3929327c2068c0329349278a035c3a0881f0f561cfc41987c50f36037407283b90b064fee11782b305ae0d2c19e53b380ca035c3a0881f0f561cfc41987c50e7a21143bb83d106da0ee42c1822b045e076c16b824d27660cf29fcc07b270e46f49fbd31d27eb48846bc441d8c0610729f9c07b270e070499953f18de6377a9e2c29927894fbe9f09349237a01ec9c39293034603a407280e100ca1b2c215842f088a492421893ef1bca375415093e701ad4fbe9f091bd00f64e1c94981a301ca019414c80d727ce35ac674803d25c94fb629f93eb876a4fa633e868709ed4f9e39f88330f8a0dac01b806507a24f041dc53e1a69211e423b8e810382496a9d2d24f1c454e869278d3e8f371e6c9d08ded037e4e929d0c79b01d24e8495a86471c1127b60c389eca74301ec9c3879b1b9e0a648de8d65063e31dc94981a301d2019436580d70e7a21143a887770fa24e846fa91e51bf64ef49e48e090c062f64129825108321bbc28a93d583ca078c9e7c62123414ef614c831f002a005c0ba841504a54e868de807b270e4a4c3cd8dcf0532068c03280d70e7e20cc3e280e901c21b2c9de8e0507ae4f3c1dc836b06e24e829e7c0e90b0616149e753bd8f3601ec9de8e090de638040e093a582ba34ea9b5c24307ae4b4603292d0a5531c641de41fd86d60df40fe83b6a44b4c9469b4e2ba3ca39a26bfc07b270e374c8de929301d2038403286cb0082077c00c824f06d6180c9b5479b80f64e1c07480e10daa1b2c36786d10c8e002c1b292a90f36)))) (q (q (ReplayFast.packedGroup 6 0x96c01480eb08fa37fc9ca8cf2a32705a419885cb134e4eec0d8809100ca035c39d88430e621bcc8c953f9807a02b29d8ccf319b233b466a83d50b2608cc9685193813a024403d86cb1bca095c12d825d006e07a42168da3086246dc02080ad19f5269e0b485131ce24ec46ed829b277606c40488065232605a42898e712762376c14d807b0e7e20cc3b5941d1c720d241a282d72852269c6de53b182d2144c73893bb03620244a1793f9276150be07c80ef1bf64e54677542d846e1c3aa15c6551bf54ec6032809b2512096c6de8029006e076c0f4829f1b2a035c11980410e7631b4421858327624bfaa14c065247608dc70c83551bf550763798e70a7f3039c07181690a2639c49dd81b1012201ec032928904b636f401981db03d20a7c6ca80d704661cfc419876b043a0b5c0ab834927020b7471c4169a82646cc0b48646911711a4032837111154cae032888b87aa0ee20b4c88b1cd239cc071848d1cb60dc41ea941d1c7e05a46ef93f926564a62a08d23b281e1c5a9fcc07b06920f544458e6906e211a403293f92821509e1aa8e22a7f339a423480fb012201943e288330e7e035c14b8dc3134f0bec9fc416980f60d2416b8e7301f60244032928904b6370c0ed81e91b3a08cc020807f0e4e210c382801902d205944d3541d9116123472d83d506e2038c23480fb012201940d793a11bbe0a64a0cc0d70e7e20cc3e294118772503e2c18642a7430194944825b1b8607a414e93a11b39502603287c50ed60ee41e88db51be2078411b821ea6874d0c06b488b8c8e222c289867d0d0e1234244941109ed222e8d9888aa7e7026c12d8029281d222ea0993f30532507428981b11116024403293811cce045c07d846d01ae1cec39e873f1086211441987dd0ea21ddc3e2876b02de50243258583284239549e48dbd05ba078411254099cce11b407d80e301ce037c2468e5507aa4f04a0c824ca7e7144c0d880910d9650249f9809d091200ac217541da3665072a12ccef0512508e130922ca81f1b54368809b04ae096c07581e9281d5076037888b27e60a64a098513036202440328e6701f611b406b873f10661f143b5941d0c96160ca108e55279216846de8e6d04764b12a10c46d283f01941ea83bca83b02442898e6701f606c4032846d01ae1cfc41987c50e7a21143bb87510e76210c3ee806f01c6037c2468e5507aa4f04126941902de506e00a83b6a78301940ed801703c20ee49e08dbca833060c36986d104ba506405f80c500b6116aa0cce6708da33bc0538541093d4fce28981b101225024a0693f3267550267338ddb08da026c944825b27b6076c0f49408a82f00ac075488ba826222aa0ac25f110d222e44593f982ba4e02445c16d02d64fe44458e3f26574c5471149a79ce6024423489a71bbe0a5c99549a79ce611a4205809102c21b5436986d1266a38049ca8cf508c2067421b89a69117024418f8ddf01364a24a06825b1b8639a40ed81e9053a36741198041111646cc739488b80ca03ec2348c6d01ae160c39e864b108a1234384888b1cb54fe603793f90a265044a09c4890c8d504671c93151c314fe6289816b01220c7c9fc8ce901364a2412d81db03d2503472a940908fe191aa07c1070519503604d825b006e1b2c244842ea813019472a8e671b7a365424680fb08da0a74119864b0b0631b29fcc31f02d64fce8d984770a26024403d86d30d961b449ed809d091210ac217803706d60df4232809f27e64fe412d8162a7f3024407d83d524d94fce14980eb04b604146e753db80ca376c73380f701364a2412d83d51b7a07a414e8d952743035c119804126871cfc395807ea4e333d49248e72a37b33ec9248e7a881b38fc71e8ce70a264d0a0b1cddf19b6377428992491bb501ee07b807b237a03a43658163081a35b48f293c927f148c66ad8e43022e1e6e18f8174881b10340b191bd00f64e1c94981a301d2019436593a10386070467f93490f3649c48f293f324621d44422873d2562035a918c17102e6045c18f8d428f374d249d081c102c603a4365879b2462479495852319cc64a5c237818726051e6ea04934901d201ec0b193a1038633fc0e0840d0f3646f49c392930346037403286cb01ae1cf442287510eee1f4491893db23ca0574a05cd431a9a4ef420e53db9c660c7c9ed5409a7e64e8603d938727424d24074816319fe128c14d879b280f493c6e853a1a69201ec3cd8163274210348de93872526068c03280d7280e493c0df8d3ea80f1cf442287d10eee1d4494981a30d96501c0b98171002a501418f8e331c86479420e8e38a80f068c06e80e10d96060ca029231280e38cc8f28185030e38e468a8ce70c06015c20d84310181501e365831f27b62f648f293c78de64f1a918ce4324620c7c12e817500260932a02cdd327cf4edc6ef47458e8a035a9eac31f0c06144c28a93bd04a2094c20c8c810dde4f529c0cd530a263532692ce810a2648aa206c16300f603a43658d250386070467f840d24e247949e492b182ba4a566ad84751a9949c60e092b099ff33fc14c829b1c664f247214cffa70e374c6eb93c9278910362068d250382070c0b191bd00f64e1c94981a301d2019436580d70e7a21143a8877719fe47949e493f324e205bc009811704a64a546ad52719a4a4fcc0e1853f063e4f9a67fcd491bae) (q (ReplayFast.packedGroup 6 0x9740ed81e909ca1cfc419876b0e76210c3b182a100ca31ec6fa8d93046e01041058209043e087430b82bd0b1551161508091035e019406b873f10661dac3e283b5243e36f497f8dfb046e087c00b83bea43f024403280d706e2103c66a8daa9b6b15746e04cd581361cf442287090e76210c393809100ca096c010803303b607a46be8041047a006403f811507a234244138db4881f0dc403280d70e7e20cc3e2921e82cb026c048806501ae058c9c2939504ae096c12e81db02ca139472a873d108a1c2439d88430e6202440328d9319da010420741658122019406b873d108a1c2439d88430e62335402094431b7a33641b88164a88701942c9823318d9335639e88450e121cec4218731012201946ca8cd506e200f40b2c16501514f561508091035e019406b873f10661f146ed8da72882375c27a93d4a8830194960543f82c64d64738943f252e13d492d543f9bca026c9448dcb0662172c0d7809100ca035c39f88330f8a50d473184f5081a356aa1ac07b0d960dc4a1a83d51cf650ee2409336a86b01941db54318e7e20cc3b58de501364a246e583310b9601ec03293d10466077412d821d005200cc16b82dd02ae356aa16d42d1caa11a48d98e58a85b11c423591b31ccd4f6e149829d1b554f562068d36a74301946dc8dd71bea026c12d823703b6087a938c55d1bb9151e8d993da881b045c0b4c2dd2545058e3658169081a151c8f28e5b02c649c47268e3f034a1c3e740870f053611e4048806503c24f942c9942d18d939369388091035e0c7c726527181de03ec9384e4d9d020a6c36591e51cb611e404e806501ae1cec42187311c9a380432a8e73249211f468c8cf49c9b1b2c8f28e4d1d02396c23c829b00ca035c39f88330f8a4e84038873d108a1ddc03d942f1ce64f5499585830456076c31b8252a7ab0a6c00b862904a54e867408e5b08f201946e185930779058e0b4840d1d021b2c2a391e51cb611e404e80911bbe4a246e1829f0b26058c9ea8e3f035e4e820b1c1630a8d4e8604e92891b86393436591e51cb64e84968942d846e3802726c6cb23ca396c1e883d51c9a46b473953a18d96479472d809d00f64e84a1783d51ce5151e07b8546a84f16145f354099b863a04342867d1cb64e962e189a78b262f9a2a3c169081a3a047348475134e38fc9ea8ddf0c06151c387cdc3274a002a2a3c169081a3a049ea8ddf012205849f28e01046e1c3c2a38a7ea7cb01eca138344a7ab024403d806501364a246e1825b06920a7c0ed81e905ae3674119821d0ede1ffc3a19193834a035a4d3c169081a3a0423a809100ca06bc15080d70e7a21143a887770fa2269c9c393d51bbd269e0b4840d1d0211d404881af00ca0a8406b873d108a1ddc6e189a71bbe180c18f81e104a5269e2068dc302d23a0423a8091035e019415080d7134e380432a91931ce516462ff91a08b1716442c591a0a43f164c1df51939c0208dc04d807b00ca096c9f981db08fe31b42c98e5a934f026c39e88450e121cec4218731081a0244032939504ae096c67a825d03b600f4207d3f90152103c0b2c1650031103607b919302d2269c9f2921f1c860a6c04e93bb0362024403286cb01ae1cec42187312812002c6f686551c7a50b42064d1984c23462a04c169277602440d89193134e4f9490f8e430536019406b873f10661f1439d88430fba01eca17943f28115086313941ea81338f49278e1ea43f06c404894090532508437993bb0532019406b873f10661f1439d88430fba1cc436591e51cc6382490f809d0d9646f473d942d84c211f468ccd1927f15086379807b285e4eec03280d70e7e20cc3e2873b10861f7436591e51cc6487c73d540981de03ec37991bca7cb03dc8c981692862390c14d86cb134e479404e93bb0362024403280d70e761cfc42188330e621daca1d942d284250d492491ad08fa10ac217843106d650242c993e4a8434eec04881b11c860a6c03280d70e7e20cc3e294410b265082a20cdb1253f4a7c6d7542d9c8636e4a168df4a87705a49dd80910362464ca188e430536019406b873f10661dac3e2873b10861f7436589a723ca01eca17943b287f1b2c8f2807b243e50f6719834506aa384aa1dd4351cb150e603d93b19b624ec41a2543785ae0d22a17c09d0d9650baa1ac29b00f601946e08e3d03c2164c1a482d7044950c60b489a7232606c4048831f0de650c2a19c37d020a1192a18d43101de03ec8de54319b96078414c86cb23ca02749dd806501ae1cec39e873f1086211441987270fba1ddc3e2824d286238249db826106fa33ec227842ca8631b2c8f28e63013a4eec03d921f1cf650be23e810d282f505c217521f80ca0f5404e86cb0a820edc24f836b086210b28c9c6cb134e479403d867d0d0e464c90f93871ba64c561a482fb09ed487e90f81692326390c4d3807b02c64c542e58295053e0d146d593b186aa36ba98ac6cb013a096c01b842d086210bc23e81e904ae097433e91e50d0a170c9dd81b10122019406b873b10861cc49fc93b1017a4b5e314862f25be059c51c4e438946390a90fd193134e05a49dd81b1012201946f28da71ba60a7c0b192d70e9201ec1a482d7243e34dc98a8dd0a76f01946e58e631c12394c11b804307a201fa8c9c9a702d2058c8c99387276d058e04e807b01da03e407780fb02c6) (ReplayFast.packedGroup 6 0x390c23c8acb287236d48c9c7c510661cfc8c94db588f20ed4365807b0aaa01946da836b06e2517c97f8c6b0779517e365943d813a10baa1cc29b053e172c1a28da71b820d5404d810d24be03aa6dac4790d9601ec2aa8065077e164c6da4acb83ca05943238e4308f21b2c0b1807b0aaa155c048806507aa50e42128acb287a0a6c8c94acb80ca05940b186cb00f615542ab81e5076a191c72183d52872109423c867d0d0a170c0488acb25bd50f61da86cb25fe164c04e842f1b4e00dc12d442588f20ed4365873b0e7e210c41987dd0f8a127c1db83bd08620dac21292fea8730f540f283b502ca191c72184790cfa1a142e1809100ca0dc41db87c510661cfca2c8acb82d6035c14f943882cb07940b1848b091e390c0b291bd159649a632a8df4959701ec0f28163091650f40b2c1e502c6123c721848b09021a1433e81651c7a49a46ff800b1b82170c2c98237159549a603d81e502c612040b28e3d068a0d5470f416583ca058c2478e4324d20594a2ec00b28b719546f6416582c6123c240926903ca390c0b2829b07aa121c245846701220194342867d0b864b24a1580d702d6516631792dea59301946fd8dbd25fe08dc964542b8e7e20cc3e293b187aa0194a15526983ca058c24393b124d238e49278e18a4d351649d881e502c6123c721816505360f5423380df01ce024403283710c06516c11581db04a649a43bc545b8b06222c3e182b7108a09743bb8250a8b34ec40b1848703ca01eca2c8e3906920bec9a0545988ce02440f28163091e390c0b2829b00ca05aca20c0d70e7e20cc3e283d528570dc41db53b183ca058c0b2848700f650ac9d88e39068a0d5470c53b182c6123c33e848b0d0a170c0f28e4300f6180c5f38593276150ae0f28163091e390c0b2829b090e119c048807b00ca05ac06b873f10661f143b5943903c2164c4458225286e38e20b2c163091e07940b2942b270e002c6e9542b82c6123c240816503ca390c243848b08ce1a1433e85c31796487c0b59407a5be164c32a8daaa43f4ac490f942aa5630a5414f8daa97974b4c6e7416583ca05949c394071ba505960f28163091e390c243848b0902119c04880650d0a19f42e192b118e62f240b293951b4e0a7ca208b130e3105960d2816497931b4c368809f086e11845e5863717914ac60f28467012201ec0b5816728b24ac40b293951ba60d141aa8dd082cb07940b1848f1c86121c2338cdb02ca3362a2cc1e502c6123c721848708ce376c6de8165853e0592958c03d06e210dc055873510661f1495841e581ee0792a2ac2dd274b180c5c151bd8902122c72c4c7d80e203aa2c5ce671cf6180c2c549ed9bca4e5467d40c78ea21ddc3e880c68b170ed4342867d274a37020f2c16300f61b2c2c5831f03ca102c8f284870aaa31f44f691c50c8e515431e922aa36f191c91549ed98fa058c0f2858b063e0a6423c846b13da121c32349ed813a1b2c0b18487085e0df403d8555085602440b086d50da6394c8db91bd1cf60f44250819d13d931f6365816300f6079424385550aae0274217837d06d610ac21891e50b160a640d7809100ca035c39d873f108620cc39887dd0f8a31f47238043238a37d4a2b930304c202b2a2bc3db093d471604e86cb085e0df4015842b0da250bc075810523894f0620684e91a9131f603292b1076e0f442ae8e4a83cb058c0f293c128a2058c0f293c108ce11d463e545586621b543678df506ca514e1a68bbaa7831b2c03d84670aaa11c423585f883cb162c14c81af02c6024403280d70e7a21143a887770fa207949e080c728a3139472a53c183ca4f040b1544fa5ea3542206c1af012210329e0c58f18fb191c638c4e51cc5163e245848f1cc507962c58299012206bc03280d70e7e20cc3e2873d108a1f443bb8751063e058c29f807b0d96513c0638c7d03ca1554635858f076d31ae1ea85f98aba399a2c7c7770122005c1b982530bf246920f2c58b053202440d7806501ae1cf442287510eee1f44a2780c70b1e01c439f88330f8a0c7c0b184811cce0f549e0824d04ba50ac0f1c0df056d031e18f8299035e024428a93bd0c061064129893504a210c4310801303be07940f1825d0dde05bc0c180a7234231ac6388059018d163ea278625076a162c14c8091035e019406b873d108a1f443bb8751063e1a1433e85c30b1e31ce97f92de8b1f189433e83b50d0a170c18f8299035e024428a93bd0c0610641298be704a218840f081e503c6163c63991a0a89f058ca2793591ce1513e2c58299012206bc03280d70e7e20cc3e2873d108a1ddc3a88163277a4ac4a25c07b00ca1b2ca1f8555077e160c32594458aba39eaa1fc481091e39ea958c0652889162e0d7816301221b2c2c5809d090e10bc01b92b104b6102c99d847928263792958c6cb090e0274217803704b61b2c243809d085e0dac20580652676512c3e288330e7e035ca0993c48b17058c9ac858b252e13d4958458ba87e0a840d781630122019406b873f10661f142c593871bb65124a26c4e51bad51269c3806506e25124a25c07b00ca1b2c2aa83b707aa49c2a24c4811bba51161ea83b68b1750fc1508091035e058c9ea8165288a511c2c58e5509ea10346a6458b82c606bc04894470a2a162aa23c4e51b71162e15080650b16035a3b1c34d055d162e04d825704b6))) (q (ReplayFast.packedGroup 6 0x2443658e81190650c418f81e117b205d41268bd70de2046c08c86150b1a46826c9c5471b26172c96393ef08fe39cc3798e7aa58f1a1433e83b50b86518c0d7809100ca035c39f88330ed6038c0b186cb28d2164c5eb831f06721bcc6ef92c7044951a60d7809100ca035c39e88450ea2058c3658e81190639eca18847d283a0c7c5ec81750bfa181437893cf823604648d04d93835e151c04880650912120c2468e671b8239641b8829d01ae1cfc41987c5281e0efa2a3d1b71b2636c42a38163279e191c72185f928cb1b2c342867d076a506e2c985c3280f18a462a53cf82c60244245848f090e38cc7218e390b260dc4445946b27831f0c992c8450fa1364e6c991b788ce11ac2378469236d364e2a38d930c8e172c2729324a763026c07553258c8e02440d7806501ae1cfc41987c5121e4f046dc4e47813a10aa487c06507aa243a6c9c1af0a8e0244032848b091e121c2e580d70e7e20cc3e28d931b724ec46de4d93812206bc03280d70e7a21143e887770e76210c39884870916038c0b18d9307aa163c72a8e470836105c30180092649364e04881af00ca035c39e88450fa21ddc3a8873b10861c9c247848b090e058c9e78e551c8e364c20b53cf812206bc03280d70e7e20cc3e2873d108a1d440b193cf063e506c0ba53cf812206bc03280d70e7e20cc3e2943127aa164c9c292d1111608cc6ca45478926058c04880650d96151c9e7946d280e38fc6d88e33036201cc8f28e390c8e172c72180d70e761cf442188450e4e1d443e8946b06d6005ca3483cb28c951b6365846d08d24a92a03d3cf0a8e191c2e593ef012206bc032940701ad51961e4858300fa31b2a03c6cb23ca1cf442287d102c60244a03946525521074a3354658d96479439e88450fa2058c048946528614f7603280d70e76210c393807f000e31b29e7c54702c6024403286cb01c6119c9ee8e3f18f238cc0d891e5091a38e42e58e4301ae1cec39e8843108a1cc43a887770fa251ac0048015002e0ddc1bc817528da374c1908603049e106c37693cea8db4e5412b8ce704ba10dc056546b883a105c6e98437272a339aa34c6cb23ca38e40b1809100ca1b4c368836b001200541b7807f02e238bc11d8233030639046c583e700c21e7c23083aca8cf1bcc73454658de639a46ef8417272a10dc67a53dd8a8e01940b193dd08ce02440d785cb01ae51749f7946308ce103437984ed1aa5517639e88450eee1d440d78091245650c49de945ca8c7370ca30c6f31b95517639e88450fa21d440d7846701be038c0b18091245650c420b831f086210cc21b81731ca633ec0c1805b0181501e39e88450ea206bc0b18091002a05d40b8831f2862124c36986cb0d9e158c0e794038c5231329f7ce5b0de6398a9eec1af08ce038c0488489091a39546dc829d01ae1cec39e8843108a1cc43a887770fa2391c20b8009277a4c966eb939504ae33b412e80ac9c8f0a7406f80e3012210c421984371c8e33b49ca805b1bae4f740614d93835e02440328009277a01fc6eb8233270a364a2a3c09100ca11ac1ea85470c8e172c9f78e3f03624c929f7c5470c8e172c1ea846b012201940d7932581ae1cfc41987c5121d4b7e6d3939519b14aa624986cf0da6158c0b186cb1d0250c431cc5590c71243e1da83b7077a0dac1b8945f25fe39c22a3c3d508d6024403285471c7e36c40d8890f1c86172c2c992a8921f11ac0b1809100ca122471c8371121e2f16a07888a921f1f0c3e2884510661f4439f841701ae10dc14b87cb99ce4e546e9454788d60ed4249809100ca06bc2a385cb0922035c39f88330f8a1cf442287510e76210c3ee81af01c60f5423581630122019436583b706d60054216940302e1151e24481af01c60f54235809100ca109406b8299053a151c6d38371272a095c1db8cd904ba1f2c21b890f27f11096032873d0e7e211441987510f8a05941db41e5835e038c04880330222047412d817502e20c7c9f74165835e058c048801506e205d418f854682c703dc0f284250d96058c03d81650aaa15742728e589597191c72141e583ca05940b1807b084a2f143238e4308de4e1c0488acb06920b5c17d81a509ca375c6a4829b26492f16212816300f607945e28e431596464c2729268a3271a2433e834506920d542748306959710940b181e50bf31394719442582c61b2c03d81650aaa07942fc84252326191c0058acaa32710942fc816503ca058c0488065178a390c23c8db52562464a725c59325bd2f160b286469597157471e44258bf205940f284250c8e5174721442587aa11ac2fc86cb02c601ec0b285550aae079404880650c8e390c9588acb02d6035ca158424959719f41da86850b86501a2fcc3b50d96058c03d81650aaa07940488065159647145e286471c864a5c938829b034a035c2fc86031c9550e617d83489c970dc4038807b00ca1cf439f884510661f443e28419076e0efc21883cb07a2160c1158021005e00dc63e810d1c9613e41d55271a70e1b2c9388554978b2b2c03d86cb02c605942aa91c5270e0794048846b0c8e390c5e28e391bb60d2414d82d705f606949928d4c978b0794032816502c61b2c03d85550aae0f543238e4308d602441b883b70f821f1442188330fba1cfc24f84110c6a035c0b584ff17892b2e0b281e502c6024403d80650c8e) (q (ReplayFast.packedGroup 6 0x1bcc075810d1cf504661bb8547270e024403281190bf24f8406b870f1c7a120471f470f8e7a21143e883770bf2151c9c3816301224dec7268481090e50fc2c68e668bf3123c2418e7282330ddc2a3938702c6024403d80650bf24f8406b873d108a1f4408c811b9ba638f4721942f0b1a38e208cc09100ca035c39e88450eee1d4406f83770a8e01c40b186cb25ea0c7c5ec93b302ea1bcc3788e530026046c08c8c831cf646b4126941d0c2a18148d045f981221b2c24484831cce38f463f91931bb90de618f8e1886ef06941bb854700f61c3a1bbc3790a8e35fc1bb864718e217e471f4c71a70e058c03d86cb18f2155463891c5289a0c7c5ec860328a131e63658e5b1bbe3a048f2831f248639a21bbc09100ca0de42a38d7f19fe035c39e88450fa24e1c0b186cb1a7e384c63c8dd31c8638cc8f283771c7135fe1bc8547270e058c048807b00ca1b2c1ea8d7f0c8e4f8406b873d108a1f443cd8dd31c8638fc2c68555238a38e23cdc73f10661f1439e88450fa21d442a3938702c6024403d80650d9639342aa91c5076e4a9c00a879a9c9b058c0488e811bbe39342c68e689aff0de42a3938700e2058c04880650d9634fc9f080d70e7a21143e88e131ba6390c2c68e39013a35fa709c53f0de64aa269fc3790c8d1f4e21b895c86f3151c03d83790e1f0d2492782fb1a7d1bb62468e128b1b0dc420e44358e1e377a1d1c48f09ed0de61d18379035e25cc2458e3286f30e8c2a393870b1a4f840b1809100ca1b2c06b873d108a1f443e98c791ba638cc72191e5091638e471f83778c0651ac5ec841b06ee0de419086ed086a46823e9c547270e16349f0809100ca035c1d181630d96517437987d3063e2f063148bd88fa7377c2458dd6874716342a38163012201941ea83a3035e06b44b98e431a86121c71c837128d61f4c41987c517810e8e2a393870b1a4f840b1809100ca035c1d1873d108a1f449958e3f1c86121c71c837128d54cae2a393870b1a4f84048806501ae1d0440f87ab0e7e20cc3e2873d108a1ddc3a883a301be01c40b1937b063e05d400a8013265609342c1825d27f54dee9c38ddf090e4a9e39f88330f8a4e1ca248dda87470f542c685470122019406b873f10661f141d193ed17834a9c70643a38122019406b873d108a1d4424983b50a7e12441ea80df01c6151c03881630d964bd418f93b3178205cc0ba86f31ca6060c088811506fa34b4216805f0746050a97ac6f328614a9e03882ef045e160c1de458d8a8e4e1c0b1809100ca1b2c2478489091a25cc2c68e3318f6375c72d8e5523270c7c14c8e1997b2035c2fe86050de21cf44228751279e05d24b9c1af036238fa125c4930da61b3c2ac856304951636244848f0926151c9c381630122019436986cf0ac6059406b824b0ab238fc14c8dde84971b2c5e98c4d04960cec6e94165a81e1cfc41987c50e7a21143a8888b2656059471c454780f61a2433e8547068a0d241aa83070b1a119c4b9864709464eec23c847525ea50bc94b84f51cd125ce235919328d916362a3807b068a0d5492f81630d96163495389731b820434a17864701d636f4251809b12ee180c6d349738a8e058c2c692a70c8e128c03d834506aa497c36589731c26387c8f2810d1c3203ac04d89770c0637424b9d2a70b1a151c03d834506aa497c0b186cb0d0a19f41da86470946170c2c98e1f12e6043407552a78b1a151c03d919306624dec565458da54e151c03d834506aa1634709847f1c3d16362a3807b068a0d546d7867d0b1a1a141da85c30a8e128c0b186cb258d4a9e95385470b1a128c03d834506aa4dec2728e12a6f7124c36986cf0ac64f940b186cb0ab2500a953c58d07aa151c251807b068a0d549538dae9897124c36986cb0d9e158c6e18559189a18dc62552a780f6151c1a2835501220a7c9bd458d80f6151c1a283550906163470f4d93a54e035a2c6c547034a123403d834506aa384c2a3807b068a0d542c68dae99c70a5c91d458d8a8e122403d834506aa02442c68297281e38641b8888b00f60d141aa816301221f0c42287d1082e10dc6e8939519c5163603d834905ae019406b873f10661f143b5940f2656005c11245478a8e163471e810d02c601ec3658d930c8e390c7158e3300e647949f1ce3901d64a56365809b27c625da715ce4328ca36c26c9c5470b1a38f46d881630d961a1433e847f090638cc2e1862ba58e390a2c6c54702c61b2c344867d0b1a119c6c986471c564f1c8f284f506164a54638931105ba18aa9e3c6cb08ce01ec2aa855d1cb138ae365846700f6155423c94449b271b2c98393bb1d0211e423a8e2b27dd16360d78547012201942c68d930c8e172c06b873f10661f149e38db5288e16342a38d93035e0244032807b0c8e172c06b873f10661f149e38db50d96155429f840d0aba513a9e3c6cb00f651142aa4d9382c61b2c342867d0902122c247943f237a506c6e0458d9b26191ca3181af012201942a38d930c8e172c06b81630d9616341da91e5280e51a418f93c717b151a6039807b0de639cc6ef810d2761501e0d7809100ca035c39e88450fa21ddc3a881630d9639eca18922b021a0c7c0f093bd082e248c0b9824d0862029c0c1825d018a33ea2c6c5cb02c61b2c342867d0b864fbc2c692c78b26501a2c6c73d108a1ddc3a881af02c6) (ReplayFast.packedGroup 6 0x4646ff862509062b2a1bcc1190dda0de408c8ded035e024403286ed1c120a8406b873f10661f1439e88450fa205946ff807b0d962ba49c38c6b28763932574ce091bfe320c2408db48ddb04640b291b31bfd05968db8164884b0c7c16e8b7c874708dc21243778d964aca0b2c11906ee0e8c005923f0caa059231ec237253d05960b2811906ee0e8c005923f24d22f2c048816100ca36ac31e80d703622ba427a8e008c7b01ec032873d0e7e211441987d10ed618f46e7809b04b60d246c181db05ae08cc10e463d8d9647946fd81630122180c20e841b15760dbc11d84991be238141f38c1687470e8c32a83770c7a4e1c9f0809100ca058c0b283a3178206bc06b873d108a1f443bb87510e76210c39381610dd918f61bb83a317820e8c32a83770b9605941d1863d1b9629de276840d1ab5243e048806501ae1cfc419876b02c608dc91b821d05ae4ee2376d22b1bca4e8c9de8a770932105a31ec6551cc50e8e08c837702ca0de66f68df51c121394638437782ca01ec1bc834906ee191c17586ec86ef04641bb864700f60d2416b809100ca123c2468db91cb608dc14881b1266a035c9948dd686f3059408c81630122019436583a30c7a4e1c3238c03091e1224246897318f6395472d8e3306f2375a31ec1650746191c08c809100ca123c24689731b7238cc14e823701ae1cfc419876b281e36e403292c527410e8e08c83779bea123432341658232058c36586850cfa0ed41bb8165001648fc2e18655258e36aa0b2c11906ee058c0b293870c7a31cc1bb8165270e058c08c83a282cb04641bb8165012201942e5890f01ae06bca2d8e42921f1cfc41987c5121d320e6f68c7f9c1231c63798e0086ef191c0b2c11902c60ddc9c38165001618f46388c73835e2f02638c16302320ddc9c3816500160e8e31e93e107aa024403280d70e761cf442188450e4e1d443bb83a314ee0c7c5e0c6551c8529de0b1809100ca05d4002801300fe0aa4126463d8d964e245e08e088747373c32a8de482cb0ddc03d848f02ca25cca1c929882cb123c1bb83b500f619f4343931509120464048806502ca12241bb938707aa0e8a1bbc3d5076a124c08c81630d961a1433e83770b862f2c53b81af0362390c32a8ded1b56380431e8593090e315430192c88c7b01946d58d830c7a164c119871694ef04641bb8bcb012201ec03280d714ee1cfc419876b18e20d2491f82d7265e4a7a638c11906ee2f2c53b82470122019406b83b50cfa1a142e183d502c631fc6418c711b8636c46e58487063e50ac6394c83876a19f434285c30d9636ac9c48e090b262f5a63fc24702322f2c6358c7128c236c2638c09100ca035c39e88450ea21cec421872702c6058411b93dd00fe164c0028e43274605d2635cded0de638225e5c5cb256248fa53bc6d10daa0464071849306ee2f1412b825b03d20a3401b83b50122019406b873b0e7e210c41987270f8a29dc5e58491243e50d47384bcb876a1b2c216844f0caa4eda5e2cbcb1bc929de6d58d831c120774a21437787aa046403d8065091e0ddc06881b112e6370c7008345069208dc1a582d70a8e50446ef454781c6096c12b81db04ba49fa1bbc1190a8e091c1bb870fa4ba0a5c6d543778a8e01ec1bb834905ae0d14244809100ca035c39f88330ed61c3ca148dbc8e1f024403294408a8f0ddc24480e307aa046404880650a8e096c0f4870f14ee0a446de8d7d008208f403f872710861f045e24a77823201946d58dfb1b060dc4020823300fe1c9c42187c1076d1c3e07183d500f60d141a5854704ae0974244806501ae1cfc41987c50ed618f432192370b0608dc4458dbc8c7b01ec1a482d701c636ac6c18233256d151e6e78da7052208dca0793dc884b0c7c53b43778912038c1ea8119012201942a3842504b607a41bb8db11bda362c148823700824d0a1bbc3d50232024403293db06ed151e2448119012201940b2d3cd02ca035a212c4890747046404880651b9e374c1498377884a035a08cc16300f61b2c2a38071270e046423383770e1e191c9dd8c6b1c8611d41d1810d01d618f44bb4c6ba776058c63c84e5278d1c3e1bb8467076a11c423b83a3285e191c94b43a38d9639cc73391c50aa90dde23386cb08d611bc234946d245615549e491c51ca904660d283770a8e4e1c038816302c201ec36a86d30d9604641d1834905f631ac32384a326661c3c086942f01d6025c4bb819d0c0621e40c38cee98d71c3c23f933c8e1f05746a843a382320ddc2a3938700e2058c03d811b0c8e31ac638870f074531ae71e8e43021a50bc9f1470f8d961c3a1d1d3311bc9046e8de811b074610d43cdc6f318f110d671e847f1c650e8e08d8e7b08fe398a08dc483091a396208cc3770a8e4e1c048807b02320d2416b82fb0236191c251879b022e4fb421a927105364a8a08dc1190a8e01ec1a482fb06ee4e1c0b1809100ca046c25193ed086a12042438ddd1cce0a6c1d1479b8232151c03d834905f60ddc9c38163012201946a88d37285e0a6c6a683a381ae1634992873c82370ed433e8687074504661bb8547270e058c048807b00ca1b2c08c864727c2035c39e873f108a20cc3e887c5023631fc3cd8e4d0aaa47149538c6b06e21634a254c7f812201942a3938706ee046432393e101ae01c40b1807b0d964bd4387c31f1246))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0628b87908e35a4365809900f62c160c0811f02b634520b1c1630c8d2ba636986cb0da2026404b809d19a211843e98d7082c746cc062867d0d0e123c2468ae902c605a60b48d7295d3031424680e300f61b2c55ccd6d247206046a4811f1243056c68e4163818a123c24684890cfa1a1c0b18d7102d348e427b416382d24e1c062848f02ca119c07380e301ee01ec365816324720604019811f0456160c08d8299121f34dc21ac15b1a15058e0b49387018a123c0b2846701ee358c14c816282d3031424781650912119c07180f700f61b2c4878dbd086a35c414e809302d1243e062848f02ca119c071807b0d96243c0c0803304b6248414c8a77853a369a490c371012a0f5407b806524d5243e062848f02ca119c07b8d5f053a058a3a1c09924ca0604013811f0e8603aa0b4d2390302353408881688e8704140d0463da4de1c9a1d1c0c500f61b2c6b683a31bad10d6062807b0d9635c46ed83a3a57206020b2c1b3036e354c91c8d7482c7503c08dc065012a1c6444540c581ee031208ccdb11c861b2c342867d0b8638cc2c98c54818b058c08c80c502ca046c251800b06ee4c4411b83a282cb031408c81630daa1b2c367843502360ddc31e80c502364eec0b286cb26c6390c71f91e508f24f1a31ec31f06ca18ae1a68bb48a8f4ee45c34435818a059408c81630daa1b2c344867d0d9e046c9dd837707da11e423a93cb01364a2420d93c706ca479427a830b1c7210761a68b8688371b2c95243ed8daa1b2c3678e431bca026c9448dcb06ca08dc1a68a8686ef4ad4704411ba60e031608c816306ee031408d84a3001618f41d1c6cb0c522aea1bcc065046e151a08dc0c502ca01ec1a4837702360a3c1bc91b305ae02446e082fb1aa2045c0d692a286f30ddc08d828f00f603141a482d702ca0244032823724761dbc3ff874301ae06c42fc864682370ddc0b280c5236601ec1a482d7068a0d2c0328ddd01364a24926825b1b8209740ed8237052249fa062c37702ca04640b1809100ca1b2c0d28379270e300c06b873d108a1d443bb87d107460fb4487811b1c7a390c71991e51c724a54301841d0836005400b843102e2093c0c1825d04c2339c08380c48237046c60181a501221b2c18f8bd9124605d40b984350026045408b8183049a0974130825f260618aca0586f30c0631e427a8e54921f0fb41d18165034a0244032837702320de49c38c0301ae1cf442287d10e76210c39881630d96243c71e8e430b1a38e404e924908fa3464673490f87da0e8c0b281a5012201941bb811906f24e1c60180d70e7e20cc3e2873d108a1ddc3a881630d960c7c5ec892302ea05cc00a8013022a060c126825d04c2097c21a862b0f3718dc1df462b9a5a33ec6d1805d0c5510d63658bd90c5239ea1f6c379270e37441bc93871ba606941bb81191806058c36a86cf07da4ee41b28b8687db4e1c04882d705de48921d1c165034a0244032837702320de49c38c0301ae1cf442287770ea20e8c1f68e3d0906192c9e485830b4638cc9b58e4087db05940b180910d960c7c491817502e6004c08a8183049a0974130825f2366348c6798d990c8e017406f80be87474e1c6ee84830c964f242c185a31bae4dac6f1437982ca06941bb81630122019436583a30b96035c39e873f108a20cc3a887770fa21dac1bc83ed086a38f47198db11c86479411b8e39258a10742c1836f07c638ba21ac16302ca091c08d85cb034a0244365831f17b205d4009824d04c24c0c21a86eda626372a21ac1a50122058c18f817502221b2c490807b00ca08dc91d92c505ae18bc0ab923087db0de40b2811900f60fb471e843527e6374a1f6c37907460fb46e59447121d0fb61bc81a5012201941d185cb06ee058c11b86ed07da18bc53b8e628ddb0de41d181631bca4cec20593d50f350fb604d80d70e76210c3c18d9318da0b5c0ed93b904b20974157437982ca069404880650746172c06b873f10661dac39e88450eee1d4439d88430e4e0ddc0b183b507da0de4376831f1b62390c11b859325891bb633e86850b8604640b180910d962f64491817502e62f5c0098115030618dc1268d2d276e0974130805f19f618ae08380be86f319f41d18685076a170c0b186cb06f218ac6d8437982c605941d183ed034a024403285cb01ae1cfc41987c506ee0de46e58da70dda36d4487c6f31b851bb623e8cd506e236f21bcc163023205941d183ed0cfa1a141da85c3034a024403285cb01ae1cfc419876b06ee01ec11b837927e60ed43658de5265a164c19c8bd686f3058c0b283a307da069404880650b96035c39e88450fa20ddc07184810dda096c1bc82568ddb37949988e4c87db19f434283b50b861b2c6e092c71cf50e8e0d283ed074604649e6837702c6024403286cb01ae1cf442287510eee1bb46d8831f124605d40b980130306093412e826104be33649788d7c8ddb1cfc419876b0906019411b936887470ddc0b281630d9637041d18e3c87db46cc1bb81651b82377471e829d0136096c12b81af06f3076c12e890e86ef059408c816300f61b2c6ff83790dda38240058dab157237d41bb847f27e6373c3018abb047638141f6807d182d2ae60058dab1c121b5436586850cfa1b441da85930b8631545eb8ab90466360c1238603049237ec582924905111bb61bc833102ca) (q (ReplayFast.packedGroup 6 0xe8c6b1834905ae033c3b786470c861ffc241848d0b061f246b9888b1ad9002ea09800a85bf1bb403d816301ee10d437683ed03fa1b2c8f28163018a0194342867d1abe35b46b2823705220b7c25185c308f2164c5e888a726690fb6376816307da01ec21ac34905d603146b343ed81ee0fb2207d36726be0d5418343ed82c601ec36586890cfa0fb41a28349081e026491c8181060e00cc1aa825b0e1e4cca207c16300f60d140628d5f05224dbc6b243ed8dda07f40b18331018a35946b88d5f07da119c23a8aca87db08dc0628d71012a058c03d806501ae4cd439f8d6310661dac97e834883fb058c062807b0d1219f41a2834906aa4de41834163818a058c5c3416988ce11c49e48e3282c7058c0b483ed270e0b64a0981a90d96479404e80c500f619f434381fd086a35b20fec6cb23ca027403d867d0d0e12d420780c500ca07f225ac0c500ca48e40fecd65252635e407c847901ae1cfc41987c5096a07f4a2f44b5818a35e46b2847d25390fb60d486cb02d2479404e80c500f62ae40b181690d96479404e807b0cfa1a1c1f68435a472103e0c08035085e121c27b43eda7b60b7c20580c500ca35e46b28d5f25f611e407c82371796517c1be8d6b07a24f7438b800f043d0b7e36591e5018a01ec0328489281a517c01a837d242635ac6b28d6d1abe358c02183d101f208dc03f872710861d9c9b4416982d20b7c9c383a30d96026403d8181023e48e4639816905be4e1c1d186cb013201ec0c0811f2472031498e938708690b7e0d4816302d2103c2e587c10d96026403d8181023e48e463981690b96058c20787c124721a2433e830b018a4c7425a824705be0ddc23a841307d90b7e9b086cb013201ec0c0811f01ee48e466a850f05be025403280d70e7e20cc3b5873b10861cc412e80c5263a08dc91b8627277231b41118411000e077416e80ad1a6609dc66744b58e8612d23e0c0c51af235946b88d6d1abe025423a87c10366059427a8d2e8f8308dc07c80c5263a01943e08d2f05ba189c6c947c1818a13d45d4440f82d2103c9c387c1074510d648784350c06320a487ccef1ab5211e6fd8dcf0c063822207c16302d2172c20786ed80f64a02207c3b5252e03146bc8d711abe06a404a80c51aca03e4207450f9a76056c687442b8a1e468216fcd3502b634220b4c1690c8d0b669e68c031b9d05a60b1848f02d248e433e8687091a13da0b4c0c5091e059424180f7091a119c0328d651ae235cc6b68293012a51020b1c0c500f61b2c0b18d69108e0264582416382c601ec36986cb0da205a416c93870b1e1bb41d18493013a10ac217943318f90b660b480c500f61b2c16c82df013a47942178d6d006a060216fc2d902c6172c0b4807b0b1e0b7a3e0c6cb013201ec0c0811f247212d463987438d96026403d8181023e48e4062931d0c06243a25ac6cb013201ec0c0811f2472335216fc0c5263a01946b68d791abe35c41d1809508ea4e149ca84e51aba33440b281dd046603bc3138c6c85b3058c2e58169018a01ec03286cb0e86102c04e842b085e10c401b803506d60df49098d6b1af2357c97d804307a211e41df87c10f861f2442188450ffe1ee4384876f07360e6412d80c5263a184c2b48c6f00ca4a4c6b181e1258a4cbc00c823b04660b7c16c84b525e51d0e03d81630b964a041da9297018a01946bc8d5f1ae20e8c2c98371270a0efc6ae87c903ba08cc3ff876f043d163e36a86d30d961d0a1d1c0c527ed05a60b180c50746163c0b28169270e4f140738163270e1bb491c86cb01c601ec0c080330222119c11482d7124250bc07b8d511bba024c9514921818a4c74999925b0c064d02376c0c5263a01ec6b98d79285e48820b4c0c50746163c071816300f61b2c0b486ed24720604019811f04b631c48f2942f1cb11bb66b9847f1ad9163e07180c5263a01ec3658481287e121c6b98e670302180c019825b1bb905a633e83b50746031403d86870b1e50bc0b4458f818a05940b185cb01c601ec365858f24720604019811f04b631c22c7c46701c6031498e8d791abe35c49108095270a4e5412d8d5d19a2076c07794428747039c0718163018a01ec36586ed074605942c79387278a305c91c81810066047c1158921270e0314249931d092216a463d8cd50c0619447364c7b9bca19446f1458f818a1bb41d1816502c6172c63d43a381c6031498e858f09ca121c1d186031ca931ee071807b0d96305c91c81810066047c12d8c71124347944908d4898e3031498e890f19aa180c6394c1781f6119c07180c5263a01943658d6d1af247949108d71270a4e5412b80951aba334412e80d7008210dc97180ac8ddb039c0718163018a4c7403d86cb182e48e40c08033023e096c9e286ed0456160c638848719e631ea638c16318e2305a376c0e30d9601ec0c0803304b6047c91c80c5263a31c424386ed19e706cc6ad8d4d19df180c69b46eda78a031498e8c7b18d61bb42c98cd59ab6320e0ad8d2c98f703ec233811b18e735340ad8d1e98e348e49f54c6b9bca164c6d34c1781f6119c062931d00ca35e41508c17270e4a4c910848702ca035c39f88330f8a508260bc0c51af20a841ea80fb08ce4c746af8593182e48845e5c4871795305e0628065270a4e546ae8cd104664b625e5c0c5175235e25e0c0d70e7e20cc3e2941e82c7) (ReplayFast.packedGroup 6 0x123406f809b04b6002c064858f1955032604880c92366028404d825704ba096c9ca93852596191ca1680df0b1e1bc2388d4010e691bc60058165196d163e0148425804202020b2c00b193632ec64b8c87053a011c21b80f501a34e4c05640a18d0a19f405080c90bf206bc0d689731c7236c46e98e431a8613d430185c31c6604642c9816b17cd03260648d6926b20592064d35912e50286949800b019203442fc84250b1e02846558e391c86042430184e5019f002c65583b500e61b2c6a2874307de0214028804f25b62c1c51540a18d1219f418580cf063e02846de8d4d1ce201a40f0811705ba2e0c31b874d0449028618f86890cfa0c2c06786cb0856042405086f117b2243c30182dd1b951bc618f842b0212028427286ed8a264e0416e8dc281430c7c36588f711f22df45c18413121e180c20a81171b960784206814f0e961d2440f88330e221dec3a98019049a05bc01d80a104ba060c05f8cfa8b1f109406885f90cfa002c34285c30b1e32ac71c8db11c66390c03681090b26180c37681188b1f19f406886850b8610942fc868901920c2c18f858f1b7a353473892ff05ba2e022c7c42501a217e418f86890cfa032418580cf25264fa421586f10902163a378c10900da1b2c2aa84ff011118e616e8d491ab6243c4d3458f863e1b2c2c78bd916fa180c3788dca8b1f0c7c2159297259618e43788dcb0b1e3702378d2cb03c20b746a48d511ab6243c2c980ff267d18e606f80e70cfa1a142e186d30da22e0c5c086030822372c7318b7b0b12118422d8e85009e46e2215c00b19363244a2a8cc6884b03442fc86890cfa03241858dd31bb6369c69b8de505ba0e8c27293f08837013c04243a39bca31d436586850cfa375c2e18c6b17022e8c5d782df863a145437785ff0bee4682068c6890cfa0324185800b0da61b448d983a3042e35a46b88c931abe34bc6b9806d02120b74068848d01d6025c16f8ae886371bc418d842a874703241d180d100e60ed424684e523661a2433e830b0da61b2c368841b021203ac04b8461084a38e46a28e3d0fa6339a212c6cb063e23e44918935123a4e0420882dd1b79106e344867d0616002c3658c9b192232ac5208424874746cc344867d0616002c36986cb0da2327c6e98ddb1b4e34dc036810905ba034424680eb012e244448282df88c2104447f40d18cfa1a1c9ae40c981a203242fc863909ea0ed41d18109019e1b2c20d8e391a8a390c301874307de4b7416f8a2b030e339a3a1ce3f0da61b2c36785631c7a1564626441b89ea0ed42fc92930e861d9c379841a8ecf0c7c27a83b5029a1b2c23a8603125e2f6428980c7108a1cf406b80f101fe33d4a2783ef05bd1d0e18f84f5076a04243658d25096a0fbc96e82df0e1f27cc0c38cfa896b3a0436986cf096918e633e86850b860e8c084806f0c7238e46d88e331c8638ac2c986030ddb2f9c0b38a3925b6020231cc67d0d0a170c18f86391b7a39547258e708c7313a4217c31f085e180c3799408885f19f434285c30da61b3c7318e810a2610bc1f684b58ac612d473d45f9a7ea085a2c7c0ff0a1f4e3406344b58d9618e221ac55917a510be365831f0de62f5c6e585891d090fb620285ee8747002c36586850cfa326c6558cb7198e0c7c3018bd9148213d42e189a7196503268d980cf074635cc07f80c90c8d0e8e32391b301a2033c24780c906f20fb41d180ff0bf10fb607f8e6687470c7c36786d30ac61b2c28981d517a50de607f8e3c83fb002c07f8cba81a3376c0688de508ea369c034800b193e042403780cf252607f406b80f11032336a16fc04f021201bc04241fd9bca11d46d380690e7e20cc3e2940509ea375c1b88c6b077d022e02a808a81a301bc3238ddb236637742348da700d2002c64f80cf2526123c24680d101ae03d466d81e5809e495a068cddb1bae0dc46b18ddf0a2611a40058c9f25261cf442287d1082e10cc21b8dd519b6015492b40cf819e0a6414b8db0819f29dc6e940c9891a4b2c247846723664a4c06b873d0e7e1d044228833103e1d443b587ab0192033c06841638a26388a068c0df0571033e24780df00de002c06782d701a2058c64940d181be01bc00580d11956058e040801f02ad034606f806f0016055c00f81e501022902067c34b091a4b2c06893d7019e357a068c48d259636c4067c1e1281e0892064c741103e1ff42338ddb1ac637746ef80c58a2601ee2ac8548801701ec0b182df018a0d2417d80c90016363c1f684870b1d002e06480c50016058a064c163018a01ec1a482eb068a1b5436783690192058c062807b06920bec9c3858f096a0fb424784a28193058c062807b06920bec9c382df25364d641d140c580f61b2c067809d018a060401a842f090e0fb2062c0cf013a07f416f80c901a2058c062807b0d96357c6b284351ac60d141a4825b06960b5c01b8379085d10d60fe80c51aca357c11b86cb019e47946b6840b05be034c06480d102c64c7403286850cfa504c25185c325f629f452792c524f21c5c92483d51ae5033e03d86cb019e02640c0803304b6033c91c8163086a128c25ac2df018a4c745898603263d10d69ac83eda4720b7c0ae81ab1aa5033e0fe82df019203440b180c500f601946af8d65046e033c04d924d04b609741a2834903b64a12067c237018a35c416f816300f6))) (q (ReplayFast.packedGroup 6 0x1a2433e86d108c206740b284e906160fb20b2c6d30d961b3c2b18165063e10bc28989f317a607445da41658d9e1b4c2b18dcf19b6377c6ee8437069a15645f640c9a7b606bc048800b193632ec64f8ca300d2040423480d70e82207c3d580c88233060c0b740c9863e06bc00583a3069a4f5c16e84e91921028605080e1034603246b48d711abe0254034829d269217e46bc9385272a095c12d84751aba334412e8021008e046407880d08233002c6498439086e35ac8d78d72819302840d180e100161a1433e8091019204646558db100d2477c31c85cb1c864d8c0b28dd30f964e1412d8d8b006e269c2dd8e412362161c11a8e3d01ea31b20b2c1190c724d8c72185cb014236c48ef8e39001632ac06481a301ba0394301816507de106c034800b1956024467380f101ae1cf44228777010a093c02982631b1505960508119019236c471c86391c86180c33e93630b96477c034800b195602440d180e901ba039407086d30d0a1b441bc80d70e7a21143bb824f04ba059402780c31242116c2dd837b07d20f220b2ce3d1c721b5436986d119ce11840ce8437030e285208cc0c90142038400586890d0a19f431c8119196e36f473881650616353416e83c11bb6096c01b89a70b7639b48d886511ccd0f06738831f0c522e0a0b2c639023239c428780a0823318e42e580c90142038436a86d30d121a1433e83c1061604649c2939504b6067401b8165086a024400586cb193632446638c97190e01a416e8475008e061c07889e925ca10444f141658142038408c825b006e095c12e9395270a19f431c80c90122068c07480e50d0a05944d385bb07e60f2208cc0a10d1219f41e0830b0c72172c06480dd01ca10ac08c83ef08361a2433e830b08561b54369819d0c6e0c7c378860313f21c3e5ef8b068de3372c67d8d5b05ba061c4ee46378d96379463a8da719b634dc16e818713c6277416f89e8823310ac06e80e50d0a19f41f6804f124216ec31b831f28b21a1433e85bb0da21b4c6e58d5b1d0a0b745c0811908b617441f48b78886b269c2dd91b0878318e406483b50142037407081c107821d241f792dd0de20084027825b08691bc606e80e5010910d636593e7063e10d463c86f30e1d10d62898d2519ea180c0c389f8878302840e086390b9603241da81a301c21d240aa83c1012210d418f84b51d0231e473984750c06031c07f88450e7a24bc06b44b58a261bcc25a4639a692028231bcddd1b4e34dc23480ff08190fb636a86d30da211840ce8637063e046431c82dd1b820fb466c46399aa20fb466746379bba369c66d8d37086e061c16e89de886b1b3c36985630d9637746748ddf0ab22e7c19c8bd2885f33d473983ed830e10dc4f743a38d9e1b4c2b1800b0d96290465f8435197504663658b8316fa10445bd40c98122028407492cb0c8e4a5c0648e391b62390c71991df06e2164c1d18d43022e04643018dd30f964e146c580470de1046633e8db101d2191c7218e330b26002c65586850b861b54369811917ce059c51c8bdf03350e8e6d880e90c8e390c71985930cfa1a142e186d50da61b2c0a693c30a2604643018dd30f964e540c3819d1451032633e80a101d2191c34285c30d1218dc06480a101d2191c2e5867d0d0a170c94b92cb0122068c07086d50da61a24217830b0e960e8c1239385272a095c12d819d04ba076c31c83ed1b7234d496f8d7d06e2045c0c3804701e2006438880a887db002c16e8c911a9234cc66783ed0b2603c46ab823518d918e600587c10c7236e464d858507da371a31cc7c10c720fb498447c18d962e045d1816713cd18e60058cb3190e164c0c389e6874719f434285c308560e8c1f686391b72369c6e3831f0c06509a3a5c67d0d0a170c00586d50da61b2c6638dcb1ab6398c1f682dd1d0a16245c08ba32746059c9ca819d13cd032633e80a101d2191c34285c30d12032431bcdbd1ce24bfc287830b1a9a0b743148bae8a1f0704a3340c9814203a432385cb0cfa1a142e19297259602440d186cb0d1210bc18580c9013e4e5431b83a30c724b7c6e0831f0c0603fc2878bd88c730b7431c831f1a6d0e8e1d1831f274910ae0058c9f063e10aa31bd2970122372c6ad8e7b05ba045c07f92a2819319f434285c3252e4b2c36a86d30da211840ce80c90c6e370466c84371792061c19c89de8c6f1b4436984610fa618dc3e040c99b96356c73d8cfb01920b7421b831f16f510be05080e90c8e03840e08749085e0f04a0240c9812239ec4f693d1086e03d402392e48143032400580a119250f063a5825a819303241e046f180321c2442287c325790f060058cab01430424050809b0b1e096a064c0910192028404d825b0052095c12e9395270a06bc37888f7078224724d3c10900520084490c3f5010924760058165196d23de086847f01d50f06050809b04b600a43788021021203ac1e0808482cb002c6638475193601a40b247d385ba3544667833917911f0636587c1174518de2c98e5919da10dc31b8b988f832ebc2088b968de302440d786f08e9b0c7437791a08de3032494b92cb0142026c12d802904ae09749ca93850e9a1d9c3a586f08ecf04343a9c48101d51d3606480a10136096c3a4874b8212163a3a4c00b198e1d0e3798cbe8193028404d825b0016191c06f80c90b1e324a064c0a10c8e) (q (ReplayFast.packedGroup 6 0x151c91b825d0c4e09640ed8c6c882735e494e8d6486ef35a46af82170d1219f41bb8471082635b4388841c86ef03f40d48069012a035c39f88330f8a0ddc8d98d7286ef123c32d86411aee160c2d092bd1ad9059605080c91ad21b3c36a83651aca0d340058c9302ca46cc2fc8d7901360ddc3298d768a8f002c649810b046208e46ae91c31aed05966ba800b192601b46b882170da61b2c36786d11ae6158c2ac8bf308222fb40f28460819303240508e39012206940b293630a8e37b407e8db100d20a4406b873d108a1ddc721800b195601b412b810b080a162c0428dd3003a0dda2c5c291001632ac03681e10c06093c12f82611b16496467345479c8637b428ac6531c810dde085806d0daa1b4420291c3010a0084027828d04b1095e7218ded0caa38f20b2cdb126b20592126c06d00a602120b2d1b3034a02446f680fd00d20a4471f847301ae1d0440f87fd0a2601ec71e40c98192028436a86890cfa1b3c1b28165049a37ec738834d283a39a40e0830b0bed09360b280e10d9e1b54050836501920ddc0e0858b04ae093413b825d0d1219f4185854727b606bc0488515069a03f49b884130b2217de31493708b23372c6d18069046248da28ac6890cfa0c2c6d58c771c124eac28a8629171514562a385150b224dc22c5c6890cfa0c2c36786d506ca4f6c2c58547035e02441a680fd26e2104c487806701ae1d0440f87ab0bee180c2068da68bef06bc6e58de505ba4f5a2c5c84727124ea21bbc0a101920ddc63f44358d962ed45dd8513063b180c7404165814203249ed81af0122002c3658165196e36f46fd8e71069a03f418e941d1cd209340278103086a119c315431d9bf60d3473886cf0daa0d946ed831f0c522eea0b2c0a10192059418e83770b1609322c8c5ff0bee1d345bb458ba7b6002c365858b1936013c08184351b96120498c458b81fa0d340d780910d96162c23a8591009e040c21a862b80d2026c240825704ba09dc32a9237046236622c8c1af012203f4034847501ae1cfc41987c50016103464884f5258232ca2c5c34d035e024400586cb198e013c081843500d2026ca1f825704ba09dc91982311b450dde05080c906ee172c3a443778d9e1b541b286d3033a0dda1e0d287160d0dde365834d06ee1bcc6408cf505bf061c4ff89eb05be281a1bbc6cb1d0233ec289818713fd0c769ed8dab06ee38243798e010e9601a40d7809119be03c406b873f10661f142068d3b09ea4b0a126c09b0daa1b4493a825682cb1b3c36a80a106ca03249ed81af01220f0431c86ed00da059404b810301d6119c240848b25960c7418f858b0c6e1cf442287510eee093400981e102ea031c6e5424d8206013c04b86d30da20934129825d0c06030c22d91bb0cb63a1218ed2d31bc9059605080c90d9e1b541b283c10da61b44144819d063a1f4c31c86cf0daa02841b293db0d96059424085550aae18aa2c5c58b1cb10c7636a86d105121b2c6f28c7519b60d340c389ff137227ac50385150c2a0c7437785908ddb002c6638c9f0c060c7ca2943c1a7b61b2c344867d108e36ac6e7938906ee38244978bd917761bcc19b80c717163804422830b0ed213d49978df48193032404d825b03d2095c12e80a127b606bc04883c11b7a37ec6ca806904620d3407e93468783028406493490da21b5404d825704b607a414681db006600a412e93db035e024400593070782123c0758103136e328a1e0c6cf0daa0d949ed81af01221b4c36589a7136e040c0758483091a158c96586ed1b820f046e146ed812206bc9ed842f0e7e20cc3b586cf0daa0d94344867d13ba0c2c2a385130dda3674118821c93bb02440d793db085e1cfc419876b281e089416b8156936f002c64d80fd264201a41a69236934f002c36986cb0d9e328c70081030a2603ac24185631bfe15645f9833517a503269a480c8923b0fbc04247d3a8463362064c0a10192376c18f800b196e37ec36a86cb0d9e0d941a687c10206013c3e5848f086b155403684348f971b2c5da800b196e01b47348541086a2eda3e0cddb1bf61b5436894248193032424186cb266e18e23a5c00b0b96328a388c4f5061518ae03486d50da61b44144819d0e221d2c3e0831f0c561b4c368834d245a2eec980841100a62ec48d784628f83002ca118c868e970c7c034809100161b2c6518cdf00da042c0788187136e27e44f982630822104c9728045255d1c460d780910d96373c66d818701e60d340ec8a0713fe1d84209935a8de31d0406b46398d9e1b5405083650856172c287c6d50da61b44144819d0a1e0c7c31c862b0a26508c67a462b8d9618aa31cc6cb19be38040c3851313e5143e3658dcf19b6377c0c3834d0a2627fa215c00b0d96327c6518a41063e18aa064c42b1b4e0c7c0508dab019201b436a86cb0d9e0d940b28103009e0d345da85130a1e370a31bc4692619020e1e580828b97013c036925688570284064806d27b61b5436586cf06ca0594081804f0856143e2478555086b13fc041442b820601a40d7809107da0c7c0f0842f0e7a21143a88777049a0974970842b030605cc0b78117270110be2178dff1ce603f49d6442f88d203fc06b442b809e040c04b86d30da24b8406192dd07fa116a1f6c6cf0da6158c3658dcf1bbe37741e0c34d0a2615645f941658d9e1b5405083650da6) (ReplayFast.packedGroup 6 0x86c62584031b81092e342867d0b7624842e141e584b2085c041817d03c9058e12c8217010605f41a481c3158e1b5436986cb033a092c0b1870f1455058e04183490386058a125c00b1482092a16cd357010509660be8083158e0d240748dd10c06191c91f41e58692070c563816282fb020c12c925f05b204240be809b084a096a0bec2d9010619f43448259060e497c34281e502fa0b7c27a93590b860ddc251431d8d964b5c18e4377842e1b54369819d02121b2c9438b0725ae28aa18ec62f18a90b7e10b86d50da60674084925f0d964a1c583816314550796041925f03c905f6041867d0d12096418381bf24be1b5436986cb0d0a1b440ce817d09ea4d642e184a30bf2180c6d38cdb1bae061c2c9888114521d9c2088461142505f636a86d30106067416c810904b2497c36786d102fa35d42fc8cd1236611846b985630ab210dc1e08a1082fb020c16c825924be0b7c36a86d3033a0424365817d0a260f0443c417d81c6191c0be431b8f5a1f5a16fc08305b219f43448259060e06fc92f82df0106096492f82d902121b54369819d0d961b446e89287160e27cc12489bd02ca0a2a16fc10901d6119c04a85130822370c6ef8cf500d20a5c07892e50076020216cc16904b3020c12bc35514420d12125c00b042e1b5436986cb033a321c0c38a2a818b002c6498a41192e321c08b8047030e03c405481710e620286421874e8107020c05080c502d1032604780f304d2011c05440c780321c543b740a18106002c12580830016032405080c7270e1b3c36a83650106031491c800b194632441a6934d0016327c6518c690daa1b2c368934f023e321c144921304c22bdc57781bd15ce17f4302831b197d092e0628caa8193031465b40c7810648e4344867d06161b3c36a80a106ca0c3a062c0c5019201b436a86d30102495c06e80c6818b047c5ef92128143028404180c5001632ac064807123d1060608282b8818b028406281090106032438d417d863a377a067c0350761031605093870106002c65b8c9f018a331c23a8299001648e464880670352025406780d702b203c4646934f190d033e39e88450e12002c91c8c9100ce025404c86cb0de632fc0de84e503024aec6598111023e325c1b88c8d03be012c00c40c5835202549c3807101321b2c1bb91b3018a033c2c1864b045603a4019818082d3002c65340a18106028400581691955028604192390d1219f418580a102d347ac064c05101321b5436986cb26d9031e0d09264814305840be92390132002c64d8cb719220a740d482dd0142331c3018c9f04b600cc90981bd0e85028604a8069001646cc65d81fd08d2035c39f88330ed6503c11281db03c2096c64f4083810635c405093870bf20ddc6b6837108e235a46b18299252646cc0628d731aee0f4c03581a901fe5062062c5a30c85020e0509387252601c400586d50da2031c0418cab1c7237b46e980c51c86180c064810b02d202140288053009e4b6c1429301160e27020b4ce431bda002c65584050a2903260418e3901424e1c94980c704ae03168d98169034a37b407e938705b20ddc719806b01ae1d0440f87fd1c7a191c24780c51c7d020e36786d5018e0d9405093870016020c65b8dfb1bb61f041a6831f009e040c5dd87cb26b218a473840838d9e1b540638365014201c412c808306f2042c064831f0496247405080c70d9e1b541b2825901060de4064831f04960b7c12c831f049601c492b42df8daa4e1c3688289063e042c03886850cfa021420285b905be516436a86d105123824980922c85bf079c10840c982161b3c36a8365270e0b640388dcf1bca0d3406483ef083631d436a86d30d96067416f8cda81934e1c08580711bae0e8c02780c8874711d494981af1b9e03f403580d70e7e20cc3e28371069a1b54369819d19b6061c3cd8a0686f3028406386cf0daa0d9412c938701062f1418f824b06f201c404086cb01ba037c2aa84ff010d0de61f684b5063e38041a68434810746cc041424b8da61b2c3688051009e4b6c02a8b0708c627cc4fc841113dd020e0508377018e1b3c36a836504b206bc9c382d9252601c432380e301be03a4247850f07da0e8c4d3804f085e1cf439f884510661d443bb87c5277a190c9c38377074601c42c185a30106092c1dc8e590cb6397a12cd3870016328c21593590dd9031e06380a10016096465540c7818e002c65b8259014103262018084818f02840648259270e002c3658cc7193e11d4301831f17b2031c42287c306f232cc0059387193e0c7c30194590b52330c53f85db17c50de623a8371125e18bc1df40c9a6b20322125c47108d23962067c00b193e07f465d8cb319860a64234806b06e20f4c96740c981424e1c949807100161b2c4b980c9195638e46e98e3f021211cc289824b1c864f843018975019e38cc2c687d1108a1cf406b80f11032339a125ce3f08e64e1c8d983771c7a0de4719824b0ab201ac06b8741103e1ff42a440c98142032412c874888271c2c12940c981424e1c8d9825901910e8e36786d30ac601ac6eb8e5b1cb20c7c2ac892486ef12349e442598daa0594084938700e21b4415b88190515059602991ea8193002c64f831f074502860648d5f00d235c404a80a11ad24f6c6b282170daa1b3c1b281a9069a03f40b283770bf235e404d84750826)))) (q (q (ReplayFast.packedGroup 6 0x2c65b45ff801632ca2fec00b195d17e60058ca28bef002c64f45918016326a2c5c00b192d14560058c9086f3002c64643778016321a16cc00b192505f60058cc281af1164375408182fa0204872911920fa43fc0348291012207840d280fd05b23e6c1308187049e1ddc3be88450ffe1cf439b80d7015200ec01e804906f23cb216cd11920fa069487f809106ee3cb40af82d9200510763ba824e85b3047407e8e3700de055c0e0916505b2097412f858b21790b660f0829100d2093c3bb88450e7a035c08cc47709da4582040c17d0102046416c90711e2a37e486790f71f1e02440d7829d063e078407782530efa1ffc3ab818702de106c7f5825d04c6162c85442d985260b648358ed51ef641bc11b808f04c2078420e824e85b30a4c04882d90a2a3c346ec8f8b01f208dc01e834d030e057c9478fe704ba09a4850858b80ba138c277854783da085228ac069035e0244149806f063e0784217825302ae1ddc0e088450e7a10d407c80d70b1614542a3458b830e151e7d1847709da3e7a21ac293086a3a6228ac26108350b66048829321963bec16c8f86863b01bc9294119810205f408c90711e2a433c87b8091035e0c7c032829d03c2094c3bb877d108a1ffc39e875701ee035c0b78feb023a01bc0ab81c1224a11dc276911e82df024408a818502dd0466040817d023241bc8658f0d012206bc034823702be3f9c08e8057069a0a4c037815701ba0c74021850f904e440a212c45509510f0638186ea863b03e404b84ed09d24414884847701ae48dc39d825d1086030c393807f07aa0f44883845522050b7e414877e823302040be806f023201a418e8ed502be3f2c08e81570382422407480dd023a015c1a681a901f2024c14982df0306051c1e080d70e76210c3af81d90aae156484384fb09590f0623b84ed21090c760f0806901260a4c03781af063e094c3bc87770efa20cc42287ff0ed61cf43c2875707820c7408e81570382109407c823701ae4b141a6858301d206bc14982af0c7e09748f086490306461c2a28172884b07040d782931e8e03f406b847709da3cea1e0c29303c204540c281e4863b0a4c04981e1063e094c3bb88450e7a1de4419876b035e01a475680f9046e035c96284670b0618c4324901a8233024c149806f1df641ac07c81af063e057c7f1811d02ae03740e090ef078221143a8877704a60c7400981188783019439e80d7033311dc27690e8810305f4037808120e2433c87b8091035e0c7c14e81e104a61df43ff875706ee3e3c0cc818703ca04542128fea83330244088811d02de06247f5408182fa0a4c1e0808120de024407e834d06ee3e2c0c380878a1e021a0cbc1990dd2065a287c03b00a642841188269251d10965ef8156810f01a47c5906f01fa103a040c069052601bc04981e106ee10947bd80f304c206a41278777108a1cf43c280d707da08c411c90672116014c0408087096b042c1fa908708d6421221ac0f304c2061c20d442585260784217806f084a08c40ab80dd17be0204215805303ca04547ea442f822204740f2842b830e06147b444258526024c0f0831f04a61ddc422873d0ef220cc3b581af00d2087c2c1842504c203f406b862f08ce19247d344258526024c18f8253083b1ddc422878507d9106e049831f04a61df43ff873703ca001405443ed852603f43b141e5812606bc18f81e502dd0f0614990cb20d6024c0d7831f01fa0ddc7c38261030e09443be87ff0e6e1d5c1e04377809e01bc92b417d82fa0ddc872911920fa43fc8238069052202440d681e101fa172c7cd8261030e093c3bb877d108a1ffc39e873701ae02a401d804906f345740368087235e0fa48b1846b22c10dde1bb9071219e43dc81b8259812206bc18f811700d20a740f082dd04b10dde14985cb06ee01a41bc906f20663e2c0d7811705ba03cc1f690a100a6103e048806d0102021c08583fd07e6441c8819105087e012423592e487db01a40ee823127bd0de6149809303c20de48128f73035e0c7c079826104a61df43ff87370eae061c1e0c0a9000a05ba1bcc1e1012601a414981b305ba0de47bd80f304c2093c3bc8777106621143b5873d044a035c2c184670c7e0e8e324908c86f30b740d981e101260a4c18f82530eee21143d4834d27ad0dde14990cb20d640c47c38093035e0c7c08b826104a21df43ff8757030e05ba0bec17d1e5a0d9e0ae904682fb05f477d835f82ba40c218ec093012e094c12881df04ba4bbc84a417d80d20a740be82dd204a40dc7629033012206bc11b80f9063e078412987790eee20cc422876b0e7a087c06b858308ce18cc324905e85bf015c0a0417d82fa3b54125c15d204905f614e8069012206bc125831f03c2094c3bc8777106621143b587a924764f5c0be834b061d0b6618f80f9007a0984128877d0ffe1cdc9e9425984a64a843bc424ba066057478641e583ca094a10bc555097e149a0f2d28b0ea905f688982371e41058e1b386dd06bd031604186890cfa031491c840e818b020c04a86d50da605f41a492272452038407481a3037e070c0b19385272a493412d819d04ba008432384a3018a092c0f2831d042d0796041817d069203a43238e76818b002c0628c9082c705f412c816303ca020c56383490d962e940b4804f038648a4913808515760b64251824b18aa) (q (ReplayFast.packedGroup 6 0x1f6a419c58910630db41dc482d850211640614829837e0c7240fc2d704390a1e24680ea85070a1c3738282903b185c38d48198fba127a40bd1cf0afd1fb623b88aa81af35346a580d720b10d7e04087ed06bd20562ab850a8fdb436c07e81a5051e172c7c38261030e0e0484a80532446471c08590ed0fda3f8c9ce903100ce0ff41f990e721d2012421f846b01a11fb61e5815920620ff427483f321ce43bc874836d0fd90d7e77d90db02be3f8c9ce835e901f041c22a80c2901b0dec1d747fd80ae05043f2c03304291dae1ab8342892b098414780930fca001c20e4381808e077c1bfc0a9121a093a133c09304be077c20e42518c3246820b7c49500fd021e1c0837f0d210206041808105ae0944034816f010e446483890f71bee3e3c14c831f035e02440f082530ef21dec974932725220894353818701e205cc20d938b0a8a099c31f92190de918ce12e820e8a8f01448e343a383120c22043c16f04a2020c04083a321fe021c87d45438e7610d63b5855a810f3e2c1a6906f030e10d485080f31bb20a440438f0d046e00f40ae815f0fca40cc7f3825d05e6047402e814709aa151a043cf8b069a41bc0c380f301220a440434435852208c4079804704d21f921d1c251052205bc034808301020b5c04981e10a861de49d39327044a160c21a907d1ef603c40d488ab0c66119c1d1443584a2020c04082d703c20a440b785430ef24c9c10e8239046e08c49d387370ef64ed43fe84351e591ff640680f304c21ff485e9167030e014c054922300920ffc8ae480d8ffa3e6a2a1c24f0a8609847bd47618ec21cea3ffc76d23ae053a3d4c11d27b11b0e993870e8a87094c127831f04c23e6a0b7c2510106020416b85cb0a86446483890f71bf23c5414c831f03c2094c3bc877b264e4a449da821d0e2208cc11d9113069642a4893805902de3fac0ae9037023a051c0a083190a76064c36186eb0502083a2a1c5cb04a2020c04087a920de43fc7868091035e057c7f382d702ba40cc02b90ff069a03e411b8dd90522025c034808321f613a48848543043a076c0ee90a10ffe441423b923704ba47d22a1c34d0eda491493e874111561e0c23683ed0a86441c12e81d9020e060c05f48078d8e17ca402c4ed22091ea612882910b9601a4041808105ae024c0f087a91e5a41f411b80f902ba06940af870f208e400c3b4924525d222ac127825f217a015c71b8097010613a48b2847722c244c43ffc11d00de0bcc174814709aa1a440f6838700711ea60f0829105ae1ffc11b8ed5069a0c7c388825325d21ea23ffc1e101260a4403482d70e1e1da43b6924525d21d04129824f063e097c76a906701f2057c1a6815d03523f2c81288ab0ffe060c0ec854309d242223ffc11d00b2050219ec6b706050c2608a81e486030c04341830884a3020c04082d720d6439486590cf063e0a6419e8f8704c209443bd93b50ffb0d3438847f7822e053a19ed06b21ca06bc8658299063e433c041808105ae025c2e58efb02ba40c4037834d067a057c3d48fe325d2015c08e825304a2076c0ef825d0072487484a47ed812249b220ec28f0839106e14c841a8fcb023c94740d1811e03423edc06918d91f660348d928faf1a9495647d381e24b923e8c07323a9046e238811a8e2f01ac38b41e5853207923e7c09326f91f2e07d94568b1b02542c6440d853a10323e2c06b265d1f0623992bc8f7f01748f147bb80e624823dbc10910311ed603988f68f5b023c9fc47ab852e4bb23d3c00b148101fe032807e8afb1a542be457f8d2a15fa10ec069043902b604780ac849f024c1274171812205c20bac09102e90eee03583ba877301ac1dc40a9811e02a220cc09508310ede03583b6877f01ac1df43bd80d60ef20b9c09102e508860348220844b01a4112421f80d2087a111c0690445053e033814e882f025420b40ab811e02aa057c08f015d110624d844085a71a6416942d18d320b4216ac69905a9134634b84d0899f1a5c26744cd8d2e1332167c699059d094e049825289971a5c2654251812609422c0c6950b0115e634a85788af71a542bd479b80de4a1a3cbc83b10611e1641d880c8e37212c38d4019906600623c0c843275d1c1642187048eff210c3e7477d8f6e1ed23bbc7b70f4d1dd63db87968edf1edc3c0475d8f6e1d723b5c80710091d9640387f68ec7201c3f64761900e1f6a3adc8070eb51d5e414881c8eab20a440a475190521f623a7c829101d19c642b86708e9b215c40b474b8f5a1f923a4c7ad0f7d1d0e40f87fc8e83207c3b04709908a1c2239fc8450f751cf642287648d9b214c366473b90a21b3238dc8490d991c5642786cc8e1b21343664671905a19c200cc70d00311c2638480188e0b1c1400c4711863e06bc14c833c8e1f01a4671416f834a05ba385c69926c9109e04e84268187025c061422980e208a2214c09d085110b604e842c845b01c4116422b80e208aa117c071045d095604d82548a471b2c29145258d961492293c6cb0a4d14863658520879301cc1e4415780de055a044c06d0111030604b80c0817f025c05f44dd8d3a1372042c06d01091b2634d86c882f702640bd4179813205e20bfc09902fd14a63658528818b102c062425b8136096a377c00b26351bb602991be8c83042c8e146398016331a31bc00b197d18ae0058cba8c0b) (ReplayFast.packedGroup 6 0x13a416b84ed22a21c3c3f691448033035c00c90cf20e243dc7c7829703c2061c07883812152103c1bf8f14881f3e3c867829720e2061c0788381215202440348053238e488c085912307fa0fcc88e911f009210fc23587d28703098c1c0437f8c6605be01e80ef06fd006606b808106be01a414880fd003241bc7bd809303c2098412792e902de3f2c9ce9025034e4e2c207815d1da9103e148906f1ef607840b78fcb04c2093c3bc9327012603f4028840f10761072207c239238e488c25a908a82df03f40c580450d85006600c840f02dd125615f8322881f0a440f0840f007a1daa207c15f1ed24e740ae8f72803303f4148806900323e2c78684952066491c00f840e892b05647f38051081d031e21f80aa8033006401d8843105a031c0c380450092125411c9223109e4e7482e83ff2099213e80c83ff2011210e00c803b03c2069404880fd052201a40ac88431d323ab413081870092093c79992e9274e136c9c58737028e02bc016803508620eac1fb810f123a3d12421c03b01fa0a440638261030e0e0402484950472488c42191e707fa45ba421c4072181125607e826103c20a441278779264e125441dc70f04cf0d2c42140c7909e07840d2809101fa0a441338f8323ce471c9118fa502160fcc7d0883b1f3d00660f081a5012203f414880690ed63a640638f73248e007c08884e909da3e8c7cf847725aa00641b692411f39031e14881e10ed605647b48051018e213e11c9223080e3e92063c29103c21dac0ac8f6900a2045c048806904ce3e0c8f392231f4a0ff41f98f9d018e3e7a133c1e101fa0a4412f8267049e0d2c3bc91c7264e037438782d7068121361ff9222905b3a647628045273a3ab23b5c0fd030e1b0e130837e87c7136c1d7435fa0d60d7c86540d78102172c06b83e31e2918c601b821287c7057c0ae8feb273a40da1abc1ed04250a0623f84a684971b1c2fa40d78b96020406b8f0d02df057c7f3939d02ba40ca06bc5cb0c0a0204361806903c205bc08380d7046208dc11c8ee7196a3d2402c824b07c61efc0c986c706320d5c416427f850209fc37543e3820e065422b80c0849703f476a81a51dce016414780931d5a05647629247006613a42768f471e7611dc427821081af172c040824b02de041c07e84930d860204318885700ae4e740ae83e320ba1004363876b04ba02fc0618193032a035c3d5c35706311dae42287aa87c74e7402b810709260f8c12e80bf0186064c0ca845501ae41343b5804307ba21321f1c1e1051e093c3d587790b0616242e8872b20a601fc1f180432099215e0d280fd020e07841478093012e057c0ae8fbb00de06fc27484ed202e403c23b87db0b264d4c80d48458b0617ca0b7c6c30b96020442280dd02de08c411b8ee710ae3ab43df80b1041d24861ab86ea90af05649878ec482df172c040816f0495207e985921682df211436180810c62069407681e100d20a3c42b8057273a057482c816f2056248412e8925209a010c32d83db00fe417439386c724fa207c18a492589b61f940a3492183c20a3c049824f083a1de432d834b264e417410e86c705ae0c42487c0370759215e0d280ed00d20a3c049885702be05747dd84ed201e11ac1ea88538f021d14393939910a5215e0af9014908b1b0c0f08069051e024c2e580970102211411b8ed51e8a0694080891d10ad21162e58081108a092e76a815f1f964e7412548458d86020431881a501fa07840348093108a243c9ce815d20b21b1c0b7902b06320d2c319841c82df0a3c049825f0082093c3bc92e90e5605bc9c5490f834a03f4034828f0126025c0af815d202a3eec03788f709da1e043a2900f0e4e4e641ea885380fe00241db484f84ba230a422c845273a213c0ae905c909f4e740ae865b20b12116422815f203121160d280fd03c20a3c049809702be05747dd806f11ee13b43ed8589201d1ff63b8939907751b0e1af906a8c630d7c040863101ba040c0838f4501fa06940f08069051e024c36188ab248a50dc10e46c388da11ac7a384e51e7518c6040835f108a243c65a860500ae03f40d281e100d20a3c04989211e8a18c44559245274e087412782d704ba02fc0618193032a213a318c9211e8a4e747628117196a181402b828f124a3b9c3618193032a18c412e80c308b21bac429876a8c63119c31846c380ae078405f87fd04ba0b5c361824e924b119c12f86318f56160c31886491e95248604b81e100d20a3c049891d11564e9c127825d04be083c773491d88ce11b42358f471e76070c03980ea921f015c8e3490d89ea3b1247bc467202a11b499c9016908b03f40d28069051e024c42280dd0206041c7568f45030a056476282ed068213b4274834b1e763d1c23b8559246921160f0828f108a093c12e825f0b963ab4773815900b23b1405f80c305da14f40cd832d0685211604b80fd034a01a4147809325d24e9c9c585cb1d5a0564762806f037e13a44228f4708f63d2a42bc8ab274e215a440c0290419215e154824e8fdb49143f6484f88b2213a429c2d70ffe1c3a428c4db07651ff602c87fd0182052c140827f0a72213e3b586ea909b0b5c03f88890e1d212e395807e90931234423c37b07911b0e3618778905b20b4375484581d6119c24788ab03623d1a421c2d7061d031e2c4836d018e4b9a41dc58908d6))) (q (ReplayFast.packedGroup 6 0x24403491ef0f6e3f9c8e380891f160564025801f00aa40cc92384e92206100c1f990ff0d86441c14e843f0fa5020608c80f7023200644de8119033200640408173038a3c8408c80ed0a8d071614b81e123de074c0e28ec5273a0474796831f04a61dec9da871105ae055c07481c11e8e1bcc20741c5a3de09644ef8f2c82e707841848173080603b4042804f12e905ce03680ed0f6e10ac9cb89728103046400c89a7010203fc7a2411983320a5c0f08069012600640f2811902be057483b8fcb204a4e74274907d211206a40b9908709da421423b842e82e741dc0af8fcb02ba40949ce907d035213a4844829703c201a4049846d115649149d3824f04ba4ffc08e8d6f0016055c16b86b709c61c3c119832120cd04660f28199052e078403480930032106c128810d023207140b9939d22a213b40d5914508ee18ca0e2c4e902e705744ef903e823300640cc81e504a2106c14b81e100d2024c0d2825702e607141b39165023210be45593a7049e0974209441d8802201a209c10d056d0d9e128841b02e607140d281e100d2104c276934906ce11ec23b917c86cf45ec23c918685fb010403f4173834a002c14b81e100d2024c17e811d02ae0b5c35b8173082622ac71b9245274e138c387824f0466097485e832183da47d20b9c46702e604648b24173852e078418f817304a50bf60d2810d052e07840348367063e104c1298467274e1cdc0ae905b08ee414c3da83eb012e12a47b98431007a061c0554257834a00640cc81e504a20784034848104ae07041b3841302ba139482984790c8e417a12bc00b0aba12040868555042e14bc2554251852e07840348093085e094406e81a3037e070c0ae903f04ae22ac1aa84b484a310bc20d800b052e07840348093083a18fc08e939d02ae45448a78e151c2e0bdc17e84e3035611b42ac84ed0d2222ac96a8781228a15949d392cd0fba0f541de8595076e094c24f83730642094231fc29703c201a404981a502ba40fc12b88ab06aa247220ec4e9085e0a5c0f080690126069420e88ab274e093c12e815d24c240fa217c41b052e07840348093034a18fc06e842f03821de48b1916508da18ce45593a70c651de60f08069082613b4361c6c308da11dc8bc46c3a30611ac8bd442f883618fc0d281e100d20d9c21781c48b6316ac2d886908c7f0694005829703c201a404982a30c7e04740ab82d70d6e13a436191631c6a38dc8b2846d0ab244c445587810de20ba427184ed248a4e9c3ee87430d22458411282530a9215941ea87c50b2a162419085110f2e127c41286190cbd1b0e14b81e100d20c7c209825308ce05ce3bc877b264e4ed411287110b06073432481728c7f06940f0806906ce104c31f815d04ad18fe0f08367034a01a4217c413083b057482c846b09ca414a20dc29703c201a431f88f708361b0c0f0806902be18fc27484ed0839106e47b863f06aa06944168413085e07040af84670c8e106a47bc15f1fed20b60af9002885f0d2c037831f0826094c233877b276a1c4416b8157005a10bc08280ea8c7f05740af8fba82e70a5c0f08069063e06bc20982530ef21dec9939291044a05cc2a2863f230d1fb62b88690896b4e9c25a441da006405c80781af08ee104a20dd0032036405c0d7847b0825095e82c846d20b507960cc801903ca3c8476a8257021a106c9cb8f2c8837095c08681a503c201a420982591d8a107474c818727fa106a3b5c53b0dd510760378467021a025c20e42579e423d143b582571e591e7e06e83448ed706940f08069082611b42358f471e76096448643099d5a24bc0ac876b0611079600c81e5074704241c0c4030111079600c819923de0a5c0f281651f96419c0408f7b03160e020f2c165052e078403481e50b9610ac3cf41e582ca042403680930f6e471c215801d007607941d183550fda0acc0d2825d049e4ba49d3938b0e6e23dc05481591ee51e7e7ca838121690e8e7cd8381217907960f283a3022a0e047b44199803241ac4f48efb00ca03dc0af815d21b63f8c818939d09d2439487781990f3d0e161c383850d211e7e0d284130026077c3ea909503061e7c41647d581260a643ea49e9803247bc4f4441381260a6418f841293d300640b2909503be04248358fe3022a05640c290db206207943f690e493cf222410f49df86aa24924eec47f079126f64de8ed49383120420184ac937b02040788f7a9373051c4dbc53b0339269e07880ff1f4125d60788f9492e725cc08a81e501e23e6a4b9c0f11ed10c2679683091d5924be0c28eac8d8706fc3614925821a0ae21f3c3e7079124769d3824f04ba0ad242bc46d0f01213e03781bf01d5210e019814090770d6c375482d885620b40c38f72905b060c3d481871f050e8e7c183a31fa91dae762876b1e4112d625a82b28fdb491c00f91c68ed706fc1aa86c385da0d02319d3fd049d12d612e824e883b03ac0e08f4708f6103e3238f4a87d314e4375437f838647221afc36d076d020603687b6803300648898019010243ea0b7c087075d035e17e82f70d21020600c907706be0784148808104c2093c9d380f3012601a400c81a5030e1dac455816f00760124790913b2436453c235914507d2488a040c01920ee00647ca81a501fa024c1af829100d2006404085cb1e4208dc0af815d1fee40fc0df811d02ae) (q (ReplayFast.packedGroup 6 0x257c4b789830492104487d4bd7865a025c016801d0132051c0cf48e78d4a2f641968097013214ec0cf813111ce21f663b937284cb22dc0e7826490d3187c43e426597ae09923cac53d08c1099608c87950d4a1a4c04b809b10d247e441b878f0e361c2c13582651f11320e31089608f2b21ac196879498f7186c38d48b7917222dc63d4c819f8e061c7b048b7917222dc29d8533118d22de45b84f9118f21940e788c6916f1a4c04b8099065a067c0989195116e31fe41b878f26e531ee45b82c30d26230409c82d10eea21048ca4c7985a231de3ba884123f131d604b801d013600bc5d74c73812e026c583828298e31d3c3c94c6f97c6224a636c2bd026a0b42635c2bd05a12f66196809701322f6246ac61f12511e56349890911aa1e545c54c6990d2097400e802f0132085443e82071f8605648104c558d260ce48ce4c4d8f221c2a625c8370f1e1c2a08cc1190629305e2b4857a980721e44bb824917472e8c0c38ba3012e026c0c28f5c97cf038404e834901052f8e2f186ba97b314dc0ce49618c3e258208cc11917af0cb44dc4bc98bb615ea582c13905a2248e5e58bde8f2b025c04c81310272067c29d8902823313f408c42e5813a02642968bc8823321b417288f910d6235448182bf05a21e543b184cd013a12cc482811911c3073c48348d982322412436c86d026e04d4470486d90d204e443b42e585ca21dc0e7850112c90b96016801d028200bc11480d9238e2df4070809b01322364436886905860b443c687950f321d8c1728ea11d360b741a48ea685cb0b0c0ae8bd705ca199c26648d9960a236415e82d10f2a1d8c5ec809d0232248c5efc4b309992f660e7892697af3ec418f8fac960b00b400e814101c20d2419c8b0497a713345e8c2d117971dd43f749b9812e00b400e80991372065a5e4c4b90a4d2f1615c8282977716643484bb58d3223d25d4c6ff17512ec638a871f0cb90ca604d80990652358440f4baf84260a2a5d4c33912292e9638a874f0af12e8e04b809b01323dd40c58fc4883711c420d4b07803a00bc10948cd8c22186c4664b05812e02645828b06972f025c04c8f7703163f1a391c7231081242630f890897170afc8e64b87813a02645c1c4bf0a4d2e0637286e703392df601680e102ad2dee0c581851ef923de47b870c96ef26f42654b138dd20da235ec6930d792c1e7e4818b1ef12c160c281871ec52bde0f7822a95432abc550839315292bbe30a8249242e4c2c1914ae983ea07dc3484ae783ce08aa4efc9df065e0302382c06903ba1c121f3c37b07cd2b2e2c983bc957710a4a1e852f0fa52ae604a84730f0129f614e81b725a929de0dd81788d4f1a9c37b4a41a35a148c26b855f0a1528e62598518945715a42bf4a29886e10cc7b24a13855646aa4fcc65f132b1c7c41e498788d60f541b3c36707792606289841692e301740a34969a6fe02a249fc061042524ae030803891d715b435a869091970084042487f890a27e23fac4f909fe0eaa3dbc27d0f63041406147a5a3e61ec23cbc2490c5244023adc53d017a0682387c70f14ca176c5b7470f8bc6175c530460d84364352193c6ff0dd509be35086be8297047c0bc41458296007c0a2418d864e1d6c047826f10fe02440c6860d039e2602306c26f10fe1edc4ca85050e1e25a2193c797130e1a5439d426f84de25c43db8995064e1fd409c88ea864f13f44b4426f930e185c34a87b7132a14c4137869b0d96183437586ff127e0244049892b066a1b343bb832684df0244049832f119623ac49582bf06521e9416f861b04dd18364c386950c19281e08384aa93f30e0c1e449ed8af2206e3c2881a87671a6438a43a98752008c1d949e98e2a1c7c33049df820e030a4dec7630e75183630787a90c191ede4de88370f6d26f64c38617136f1a4c38d49a78fd2202c2bc866b0995182e308860a931f12e426e49758d6e13da4b9c6b706091ede35087b70d7524be3d191f326e5182e314860a923b20042ad490d8ca21bd228dc5410a351fd604880950c7e12cc3fa88f78fd61332453c6a123f120b609f84dc900b12e429047d3897e148a137c08f01260cb4197893f11960aac13747c1827606323dbc5e3114d1ea63ab87148f2f185c4c3477ba42e0afc98583288ef30afc194473783d20952306c98f130e0254049860c8e234ddc8fc470f827623aa361c83923f118362b4860c8c7f12cc28e463380d21f24966924525aa003c10f45958a7a1c8419680eb0a1f025c0ce44b58dce1ba422d442f8a5e149a215c7330f85106e1b883d7081f0ee41b3c63d00fd0c8603387c123b2053a184c18b0151096602180f904860f7403f42578a6e0682129c551097e1482128c1b9024a05e20f2c62308c5071602a91ba82e706e40ab4119897e14ac2a58520810303d4024843f0159012e0bc9263025a148200cc0190102432c0258f0d02be057487d8fe72066047408c823304764284885805d0f521b1c5718319028e0d6c4db411989d244249ce90ff053a03dc83781a5012201a40b98f8b007a061c08c9107021a13b488284770f021cc49fe80a8823313a4884846d02324d0a0ccc72700fd05ce08e84e922124e7487f829d01ee41bc0d2809100d213b488284770f021c9c0b9807f00822b8c850417380ae0f44287411987aa2012025d06f21f60594850810900da) (ReplayFast.packedGroup 6 0x1b475583cd1d512f5e037806d17ad251e013801b028e01bc036894711ba04e45d78ea499270f541ed913899231c9c93783b6885710ac0554c8d8056006c1d7489b8a06226a626c6b1061a028a44dc85b189a01bc44d83d500da0f4c76583cd1e7200ac00d83af09b6320e0ac8eb2913701cc0368c831e8217940368073004e006c44784fd028e226c09c8eaa990701cc03783df18df057482b4c698d5e1b22626cc6900e201bc013801b09fa251c46e8147027231347d74c6980e201b4013801b09fa251c46e8147027231340ae8ea0989b237444b806d003600a44a88213040a3a7c11d8fd8980731c41674be78c8e17025ebcbaf1d4a01bc0368bd382b23afa5d7c15d02be3ed242dc50310b51ffe3ff822497533b1c0ac8eae92db009c00d814690b713f4013801b129e216c4b681471ff125b6037806d1e46056c820485b8d8e25b45d48baf112d1be6037806d1d92056475844358df210d442d485d869e1df442e494d84623c5a3adc32f0eb524ee4a681d712752ed60ae815f1f792ebe4478073004e006c44d8147027240441eb901c9753225c039806d0056006c79e8f4f079e3cd427e83ae92db006c014821312d92e5e06d82b896fb3f447ec82431d3d23260ff820511912bbe48f813911ad27b629886ea92df2f2c9b9496d80e201b44b6896f13cf425c11d8ee892df01c4036823504823bf24b6c07100da3d3c87882332185259611b82332145258600b83be92bf08cc7a7495d803600a4109495b8c8a24724a7c0e701b612b24a5c6e3175d252620380889273471c0108228922b0a443ed47178e2e087a488c1dd12130a7c10f484b893e212c3f04907809e2312482c0552481240e8e983c891ff12341e448fd86fa109a0c4c115031205c247cc1f1045123d628981748fef06b43fb48e780ce06d445548e189820e2434848df852e089246cc05f09b60ec246ac18f029523360d9814e918f14bc20f8252918b040c04248c1823e484245fc48911770e2421448b98e2a1d5c30348b7916e04d409c8a1c916f275409b8b58910b2214433813910e9221609b813511bd21e6038822b005e03aa43bc837101615e2438c6a30d7521ae25b86b70d2121a638091dc90cb0144911485f8ad215e2412c6670cd22f4a3b0c5370ac51d4625f852110fe13da322c6170bb20e544d3463f90461982221c7150ea2110a316c6170c5215a44f6860688831d842204627865e188c05e8288819f007c06743ab8d3231321b0cef521ae0f4486c42c782320b1c1b086af058d0d8605185030bdd0b1e2f682c702320d8445480e3115e1914313915a86c30b1c08c80e3013a026c1b090fd22a619144c8860322b50d86163811901c61914017822906c20eac8ad45178f0a20921d5c62712210d8610d90e0858f04642e282c706c2028c1d589970ba622ca1b0c2c706c20eae2f185cf11510d8616383610d5e22ca1b0c5e50ba6265c2818954858f0b1c35682df05890ca61e185be858f0b1c16fc5d70bc6228a163c1190b8a028c162c8b30bb62632108c6ad01471bfc36440198032028c49c88f90d4a31bc34988bb11aa4dda052c9e700fd028e00c88f902321bfc20a85010d5e1b24051892d125222ec06c801d005e224c15b82110552080410d90908147249c45d80e301b2007401785e91126246c15b84ad125208441548201093a42aa00cc0190a02029405180e301c2026c46883490c8e2f5c4cd40198146006408c80a505860b144cd88d1176a185412482e512f61c54577832905be0cc45d48167110a0cb41b082a311ea2634103826c858b028c00c88d1014a25b44cd869705860ce4577426584d23e2200cc11901c6036404b8031003a1bfc00c862d09fa1abc16385030d92099425383ab058a25944a7896f12be12cc1c884cb1f221f9c3f88517086e44f2162c1190dfe140c00c862d09fa00c400e86af0d9209941d580e301b2129c163832d0d362f9c432885f058a22fc4b0863f12b9217e45e894b10be18fe259863e90cb23044a4895b10be125c2ad88011c361c6a42fc60f234e320a31fc697012e026439d8763032e04c4266462d89fa0064316887b0a0621dc34b886510d2150c24e88708c5b0464016801d058e050c5cb8167039e25ba00cc2c702322df4316863f003225bc0e788788033105404e809901360064016801d0a2613f40a18b9718d2219231fc63f09fa231c124802d003a050c5d1854110f518fe016801d118a13f40a18c028c5b0cb437f811901c203641a482b706c1099629e8264882b00bc1144265813a025c132840107f61172132c0e301b2027404b8031003a0ebc256845c814b028c08c8915014a099448282c78dfe04640708b870dd2321a132c4fd11c221ac45c8903065a241c07180d90062007428188fd04ca14f447f84a707560b1624b83912279099634b8909012e02640cf8131137a2f7a052c119014a2f644358167191a22e2052c09d11b1028e08c8b7d013a22dc13288e7119a21ac4838c9111b2240c484869302ce12cc90b87f10e9a18fc28c847302ce242442f8097011a026c04c8911049210547ba90230652028c05281b50cda0b1c16286090e1218b49c54c9185ca24140b38c8d813602648368249122123363528693119a1c42643c34906c531de8cb86f697af0ce43cb48e797b2241c4738bd9013a026c5eb853d0a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c76a497f80c604c45eb442581ce036c212496d84d202a2440c88107b60f748bf4881a2d20f7c8b544d587ba39121b9c06302be0dca0c8c0e5004e06440bc440f803622021bac83b05650dce039806d00c601bc170c1591d8502fe0c580be85b7024c0f08708817f03c405540638796039c06d8063095a02fa15dc539096e137205fc37305b601cc03680bf1e3e3c741e68f22817f0b6c1b980bf00e601b415d8f311e7a0f647a042bb992e3ce41e68f4e817f0aec29f806f06e60b6c4ca8063079601cc36391cb09aa0b82031c37506e60b6c15d83cb00e601b40d5840f02d232947528f1f1e3a11dc1e6836d1e46157c4b680631d2602fc66c40638e72039c06d806d00c6009c04780f100921d1414e84a91e3610c40558183030e29dc767496d80da01cc78f847701ce4e641df85830b261924794440f86ea0dcc16d82bb079601cc036897f197e25b47988eab081e3d0429f8c6e99b3158466c86ea881f01cc03685ff07960f6479e8561081e3a5c66c86eb017f338c05f440f80da01cc1ec8f3d0ac217fc0d583cb01e2012466f840f0dd5337e07380db00e601b40318029095210c4311844904aa3cec7858473052e034413082b71e2525b627c896c99b3039c06d8459095125b616d8373079601b44b68ea9079e3acc28085f489cf0a442734cbf804e006c2af85330a6e050c4ca4c9787a633a24cac06d192e3aba4bfc06d004e006c34e81471915209e4ca865c89cf0a5c78244df879601bc0368ec1079e092c765440f99ea25fc4b6437586e601c403684e71d410dce15d853f079601cc0388375104e0f741b990d91fc231bc8754373904e0f741ba840f197e137c1b9806f00e633560ae903c86e715842af800b00e6009c00d83731cba404c375896d028225fe2828cd486e715842af807300de0dcc363800b004e006c4bf8cd8997f209c1ee83db06ea0aec29f83cb00e6451c808917f18df1b1c039806f004e006c0a384d50be61acc27b440f98de209c02183db06ea0b6c15d83cb01ce036c039806f00c600a465f903d081e06d425491450862188c22c847301ee09547c990f9052e034413082b7222131be41383dd06ea01cc0378d1f18dd334613480ac904f0b6c67d837587a20b6c037837502ba3eda1bac4e707aa0f4416d83cb00de337a170c4f70d6e0c5216dc0270036209c16d8d2506ea34541e582e107ae347c668483b86ba20ea668c0e701b63342170c06d01ce036c1704d2586ea0f5468a83d300da3acc68fc6c70b81155e0ee821c86eb155c1ba4d1d8eea0b5268acbd71a2a25b268cc5131f8d345668a83cb01ce036c27c84ac9a2b01cc0368d1509b63a947fa83d51ff1345668a85571ff1345668c806d07aa345268cc0730aae3fd268ac96d1d49343e35d920905a1342e0f087da99c7009c00d8ce29a13187c10382d50b0331c42c04cff852e4b9a646c0e701b6323267dc07300de05748254cf5804e006c0a04cf3a41a4c8a677c439082d02fe06d801b017d0d061a08f2a99db011c0684ce3865e05021adc35b12492456118891490c301b443085f8991b114c2544c89a82a17da4bfc02700361a740a3486181ce01c4036802b28be19c60628604881f039c06d844909510aee15d84e7081d155e26d896c89cf13e44b6440f90b60aec2ab86710b82103c42d89850796039c06d806d09ce178479c83cd095a3d3a422c233216d19c626f855710b626142f0807300da3d042e0c3cb0be9139e1e593be89bf155c20742bb85760dd603680731d5601bc1b9c15d1f710aee15d855707960dcc4a783d506e9103e03e889c86eb0dd44ae8fd686eb01c47f2823311390dce1e582bb07a20f5427c8373191a40321b9c4f90aba323480542bb8576140442d42bb80da3ac42ab82ba85c312b475742db879613e464642bb80da0f2c26f84e7057613e42ae8eaf191a325a15dc06d079626140c98eaf081e11ac1e982db01fe211443082bb12fd0b6e037806d034e3a6a15dc06d1d4a0dcc0388ea100de3a6c6448c8b06f2018c16d82e11d6a0aec5dd437380da01c475080db053a0a4475393971d450b8696a92cd077e00541ba837325460b842e042db8b260a7c96a92cd077e00541ba837325460b8416d85c18d7619c441a455780da155c24e85c119c6064c7574ce38aae170424e83cb01ce036c039806d19c612b479e4ce9879e3cd266cccd90dd5339e2b486130af5338e2e083cb01ce036c2568ce2929b25347804ce380da12741e5885b277e3cd41e785f51e9d331e28f85548b8312741e5885b00de17049df8cc707a2337e4a78cdb82ba413a66cc14119ab0cb418c4cc781ce036c039806f095a057482a45c1893a0f2c07380db198e17041eb8cd1895a4072667c78f05a932be65783be8b8312741e580e701b601cc66745bd8b8219fc2de4ccf895a4042663c3cb10b617d2661c15d207532fe8a38cbb87a244f20c9c3cb129d02fe0c980be996f1a8437a4cb38c4602f42324cafa782105a655c3352415329e1b88416994720dc64fc78f059d326e102870a98ff31fc991494799263c7a207c07300da3acc1e98eaa800f005c003840e913701cc037806d1d960f4c761485b90b601cc037806d004e006c44d86c709fa051c2818947191a325c64d8c9f079a3c7a64fc06d1e39326e1ed815b2075325e0398c9707aa0f6c8034c9780e6) (q (ReplayFast.packedGroup 6 0x197a72cc47d1c8d39563f885189ca7008401981469c9b0e4424b920119bd301e24e8c069c97016c0cf4e418556197a578ce4115e20ab45254e4185563902721c1391c5539061548a88907b18a435486f48df71c6c42c86fa8eab121c2144597907a1d542cb43298d660ca271fc2bd1c5538f61e184de9473468c51c4e39857a1a941714e37a436118271ac49b093a2cf2719c49b0cb938be3498d4a9c571a648e64d9da3ca391c6ce84f69b5736ac2314b1588c6041c2564827904e4c8a57ec611162921763088afc8def217437b4e2393f24c8a70dc1ff1b9d370e3528dc2962b186c58a4c9f8d42327a70cc37d08592c3e30d8617161d327e991919f106e19b464f4ccf999e4c8a70ac54125f1384e103820514953826103820514a51c4634987109c0b081c5244e0180be0eb26ffc6931a9937ee0ff8abe9bef14b425c8df580c2017426e4df18d321c6a38ec71d0d75290e1038205148537b629e920e9bcb473c42f4de389662dda6efc1391b05377633986770b71376e0ff8aae9bb3042449c4bd197a213426ebc6b1061a0c0a523c205148d37563508dc29ba71ad41834b778d2e2dda6e8c503168d172635185c89b9f0af41674d1d9a3a1b326e5c20705a930e624480ea95fb30e430f861d15f930e658786211871360e4128d829b8f0e242b84d5188fa10a22e4c5c90d75133e6a884ce9b871a6438849bd937a13426e0cb6d0bba298a6dec383090a10a26dcc5690c26473c2bd48b98ad2184c45c4db58d661a426d8c47d095928360b38a0c9b5750f423e8464905b073c50141918c2e06423d1c539074e20b2361c7a30d421b0a6d3c32b064d368e349869516dd255e03189569b3b03a40ab4d998066096a3bcc1610ef1357e30b8d5e9b2b00d401181469b2704e416846bf8d4204e435f4d8f8d520cdc37b4b8b8d66170a408c69917151d8e3b188109b1706e4092817a9b0747e46a9c8370f1e1fa46a94d7f8cde1332651cca3264535f64de84ce8f131e246bcc8230cb935de2b48bc89aeb3ffc32a8ff8999f333c41b4d7389861a426b8c68b09ed35be09284f69adb130c0a989749ad7054c6b4c4c3025d359e7f48fdd04623f4a6b2c0230425358e014825a864f1a6c1934d61a41a47e26afc5d71a953576030846491bb1a4c34b8b5e8f53018c46e460b8c1618443d44d5b8d5e1a426abcff90ab23fea5e5c4d117960b526a9c4cd1aa319bc1684d4d8d421c42632c61718c9352e9bb93229a93185c3088b6c909703ec42547d5835e1f5266cc489157506462e48190814303f4050494b8dbe252a53ec06914f9261e07d8986864306d4190411b81f6046a5e4c617179133462498cd8992f011c66842db80d20b6a47ac3d7192d06c60d888f490d71a744354acb88f22b2a063c0f5018d0c2602283088f9f0a643e7458d88e216323e2c29b0f893516349919c882f11a420b4877837a21da05fc045017d32ce29e8cb29457184c5154d43837e50e269fc1c3068d05ce09281728f7704243dd47ad81de1eb20c6c0910d9602546b891e51ada024c6b193871abe50346bc86850cfa0632430c6cb02fe00d493180e9287a06ec041402b8052096c01380e524264a4c037806d0a2a0b6408b80730bfe00ac36580e7287a1814238886100e2164414881ad010603f498b834889a716742694d3b9c8e10a425c837d09b934de2c98716831b164c2e1818c979308145e44d3585460da2699c7811a5f00441db4007800e0882696c68d0b7d349607c87169a3f0db41dd4d158912192a38bc0070e2d33ee0e1855491bf078446f4cf58c22186430b8c38952717645494ce98bb217442f08c6299b30f544404c258c5e18a46124c27984e173c2f18a9c984f2a7c2e98c26998f042415c4c8399063b2a646ca931846178c54d4a938bca17845644a41872e0e5454948c5809e101446249df8972148a4cac1bd029525fe348808712db15bc01c494f8d42466437a441786de10cc20b49098b4223fa44dc1ef04a921de2438cc68b830494923455f8abe17044da8205137d17060ff820113a9157e4ce89af040e267a26fc6b30b71134e33f86770d0a1a2c212c1f10455103e1b6846b01021cd41bad2cd076d0dce0848948832718742bc41918d46159c43b86ba822b164c484406380c601bc66c897f06e60f2c08a83d507ae253c1259060831314f40d0411580da3364037806312fe0f2c0c9889b1d8d02860c5896c80c7018c0af85c10aba01bc0368cd90a2a25fc1b980630796323c76481ab09be158408a899501423a2208ac47700de01b406d801b084a277c0c88ec10862112c75b836d1d8a04540c28513082e499c0b840a180de01b466c85150b82323c1b9897f09be15842ae8ec90356157c03183cb01ca009c02280f104963b2c1e78ec106ea09741978309110a05e439884d30a0a3adc0508a410312144c762437580da336403780711d760dcc2c48477191e14544bf80db081e3ae448a83751d79137e1e58c8d09bd17060378cd900da170476383cb12fe226e125889a8b830dcc66c806f12fe0f541eb90610d8e33641b983d700de0f542e0906099c714e426e4cdf8966132a66cc15900c524560ee8914997f20ec18c4c6f8cf219cc27b45618abe158437549958122023c04980e500da009c01489951d163a3c12a832f02f12656048809501b601b400d819113be) (ReplayFast.packedGroup 6 0x3dda69bc4791a6d408e077807ea04306a407f87449d173a2c85d911704624382745ce8b047e08d48664e8ba14608e484946f58a82465c3f88e8b0de9064e1c98192a0371a5c38d5017804602127bbc1851eed173e2e790171592171c5665019959229941038a52963707fc1008b6e8b9f178c2eb85cf15892b465688b1b03fe2b82568c20504022b4280bc5db0ba6318a809c41501d50bc6117822b05e207c2807c1ed1a0105c608b8170a01b0cb40ce4f3f9e7e144c79d500183de168c1154fdf8a1a05ea7dfc86105b13ece1b8847107713e2e30d861715f53dee06e80e909513af60bc801f1ef50c96161832491d323a475e8ea29ef700d41d64ea7806e00d47bd474982b23d8239cc7490e710e0608583809463014c1094a059462075c5024d9383de08a2692c051028d31e631983b9154f004400b87da940f0df43aa49df80c208524c9c56d078a16fa4c2c62919be339a4b5c4990726197428b819292cf15a43a78757130a15ea3c4c7890c0d24362258a0690b3200442c890d0ab5254e03a8f471f1525161488d24923f184430c8aa6899747fc265491380ca4d0a480c09b012e0a0c4464753821601b40e1875291f711c41b883b691e306d40a748e982be05747d948d78a5a277a469c0f900fd066611981988df301bc37c815f02ba3efa447c61908811a9e89b8593225d1a7e15f832485c70b0c171460d87a245ca0c8c60d03221abc27d8956832318343598063032213ec4a941918d6e183435380630d3e13ec47d82bd0322223c15d813118f1223e306806309f6251430c860d0d6e1a9c27d80631b8623ea0c8c4fb071a018c0c889508d4f13ec3d4460d8d661adc357860d132623c44b580270036051c09c891301ca01cc038893706924dcc19c878d1fbe40048cb85930d4d183635986b70d5e0394038890111a623a41a488d70672223c18a860c92031adc48f8ddf1201247e34f86b3123e47e441b878f1d4e259a48fc2bd0b9e364c3178c55123d364e34f91f9106e1e3c6c948e58d1a19fc18347059dea164c78f419980821c140cc489d91ca22724c2c60903f6091c142497d80e601c403786b51f961a3418548e591ca25f4102861710b626142f18c9e9c47178c154861b1c453f1e574825a8143011405041e5817a0792765c6131d9518263098608992f1c043b0485f8c26217a184c0f3192d03c607883089b4714ac7e3445f8d32368a22ec45f0dca11724dec6971379402615880eaa00f01440425003855a46aa7ffc2bf026a31e261ec6110c3230f27f5c0552445143e04c850e9fcf025c04e84629fc7054c1834fe188e6144c6534fd98d1e25ca7eac6810d0604ba129c53104a53af60af81591d7939ee2d9869084af0cb412b42539cf6149c12981bd01d53f2e35a85be897b12e425e92109f9306840ce811f12e109b61659210849309241364fc78a961f4a443cbaf17a63a921bbc5f9110e0dda7dec2bf1f793f1612f834e9ae71acc6b94fc38dba0682132d0f504ca427a45ec88d00fa22f27bec09d1ef93ef619a8324991317e40418c890b153eee06c82b29f731bac9aa819c9f6f085c29244a781ba129a443d24d110e09842fb40c78092031a7dac1bb24213ec6015819d034202647ba811f245e017c0418f7d86fa00e2644d24d1911093e301824e9eeb00dc01986cb24224954074882fa8be020a288c7a1105e144419248dd8d3223720bbc1770a452e36020898694e31ad47ce869094d33dd45c64a6794e2299c53449659efa3b844b290929f5f07fc3854fad860e04a43484fa787a60f7c78f4fa58d6e35ca7cec2c91f39203e02d880e9f470ba43484fa189de3e7e27186909f2b12fc73d4f7d9f2a3df27cec2cb007129c619b833914e1398e3508e629f370c640b44b8d977a0ce45c64f95847a08c477a4f8f9e4e3e2e88b823721c13e26793815d20851e5605e87949f0f1adc34783028ef71a643bd4f83855a297a7bed0cd12ca3c3a7bdc2cd010d3de602f81469eeb0cdc19a8b849ee705544ba4f4b8d623d2a091c12102461a427a5c2cb06053d1e77390cd04763c3a0f2c53d03c939ee2988520871713041c54c4b98964c8a6c7ce7b1b1d3cb608f819c9e571b1c89e4f0189323c0278ac6190d993c36058819c9e0318644f44ee78472090c77a48038c52200a76ac6b30b7516062c082ce9d9715a43034ea989123aa26bcc3971d95291e1038a4699bf202c6bc47638ec6337a72ace55242d3b2e1ca8c0e9a9b1a4c5878d4c9b3b397c6ce4eb58d661a444b6c56d12d93ac61d084dc9abf1a546af4d618d4235822bfc61f0d2a081c386878523e60b5416781310cda15fc26e4ead8bb62af263bc4bf085d24c6498849e94571a3426f477f8efe1cc23b1c7631455208663b88209d5702e40c44ea9813a505a753c2bd1b253a6e27e8b5c9c0b08147024e9982c2066a3f2c05d0fc93a2e33385189aff04e43f5c70d1c561fac6bf4e81855a3a02742c1391a393a062ed865e961f1844587457f871a15fa73dd1fd1b9d18262b48608982f081460b4c7189fa051a60bcdcf18e2305a601cc03182d1ece3d9834e92b712744ad428780e60a1a73bc1391c7d39ce4d387cd07c139c624d89e89b731a546dc4e6d83360674734c057028d2f2e09c8bca9ccf04e45e84e63a33647e23d9c71f0f65129e07484a69cbf121c7234e5b8552))) (q (ReplayFast.packedGroup 6 0x3d1c7c7486f90de075c0e789a290df2a240e689ac805f155401780ea8e3304ac0bc46fd929a1c6445986fd129a1c644598ede90db042c803486394ae290c5454719929a08fc12082351de51bf611c8eda8b9b0f541e68f388a1f042404544cd821202221a0c021006e0eba16fc4b71b690b1625981370999009616f8025058900be36580e301c2027404c8fb6804b0094018802d003a00bc1a0850312050d061a0801d012e02640cb802d18e110be36d86dd0a1d0d0627e886301b20ae4431842f003a00b40a1886d10de1c640178213003a0364042809701360a0c2e688bd0dfa0d02437cba310de075c43d45cd8136025c14180991d3a17349258e8690c71714626811904211c661e180248dfb098c1308fd0885f140416242c78d2a22e2159c6232351085e30d8a12829b057481c408d8b8a0f5c4404025829a036416282c7004a0ae46394025885e009416380d9056609041218065013a025c046801d013600bc04c820d042e428c8549065214e3dfc84e822b05de0bac238837107ae03bc2c19027214a0ee40d682990e3110be1638893005a00744488699057e10bc098814105a226e43ba832f111a1b3430f88a2885f225404b8099039a065c4314025858e0c3c012421781b2007401782b3041a22ca012c02501c2038c06c9013058e17141a38c690b8a002c07180e101b2027404b809b01321b6436d86dd0dfa191c10b82b90a4a0a244a980d905722254449842f11190b1e2e28c4d0232084416348b38476090c12090908f2f4b3447d4681865e26e22e6c09701363a3c2e68e8d04be3a422e6c26104c63b7a217c33501360aac3cb911b130615044bb44158d0634b21a0c09701363d747ac825f1ebd0b967ac85751ec905360a680d9003a471a0a6c2e5029a03842e28341132e24b4626834512820cd400e802f045622a41098ef7046a3b8a1a0c2e5029a0d042e28589082a173445980e1005e31341a2822b1126236c77b441581c200bc4c68929189a0d1449e833504563bda172c14d06820b942c48415132d0b960718649005e08b404e8efb01360b947818585132110562c489890a0625542ef88a885cb3bc43018f02829b038420a814d0d6a0d220a6c2e5120210bc0a685c5178a35c42dc42e5813a026484a84150d02171417286cb0682038c07080d9013a026410b86db0a5e1acc4cd84ab0c8e23d42de89591da61b22340c09d0132171429585270d021a2c5e285b885cb0b9404e8031003a026463b83b0885f160c1a0891709d22404172850d013a3b141b88471012e3a24018801d013212fc1df842f0f860ec49928cef1d8124061a080e301c200c400e8555120213e427f855d075e23d44ac4917922e171420a80e1005a055c07186b505f62f9a48bc5830682027404c85c51d6e3b24762851308ee0dc46578ec9013a3b1404c8eb70a26025c7448031003a10c421b84391d8e3b0448b83ad1d2e25ea48bc09d1d8a025c74480e301b200c400e843108723b041d685090955105620a82c49203038c07085010aa910562e289010d5a038c20a8be692031714626890111b624a444989170bbe246c28481d7124d236e00e802f0426026c04c8335127a236c44a82051d99240600e802f0426026c04b8e951e123b8c13189011dc6036411f82b91e21240606c82b912013b36766831f1db93a5e04e809913361492747ce8f1dba09a4782499b81c60364018801d0a560b9429784ab0ba70ec420443418ba60d0474b899a9da703848fd4e9781363c2c04e8f3b0c063d0c5e2c0e30c8d0d0604c8ed301363c2c04e8f3b0bfe038c07085c50d5a0d0436486db0dfa191c10b8f431e7e14948464341812e036400e809b005e17141a08c4d04263b945e280971d2e026c78582631f76223411f8f128683160c08c802f04523be400e908901363c2c11a834125d633fa1a0c09b1e16078404c8ed3012e3a5c07082630f9e0d022e9d08b0b8e174c4515095897e14a2846c60312ed422e454801d005e08ac77c82352113084c772508790fe27742305085806e00d41664c178c26305a2eac5dd0ba918b62328461071a102c316441f883e153429040c185160414060496b8bb225aa4a5ccc1129639d2835c3d507b641ac72e494b87aa397200cc02f0136007404b894b003141fe07d80f91bf908860ee8233044141f631e83bc9c27297c5b3820115b518c60308631075d37ee7098dfb16150b3e33682cea0ef1a6c2fa50718c7a23ea837c44b020e11f4254506da4a215e2835ce4f00c22032833c29f0522381a82fc1dd20bb0a4410f505b802e087a82cd26f0f71415e22783b09bcb184c6f2480d8d3a203282ac5d71821414e511813913b5413e09d89aca09b04e4532504b8786411e34d85cea07f1ad41854b8b9daa2e2c1e185f4993f081462549678546259a3b5c69d065e1daa4cac20119cd243e4ca85208e47008448745d5840a327a171c3390d4a1754171872326450b8e10d82e2929b40fc4a68eeca07f40fc11b8233215940fe84d823d21a53b0e0328ec28f571b54368828519111b1636287aa9d87019c0358ec2a07b11ac2379120a06f15640ec503380ca03e414786f0a063138c47c4cb78a8232da2b5c82f06fa020a1c7c33905860c8a004c269002e00243b487330e7a0c2410586170ad60e3c5d2502b8a761372812c1a5035606a483f4f778316) (q (ReplayFast.packedGroup 6 0x3d5c04881a312723d6c03480ff037e3d8c14e92d5259a03a41e5835b877a2b2c2c186491ee1070e1e5840707fa3dbc4198f6481ab032c7b580ff08d624e47ad8069034603740ae8e8703863d8c0dd8f57012203541ad92d5259a0ef41e5808886b724e47ad80e9053e08763238f7081ab057474389391eb6037406a41c381963dac23580ff02ba3a1c49c8f5b01ba0a7400780d58b1225247b740cb81aa3d7c06583a31d0d03560e18f6f01963a1c49c8f5b034608e414880fd043a0f2c1f783f91ece3d942c4836d18f21ff406a421d8196070474341c381963a1c20281c181ba0222065c21d02ba3d5407b81b91eae02440e08f6d12723d6c14e80cb1ede124c03481a3199a332466584df1ec213b47b384770f021e0c0e18f5f046e0fb430d8bb0838710047bd80e901ba12b41ad82b70c461582065c0f7019624e47ad823b0346070c7b3858907ae31e4111c29d043b3adc7b141c392723d6c11d8ec51eda032c0d181c31ed2025475b8f6314fa4c9c10e84ed1ea9087614e82dd043a004c95141c387d6070a052c23b053e02920e1c38312723d6c11d80e9199a332c43f91db0b06070c7b2804307ba01fc393927d19fe3d748f284bf1f8d070e07480dd0385032e49c8f5b047603a406e8ec51eda11cc7b480cb07960f747b281c3888a12a2065c0cb1d8a3db423b8f671d3a1c9c2398f69070601fc01d804307d63d9422287f5094d035606a89391eb6162423b82231eda07040e18f5505ba3d8a74ed27d01aa24e47ad8e9d0b0633fc10f8f5d03b6096a74ece9d1eda3b160e08e969d6f06fc74b4e9d88e63da41f5887e92733a7475b8e8713ae24e275bce9d199a332c26f8f711ec20bbc11785b320613a7674e80dd12923adc49c4997932e3d8a760c5a904553a7674e8f7109be3a1a74ecf551d3a08ac11485a31a163ade7b7807b1ebe0e043ff4e9d81ba00848e38e871d2f05747aa493981ba24e22d3c2b71ebd137e26f8f6f199a332c0ae8f551ec23a5c7ad82ef045e08a42d384e303e13a5e74e815d1eaa13b47b380f7034601940df8f63054206e47ab809125aa4c9c9668e9715960efc03e905a9d2f164c74a44df9ec23a742e286251d2e3d6c0ae8f5505de08a411781f309da137a74ec47908f63d9c2728f6c9d2f08ec14f81a302ba3d5407b80a507ae3a562768f669b6b09c415b499b85ae08a23aac0fb12251d0e01287431ec61d544cd8f5c8e870a4c15087428eab0a3c14d87439ebe3dc4086848318f9001e1eb823b0b12001a2c7c583283d0b962438f6c80f704248e38db51ede008c01d805300aa0b941c08f651ede3dac1ec810901120fcc7b3846b06da163c3e187c70e7e1d0c1cd8431125a1d542168f6d0a1a01ea5e2cae7045e2f147ac4e91942609047ac8f6105de4dd2747c46906de1062746c3ef202e46c2744c6511ed51ffe32d8f6a844b0f2c1ee83c906f63d92007c1b300ce0b7400692d525464c9c0098224801b003400787fe9b6b069c0d48d719eaa0bec7b149898b463dbc06f80dd01b22624743810b18ee287e50f8f6a9313077c0fd85b51ece168c7b7858301da037c02083d7048201fc20d87270e523da44c4873d1ebe097c10582e50cb60df47b58445085126260868f6b131211ac2378f670b6a3dc24c4c10d1ed601042c18989130e3d9a4c4c0ed00ca024c2da8f71053605743c08f5503562622696c10d1ed611ac23689891ecd2226444807e9a1705747434cef82ba055c7aa4cd3999a332c019812b19a61a447d286b30459334e01985ad132e08b2661c3eb1ed532d67b08de91eb132be1fa80889903007404e80d9004a3da47b78085080a3dac1fa837f1ecd31de036810901d531ce0d482930f0131c60bc8f5697cf024c14c92d4978b08cc5ddcf6105de3d6a495c0871255163e1dc85830b123d6c2c7822a8f2f196c7b7437f971203fc0358469012a01b41b98f5f17721e5c96a81a9035606947b18f6d1eae026432a8f7126960dfa5dcc28f05220a547ae8f5b20023dc25c4c3cd1eca01541e5922296ff19547af41ef83de079c1418f6b08d601ac12e80ff16fe0cac14586e503422e245d1c3551ec12e260f78f5d0126076c0198f63120706a414c81792716240c7ab4b7f83de079c66382828ea711dc3a98f6c95af19547b54a1f8cb63d7a509c0fb00fd275e1778f60934711e41de499b9b26265e1758f609323024c6854641847208c411b8f6f1eb23a1c32a86411ed52636080829f046e22e61ea8d368ea711c42358f691ed602743a940a58b0e029445c498989ea3db2052c003001e02924c1c51f242125ee0d281731ead25de2c9836d08f20efa497c92f0d3d25662cf8bba92ab3ddc640495392a62e2419c8bb892a70cdc19a8b7e929b365c6c6843f19a525064a089bb027226d24a0c135026e2b5a0bbc53102ed116e29e845a927b330c78e492d925a405421c8f6a925b10fc2198f6892531b8436b869b0d3a249e2b1850a923732b445e8cb4922f008c1e44903a5d21f3a480c69b063233820a4c057029122f602d869d1179236e02f8148917b0df482b48b9853e08ec9ee48b38d360c64688419986e20662451c8a30b0e162473048a39b9216146db48958d360c64652480d80b62032449c015076d224644690bb21c208cc793488d911a08ec11a8ee0911b424c1208ef49103287c09c89d690f7) (ReplayFast.packedGroup 6 0x163c1fc822d05ae4a8c0d98cd31ec501ee19088f11ece05d47aa8111006601ec74383d50ac2160c1de87c723ae08a416b88cd132d01ee06a8f57025a00d400f8027005a00cc6668ccb045208ac538859d00f62dfa190c00d1eda05d47aa8027005a003c7b584810f0603aa0d1c027005a003c07680ff01d612047b5400d806600347ad899b001a3d6c0ba8f55036a0bfc08881a32546024c9c38f5c834700cc1908583045500360ba8f55001a0b742068f62801b23c47b381a31ee2164c0ba8f55036a0bfc0888321001a4a8a206c40d1ebe003c16b84f083470fe42068f5f112605d47aa81b505fe0444951815d0e920b7474381a31ec510360ba8f55036a23c47b3806705fe007c07e87671d0e0fe43a293990387070c91143f98066024c41941158c662a9c1df40d581aa3d8c0ba88f11ece3d5408a87531a15045606a8f63001e50dc04881751eaa06b408a8f5f01fa1fda06ac11501aa3d7a08ac1151ee205d47aa802d001e224c2d881151ee205d47aa81ad012223c47b3806705fe119c24484830e8a3da47b5939906e21ff41db40d581fa03547ad81751eaa10344788f6702ea3d54013802d001e1fd208ac8f11ece03547ad859302ea3d5400783f9022a03f41908f5f05ba3d8c278c8ff1ec104564788f6708f203547ad859302ea3d540d6809100ce0bfc4558745248a4e642788f5f0c820452278c1751eaa03547ad84f11ec20b747b183f9001e23fa378c88b1ed113c647889131ecd0fe64788f6708f203547ad859302ea3d540d6809105fe044416b92a3064323c47b381751eaa0444013802d001e03b407f80eb1ed6120423e8f6d06423da206ac16101aa05d401983f9045903563788f6f09e203fc07e8f6b1ebe03540d744f18de23dbc2d184f111e23d9c7b8891388f205d47aa8091035a1fde08882ff25451bc64788f6702ea3d54013802d001e1bc43fac46708d61fd407546f182ea23c40b085c51226224c7aa81ad0122019c17f86f123ae13c43fb49139faa28ac2dc868b025d23fe1aa834691e3007c3b38e8707e6488a3b3c1751d2d16c663b8d0a89e300cc4cd43f9859635a208ac96102290c7e286943c82eb003c0ba8f6302a60d220d8c4e91ed906be07b8e8682eb04947ab8111006613c43b3929102ea123c2448f6d1ed206c418f883282eb1d9c94884f1112604947ab83f91eb604a4093802d0066333466588f10b0616c44ac8f671ede23fc41981af05fe044401a831f132205d4238850d287a3da247fc00f047208ec7af8c771d0d23c632484f08edb50f4214852f0a451d9e2788893024a3d5c0d783f91eb601a40488129024e0bfc01a86f111e23db43b3846b09ea3d9a3b3c035024e04a427881251eae06bc04882ff07f23d6c03488930de200b4013800f08ce03ac4788f6d0eda00cc7b5876702163d7c74382370c92160c67f883291e33334665846d08ee3d9c2d88cc311fd224e013802d001e03b407f880781d6120c7b544f1804e00b40078f7109e203b407f80eb1ed61204403483384b63d72278cf71024a3d5c0d783f91eb601a404882ff09e24b5496688331ece164c4bb8acb077e3d941e580170fb63fac03e8e86906713d4403c6f31ed913c6093812508f611e47b684f11ecd0fe64eb83f88b6f16bc2db86908feb3dac3c1c10b1a151586019822a87f300cc11442ff8ac200cc114856105fe3dc4150899685ff158408880330f06120c246848f09123dac7b38f6d1ed21fd411682d70ffa0bfc7aa88f123b223ea17fc0330ac21fd41168ccd199604a417f82fb1ec63f1c1fc47fd87aa2e2474347f58f06160c2448f69091e3db42468f670ac20444019800f04b63d7414c8f630692350c16b87bb86423d523c1c561004e00b4019800f01d6096c7ae82991ec608ac4c48cb48b1f16b473d45619eb60a5c6cc8f5c89bf003c98744a7836e25ec1768f6287f30a647ae43ef83523d8a1f3c23711a50e8e32884071edd0d6e07f84931ed224b4234849e849f12340078c77003a00943dd8f6e844714342a441c18b0616247b78407100d068e084939681ab10140868088819b06ac1ea80ff08f201ac14d80930de21e043a291d70e4e4e6406680d50b263d6c573822f1eb20b5c020807f178a3d5444988f081ab024c14d847900d603fc5e040cd80d603fc3a293990b1d032e14d824e814b042c044400f814a3a1c00783cb0381029600780cb1ed603547b380e907b60f7c7b28f6f07ce168426f8f70801f032c7b5800f08da3db406a84e51ecd003e0658f6b01fe02941118e87001e032c7b580ff01aa3d9c49c8f5b034603741f9824d099a3d6448a8f5e801f032c7b580ff12723d6c04880cd1eae06e40dd8f55001e3d8a111c22301223d5c0dc8e968447032c7b580ff014a24e47ad81a306b63dbc11d822327b90d6e06a8f6709be3dc42d08f6107e2201a052c58301aa3d9c0528e8707e603547b380e901ba405c1e440a58b0603547b389391eb6068c074835b014a0f2443f837b1ed23d9404a8043122608ec7b0824b1edd0d6e49c82231eb502962c180d51ece24e47ad81a307e20f947b78f65047602940218f711226025468a8f6881ab24e47ad80d51eaa06fc7b1829d034606e47ab809101963dac07f806907463a1c1ea846b25aa4b34074835a87470e8c0e043ed879a0d7a1d1c0cb1ed611ac06a8f550372)))) (q (q (ReplayFast.packedGroup 6 0x3fc7af80cd00e6001c0078f61043a4ec40f78467091612142468f591eda3da47b881dd012a244414f924504e21f6a10ecf6102ea3dac07f8f5f019a01cc00380051ede07047438065001e3d74049829719fe491410e80eb08ce122c4558f6d04e3129c4738f54843b3d7404e88a91ed216847b88603115d07be6da8f5e82eb0bfc7af412d895204b4256862310d1033600281a3019a3d9c003800f1ed607bc7b481751eba026c9d88c7d1eb608740378f5503823a1c0d3811b053a09c20bacf67000e07047438f6b03de3da444587c9248a0ae40ba8f5b052e237c13a811b05ae25ec7aa41759ece001c0e08e871ed607bc7b4888b0f864c9406680051ede003c0ba8c7d1ee2026414d86030b1a3d5c08d816b126907be7b581ef057108760078b97276107be066800f013a31f47ad8f6703de087213ac46b03823a1c07f80651ec20d547b183ef05ba2f9c99388de83df11ac0e08e8701fe0194006800f053e0ee41198f591ec20d547b181a91b6a3d745f3932703de1f12066cf6704ea0ae415b8467000e00140e08e8704f63d6c07b81a31ed603347b8848f09120d9c7b68f69259a025453e827197463d8a066c1c11d0e0a7c1dc82331eb23d8413883551eba0fbc066811b05c90ee60e08e8701fe22e21b3c1c11d0e068c24486f11ed509ee15b86e90dca09ec190cd9326ea0a2a13dc1c1045a3a1a13ac2b708ce07047438065001a003c12e83210dce0ae413a827b1eba3d6404981df1ec20d540d08f6301ee240a190c2b9199a332c41d8f6085ff00140d1422587aa284a003c0051ede089400383f11ecd001e0038f5b0b06164c3218f70850f41c403f4225800a160c2f78f6e800f160c112400583823a1c0028583000e0bfa112c1c104963a1a003c005004a003c2c385891ee20a1c7b3400583823a1c00280711eb608ec00388a4844308840d7c0411111001e7b08005272e070474385c5001a003c4be8cee800b07047438005047609047ad8f59045a4dd2002c0051ee2009400781af1eb6001c07541af835e001401285c503823a1c0078c7d08ce0f1c7b38a2b06ce3dac23e84810e863da47b6832126ea3d6407b822486430704743809507ae0c8407b92d086cf070474383d7004a00346668ccb01fe08947ac937503ce1ad44958f650942010c9cc872f142506be0e08e87035e0bfe1258f5a844b070474383d70082119c1b341af800a3dc40e08e87001e0a7c00393b11eba06bc67f927d0e4e08947b38479049d08960e08e87044a0704743807f00863d941bd83e50791001e14f802503823a1c0078467000e093c7b387b51d11093e1eb8716800f07040d74005804a0704743800f00f63dac07580ff08ce12342448f671ed2222c3e49245000a093c20d80411eb22b9c0038f5a849f0704743823b04823d6c5738f58800b003c012807b1ed6070474384891ed212347b3888b27321cbc3e49245091e3db423383df01fe001c7ad85b3000a3a4474b400583823a1c0068ccd1996001402180411eca3d649ba81e712560b5c17c87ba800f0704743800d001e001c0f7c2d719dd07060f785830a3e07041dc8f5e8383147c17f8f7103823dbc012806d001e201c0e0879683df07047b784f5049e3d9c0e08f6f03de3d6c2c482ff1ee20094036800f07723d7c32d88068773093c7b382ff1ee207047b7802500da003c03d85611ed603ac7b480ff08d60f4c24783711eda0ee42ac92cd0fc2127c5148055238d07be1278f6705fe3dc40e08f6f004a01b4007822b0a3e03ac2418f6b03de196c2d3451f83823dbc27ac1090216287a127c1c11ede0bfc7b8824f1ebe13d408587fe89eb0bfc7b8848d03823dbc012806d001e03aa278c10b1d190bfe17f83811ed510367af8db51eb10fd614a92d487470adc12e80ca85cb0b947b442ff83820bfa1bfc1e7146107061d18f7103823d9c1fa89090046488a0e0c3a31ee20dfc7af8bb9080a3dac07f84f11eaa069c033846b080e1d247f591e71eca3d641e684f525aa4b3420684a103823d6a27ac09311323d7411890011eb50e8e1bf8f5f080a2b5a1bfcc8106fe0e8c7b8437f880a3dac007824f0ac23d9c1bf8f688747133420283a31ed513c62788f6b080b101405244f1801a003c27881ab034a3db47ab84f51ece0dfc4c18f6889e313c47b4837f0a3e3d9a278c4f11ebe320400785611ee213c47af8109074602222b0c48918ed147e2788f5f021232ba278c00d001e333466584f11ece3d841fa808902ae488c06f84f305d2008c3e844f189e23d9402a884c89e311ac5dc80ff079a0db42748f6d0ab23d84035800d001e491c7b183b7069a1f1c966874125aa0764048818318e1128623583cd10611036235890524463d9401083cd06da08ac2c183b887f33d9c7ad829100d603fc23386551ee212242478f691eda02541b887fd035649aa190c1b5036e35c217fc6511edd092e117822d9ec20bbc74b41c382ae138c2778fa283473dbc7b08401049505d62d18878825b12a429a84ac81ab06ac55c407b821a4d4a006c03502ea3d544788f6701aa3d5c006846708ee11c42358f6d1ed23dac28f842710ee12840528d0a801b0fe40068f6d034601ec7ad88f11ece05d47aa806705fe007c0d3815d25aa3a1c96681c280f700347b680d51eae04b409581751eaa0bfc0888033199a332c0d1807b1ee2) (q (ReplayFast.packedGroup 6 0x1b2c4268b630d42150473f84af0c6e101c5a3417785c607245ba8693264620dc0bb8c7b15b905de0e48b75109a21e44ec832d03264c8c41b87e90fe611045b184bf02ee231c40588ed11de188c05e90090c4e0a34323938703f62e2c5b68d490aca15ea220c6a10a7a20c45b48541095e2d1c3fe883285c72ca453182e3088207245b886430c5e17b48ad44418d6e07245ba883116d22dc44388835232e064c43c89d9065a110436c86d706ba18bc7118cb715ba2d8c05e875b097e403c146444183922dd45b8887913b2064c29e832d0c8618bc7118add0c461bac2f68e8285c707245ba8b7105c62c720e4c5030f7621e44ec8193168e13f45ae81c910a62db20e4c83116d2127429e832d03921f341f0800b02be0c9c30789bc839319145b6419396a222045ba87bb10622da424d84410a7e07242ad86651002202c2818b4703262db2220cb5111022dd44188b6908822d8c2a08503168e393474d444196a222045ba883116d2186443c89d91f2a102c28184fd168e2d7434b83910881220630c8dfe8f771eec6e848799062073c5b4485787e22422429c3951d3521462a08434909b14fc35081c8907b17a410841c983922db2160c6191c6507260e485db14c507261608b5d09f620f45a340d18392034241ec6170d2a1c6c4188b69093a24720fcc22703f10b064188b690c2e256c5a38503058120ce27d8b5c90631fd42808b74900f059c72a47ff93f21aea3facdc10fe91ff62598bdf0a321fde0988e988feb1a4c6a48d4a8fb70cbc05e87d19f920a32172c69705c91f1e30d870c8f8b06ec93147bb8bca298a3d9c2ad14c50b0635e8b74841318a43178c66829b053478d4133a08a057479440c9890612b2004c23103ba01a41348047011e1da400487330e7a1c24064830904120b0430c81331c551e5e2a981768f2b1a5434b8c108f0715bc12d47678c2e18a466f885e8ea7136c26f47498126230a1f1c05f07c51d1684283848e87017c42842d3857e0b4a39cd02f02ba3bd238bc53f11ad1bc634b88f68d6b1a9435e4641840a16ca2e3c04907321ce405545b38d321c54366874f0eea0b3c2bd45b18d323a122d3c6991afd163e2ea8a728b1b12f40cb4589880212922c3c135027227f22c0c70b05aa147e09a813913e1145e15f858089eb168c11742ff890e0bfa253c17902fe06f429044a38946129c55244df80be36541d74261813e098413244d3968a134659e8397167d129e55084a307222a6a251ca41154112164408137026a2d6a225c83d25ee217a213c47d084d1036239898087f3243c5c1417b823e05ea1fac3f50b8e174454d43f5953a176456243ef99d2309a1f2c05324450eee1dd83e507de15644f343efa13208ec77543e5848208d477f85591df90eee1dd90c50ab2430a1ddc3bb07ca08cc2ac90f287cb15647a843bb92be43c21d3c3a719c50ee6197819a874701f479343678f66197a1adc1351c550bfe1be943c85cb04dc47b42dd806a008c0a04297852e286409a8b54852f04dc09c89d084f702740388c3884eb11f42258e4684e3186430b8c2e849f06f4908424b8d361ac46268dd7060a134c7cf422da6b2128a10ec6170b8e159c32e85170af107be08691c0838725bc26841c18f22386a0d8c7750c361b320d1c38d081607920bac697147104663118794822b1a3433f8302821f051444340d3889e386200bc0fd07e900461968364801f1b6c7e1400d81fe215a002c05b1ef9000e0e08e871d2e001407681c11d0e0194006800f002204347b5800324de005c677822d1ec23d6c17684ed1ec63d9c0d4829d07aa34ca00bc0051a5a0042001c1c11d0e333466580031eb6092c35984e303e208a45dd80038fba1c9c0e08e87000608cc7ac8f61000a00440868f6b01da037c0e08e87001a003c6668ccb09da138c27784e903863d9c0f68f6d07aa11ac49f8559093e3d9421888bb06b5000e0028011021a3dac27684e91ece3db423581ab00060a747b084df1ec5004674a8f5f01a63d6c14881c11d0e08dc08a872724de49f4008810f043a087c00b83ba821f07040878004802304543938f5f01a63d6c14881c11d0e0f547b5821d09d200447b641159ebe034c7ad81b105220704743823708ee06ac001c00501da07047438065022a08747b583d50005034e006800f13ae055a001c85300060892008c47724de001407681c11d0e01941df801103561e02003c04307b6284a002c1751d2a001406981ee800b04647b581c11d0e001407e80071eb60a4411b821d049e068a0f7c17500de09c423881ef1ed109c608c8f6b000a001c7ad829103823a1c11b80fd022a08762c481a283df04647b5800f24f505d67aa81c11a1504660038f5b03823a1c0028237052211ac07e83d50e2e160c4c68f71076a0fe432440cd83ce24fa003c1c11d0e0034007822d19dd00160e08e871ebe00147b780cd000e3d6c2d4824a800f05d47b58f5f019a01cc007821d000e11a413a400784e208740f78f5d052e024c0e08e871ec205d47b580ff1ebe0334039800700ca003c96a932711be0b5c15c811901d509d67b4809d01d509c67b08f5f272e0fba10ec1ef1eba078414b81c11d0e3d840ba8f6b01fe3d7c066806508ce122c242848d1eda3da47b8821d094e06d47aa421d812622ac9d383a283df070474381ef046610320f7c1751ed6) (ReplayFast.packedGroup 6 0x21dc1fd845a907f05841988aef119220fa45ac07100da22d44668ea104623a8a466c233047a3f6a45dc07100de19ec3398306916b01c40368fcf1d3e08dc7e8487381b60adc037806d11d20aa445a47918f222ac443948b98a5a263a457cebb04623ae244bc20d0df921ce439807100da036c15c895d0df921ce031889710e6140c458488186663f148c848738f221ae418c485990161e3c1678bc88a8b0af42a2484d865e02f4311828c8f231e4427d806f00da009c00d8147110d1e465eb80270036051c03184f91275165e26d8f788acf159c2cb460d80be392a2e6c5cd1e9e18348bf45cd99a217347a0465d893a126c5df42d18f220b443378d7c887b10f432e481b90be206c765481d831214f43738464903337ec70947f1830e061400144d389a62d641c88b4e8fdf056480e476f83163e62124c76f04910b161628a93191a176c54f47eb84be3e023f3c1c705191f0621f8049079a0db42509059073503562ac80d48ee72aa42ed8c3a898f0db40358479259d13163658691098e131401c476594a60aac548422d845a020a3aec05904251d462ae84a48e7701fc426803f00051c4634c813b1a391bd6244842881ab11a407f80d510311b0e1ea89448c0f037407484ac887b10f4219860687d31a741f446bf81260a3c96a469f821a12b2330c881278223ea122cd050489193e0de8487242600d4a2f46218c9e30ec3108b108c9f187c30e8afe8a9708142ed85168a3f176c320451b8d2a2072189c6951bc9071e48e851f0626152c1958b3b038e07445b543138656247428f864f177a152c1898bf702ce071c5fe851b0c2e300228dc32b177a1a643bd873b242e1d9437a851b0c063012327c51f123a193c2a581c703a22f82327c64f038e2474189851f0a964dcc3c6930b1f7a059c0e88c4e8c9f04d42a545fb968607445964581866a400a2a5c313065e152c19589ff038e075c512454b923a071c197832b0a9616044fa89d31466140c50589ad00fa28bc10285df0e161e4c3b982ad04891606197832b123a075c2a5c9eb1392282415f89c9160a13f44fe45458d4a343a28ec49b0cc114665748282887713ec0a2435b8c2238ba19dc62902ed0b4e314861117610b162eb8c8c852f1a84687426f8c2e19020e9c135026e2c8a0e3c313065e097428084f911ba071c13782c503a628b440f8a23039627ea0e9c6a123f220dc3c7858103a623bc4f841d38d4247e4420877d106e1e843c782bf066a4dcc36188bb268a0c8c7318139052e05ac0e98545052a077c43985111baa17ec3a442c593b6271c350871123f20cd44208e630efa193c9a2426f839a071a0e5c96f17bd071e27c850106260cac197835b04ba071c5998b31167604dc13741c786b623742a58bf717e2207c5de894302ce12cc16288f70fce1fbc0e381cb0fe24c2c3ae87750a3a146434f87c105a611cc19d843b19d9152e1ad86a1026a21f46c18bb286b727fc4fe8a090d7e2722189c91d065e147c374835b09f213fc6d182510a960cac25f83130d6e25d43a883190fd5207e8298137026a2d7a3f5c14504a223b438c80dd0112221a189c14506860c4c534825111991c6e0e68bfc86b71fac28f832b065e1c6c42a86e9097e148c29f851f06560cbc457881f066a0d6c34c892a86b74be433481d716d60d6c519485597fa073c504471b90aa1a8434986e9097e1fac291853f115e1c6c42c8e2e90ab2154350832b065e28045db8fff1669215634986e9097e1fac291853f065622bc4968855243222e242ac92d0dd212fc3f585230a7e0cbc4578935066a215249ac1d1138d24b64578dd48fd71fac48ec8af1bfd1fae19781610a3e0cac457881f0fd62cec15f891c8fd71fac495cb6b03a2276a3f5c3350d321faa40fc81f17c1247634c921726160d6c5048fbd13f523b637186d511d9207e5de81d113f51fae40f869e8a3f22bc197832b09fa140428f87eb121e23c647881cf039a2cd2478c9d303ae27223f5c7eb1662075c5ab47eb902204d44fe81d71435147e28f88f11765147e28f88f1163d147e34b851f0fd5244e09a82e50cde38aa487c2bf1c851eee15f82050f75243634b869914b524260af8f269207241c7f588ff87021192473c5ef0d911b0e3618fbc915f0cbc473832b11fe140445748ff9a92185c45b861118ca360c62248f183ae07344fa48ef8a3e360a476c5b7060d239e19584f9115f184430b88ae919b3fc40ac9038918f13ec461c4fd0be90a6614e8299219122ee19a8d6091732c9c6558b34915f2ffc0eb8c58915313a412887d2914b075c59b412b825605fa44cc3392405224e30d8e4087130e2466c45cd87a6173216fc69d05bd092630a82488bbb177464f4889812640ca440c471194d21e62198e8e88830f7c2204871821a03221f6c46b07d9158604e856090a714e47584377a4f20dda20fc52b083d213601e902290671acc4c9483188fa2432402c52d10091ff6201886c8feb06e491e440f879a103a129c4bf04a51fce1658fac8f77184c60147918d2e1e423d9c6d51f611996349869916c9191602e9204895f016c1be844f07591106020824114250d4e1a983590dd50b8e4a39146839304fc09e896c8327124c205845a82ef05dc3fa8b7482ef35244188b6902ee2ce45b686950a062d1c24e85d90f6627a20bbc83116d207245ba8dc102ee))) (q (ReplayFast.packedGroup 6 0x1f1a171c2e30e3a32ec79147c79e4e455c1ea914a8f332aa42088abc8e3b324c1e68f1c86bb455c79183dd22790b9630b869704021f1c1ae82e48cdb1a5c38a874f072a15e43358b768c3b23ac409877a8afb3f1c0c8428b804e1a4c991883912861c3204dc09b012e0a2a2aac56920d90cce1ad833302ee15546ef8b9c8aab0d6c199802714de4c8c41b880b175a1754102861d1946333c5cc866d026215f41c682ba86670ccc1ad896b004e1a9435d88350f3220dc3c7817718da25bc4d843338aaa25ac01386a50d7621043be88350f3220dc3d0878f06b605dc6e7802711021c7470d8332910329444408a7e8aab0d6c2aa817692f30d0c706496f866e1c722aac0270d4a1aec41b878f0aaa25b667a8e2e92d70d6c54780270d4a1aec41b878f17fe05dc1028dce8e3b1a946e7871d046238e24b3c4010be90d6e013835a92c7241c43281a092c332cc389811892bf290c431820115a524fe08e8e68905b21b41e88f268e4b24fc0e6882d17f119fe33f87248fef1a0c3fb495786563c324a3c3cb12ad214e07f89468f671b4c3d944bb8976214a4aec6d50da2014612d828a809f1b54369804f00a20682125c30d04951e26308878884c30a8c130495b81fa31ca006c1ab00190886119822092af0f7c83549518c3a25aa4a4c29f1a6d251e0d59036928b185c4c249438c2e18445d6433386662baa49fca0303ae28ba243d14122960f348ab43f9804602ec02f8daa82970fe421480e90296121a458c0e9116124ee1e285c2923b1b2c5c3891c85ff020c8f282ff09ed24e60598188926f14dc12b811f201924d636c86dd05091ec613c87b0925b12fc1e186b3212a05cc27b492b8c7a3eca47ac13b17a1163e35c858e87d3188c1f4408d811a23d479883d91e7924867d38f2307ae451a293c4b70a5a148429388830aa61c6248ec4bf0f51085e10b8a3c84db09b418541438246050a48cc05900ba068247bc5370e0247b21a8c351124123be9a580c886ef0ddc04148ed964e0cd459a48e982a60c2a471c1cd1409237643f89dd08b923665748284919b14ac37548c99fb2109245dc4b709ed121e46b848707f11e5e25f8796916b413c55648b191723af446b48af9b7a020a1fcc4b90a5a0fe244fc4bf0aa63dca44ece0514b9220e34e86cb09721a421bbc67106ed21f646c84088fef1a3c17c84f68faf071c14547a5a0820574791475d850a1d74144474d86020c0c27684148e4b1a2c2d784f6804f175c013454d8e161e949a2441f8a9a148420f8c9708463542013c5e30d720b1453d870f0bc61a8401384fb155d1c5e08e83068d6b0cfc075458f858a21f471743b98e4a1e32192c32f017a14f40ce424984920ee4611861717262d245e386b518320c943c6874c864b0ce48cb930b240614fc2c783248d6b2f1c34a83390d52385427c8c1e8b1f058446b43b9858a0ee4124858f1abe2e3c5a283390fae33cc0b0871711050ee616282490772163c44b832d0a762e3c5a283390fae1fdc63f458f97862c8430b858e8773092429d8897077119363808010849309245a48b931846304c30b8e76849309246089055112d092612485d7112e09261248b8f168a0ce43268b45027231fa326cdc30c9a398a124cbc316f2092430b86b4912f185c71748858c5205b2441ca0d1829202634a8ba48e9b326c54f460990121d34304487d8c2e21de3088c2090eb186430b8c0a90e7144c330483f907e2962433d2112019216e75383ac907f081c52244c5854621320c8c32f03210ee65e18c2317d22e3c1dc8b44849309245e3401b80361312322c01b0c89072600d81c89027006c4b647a980363ad23c8c01b24f5001600d800480f7006c03d477b803629c2017c01b005d1d8600d900884a7006c129471380363df237cc01b1f39177600d897e8b2b006c2ca40eb803603aa01cc01b0071147e30b8b430a3e2a622aacc6b02621d6a137c5db04dd12ae7bd8760869f0d3c12382a30c4d0ee619986a5057e343c3eb871d0262058415583b915f5116e3118da68733304459f86170a3e2a520b5c16b19cd0d763c2866b0af509262eb8bc28323188c05e828a82db1c7c30b89670cbd05ae124881281cf05ac0b6871281cb0cac1b440db8c2e1dea039d17522de144c8414071982635e4611406385d6364a00dc0630a02006a031c85b003500ae1b68398803700ac00d8d5f113d00ae00d88b080531c0419683688037006c4ab8063003624643d48063003617744a84027827221f200dc4ff004e006c27d8147005200ac471889d01ce0394038402b89fe00a400d802709f6051c44e80e701ca00ac4b180718aaa150437c402b8272360c49b81cb12f100a627d802909fe14c4015402989f600a2037c231193101b679285591e4500a601484ff0057227401581cf110500ae442802b039e21d2015c1cf1b06219a014c027003600a40a3831517ad00a627f80270036051c015840101ce036c038806d003600a4255875b056e225a015c01b004e051c27f8191005201cc1098791065a0684038806f00da0d7401588b511d205640af88ae80571e44015807100de09f4375867b270622ea1aec79100e201bc22d835d06b20c0222dc6d91ac60a12039c791065a006c0138147034239b40c880db00e601c4037806d00520adc10680c310e61bf445a883f06ca0c2c36c868f12ea) (q (ReplayFast.packedGroup 6 0x1a2c346812e8b931a5458f45678d46159c2e4463b8042210a20cc63b0831164e1af83bd2286164c86b47ab841e367c20ec41d2031083648c820c8f330574698441d883a2c6c7048ade8e934ffc1b24475857e0b0c52a441d95922c6c58841e192da1e62062c023108205a43658b83170e24ec01188410d961a1433e8035006e078433880c523ca1c4c37785c30f8e17f41e7841c83c3008c4208b870b2218e414f8069127600dc2fc8b890c0a096c23a85f70f5603f40f08603243a069412e8748971318e436586850cfa008c01a803723ca1c4c2e187c70ca6107620e817c970f00dc114493b8046210401b82290d9624ec5c1d35726924d2c754808292771a1433e863912763092420c907010a037c085922710812dae29b8fc88fd3186c72d42d58fd21e3c16a901a967708145b54af396762bca5bfc6950d322d12579ca8b05522bca5bdc30f0d620c625adc71d16b5155e14882310aad2de639a92cd0942160c2f64b779836075c5f44b4790de176c392400983ba0024118905c940b2d1c0d0495f9032075c431c95f10c62cdc0ff8af2922f245c911455f8abe073c40c48e3940a238c0e78bfa96eb140c044922301ba007c0ab4b599602376c5ac4b7180c2016c028483f95f220fa5b6cf211e4a144c7674b6b855a15325b4c3970bb61d9a5b1c43f236a12823e5c0f30d7d11a623484330f952d7e25087c30e66020410087c09327007c4c94b5d8b9629c40444b5b97d607345074b5188f611e48a44b4f9aea3fa20b7c01f059605ba5a5c907168f3cb4692471785ba050437c87168c93120c3244b138db62c4a3dac7b50b85199e86c847721bd121631784848997199c2654b438a06239a59dc2ad055629323e8c32f0fa128461978623017a14f47dc47f18fe22dec7e64a0b9422282a59cc22b15b91fbe3f79060965315049008bde96471b2c297845a95bb1adc56e4543859635aa0c9c4b31bc6150c8d2838d032512d61c684b48b1b16348154b1f8d2e1a645ac4b1d8e261182585c5f1010a224257dc5db13652be6102820115a925462b4862912a1068e3b381a30f112b665bb866b1011227644e8e0504022b624fdc9fb09492326358869b11920c02577c4e301ad2bae09a89c295bb0b2c7f14a239886073c51148e191c210b256bc6d90dce0da2565c53b027e1834815433f865a0cfc1b14893872a2d2a410c82111252b1625288cd07de17ac8c440c195d2030253dd05900551e0e3c193871f9500c605b8a7a803b007401883af1fcd2ae66dc817695630ebc4a18eaa817314f405c8d5c819302740644aa5954a0212553ca530c892a960858dec9543156440c4a9f862a389a529c0371ac917069ce85c1033512ae0de84aa8aef178c55b44cf94a6014216ac13b05aa15dc2674a9d96ce28bc6368ba684a700c412944c18d361302361c2370d8507e62b781f888c71b44369846281cf024407348e38696238a361c46b0d85152e30b854a953714ec3b5827d15220672433c86704fa23da548c1a1023e3ed24b6c02712d92a3e9138364887b18a421e4a7f86aa0a0a520c0271481175e2eb85e3149929f619689ec94a7015c529426d8fea09b253dc53b027e068250ac53b065a40340d0813d242124de041835502d1052e0a588b883f30b240fc48678a6e24dc43346bb827620946a986ba8c33184430c8a148a3b186428e4a7182120a32537c4991c6a2d0a0a5c2dd0295298e374828c94a7096c06047978e021e5a520c6a110ba1af23b2ca410ec927f69a889fc91ff241437486e70b9623fa528c5cb02ca0a22520c2ad148118263048ce68fdb07b43f64a459566176c62347b180b21ec2521c619186529061548af894732a042ed8be49463186c30b8a4c945340b40ae8eec88c738dc2314a098c2e282250fc3951ce528363088c64905b452c8a0882d090d26261bf8a0d010901c64c48070902f1a5440b4a11893a12645084a1b976a2ea2509c157132d021e39180870ae108960208224941b1e7c18144b5892612d2504c61b1615215630d861715e51c6e38d885503ae28ca503cc29181e104460c4a0382ba4122500c393131d265e4cb8c8293ff3cbc0af900493fb1ba4373846508c6181c085879093f736c423148b19c32281c4588d3a898313046ad49ed8d9627b204ec0df0c91006e0118037013a006c72340c181820a124c4c989188e0e441ca8c3a93130e4c1ca8c2c919b463c4c4471b839e1c6a3cbc6cb1199108e414930519f613da129c7970846094a4fcc3f109ed27d67e3828293d744a487882312185210636986cb0da2020c2b5884093b317d44ec49e983c61a7a41cd18110723d4a4f3c643184a456a4bec5f512f906960d281a705b248e428a49d9858a05f24ebc4e51b7a20124e9cd9d006a10b23ccc799159d26c62898f4893371d7c429499782be05747e04491878e12424c9c035075d264624e84991545263e79c815d20a1263661281329313303c24d8c1e930b14ec29e83a8930738bc54f4981894a0d72211c42301d525be4b78ef492ff01841d6497d86ba09224bdd157228210fc7cc496fa1b20f5486e496b894a02324a1c05f075d24861d482e29103424c7c28263219121062328e468693181c1a445cd88fe1a7a046c08d0b9920e61ea918a8f8f18ac2fe83cd0bfd0d761ae87c707be0f6478e47c79e4e0f6c8a0471d9242) (ReplayFast.packedGroup 6 0x46d68daf0d1e1a0c00a8f85011e0bdc164859721ae02bc27690d90cce011483480990fea09440dc8f9504a61e4412d864521ba22042074045a1be06ac07b8187008902be08e859700ea13b41b0408f802a3e1403a877921be06ac0af8fdd0e72047407b882902e613b483490d90cce061c4218045844a006e86a803d011e0194000835f0f864b3439992d501520a4c12e82b721990056346868300ea1de486f81ab02be3f7439c811d01ee01946d68daf00ae006c0df81b920d2055427680150286136c27d84fd06c2092200ac66721b2024486a8057012e060c00981f500720dac00a83b7259a4b5414990cd04e6095200ac3cb12de0d8422a8f7a8027436404890c905321f545f388ab002a004c96693a70f9e0edc12e896f101e0d8200dc057012e1de439c811d0dee0bdc164833d09da43540a3836b21b2199c26d8361076e4b345f3825b2191000606c80dd00361a0c0008f8502063bd4022818302be1bdc7ee80570e2d011600d80011f0a040c77a8105219a07dc86e80d521be11b40d580450e82222486481f50446049c0af8fdd00ae09540588140808b00047c28223020a433408180d521be07dc86e801b01ba214c1a690d505ee1bda000c0d521be07dc86e855908da02fc076808f02f6127c3ef87dd0fc61ccc3a0804510a602ac0008047007a00348498ef502ca433415280ae808b01147ee812101ba060c0c380b482f707dc86e843f02f6435a022c1f721ba035486f855908da02fc07680450316106486b817b126202aa0bdc12103ee437406f8431086e23f486d4149a6fe0202090c50d02f60dc48348121030e3e12090c0d5003614341b888d720d205ec0c181851fba04840a4437182f6060c00d80dd0e3105ee1be8f8503ee437406a90df08da006c05f80ed01ba15641ff90d506e240bc20c90d702b23f740bd8738883310fc49880c687ff035486f86f32696438a1bec1f721ba035486f846d0036037408290cd0ab206ac111837121aa0d34429875f0ff215221b8c12705ee055a111c1030e7105ee1fe886481ab03543bc40b582f641a200dc01b016a03560fb90dd021243349ac864a816b1de400dc1f721ba437c2ac90df0f96436405a8f85011e01ac0fb90dd08da02fc07681ab0036003496a87dd06e2127c77a8431086e10fc08490db21ae433402a865b21c20ffc3c6401b81aa07dc86e846d017e088c77a8109219a0a3c864801b0fc21f7c966873306fa23ec86d437d83ee43741be830924e6424a1bec431087e1bd41be90d6803702fc0fb90dd01da037c6d6849f0cb610c421b90e10036436a111c1ab03ee437423680bf01da037c1b887e10ff6127c2188437087e436c86b822311f90dc603a81f721ba4b3439c815f1fba04741f682258b2e435a06ac06b03ee437423680bf01da438c11290db06e210dc24f80d50fc21f7c2149325083108968718acd219a04240358635044910a605f8375a59a268a112cef50356438c04781f721ba11b405f80ed001a4b5432887dd259a438424f815f08623f742c9805f09b60df49cd40b58f96436486f81f721ba041486680b50c96436c1b88105219a040c77a806b03ee437486f80bf0c4a0dd411290d686eb11b402184690866212c3f087df01aa3b9c11e87bd264a0a3c1cd860910f1089686d837103560414866806b03ee437423680bf01da089486483750d7d089602d90db020a040c0fb90dd08524e3c77a8965044a424a214c37103ee437423680bf192102d608290cd03ee437423680bf01da02d4393872f24de1d2c214849f0caa0dac21886f521c502d608290cd03ee437423680bf01da037c6d680b5093e196c32a843121c2438c00dc8bf0dea34542cf801a885302fc0fb90dd08da0eda05ac06b03ee437423680bf0fc21f7496680b51a5e003205ac105219a037c14790c9016a10a401b825a816b0414866828f2192040c77a81f721ba02d4227873721ae259400347cb8f96433408484ed0e711f2e0fb90dd0caa196c87190e10b420272325c65521c502fe0fb90dd017e43841ef8ef50212196c86640bf8f96037c05f85a10c9502fe3e583cb21c6254c86f895b21ae13b48178067036a02fc39c4acd83ee195486e40bf83ee437423780ed0212040c8668f85052a023c9c980be92b707dc86e83db1dea042432a90cc92a713943e5c3cb03ee43744b790d9079a3fac86b478d86fa0eb205fc0550f1a10dc86d837d017d1e3618491e721251cae1bd894283ef042c77a8065020e3e1401e808f021a433406e80d91b5a36bc39c815f0dee3f7408e84ed09d2138c27790d90cce437c0d589530f1a1c9c395926f12b61f2c1af83b721aa432486b836b15de07dc02f803892a7042c77a873902be3f74276811d1087165c1b0478d80ca042c08680ed01b201fc4b2864506d60a9c935477989d21ce22c9c73909da164c86c40bf875a0f8c21880bf1fb91bde77a873902be0c747ee462d9a52349c37541a38ad202f431684930345091e35583370c5e1bda0b5c2a90402176c0b5419f833e091c3bc44c583f6131234bc9a9026a296a19ec6f906791256631884316e50d3e3ad813126e61e343c7930b0f5e0d3c24a42d18d2e0b4249dc6a906723852421c26f159921062f685cf22b51dfe45b8d5f103d1a8e5348d5f12a510365968a8304de2fa21b7c36f087210343bf80aa825f))))) (q (q (q (ReplayFast.packedGroup 6 0x22c44b68527094e1cde46687f1142e1c7e5198223111d02ee0e384b70c4602ec1d3805d00a1105620a8a2b26b21fda38ccc5f186e307c4a88c5a8e2f17d41ae470b87de17ac4f346f5858a1bd2382c1630e051bee2c78574849f0b2c1278f7324211bde4838a7101091bd646691568d7f25b426688cd094a3d3c0af901c8d7b00e44dc81408aeb307c0e78a0e87c713ec27e801f244613e418c816907c6122e4b6871a887715d421543e3838e1c0c1f440cb8196007c0a9922307c613f421d40af815e20e406c416f87c6032c0a9801f01be05bc626808508770b144cb416f8902122c06f83e30a86032c43086b708761a6c27e816e8877007c065808502a60c645ad80271f11032e27d815307f60ff428183e3132e009c3878a45141a244c06543e3887600d41f146ab9f4225ca34bc8b712820804277468f92160da2341cd111a261baa333cb790101197e30a81448c97073c4e541c18382278409c89c48c3308144a246158b962812309c6111ced18264b186e50241177e95f89708b8f114c252459f800242e41198f248b274dcc1b84587a156434411a89ea8ac32114791421b84362e522aac39517950b3e36688170eea0b3a2a4cae11abe2b9221fc26f01b100ae3148c5c8037132427c801b094a45dc8c583db0a91006e8bb802b2316006c21f918118121564272918c8a9321947a9402ba2ee142c26484a5057621b47a98549005646022a4c50b057621b47a984ed0a9100ae021843100561ee4937835f08ee4634274854982ba418a2a3c30d02d1035630d80d48a57150437d44ef8d2e04dc09c899e893f248c63543b78d2a0eda00dc3cd003500c61978030883f14ac20f41ad865e3c320b8c1ad02e111a67ba8b910425113e029898888730cbc54d43b9879620b21dbc6130aa9036606c8a83076e0cd453940d994b210e421b869b0dfe0cb427e8a73152a0afc5828139152e036471543b7886e113c52c8439027211a454b8531076e14fc5399373104a0ee2234ca590272072c53943b794b21f4c1db8a72889f13f454a443d899a004221cc4370a0226940e78a98886f10ac1628617130510ae21b8be9168a10ac6118bc3057e10f4608844f1c56072c7c5843910e9113e5a2843d0272304221ec4fd0856308a21ccb23182910de21b834b16ed10de2158501184510ae350802710ee1af2214c6130bbe287a1ffc17708520d9c195861116ce15a41ff862908561d3c3ab871f02da217c311843d169910ae5b386950c221c521b3ca5f085605dc3148611166a10dc4768366886f3e0c59a44278d5618bc213442994be10a4215c5db16cd10a619d8adb14be0aa40bb86150cbe208c405899516cd109e19b882088330b1c5d8843310110ffe2ed8a5e87db185c52143b782c224ba176c99705da27fa122c2450e150e763638ff886fb3c3c3638f1686e32f74593826f14f10d86660834d9cba0f4472740f581ea1062077c0ef12d21cea19ec58713910bde20e83aa854b09bc55e4299826a28ca129c907201908963018176844728ec5168411142d07de5688a55147e081c53641f5883a36120e2c41d2175068e314853d0c46068a0e0c137026a2c620dfc9071409067e3088629104d061602b811f031e05020bdc53d065e02f40cf819082871c14794412f96ae31041378aac82430f945ae40e194063cba06cc60f13d9035634c81c0818f11ac5b140bf817e031c06a8896817f2bcc06a82b5017e17b418c9116817f2bcc06a80bf056a160c18c91170bea0fec1f88401080e0f2c8879111222a3c3c02687c106da12847c687c30e7e057c0ae839d1fd240d4264893e817f2bcc10780be81ab009c06340cb95f628da05fc2b5017d031e15a820f0eca107405fc319214502d62d98ab8816340a40ae8ee0815f02bc0588f53047a431a058c243047e3bba057d12b1e320904857408f856e2b5a024c619139a0eac4f7404581c206f40978038807b077c065401b87da012421f8a7a802b10dc4394013823a165a000c00100263bd400a902f02b2151c7ee401580263bd400a90e10036437400081c521ae13b420391e706e643644839093219a3e14134840e803700548708013080a3bd200ac01500263bd400d838121b9006e07f81b909da241427490d921ae437c33383cf07da156496687e10cb6127c86686510866438c2b090da802b004c77a8015120a435c8348fdd030a13a486f801b0796100c1f990dd0cce03fc2ac84190b963e1200dc001011100560098ef500021e6a009c0750e7213b403a877921be057c7ee8739023a03dc86c808f20d2005400981450992136c46b90d706c2010c1b6814105ba015c7c2818706de171c21f90db0862109c86e4013837e060c86f81ab023a03dc2cb807506c2435c86a90690cce43640328dad1b5e138c277801b1f0a3f1c0094015811e01d43bc866721b200540af8fdd0e72047407b80011b5a36bc37b86b709c600f47c2809700ae1ea4734859709f613f486b836100860d7c9cc872f00fe2a9c585403da0d2199c86c90df01ee061c01e811d0002165c05790d706be0dbc3e1804521b5023e03a87790cce057c7ee8739023a03dc0dc88d51f0a023c0c18178811f436408e803d011e436c2cb80af21ae23ec21c842a811f06e408e80010b2e02bc86b835f0f86011639980c70f22437200ac0750ef2057c7ee8739023a) (q (ReplayFast.packedGroup 6 0x6c27c8037118600e415d84dd11721b94369886b12da061435b88e112da071c0908045094a0b1446686bf230a1bf40f0404585de0b1446680448073230c01b801b09f213f40248feb00ae00e44b689d910d60b144668045094a0bbc8ab40458cfe1d4480e8f4f02b6418201cc03700ae089c46180451fd6071c00d84fd096e1a7429c8623074e12ec04d803902a6021c02f80bd0195021e31185390092071c34e816912e60fa41a9825b1269015e01b88c3008a3fac2c184fd038e012400d845f09f21adc25b869d1066015c29c8623074e026c043816915ba1772043c1c70c46026c35b89d906a223a42ee405f851a276441d405792da0eb402d84a5058a233435f90f1218644a40048fa8808b230c01b84fd0092006c27c84b70d3a011430786d10dca188c43588eb09ba171c2b283ad071a015418c82c51ffa455c79388cd02b64c8c821883709da202c38e85790855011627e801b09f212dc022902b0576122a022c4d7038e026c01b804909fa1adc25b869d008a0a34483805b00ae1b3c47585dd075a21341f140579f361baa022c1c701361a7402b8907095e011437581690ce20bac0414045806e09cc0fc84af00b6041448388c30092006c27c84fd0d6e12dc34e86cf10d623ac2ee83ad02a6115405e805f012e021c02284e518fa16f2043c0490d9e21ac33f8086812f05bc248405f8b5a017a02bc1c7118600dc27c84fd0d3a015c1e040878d6e16f427680c111c9015e3eb86850d9625749c387831daa1c8c8f2887108c100de27e85f1003613e427e80490d6e071c25b869d006e14e431183a709761bdc02b886b07d215c457481f3050a064402f883b06b2045202fc319112221ba02bc01b09fa0fbc02b4037803613e427e83ef094a015c01b8c250c86462c4b688cc80af071c25b86d10da605f426e80550ded00de00d80490d6e071c25b869d10d6021c81584dd006e1b941c280ba806f0124435801b0d6e071c25b869d2056137404686e50dee008c05d401b8d6e12dc34e80370da2006c0f8822b0036015c02480370da221ac31184fd096e1a74475859d1c0213e443282c5094a023421580d912da23345a482052185006e02b80370c461b4427e8049096e1a7400d88eb1c0213e425288c30b7a4d2c803808d01b24d644b683bb0e31006e01b84fd0c46015c2f5801b10ca1bf406c84f90ea625aa00dc03709fa188c13e864307de17ac3a9896d0412006a02bc69d096e1adc02480370da221ac05784fd0c4613e427689d700ae139402f8097120e1edc0a085a503921bf44b689b3039e2b0a0a0c9070c4617ac37e896d157a2b0c2a08ac4815f0e140f885b70ae1017e25b86b7009213f401b86d10c4621ac27c869d070a13b44eb8057038e2394185805f0ade2ba431d83c90506037c0748a150571006e00d8faa80bf017c35e813d0915015e34e8385004204fc02b857112da16dc472830b0e36017e12d8a7e806f071c01b802100ae014201bc05f038e13f402486b7096e1a7437b80af10d600dc0a081f10ae2167426c82c5029625cc12d8cbf0509052e1758f888283017c35b8049061602bc43588e5038e1a7426c86c50dd500de02480af10d6017c0e3869d006e15b426c86eb0282239435b804902950506057804910d615b401b822a815f071c37b84fd13b1017e26d84fd038e230c057805f0d961b4c276814100420fe426741418d0a1bdc0b4817d05de3f2c1f7405f815e054c35b81c7096e1a7402f8539115205fc0a0405f80be133a0c2c4a50de902be46184f902a6071c04d84fd009212dc34e853b027e13b427486f7030e093c16e861d0ed6088c0a981c70dee0b740f28185015e0fbc8a583b920f64504793915322b221d4215804301ee281c28982870baa2d02057c6f707de129404686430e06309441d80ae85bb05a49238082849f071c37b84ed00921adc34e824f017a09d447087c70b1617f421d817c849f14ec0e382238fea06720c3c13f0a7605540a980490d6e12dc34e86cb1106247429088d71b8e235457487d682ff14e41fc414b84560306362830a817715c43f6805f80420302024c4fd09f6017c4b6804900be052c0e3853b12c613e41d2404980be052c0e389b905920b2c25b8049205604fc01c84f9078a17c41f7896d094a233410486432315017e02482cb059202ec02f414b92da052c1f287bf009213e42ba838305d217d416284a5119a1fba0a5c2cb0092052c0bf84f9096e25b412784dd02820b7402b842d0bea0b1425288cd230a423c7d481870445093e27c82c9038e1b94267824f0bea0b1435f43838bea2602127c6e505921a2435b81c7096e1a747e3875c817714e43118fe701760aec01c81410706079202fc04905960b2434684b70a72188c7f380bb057600e40a0838b064a1084127404985960b2402f8049012e00e41d0837b073e241c27c84fd12da0e9625285f5074a233416282e9082b3d3c0ae9060874b12942fa871d082a1c2a024c4f905920b2c02f87130d1a1adc0e384b709f613f426d84d70342149c25383a5009212ec58386f880930b24165805f0e261a3435b81c709b6135c0d0852709f613f425b84a7074a07ec1c684a508be25b446687f10e3e01221d2c38d00a2188c2e3896d08be1cda02fc38d05960b2434686b7038e12dc27c80bb00be0e9402d8b710dca13f42e381a108be) (ReplayFast.packedGroup 6 0x17140c887bb030e1d9c27e80ec83232c8408b8618831f061462685c50c1e10ac41f80b4831b14040c241898ea61d6a0c3ce3507fd06162c78b49085609bc21b40f381e609a4157417f932203620b8c29907fd032e13280cb0fd63e320b7c20f038902ce1968721016623040c44151865a2a44806414b8d021d820a0cbef150a09bc598413f9c5619bc378413b825e0d9c1b881390385016634480591b0d024604884c6802f024400b400d81220032096c0910ea904a60489020824b024448a411f81221c2208ec0910f0103ae04892d4819f02443ec402d812248da00ac4e909f6049c092811d0a0600541c48d730dc61b84688819b0efd005601683cb09da054c0928035003e033c8ab907b2296454c8ac80150a263e6433085cb0862174a067c091079604a40938111003e00cc20384f512b200047088e1d194a385c1098d8501f60662016c4ed02a605440168033023e04b4075848909f608a42818027141a054401680eb0b8a007c8e381e3148a102406792bf0e1e04644468913136504b608f85c50a0613b40a981510d66049408e802d0066037c08481050452102427f8955032e16fc27484fb071a0e244968027147628b438d8a23146e1d8c3b0841c823f054c08e80330452009c08f8ff90cb63fa208fc5c50a06047c43d84fb209a2aca08fc5c5024a047400f80330b963ddc0cb89b304263a2a08bc65d06e103d67f7815f1e2d03b626883931125036e61f8a2702760a5a068c9710d3a1912065c26504c2098c85140c18fca25c2004c0c10112042488b80df120e3e647148e271c4a488c1f288650042008c85d8ffd0792160c004800102b208a482182f909e616da060c0890212445c085915701da241c7cc914b00d611ac91183e510ca3fac01d90bb1ffa45044bd848704d21dbc06c80f5054e034205dc5cb065613341f28ad7051902be0eb812e81372aac1378c3e812f02f412b4093823e165a048c0930d42024c6af809117c62282048c837012218444db80938126025a04ac12f02720ffa049c4fd0b920254048c0910126262c49980db02ed025604a80930c1502664b881a0812f23cc34c80950126182c4cc408d9a42343432a8d2a810f489c0b140858d3a142a03ccd351ce101de03c807701b1017e2c983fe808b13ec27c84a48063011429d81c70062066a022c4db038e13ec29d8031096e2b2c042805f09fa006c34e80450686489c982812d0119011626d84f9038e13ec29d8031096e2b2c04284fd0036021c0228623094a023612483150e2d011602f80310a76255c26d84f9038e13ec25b8acb010a04f427e801b0d3a023425280450132025c41d897c813331d4409404589f613e429d84db0062255c04684fd003625b402240978036071c25b869d0d660b7c16681eb11b1023605e89fb1965021e26d84f9038e13ec29d8031096e2b2c042805f09fa006c34e8317066629a48968f1b010e0f6c1e89133225e06b4140847f09d613943a2876d03c9021e5f581d7183d021604281030339017e27e80310a7613ec00d84b709f2136c02f8317066629a44bc405f8d9619f44ab825300be108c041832513a5017e2fe82d90d96060c1da84ed09ca479437785150f4e07940b882810eb218ac18d8416806313f4018813d027e026427d801b096e1a7402f80870d66204c04b91bf02d20b7c16681eb0afa092442d808d0e2d025e00d805f010e025c1998343013629a4706409b813200c409f813d10261acc0c7801b096e1a7416f82cd03d6146204bd35f02c5021e01884fb10ca021c046805f003605cc27d809b012d023627c805f0062063c09e853b09f6006c0e38607094a023490983e926be1c1204dc4fb010e17cc02f835c812f190c4c6408d821a129431189fa810f136c018405f80360c52018c4b7205600c41bd84bb004600d427d801b02e61a7402f86b3117606f4909885a80bf13ec01881c70a76008c02f84fd003605cc2f583ef132d017e0428103034100c63ad84b7205613ec01883ac80af1c6c6af872480930c548ab40458412190c18a8840806f4e7c146401b89f61a7425b86b70092006c01b84fd00ae011202cc44f02d1015e1f785f107ca05f2022ca530fd900de00d84fd00921adc0e384b70d3a00dc435804500be00ec27c806100ba37dc0298df500b20e9c81588e10dca015c25285f50df60d7404684ed06160d5493b4057863223942748d8b12aa17d416280572281017e25b869d006e1adc1ab801a808b12dc024869d006e23ac00d80450a7225fc25b86b7003600dc024869d10d6167402285390a7614cc057837f09fa129404686fa80af3c9c7cc915922a641ec07b836e808b00dc34e86b7003612dc0f680399bea084a01bc01b09fa1adc25b86850da600dc02b8039008a481c26e4057803612dc36983e502d2015c90382eb0ad6137202bc0370d0a1adc32385c2808b1b2c34286b701be09340b4803905d60bbc17f40398bea16fa01bc00b0da61b2c00d82d7096e0ed41e283c723ca20bc01b84f909ba33ec91784ed031a0f9494d85150dde05a431b82d905d611cc08b83770b2219c413b84e70bf203f49514037896e006c3698df5075a20bc36591e5076a002c16b84f919f61d4c27683e50a2a1bbc1bc81690c6e044c04a82eb036a11cc1bb85910ce209dc22a84e70bf24a34951401b89f613f402484b70d3a))) (q (ReplayFast.packedGroup 6 0x5d47278e5d00860db4054862d02b635540608111802a1b8c36f81e705de364c07cc75d041d030600a8e0301f2397433b86730b7e371411b89490c923a0a054c0151c0603e434e9207018205146e2897104ba060c1f381110e520b6c3998de1015209dc67b41758802031a067c0c708023302063c07920ee031c0949077002a11fc0ba8cc11c06019407c820f14a609741e4858309ca13b473e8d55036a06042da8dc5046e033c23994131cd5033e14880cf04ce00b20c0c6e10cee19cc37186d70dbe16ec903815b0c5905d634d82c4825304a4707816780c20054371869d0dbe083c52982130762115401b412983f61a6c1078ca50252259c7134129802a379c12e869b0d3a090c12c870f0e521964399802715922acc1cb871115521eb44d980bd19c101ee03a807b0699034602180411b19031e1b0807b80f61354658407b879e0f5c656405580f21b8434e86df1cea33041e68e4f0752264c1a080551639007637086e30dae1b7c660815f02ba18b40098d5480331a6c3b9401582ce160c34d869d00320b5c03d817502a604a40c084ed0bea0f2c1fd840101ee005411080411b6e36cc6df898716be057c66b8e691a0d00560c08015003201ec339801d0d36059c0ba84ed0bea10041fd83cb09d204a4032815302aa160c37086e30cea1a7433c80c7160e2b8c529820f01a2063c7e4825d08ce09448128193032206660af8d06832738ec7168e31081e33920c8c0f700ca0a7407592cd077a057c68d40c79af6366c6c88d891b1a365c23b829d018e347a0c7cb070ec2083a0c0c07b0ce605d40b38677030104a603d867302ea059c33b8129030313b42df412980f600740ba81670b061a6c27684e906e632f464c8cb1195211dc034829d0bea0f2c20083bd1972031e9cc8128803b05d403d801502ce19dc3398355003a329427683730b7d00760ba807b02ce19dc33984ed0b7e00640ba815500f6059c27480c7003a24a2063c01506aa05d42748e2109da384407b807b0002006416b81670b060f2c1fd84010442383c70e8d850ab22b8c0638ce082eb01ec00c801502ce19cc33d830706aa40fa03dc0150696059c2c1807b0b4616a40c083731d8605d41aa818f0d361a7407b815f02ba33f46a38d591a82051423c82a10352060c075811d259a1d7c1de81d9079620520c7c16706e6160c34d8c8f198a32c465481a7054217d41e583fb080232b465c80ff012105d60ba8d3c8303006417d86e3002a1b5c177836282331a6c078c4070be901ee00c807b05de03c46aa86e10dc61b5c36f815d02b233048f7862c81e31a6c00c807b004e0bbc0b386770d3a1c3c1628a45078638f409c8c6f091e03c41079215083a1e6464a40f18d3a059c34d8019058a0f0c0138a450e1e009400a8761113e28e415f881103962f442b98c5280f7059c00c80150dc219dc37186d70d361a7436f8e27004a009c07882b10e1e0b1452283c31c7a04e434181451b2a0cfc13d807b0232197c43e40f18d36083c0fa401980324ffc34d8315242a060200cc1670cee03c400c8dd9080e0ca200cc01901d21a6c18a8181994a1b8437186d70dbe057c0ae8683063a34f200cc0150562006437186d70d360c546528363109e057469e40f18d3617d41628a9e81c719dc34d85c506520b1200ac19101c603c436f86e314421a6c18881670cee19cc33a8679124a06041908b8b031e34fc19489f9002a055a0c8c0e30d360c443518e0a81e3288434d8311041e361443181f7068e0cdc70540e382ce1a6c05f89250302331c12e80e30b061a6c34e83cb07860c6444a89011c3a3844235840f02ba0ef47078d3d0f86054c3998f7901e222ca0c7c69b01c717d416283191c4d0076370869d0dbe04340c780e3003a12a20c7c6770ce601ec3da41678d3617b40b341858d361eaa0b3c69b0b9e059c34d864304123a0a0bac15d1949059e01386431d0618bc01386431d06357c3148c6081b310746814079830a14040c284fd0856147c1cc818f00f210ac06c87951682150425981670966185c59083350a821b348d28e150a561ddc33482250645059e0cc80d9168210ac3ca8185165a313459085c5030e185c40389cb034605da03cc42b01b206643ca8079030a063c59f8ad51682187c2a081d7165a3134590818702ea059c0c989ca81b3064406c842b087e17ea06cc191085606640c28c4d0b8a03641378b3f030e2c8c1728ad4832310ac06c879500f2061434d826f1396064437f8a7c8323185c0c841878752061a0ccc42b087e06620c3c0ed0b12061c7954199830a06641ff8b170c2e1a5437f80790d362c840d68a7d12762d020d6c64b07fd0666206819901b20cdc45687af0a3610aa0ccc0d9085609bc58b407981b210ac03c8695031e183c0c8cb2d0b022c820c7c43f085506362b4841880f30364215826f02ee063c03c80d9085605ac2ed87bb15aa2c5c31182c30319063e06c818f0bb610aa0c7c42b00f2183c06c818f162e35dc3a783b2831f03640c786290c462be4673880b10461fa460b8ad4831f03640c682bd1641063635486e50c1e061460b8b3d031e063429f88030866112a0c7c5690c52206c3c480ed0a0a29ba0c6cb3d081610445a08521100a12c407683b680f303640c78b7f08561b9c0c28623189a171418686d90c1e06340c88c0d00f230720c8c185189a) (q (ReplayFast.packedGroup 6 0x1c00a803d0086007434d8dfd1b9a36a46f380c11c0617d402083fb1bdd01062c180150d360f0c6f984a10f92491418a82d711bd001e01e801d002a1a6c020820f03d24e4412e821300c2001c02e8dfd194236a466e8def018202041ed8e0316f201e41f88df280bb001c02081e904260184107825d272200f400e869b00ba090c11b8dbf19ae36cc6e280810bea2de41f88db680bb00740209391000e07a41098061041e0974021803d0d3632e464c8c85195a0304048400780824e4400e81e90426018402e803b041e0974021803d0d3601ec0038cb9190a32b432d80918caa02046608cc516f2168465840078dbe1b84232869d000e33c47248d2109460f2c0c580ee800f160c32d8655000e393c6d98e510d86168472240078b06001c393872924de1ccc250808119ee33e42d08cea80f700546fe8ca119ba37bc0a480068083010c01e801500c601040718e02808300540318d81007a36a40ee8ca10082007483f8dfd0d3601bc02185830bea0f2c17e872724fa087c83385a1130e37ca031c69b007a01bc0218583003a005437186df012201ec65c8c990cb6195482f8cc1198a1dc42fa80630b424e641e5828d013f32c47d984a1123501ee021869b007a01bc0488583003a005437186df20fe01ec6df865b0caa37146e485f500c616841e5828d1b6e0bf4393926f111612846dd88bd1b6501ee021869b007a01bc04880410b06007482f876924fa1ccc39383e707962a4c06385f51cea01ec003880d1c9d02462c1803d003a32546bd8d970d86196c32a8d911b3e16846d0406f812201bc64a82371af501be11e806e812300546508d81046636a2031c0430b061a6c2fa83cb00c6171401e801d002a28c40488ca11b0236a483f822105fa107435287270ffe49f448840918b8a160c32a8091192a35ec6d086c30b423642048c1010d3610746a2894f052611b40db8125193201040964063807a007400a8cb91b7e37f46cb907f046e06bc82f4043803a1a6c2e785ed1cea005470186550c863a0a01ec01d002a1b8c34d86df043200f42f685cf15ee33047018e750086018c6cf8285047a10745278a4d0caa159a031c0150dc61b7c0f380f88087097410780151c06367c12f8de0807b00f4067801d00c6033c04f80c7008600f400e80ad0121031e00e869b079617d44a540ad841e160c05685a31cea39746cf823d171902b634d80bf0696083c2c180ad0caa368411e8041130e3982056ce791cae365c14a823d00820344393872d24de1e2c7d980f31cca22f467840918d36027c021820f007a033c2c1801d018e168c2fa80ad0796024472b40c79296102403c40ad818e160c33b86730d3616e42fa83cb0caa39847288da1094218f4068409f807a033c00e85a90b6a39d432a8e82808700f4067801d0086018e66085a3198a195465c4043807a033c00e80431cae39742d186551cc1010e01e80cf0b06007400a86e30dbe010c2d18e75129601e420480cd051a367c45e804101a2018c735404384ba00f42c1801d0cee19cc34d85b90bea0f2c04f8091015a394402184a10f864e64399872f0102034467c92831b4102b632a803c8123005483f869b1cf2392414a80911c3a0c5417582ef1c7606cc6a7409f802a1b8c36f80cd051a22f404f8d971cca010449580d0813f19546d08e6f00820344031c63d111500f60678583003a005437186df1c0637f465085a90b4603ec6f98e0707aa044404f8cdd007a0a146c98de700c60bbc6f58d39054206cc048811b025237ba01ec015003a160c0678ca11c0616a46f985a31c0e37f404f8cdd0222360481e869b083a25b46f38431015a03ac6f788bd1bf2222c44d87c31b9a4ba401e40eb80ca03ec00a869b09424b3418a82eb05de18d46f58d39036603aa056c0151942010400e8dfd1be60f5403c80fb0b060fec6f7836d09421f0c9cc873f0e5e0e6c100807e813f00547018dfd01f604446c0804107aa1b8c34d86df013e0a3420e896d086202b41358e2e815b02b41ba87348223005434d80cd2506083c6f78cdd04ba199a067c015019e328400e8dfd07be01e42e285830ca2381c2da8df308120f7c00a80cd1b0204442204129917a37e2088c46b20f9033e2e28583003a033c329865b1cf216d472b83d700f210240668243002a41fc371869b0dbe365c020841b1cca22f4678828d04d2175c20e40cf803a196c65c401d803a1a6c16291b307d600742e280a98cee19cc34d85b90b9d00760548015003a0f2c1f583f70802031c7278cc11c06367c72e80d10e4e49bc68f835f0b06033a068c23d11a501ee6cf80151c061b8c34d86df051a33dc20e8a4108620c2200ec0790d3604442fa801d01a201ea088c69b0bea3302068c4ed02ba3552067c47908e23a0c68a8e6a818f0344656804d192902a60b380a88183005411d8239194102a605485c5025219dc33980c10302031c06785bf240e044467e40cfa08e02a2063c129015203040c080c70b8a0f2c33b8673019e05d464541818b8a005433b86730dae1a6c34e85cf0efe16fc6f480110631033e067818102b6345a0c0c5c50cee19cc0bad2070b7e411a067c15b019e005434d8d1b1a1a0964393926f1a3e160c2e740cf804e171433b86730d36481c2df84950c92228a060c0a92096031a054c0c707d6031c1e581290dc21b8c36b86df019e) (ReplayFast.packedGroup 6 0x44fc89d851320e5046e89490c304d23ea208cced10a263cca088c623120504063728a62809f47dc160851d08f60a540274007800e1aaa07dc007142103e6003842481e7001c4fa40f1800e0d42077c00711ed035e00380d681d7001c1a940e3800e1ea206dc0070b6d0366003877a81a3001c80740cf800e0bc2066c0070565031e00387f28183001c09140b3800e20ea056c00710d102a600388f8813f001c13f409b800e07b204bc0070dd502460038690810b074c4f88139138d01ee71f8b8480bb291c5ac40558a5e0052004c3331a9a01546af800900f2229c02e88370f1e2a7202ecd5f0bc212740cf81cf1469015600486b90062142a027d1f703aa06ac0164009801225b400ec0070a6e1c041958623012e0acc05e83250f2e0fe47ba821300a100260138009009e0074145404f804e357c4f28a35057a4c8c41b8835232e25b400387a10d420cac34986230f2e27dc00a8c5511320ce41c786010a2100266af8a610d7217d403c85e70d720c5400483a280871ac4364403da29608ec78f4015807a1404042805d002a01e403d8a5d16aa0ffc0bb807d093a10a200ac01516c22e846288613187d00ee1718078802b005401e805d0076013c18686ff067e0cb41b482a3008614f422d80b3056d010e01d803d008601745b08699189a171403c8f01185d010e0038015007a017401d804f189a171418686ff067e0cb403c8617008602441b183690872219c02a8186809f151c02792228123001c18686ff067e2842021c617113a00f401d8c4d0b8a02d201dc03b00850236197860880bb140c01e403b80ba00ec52e8617055a0234740882b0efa4d14592408d80760cea00cc5db00320ab431f408589fa00f201dc1d7007501fe2e880788077017403f8085007a00ec103850900f2155404d40858a0a00f203fc03b040e0aac2a683708077017401d8015006201ee04d86170b4d018e363817c80bb00f428081d7189100f601e8d5f17aa2d8455b803d00ba2c0c0ff85e31895017655b803d0bc600f400a932318fe312c41b813103f61e840bd82711be1014e24c8078807f0e5403c401580a600fc00a805d039a2cca02ec03f00ba005403181cd17ed01be308813e80c700fc35088a71ffe20dc03182d51799018e01f80270d7630fa029c4f900a50176280805280ab19043368aaa80a70054029804380862cca029c05513a207440294055839a27cc4d58b3b144d014e00a8bf307fe0dc46248b3b1569010e543826f17e900fe4d589d104de289a01dcb0304de292200cc20510b1005601f8015007600644538837004e37fc28d861b17aa2c0c00d82bf01b500fe00a803b114e20dc28d8b60802b006418685030a0213f40a28043189a00fc6898053002a04ac3e2824a80a701e451289ab093a01f41ce80a51d49005603c801500fa3a944838954802b073c00a404393a21404020c1cf07fd00fe09a8139143100ee5ed803b065628b45b28665026a4dcc3c987751e2a30c43118c5318ae3ab4442403b957a2c2430d86650e1a47cc5b28faf17b5006601d8019007b314c1528b648077357c5d0857716c2289c00ec1350a890066280850300f213f400c83ff144a2e7c09782bd11ea0e54624401989fa00642818079039e278c50c82bd1cce0e545134019839e274200ac5011569001e34d80070bea00ec003c01d000e100c00c80150032001c1f980a8803b007400c800700ea1b8437186d70d361a7436f890709da37741f78e831cba01543fe862d0342121200ec01d0032001c34d803d0082377402185cf0032005600a803e8087042c2ae89c080830464003403d89ca00760038381000e1a6c00e80f10dc21b5c34d869d007a249a01fce831c06195473a403d8032001c34d83f31cba37742e7401d876a31ba00cc0070dbe1b8c00c820f00a6084c0f48a50803300f400e8007002a1b84371869b0dbe100c1fe84070b960a342328185083a253400c403d803a001c00a86e10dc61a6c34e86df07ca241c0df828d103e00f406c401d803a14fc3128027129d007600e869d000e1b843718614803b001c00e8403007a007400380150dc21b8c36b86df080e00fc6868d210cb618b201fc69b0d3a1dfa01ec69d0289007600e80070dc21b5c1c085628077101c003401d8d360212003c03d003a005434d80430b06001c020805d194237346d4907f19fe49f4393803b07962a4c2fa8e028077005434e82fd00fe360401d803f257e051c686405d8d36010400380430b0600f400e80150dc61b7c031820f257e09743ae802103b6017483f807b1b7e0a4482e932724fa1e1c39382af069601bc1e58a930bea39d203dc01520fe1b7c371820f0eba076c010825d257e160c37086d70d3a196c03d80910696027c03f803f028e341c316808d0d86168468d409f8e4e1cb493e878b20ba0abc1478da4812301ec34d86df002a1b8c107875d03b6008495f858300de1c9c93e905d0632000203dc69b079617d44a3406f8d3a01fc01f81471165017600386df002a1b8c031820f0eba076c144869b0082010c2c1803d003a32e464c865b0caa41746608cc50ee217d42d093990796027a020c007008600f400e80150dc61a6c36f806f041e0a24020805d197232646528c9d018233042fa83cb0b061a6c18a82d711be1dc49cc8655198a168404f405d8d3a08dc2ef81988083)))) (q (q (ReplayFast.packedGroup 6 0x185c0f281711c7e0522017c4fd09f6006c2fa802e8023011400884fd09f2015a024c38d013d011600880450092188c27c80b4809313f402280110012006c02484f9057604c405a81670c2e01ea05ac4fd0036062c00481090169012627c8049008a11541c684fd002213ec00d80e70d3e1f9c05f40e789f6012400886072436011422a838d09fa14e400d8481090602fc0e3828d062a17d44ec80eb02524564379915a817f00240c5810923a100460228539009213ec05f801108aa0cb43a981a0802313f40088031096e1e8c27d801b09f20aec5528607063a039a008c45308b2112427c82bb027a13ec30386d9003612dc5c081d9036e07bc8e09227002102fe27e8031017d04a678d814d02be0c747f84045808a0122084c191040e0ffc0e78108813f0c4c04f407b902201ea056c4fd0159012646380488137026c8b9404989fa006c0244105a11e46242899184814f3abc80e81ed2021013e7a285131e9901060f280531865006e27e804f0a72006c0c7845f0012006c299812d0082073c0a84041825a14ec38691f30a7214cc08280a7008104160c081051b9501062998129008104b629d801b0a7204240968174814f081c05383ff0296110c27d8198825b05ec10381298296067a027c4fd009d039e0c9820f058a17d4514404f8036013c00484b7025215fc0734129826204a4096818b1021013e27e804e829713ec04d404f89f2006c0c580090d6e12dc27d84dd03460e340c681290296061c0a881e5038a04b428b854b03921f34400882300f2013c00581850f4612ec37c80910aca20220e4c80b10be027a0e2c1cf02e9063600d816f096e15fc004416f81ce04a2017c31502dd00560d98015038a072401741038432453a07acea503ee3fd2061c26f0011023e27c808f018503be09883650656250415480f4818714043bf40638efe13bc0b481e100c5023e098808f003a1c0429b832d0336063412b8563020e13fc280906f020603bc22c80c3003e0892081c257120e2762047c5010262095c047810309d2157450d84ff09ca08842fa8996811f04c429b832d0336095c113850109fe2f6400e832d0a6e1c04483822b011e0c542a786b484574d84327822d0bee1814301809e844f0074380832d056e0d92112c1d903fd04d603e8ee0820b060409a817a811f0da404b810504fa023a111cf5113623b62110c1f103f20b8210fcf97222a09a485b415982b2410210cd1550a2641e2109c5ff03f218aa104c1a30e4906de0db8036833f1a541674191825206440cf420183ea455a0ffc1b3006d01e61f0807883fb0f3403c41f987a601e20fbc3d100f107d61ea807883e70f6c03c41f187be01e20f6c3d700f101f603e807883d70f6403c41e9879e01e20f3c3dd00f1079624e807883c3179403c41db8a1a498a0ecc50d24210056291801483ab149400a41d38a5200520e4c551002907162a98014838714c400a41b78a5a00520d9c4bf002906be365801480b319f402c41ad8462417a0d2c61715b106360dd874882db1abc5a1416b95620ea20b3c33b0012027c22f809902ce0604387818c82cf0cec004809f0132117c38a870f0c460b1c205831305a612d40b640e7813e059c073816b0011068e2ec807881370e4c03c4039813600e20cfc1291c7e15220c2c181040e06120ccc49700f10496490807880130024092407b801201ea0b7c00902dd05c600481708327002420e419180122baa0c7c0090c41062e0048afc830f0024467418580122bfa0c0c00916a505ee0048a1682eb00244e1416780122caa0a8c0091619052e00488d0829300245d5412d80122bb2095c009150104a60048ade821300244ed40e780122992069c009156502b60048c3c813f00240bb809f04de049204fc009159d02660048a0c80e312e400a403385520ab457a402780662ce2004c0271c5e2c3c1ad80091abe31146ef81768013006c27d8008809f075c027406b91720052028c9070dd204040288109119500de2908014805b0e4403c4029806e1b441968029051a172c01b86d1065a00a414293870d9e09741a585f902d216440348291264206941b280fd0e0e4c1c0164029806e0cb40388037003a02f42e582730bee172c014858b0cfa1a1c035923902d20d5445784f680d718dc0ef86cb002a0b643d385131c8e09d40699413085a1bbc233862b03fa17f431c836b00d61564026829b01ce0dc2038c6d30da201447ba819c806f00dc0b286d30d961b3c19683650b96054201bc1690d960cb4038808323ca027c04c8079006e09d425787c6806f027c19686d30da200dc68081a0813f1b4c196827908d2067204cc6cb0bf2026472c8e470c56122432a863881331b4c27d80bd0c4e366404c40718da60cb41aa85c1034a17e438393590d0e191c9ab848d12e900a63658e5f126d007627f85010a6e0cb44b18071005201e400e8701062a02b4326868f0b82276404f82c50bea25b437e8997024a2aa43a98a00815b01c429b832d12c609f44ec80ee805314dc014816904fa02b2038c0310a02007419685370e0225b41d4819d0956258c16285f500e2263c8a0817305e61704177826d0c9a12fc20f814a824b2f945b78129024a2dbc5f28afd05ed04a651b8135141a2042092cbe516de283415f8e2b027200c462340b9817a071c3118037051a02e495f89608247) (q (ReplayFast.packedGroup 6 0xda464380511899039619589fc80a30264376810b095a11f425288c508c627a422d862300a1021e04c8607094a1bfc04389e90b9a0cac3118101190e151c19340878132021c37f80e501de026410885c5092600340488009028a004434b88b7128a080a077c00d001213b40874087810e11fc2e6887f16262b5c0914087813203bc30386ff0202045c3588c870dce27ec0868086822f026437f88e68203181c252800d088e015458981db03de0112077c607094a003422b84591062041c09191c108fe012c02281d4817742cc85881f71dc101a603e8ea480af126c603401d83b2130c6b7400d81320cb437f836900ae020c00687b100d2129404c800d065a1bfc1b480570f620074034c32d00122daa00ec099065a1bfc1b48057001a020c376801d02fe3c8c0ae904100120ea4088401d81320cb437f8369001a020c376801d00fa3c8a00ec099065a1bfc1b48057001a020c0fd82a3012231a42e2807d048a045a006c08300ae00241d4809901de007437f8083001231a42e280bb00ae12940c1834b00761394276811b1b2a04a442b8ec1001a05fc09e400d800201a4252859f0ac204cc14f800d133502ee0778083017503be04c86ff065a0da490a80990106015c19686ff06d2104c04c8009075200ec048850109ca03bc251807d020201b46fd411b894a221c088c4ed0075015e04c850301321bfc00480e118d21714196853d037e00a41b18369066202440f182b727fe27a42ca805702c204c43a9892f00760dc427684e500da24f40f9813c82030ea48588ee100fa128a077c20f216244f4550913e81db03b426940e18a020262014c0990dfe00a406640c58a6a031204fc617013d031604c8009028a116c08880c481230264280850307fe079404840b39d4a07d47fa40a38da21b4c0b48e1f120e486c08589fa8123024453080990a0600240488a5b007e02cc0d24091813202cc05184e909da1404281800900fa03846268b7502e63d047a78f511db2129430384770862055c01a89931e720db40488583077e1f0c9928fe11e9211f455d40918132028c0708c4d0a020ffc27480ef0a0601f40598b751e9e181c0ab86af09c6049c8f8809081c3026405186c70a0601f428083ff09d203840808f2280f301e44d387cc820305dc47786291e5103be04c80630d8e05a4070c0990a0600242e58865099a0f941c080bb1aae087c08d89408147028c059c0990a0602ca051c09901de0cb428185010dfe046c09e814b013203bc08d813d0a06040403e85010d5e31340518997025208a40a486fd06aa21c40708f530de607bc7a841498012177a094c0091ca5046e04c832d0a061bfc2e58865087a258c91181970376070c00f81d882030264077832d0a061bfc09485cb099a0f944b1838106d20404363811b147904a604c80ef065a140c28086ff025204f40a4814b8d8e05a41b489e9019a16220a4c0990012365428181491286263a0a4c00914b600fc530413d81321e943638414825304a4443412d8a8206ca094c0990d8e265a077c0990a020ffc07781290d8e00240a28503025a265c0e781e1133d04b604c86c70a020ffc28185cb099a0f941c081cf136a267c095c1e1023504a604c8009028a1abc37f86c9110e101404c8159073903be04c8009028a1abc37f80ef0d92026437f888706e60392078c07d03c23d3a077c099065600240a285030dfe03bc50d85cb099a488c0908365003e188c0bb8a770fe2273c4ea89cd16d2267a077c0990d8e140c1c089970167068c0f08a6080e70264357853f0a8213dc0e1887f006d017e04c806300121bfc07880b30106017c03981e101dd01ce04c8063016600240a28da700e6017a081c07d03c23aca02fc0990012018c6d38083189a13bc081847500be26a44cf8bd1007e26ba02fc009121a073c52581b100bd040e1b881cf1341020e281809880e7083c2af8b7c80c7026428180990daa3134081817d00c600a404180730bfe07a42fe880f0f65018e004814500c5040e04c86ff099a2a3c04440c58012018e03183788107026462686d30cfa028c04183b5018a1b540148963041e040c377847f081620bc5638c8881070ed40d786d50da63fac27286ef0c6e102c28987a701063efc7ba8ac7005208346444123962a129208cd0c31dd2079c85f410983ce07a479e4105a2fe07dc7a7410382fa17f40f5862a80e7084c0be404f80e6040c082810903ce013c76b4109a2da144c840410583e207ac08c4103820607c40f58f3682073d340f3917080e7088c03981f302090116022812281d700bc78f80c3805e030c8a540e78132039c37f8371039620440d7860f00f5039e5fc837110220cd41f6834f1411034e04c850303c1030e0f89146807b000401e887b124a00ba057c0af028101165b681f7008902fe1ff89ad04de28ba04cc009013101c603881b6813302fc04c816e817f02640b340b580aa0052056c55b099610d204cc0c30132034c487812a813f00fc0d18ad880f70cb40e1809680af0cb449c404982062db40fa8045a29241d42899144806316143248f28805f00bc0f681f91e4500be1008f26803707f40f98f1e802303d47f9400989fa13ec16284fd005e059c00881fb0012006c05685b28037006c017803100221efc15d401b89fa0124004401189f213f4017803102ce004400484fb0036) (ReplayFast.packedGroup 6 0x12c00781488097020c4324035801203a200fc117120e2194044890524460e0402580dd01be007c011805d1fbe255401a831f08b903a604180e8804b00947fe40e981c203a2080c03f0c2e0b42074c0e9012a079402e8381021d03a60a2814b015e00fc7f98905021d033e0e08337030a04dc08140c1a28244e40f68f1c814f00cc52782ab014d00ae317802a811f2a8c1568100811705fc252805c805b00b40cc812e80e344e40458f1e809f079402e403583ca282a001c0830006137c041805d0142000c4328035020a062a01ac05d013e020c05080350006219431584e109da01c42ef8119011e013a038c2e701b5013e02e80a10106000c43285df02320514070804f094632cc0c0404f8006020c4328cdb1e6900d6001808302120024395805d0006020c070810910ca18ac05084e5006a13841e480cf01d213b40ba809f009e1a34078830a809f0174432862b006a00240a280cf02ea03044b88e690232237404784a3027601cc8b8403590fe219401a802306f6051c02f807101d20764027410980ba219405081050ea6062a082c1090209062e79a917303da45a201ec6db0dba197a006c00d007902be00680ae830f00345784185801a0cf204cc00d041100ce00680328087010c04c4181801a257a09dc00d027505f600688e280b3003402c417b86fa02620bcc00d0f3905de00688f082eb00345bd417196ea02620b7c00d14cd05b60068a2082cf05b404c4163801a24920b0c00d11490566464809882a3003442a414d898202620a5c00d0e4905266348098828300343cf413d801a218a095c00d10dd04a60069366824f3d2c04c41238d620262090c6af0131046e3568098822f141c04c4111801a2ffa086c00d1515040e0068140820300345f640f9801a2cba078c00d068903be006834281cb003452b40d9801a2cda06ac5e90131032e00682b4818b003454440a7801a2a32050c6c701310236364809880d70034569405b8d820262023c19504fa025a012c00d168d000e041809900d600940018fed008e402c0f384cd1d5d011e01280031fda143c2768a1a804b171480880a703d224148054003819600340018fd7008e402c030837b004a348c02e88490b56138406c830e808f079c1f28eae80070264006823f0006402c0f38eaf0a0221bc046895e800708fc0658849018a16d402d8fe50006077402380a08197194c80f40c586f600241d740a180fe06b2023c04704d21da439e81a30415027e006830e80f70264006807b00ba1b1c281809b14ae03c42e583e5099a073c4e4808d02562b4a04dc1d700f5024604c850300f9023e04790f1048208fc77e91ef0b0d023e11a823304623d3c8f7912880f703841ff406b873a4072034c509013100a601489ce80c72d2c007405f879200246ca405d81060174791815f0f4a3fe4009811080bb026428180990b963e5c70f88651fd60f942668ff9227a42dc88a815901422dd427684e90e6a0b5c358914722aa138c966932706da11dc1df85570b0603e4000405580fa034c7934051825e00fc09783ff012a2f42025cfeb10ca01aa020c09900fa040c3638ea4805300a4070812e805300340e88140801b026402a804b00820024281805d001a2d6419580290c46051445b805080bb0264025850301220814006c09900960784020800901c204bc0f2800d0d8e01f402e90c307023bb202ec09900960784020800901c204bc0f2800d061a1b1c2ef92bf07ca03c43038a1280ab0264025804100120384097800d0d8e024402a8c2b040a176c28181e5094a03c41f290c280ab02642818099009601542ed804100120384097849b001a1b1c25283a90135015604c804100120384097849b0096003418686c701222e6c28180d5039e12945808a1d011a03c2025c099008200240708aaf00aa140c0254055801201742778041155e185c048802914ea01541d5405d8082002455786170122204453a40558122002402e4041812204e404c800d061a01a430d861701c2010457080990c1e0034363806301221bfc24f807b10ba015419388ff00bd010604c800d0d8e018c3078da70122184430b808f093e015407080990c2e247c2818040811f0264006830d175901a609f809080a3026400686c70242040a025c099001a1b1c00484a5075205fc25181a322e5010625280410132003436381e101e2219480e400d8132003437f816c801b026441e800d0012012c0348051013e021e0e789a880a30264025805100d2185c10885c5107a00340488009028a021c01f89131fe634244ce89ad018a0ea2043c0990012140409740698132012c0348501157d01a6006804b039e26ba025c08f013201a404c883d009602441028087019603940f28501012201bc62c40e5813208440068009028a0e72065c09100122f3c15f8e2b0c223112043c091040a00340434069907a003400481451fa60f94034408f801a02441378087801222da028c08f001a024400488b48097026428080990dfe181c0258c8706920cac4f4816280970264252805108a211543038c4d010e151c22d804b0d3e00340048993068205e412a80ca8097026400684a500a21144043854708b6313422284550c0e1204926804b13d2032e2e2838d001a00244c9834111b6277c4aa80cb137e06944dd4087a436014604c8607094a003437f808701ca))) (q (ReplayFast.packedGroup 6 0x165c49e80151f12079c0f5865300ba058c7874015800a05a4091805b0b52034401d80bb094a03340c04013816e03ca008c011010623ba008c001000a017400886dd065e010c06a81e500410046006800b000a048c009801106020c0c7c3812709d20b2404184ed0076014c4c2860d0e250046000800b0b460042009c001000a00340918013037a06e418083050b6a1fda009c001000a002c0b4800d0246004c02d80d50b32168c2d080c706023e1c01d81d909d226140048037012e11340254013801a0004009800502461d32009c001001600462da808301d500360418011000a002c0b48001001a010c07586db0dba004c00a84ed1ba60b2c09480091cd9005617a80da8027003400584e101d5003602e80130016002444384ed09d2003405940138002002c3a9803b09c21d4c01d859b0b52016c02e800502d2048c06880d7002603340bf804712c9004e0f280b08023181c078400b8002002c0098011120e2414044886501ba1632008c013120e00441b989050702219402e881d00463fcc7f4802d009e023a008c0110009004e002811701aa004601e80428017020c0a5800b0926007c03a81a30c2e003c30b8103025e00a400c8086801f00fc03c400b80ba00240f283ff025e0254080814a800300140048083001e0004126816506fe042c04e8add00ba34940f28095169d0006005808300120044752802f001600140088ea501060b5c00084ed09ca21fc75f8f251e42019c08981b5029e11cc95580130b9a192478780171e51004e005800109ca190c0154001801e020c00480010076264c0094001801600447528083094a14f40008f1d088a115400e8bd28003002c0418011094a1d6c2098f0f01fa192479482951e3e11e400a800f15ce00040a1812912ee00cc78d81a90c650056008800f010600240028543002612940cb853d020e115441891c1008a0052009c03b075201841a0896104290046002800f0012009c4b8400f8016020c002801100263c7c00d80431e4e03ac36d86dd03d212940188f1d02fa11540078093033900be04a848503ca3ca4064805c80470254252803900ba04e402b40138026006e04185ee8027020c4838009000a010c36d86dd00c6020c004814502fa01fc7fe8083001222dc04a848503ca087401f80ae8023002c27284ed01060044011801b108e004a011c6cf02cd004e00282d700be0f24011836b24463c7475f8f251d4a013403381b50226053c3a3811f03ba077c0008af71e0d004600280591dc2006c48b400b8122002c041801113ba00246ca84ed175d0046005808300ba07cc00884e5227e13b481d800902b6014409d4011801613b4017400b810601dc03a80830012001400581f703ea01740ae815f002640ec060801102aa016c0a284a5001203ec09d81d7020605444de4013810600142528455088a114401784e902aa054c009801d03fe3fdc7fd8fdf1a3100be03a80830ea6221a00ec005024613a40aa801303fe00740cb400b801613a466a400b800a35b48a480750106002401a914d16a2012489c84a3001600bc734815f0021002e04181e72296016c0d580f700ea00240af80f5028a394c0c1800b00ca10c406680ab0e62047414d825521f101260418048806b01d40418035007601263a9815f1fe900d604180c8805f3e440fb8f92805701b40158f28803700140bc8158801b057c0368094800b003401780090242038404184ed09d2138c0b98169003600ec009863113260d041d4815701ba05b405480b512ca01240958005032d006e01781690036016c00684e309da020c07081210012181c252816302ae02a44c992bf12ca02ec09580fb0301006e00684ed01060384017803501ba181c00d4035801a048404686dd01de1b6c07081730106002418e819b0069014e02481d2805f05c4006401b805e017400d80c300e10146090853f00e615040a281b3021e355c27884f6809712940924035806a033c45b81a3226900e62528e3500b900d60a280991ff90036041800c8043032c1078819030e428a006c0e100960ffc0068a6b057a014455f400d81c2012c01a800d120a172c266808907ca488c43280dd0042163411480951acd003601c800d006a014c0658047031232ca023c0cb065e09740b4805d00fa022c02a88871d7e1d0c03381a701fe00ec78e85a90b420004099846f053e04743988081008e3a4a029c03900ba03840258035014602e403e8f0f00a6023a028c00900a1028e1078819026900e6070804b001a046c01a8493094a058c3038381014614f40588623017a213419287d1097a00e2058c20f103202c2053c6230fb5013e252804e8097075c025403d8b9600f4007404b80960024081404b81061324025408b8db61b7402d896300a9012e01a80e103ca01740518381094a012c02d80551f12068c086404b910e03342ef813d0161003604180e1001a012a039c12d00e5012e252805d011608bc000400d81c200d4025800d07fe29ac560807f018a18bc21382471b1e1314525404b81c200d40258169001a079402e81630692037c1178649000203a402d80cd02de1a9c053910c81d3012c1fa8f8881bf27741c390850299003601a804b045e14f40b480df019a02f4311805b11220034529908681bf032c2f7887a8117014c04581e5043630d2025c04b080e17ba025c5cb006a) (q (ReplayFast.packedGroup 4 0xe5c06c4005819601f40f0800b0036001478b400b80123fac0058089120605048af800901d9000e04180090032003c00e810301c200241ff81e500062ca4252816302ee070c053401d8032026a007c009003a006400f800f020601a40eb83fe803f01a40b083fe801f002400c801d0c2e007c2ed806907fe075c007401f803a01a400480190b92185c1ff870d0de21e14335857b03ae04f200ec0e10012032c00c83ff03ca000c05281d7003701ac07282a9003500660048019020604fc03786170221006e03e81e102f5006600480e103ae04bc09f8617039a02fc00480e101ce04ba00bc08303c900061768000802b02840004013810a04dc19a8184802346ac006400f81ca040c09e85b0801b126c07c400b8b961b943738a04800f027c000400585560ab451e400181c200140058001000e045c06a8145025600940698908800f001400580070b8a00240a2812b0296010403e8617012a079400780ae800f00140058055025500160068005001605a400081230022020c00a801902c6129429e801705f2001c345856d0b3a16bc02186dd085e00240a980e302d624640098181017500660028169002e0be4003859d0b5e03aa003c0070009005e0028123022a13b42e1401581060044006800b00020014091830505963f641808133110e) (ReplayFast.packedGroup 3 0xa80e10012000c00081390206075c04a400181c20ffc00181310002075c04181e500f61294052875b0009000600480010006004c01440058196006a000c009000603841ff8001005204dc0eb8184800303841ff8001000e020c0f2800500f614f425240078012243410b80e480030cbc00180e107fe04c4000800710a210d403d81c3036614fc01b88310341001e070801707fd0006005866301c20ffc29f8541038607fc197800301c2001c1ff81310eb606842e58831000201ec32d86570021002e004800301c20ffc09881d70eb6040c00680f9015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42989 : (runProg 6 (evenMask 217) (s42989,get4 s42989 0) p42989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7138,(R u1 Z3 1)⟩,⟨Z877,Z4984,Z877,Z877⟩,⟨(R u108 Z1861 108),(R Z5641 u114 114),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2732,Z6524,Z2732,Z2732⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4104,Z7372,(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5113 u84 84) u93 93),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5942,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6708,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4330,Z7659,(R u7 Z344 7)⟩,⟨Z1388,(R Z5271 u114 114),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6108,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3306 126),Z6816,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4655,Z7832,(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5426 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6358,Z2586,Z2586⟩,⟨Z3534,(R Z6949 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3826,Z7174,(R u65 Z22 65)⟩,⟨Z941,(R Z5017 u117 117),Z941,Z941⟩,⟨Z1902,(R (R Z5694 u114 114) u117 117),Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z6558 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z259,(R (R Z4167 u84 84) u114 114),Z7506,Z259⟩,⟨(R u7 Z1149 7),(R Z5138 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6735,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4390 u93 93),Z7717,(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5328 u90 90) u93 93),Z1464,Z1464⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨Z3337,(R Z6842 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4907 u84 84) u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1743,(R Z5482 u114 114),Z1743,Z1743⟩,⟨Z2645,Z6398,Z2645,Z2645⟩,⟨Z3591,Z7022,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨Z986,(R (R Z5059 u84 84) u93 93),Z986,Z986⟩,⟨(R Z1945 u46 46),(R Z5768 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6596,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,Z4216,Z7555,Z295⟩,⟨(R u57 Z1245 57),(R Z5173 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6022,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3114 108),Z6756,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4452,(R Z7746 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5355 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u63 Z2404 63),Z6198,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3386,Z6867,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R Z4933 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1796 107),(R Z5524 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2664,Z6432,Z2664,Z2664⟩,⟨Z3642,Z7051,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,Z7285,(R u65 Z71 65)⟩,⟨Z1079,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1079,Z1079⟩,⟨Z1974,(R (R Z5853 u114 114) u117 117),Z1974,Z1974⟩,⟨(R (R u56 Z2904 56) u64 64),Z6650,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4276 u90 90),(R Z7595 u28 28),(R u71 Z324 71)⟩,⟨Z1361,(R Z5216 u114 114),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6796 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,(R Z4532 u114 114),Z7776,Z599⟩,⟨Z1654,(R (R Z5391 u90 90) u114 114),Z1654,Z1654⟩,⟨(R u108 Z2497 108),Z6245,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3472,(R Z6891 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u44 44),(R Z5570 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2683 56),Z6486,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3691,Z7100,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7146,(R u1 Z7 1)⟩,⟨Z885,Z4989,Z885,Z885⟩,⟨Z1867,Z5656,Z1867,Z1867⟩,⟨(R Z2741 u61 61),Z6532,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4122 u84 84),Z7385,(R (R Z192 u76 76) u84 84)⟩,⟨Z1126,(R Z5120 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z5957,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6714,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4348 u114 114),Z7675,(R u71 Z366 71)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6120,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,Z6820,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4676 u114 114),Z7846,Z657⟩,⟨(R u65 Z1704 65),(R Z5437 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6366,Z2623,Z2623⟩,⟨Z3548,(R Z6972 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7205 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5031,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),(R Z5703 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6564 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z268,(R Z4172 u84 84),Z7516,Z268⟩,⟨(R u56 Z1195 56),(R Z5146 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2079 u120 120),Z5994,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6740,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4400 u93 93) u114 114),Z7725,(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z6164,Z2347,Z2347⟩,⟨Z3352,(R Z6847 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4911 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1759 u114 114),(R Z5490 u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩,⟨Z3608,Z7029,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7263,(R u1 Z42 1)⟩,⟨Z1032,(R Z5065 u84 84),Z1032,Z1032⟩,⟨Z1953,(R Z5817 u114 114),Z1953,Z1953⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6610,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4230 u114 114),(R Z7568 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5181 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,⟨Z3119,Z6761,Z3119,Z3119⟩⟩,⟨⟨(R Z491 u90 90),Z4476,(R Z7751 u28 28),(R Z491 u90 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5361 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2423 u43 43),Z6208,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,Z6872,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R Z4939 u90 90),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1814,(R Z5537 u93 93),Z1814,Z1814⟩,⟨Z2668,Z6446,Z2668,Z2668⟩,⟨Z3649,Z7059,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5089 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5874,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6664,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),Z7612,(R u71 Z331 71)⟩,⟨Z1370,(R Z5227 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6072,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3209 126),Z6801,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z612,Z4571,Z7798,Z612⟩,⟨(R Z1658 u80 80),(R (R Z5399 u90 90) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z4962 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5592 u114 114),Z1848,Z1848⟩,⟨Z2700,(R Z6496 u28 28),Z2700,Z2700⟩,⟨Z3708,(R Z7118 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7153,(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5005,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1879,(R Z5666 u114 114),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6542 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),Z7490,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5125 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z5964,Z2024,Z2024⟩,⟨(R u121 Z2964 121),Z6720,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4356 u117 117),(R Z7690 u28 28),Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5301 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2308,(R Z6130 u28 28),Z2308,Z2308⟩,⟨Z3323,Z6830,Z3323,Z3323⟩⟩,⟨⟨Z686,(R Z4696 u117 117),Z686,Z686⟩,⟨Z1723,(R Z5450 u117 117),Z1723,Z1723⟩,⟨Z2631,Z6374,Z2631,Z2631⟩,⟨Z3566,(R Z6993 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7221,(R u65 Z30 65)⟩,⟨Z971,Z5037,Z971,Z971⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R u56 Z2831 56),Z6574,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z287,(R Z4182 u84 84),(R Z7523 u28 28),Z287⟩,⟨Z1222,(R (R Z5153 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6745,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R (R Z4406 u93 93) u117 117),(R Z7735 u28 28),Z440⟩,⟨Z1553,(R Z5342 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z6178,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4917 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u114 114),(R Z5510 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2656,Z6416,Z2656,Z2656⟩,⟨Z3616,Z7041,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7270,(R u65 Z63 65)⟩,⟨Z1047,(R (R Z5069 u84 84) u117 117),Z1047,Z1047⟩,⟨Z1961,(R (R Z5824 u114 114) u117 117),Z1961,Z1961⟩,⟨(R u56 Z2884 56),Z6626,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,Z7583,(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5193 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6040,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),Z6771,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4490 u114 114),(R Z7756 u28 28),(R u107 Z532 107)⟩,⟨Z1633,(R (R Z5369 u90 90) u117 117),Z1633,Z1633⟩,⟨(R u107 Z2438 107),Z6216,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,Z6881,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z774 16),(R Z4944 u90 90),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1822,(R (R Z5547 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u56 Z2672 56),(R Z6456 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3663,Z7084,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4076,Z7347,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5102 u84 84) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6672,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4306 u90 90),Z7625,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨(R u107 Z2226 107),Z6082,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 Z3230 63),Z6806,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z621,Z4631,Z7809,Z621⟩,⟨(R u1 Z1672 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6272,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3506,Z6900,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R Z4969 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1852 108),Z5615,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6504,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3733,(R Z7128 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,Z7161,(R u1 Z18 1)⟩,⟨Z917,Z5013,Z917,Z917⟩,⟨Z1894,Z5685,Z1894,Z1894⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6548 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4143 u84 84),Z7498,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5131 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),Z5978,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6725,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4374 u93 93),Z7699,(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6140,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z6838,Z3328,Z3328⟩⟩,⟨⟨(R Z700 u80 80),(R Z4715 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1734,(R Z5460 u117 117),Z1734,Z1734⟩,⟨Z2640,Z6384,Z2640,Z2640⟩,⟨Z3572,(R Z6999 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7248 u28 28),(R u65 Z34 65)⟩,⟨Z977,(R Z5047 u117 117),Z977,Z977⟩,⟨Z1931,(R (R Z5739 u114 114) u117 117),Z1931,Z1931⟩,⟨Z2837,Z6580,Z2837,Z2837⟩⟩,⟨⟨Z291,Z4196,(R Z7528 u28 28),Z291⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5167 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2115 121),Z6010,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6750,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),(R Z4416 u93 93),(R Z7741 u28 28),(R u12 Z456 12)⟩,⟨(R u63 Z1566 63),(R (R Z5348 u90 90) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6190,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z6861,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),Z4924,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5515 u93 93) u114 114),Z1788,Z1788⟩,⟨Z2660,Z6424,Z2660,Z2660⟩,⟨Z3632,Z7046,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7278,(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5076 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,(R (R Z5839 u114 114) u117 117),Z1966,Z1966⟩,⟨(R u56 Z2891 56),Z6636,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4260 u90 90) u93 93),(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨Z1352,(R Z5200 u90 90),Z1352,Z1352⟩,⟨(R u108 Z2175 108),Z6052,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3201 126),Z6777,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4508,(R Z7766 u28 28),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1641,(R (R Z5376 u90 90) u114 114),Z1641,Z1641⟩,⟨(R u16 Z2463 16),Z6230,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4948 u90 90) u117 117),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1830,(R (R Z5562 u93 93) u117 117),Z1830,Z1830⟩,⟨(R u56 Z2678 56),Z6470,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3675,Z7093,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4092,(R Z7357 u28 28),(R u12 Z156 12)⟩,⟨Z1114,(R (R Z5108 u84 84) u93 93),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6686,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R Z7645 u28 28),(R u7 Z340 7)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6098,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6811,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4642,Z7818,(R Z646 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5419 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2581,Z6292,Z2581,Z2581⟩,⟨Z3521,Z6923,Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z4975 u93 93) u117 117),Z859,Z859⟩,⟨Z1857,(R Z5632 u114 114),Z1857,Z1857⟩,⟨Z2723,Z6510,Z2723,Z2723⟩,⟨Z3750,(R Z7132 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7139,(R u1 Z4 1)⟩,⟨Z878,(R Z4985 u114 114),Z878,Z878⟩,⟨(R u108 Z1862 108),(R Z5643 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2735,Z6526,Z2735,Z2735⟩⟩,⟨⟨(R Z189 u76 76),Z4114,Z7375,(R Z189 u76 76)⟩,⟨Z1123,(R Z5115 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z5950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6710,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4332,Z7661,(R u71 Z361 71)⟩,⟨Z1389,(R Z5286 u114 114),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6114,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6817,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z652,(R Z4660 u117 117),Z7834,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6360,Z2613,Z2613⟩,⟨Z3545,Z6953,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,Z7176,(R u65 Z23 65)⟩,⟨Z942,Z5019,Z942,Z942⟩,⟨Z1908,(R Z5696 u114 114),Z1908,Z1908⟩,⟨(R u126 Z2818 126),(R Z6560 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z261,(R (R Z4168 u84 84) u114 114),(R Z7512 u28 28),Z261⟩,⟨Z1182,(R Z5141 u84 84),Z1182,Z1182⟩,⟨Z2071,Z5988,Z2071,Z2071⟩,⟨(R u57 Z3020 57),Z6737,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4392 u93 93),Z7718,(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5330 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z6152,Z2344,Z2344⟩,⟨Z3339,(R Z6843 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4908 u84 84),Z705,Z705⟩,⟨Z1749,Z5483,Z1749,Z1749⟩,⟨Z2646,Z6400,Z2646,Z2646⟩,⟨Z3593,Z7024,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7255 u28 28),(R u1 Z39 1)⟩,⟨Z989,(R Z5060 u84 84),Z989,Z989⟩,⟨(R Z1950 u46 46),Z5772,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6600,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4221,Z7559,Z296⟩,⟨(R u57 Z1248 57),(R Z5176 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6024,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3115,Z6757,Z3115,Z3115⟩⟩,⟨⟨(R Z488 u76 76),Z4461,(R Z7747 u28 28),(R Z488 u76 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5356 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2409 63),Z6200,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3388,Z6868,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4935,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R (R Z5526 u93 93) u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3644,Z7054,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4052 u84 84),Z7292,Z88⟩,⟨Z1082,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1082,Z1082⟩,⟨Z1975,(R Z5855 u114 114),Z1975,Z1975⟩,⟨(R u57 Z2933 57),Z6652,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4282 u90 90),(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5218 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6064 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3206 126),Z6797,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z605,Z4558,Z7782,Z605⟩,⟨(R Z1655 u80 80),(R (R Z5393 u90 90) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2504 u80 80),Z6248,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z828 1),Z4958,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1845,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1845,Z1845⟩,⟨(R u56 Z2684 56),Z6488,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3692,Z7101,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7147,(R u1 Z11 1)⟩,⟨Z887,Z4995,Z887,Z887⟩,⟨Z1871,(R Z5657 u114 114),Z1871,Z1871⟩,⟨(R Z2743 u61 61),(R Z6534 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4123 u84 84),Z7386,(R (R Z193 u76 76) u84 84)⟩,⟨Z1127,(R (R Z5121 u84 84) u114 114),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z5958,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6715,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4353 u117 117),Z7676,(R u71 Z367 71)⟩,⟨Z1393,(R Z5292 u114 114),Z1393,Z1393⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6124,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3320,Z6822,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4679 u114 114) u117 117),Z7848,(R u16 Z663 16)⟩,⟨Z1706,(R Z5439 u117 117),Z1706,Z1706⟩,⟨Z2626,Z6368,Z2626,Z2626⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,Z7209,(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5032 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1921 u117 117),(R Z5711 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2828 56),(R Z6568 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z269,(R (R Z4174 u84 84) u117 117),Z7517,Z269⟩,⟨(R u56 Z1197 56),(R Z5149 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),Z5996,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),Z6741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4403 u93 93),Z7732,(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5338 u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z6166,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6849,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4913 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨Z2651,Z6408,Z2651,Z2651⟩,⟨Z3610,Z7036,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7265,(R u1 Z43 1)⟩,⟨Z1038,(R Z5066 u84 84),Z1038,Z1038⟩,⟨Z1954,Z5818,Z1954,Z1954⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6612,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,Z7572,(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R Z5183 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6030,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6762,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4484,(R Z7752 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1606,(R Z5363 u90 90),Z1606,Z1606⟩,⟨(R u107 Z2428 107),Z6210,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z6873,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4940 u90 90),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1818,(R (R Z5538 u93 93) u117 117),Z1818,Z1818⟩,⟨Z2669,Z6448,Z2669,Z2669⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,Z7326,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5095 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z5878,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6666,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4295 u90 90),Z7616,(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R (R Z5231 u93 93) u117 117),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6074,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3210 126),Z6803,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z615,Z4582,Z7801,Z615⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6264,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4966 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1849 108),Z5596,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6498,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3710,Z7122,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7156,(R u1 Z15 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5007,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1885,Z5670,Z1885,Z1885⟩,⟨(R u62 Z2777 62),(R Z6544 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u84 84) u93 93),(R Z7491 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5127 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R Z7691 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5303 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,(R Z6132 u28 28),Z2310,Z2310⟩,⟨Z3324,Z6832,Z3324,Z3324⟩⟩,⟨⟨Z695,Z4702,Z695,Z695⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨Z2632,Z6376,Z2632,Z2632⟩,⟨Z3568,(R Z6994 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7232,(R u65 Z31 65)⟩,⟨Z973,Z5040,Z973,Z973⟩,⟨Z1925,(R Z5732 u114 114),Z1925,Z1925⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6576,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z288,(R Z4184 u84 84),(R Z7524 u28 28),Z288⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5155 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6746,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z446,(R (R Z4407 u93 93) u117 117),(R Z7736 u28 28),Z446⟩,⟨Z1554,(R Z5344 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6180,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u114 114),(R Z5511 u93 93),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2657,Z6418,Z2657,Z2657⟩,⟨Z3617,Z7042,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7272,(R u65 Z64 65)⟩,⟨Z1049,(R Z5071 u84 84),Z1049,Z1049⟩,⟨Z1962,(R Z5826 u114 114),Z1962,Z1962⟩,⟨(R u56 Z2885 56),Z6628,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4254 u90 90),Z7586,(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R Z5195 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2164 108),Z6046,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3198 126),Z6772,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4494,(R Z7757 u28 28),(R u107 Z535 107)⟩,⟨Z1634,(R Z5371 u90 90),Z1634,Z1634⟩,⟨(R u107 Z2440 107),Z6224,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,Z6883,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4945 u90 90),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1824,(R Z5559 u93 93),Z1824,Z1824⟩,⟨(R u56 Z2673 56),Z6460,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3665,(R Z7085 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4081,(R Z7354 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5103 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5902,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),Z7630,(R u7 Z337 7)⟩,⟨Z1377,(R Z5241 u114 114),Z1377,Z1377⟩,⟨(R u107 Z2230 107),Z6084,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 Z3231 63),Z6807,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z623,Z4632,Z7810,Z623⟩,⟨(R u1 Z1674 1),(R Z5410 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2572,Z6276,Z2572,Z2572⟩,⟨Z3512,Z6911,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4971 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1853 108),Z5625,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6506,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R Z7129 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,Z7162,(R u65 Z19 65)⟩,⟨Z926,Z5014,Z926,Z926⟩,⟨Z1895,(R Z5687 u114 114),Z1895,Z1895⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6549 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u84 84),Z7499,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z5980,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4376 u93 93),Z7702,(R u1 Z405 1)⟩,⟨Z1458,(R (R Z5321 u90 90) u114 114),Z1458,Z1458⟩,⟨(R (R Z2319 u46 46) u61 61),Z6142,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3331,(R Z6839 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z701 u80 80),(R Z4716 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1735,(R Z5467 u114 114),Z1735,Z1735⟩,⟨Z2642,Z6390,Z2642,Z2642⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7249 u28 28),Z35⟩,⟨Z980,(R Z5052 u117 117),Z980,Z980⟩,⟨Z1934,(R Z5741 u114 114),Z1934,Z1934⟩,⟨Z2838,Z6582,Z2838,Z2838⟩⟩,⟨⟨Z292,(R Z4200 u93 93),(R Z7529 u28 28),Z292⟩,⟨Z1235,(R (R Z5168 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6751,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z459,Z4422,(R Z7742 u28 28),Z459⟩,⟨(R u63 Z1568 63),(R Z5350 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2393 126),Z6192,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z6863,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4927,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u43 43),(R (R Z5517 u93 93) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2661,Z6426,Z2661,Z2661⟩,⟨Z3633,Z7047,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7280,(R u65 Z68 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5078 u84 84) u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1971,(R Z5841 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2897 56),Z6644,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4264 u90 90),(R Z7591 u28 28),(R u71 Z319 71)⟩,⟨Z1355,(R Z5201 u90 90),Z1355,Z1355⟩,⟨(R u108 Z2177 108),Z6056,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),Z6793,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4516,(R Z7768 u28 28),(R u12 Z548 12)⟩,⟨Z1643,(R Z5377 u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6232,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z4950 u90 90),Z811,Z811⟩,⟨Z1831,(R Z5564 u93 93),Z1831,Z1831⟩,⟨(R u56 Z2679 56),Z6472,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3677,Z7096,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z157,Z4096,(R Z7360 u28 28),Z157⟩,⟨Z1115,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z5926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6688,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,(R Z7646 u28 28),(R u7 Z341 7)⟩,⟨Z1384,(R Z5252 u114 114),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6100,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6812,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4644,Z7820,Z647⟩,⟨(R u65 Z1689 65),(R Z5420 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3522,Z6926,Z3522,Z3522⟩⟩,⟨⟨Z864,(R Z4977 u93 93),Z864,Z864⟩,⟨(R u108 Z1858 108),Z5633,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2726,Z6512,Z2726,Z2726⟩,⟨Z3753,(R Z7134 u28 28),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7143,(R u1 Z5 1)⟩,⟨Z879,Z4986,Z879,Z879⟩,⟨Z1863,(R Z5648 u117 117),Z1863,Z1863⟩,⟨Z2738,Z6528,Z2738,Z2738⟩⟩,⟨⟨(R Z190 u84 84),Z4116,Z7377,(R Z190 u84 84)⟩,⟨Z1124,(R Z5117 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z6712,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4340,Z7667,(R u71 Z363 71)⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨(R u108 Z2280 108),Z6116,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z653 16),Z4666,Z7835,(R u16 Z653 16)⟩,⟨(R u65 Z1700 65),(R Z5429 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,Z7182,(R u65 Z24 65)⟩,⟨Z943,Z5029,Z943,Z943⟩,⟨(R Z1918 u117 117),(R Z5698 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2825,(R Z6561 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z264,(R Z4170 u84 84),Z7513,Z264⟩,⟨Z1184,(R (R Z5142 u84 84) u114 114),Z1184,Z1184⟩,⟨(R Z2077 u120 120),(R Z5990 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4393 u93 93),Z7720,(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5332 u90 90) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨Z3341,(R Z6845 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4909 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1753,(R Z5484 u117 117),Z1753,Z1753⟩,⟨Z2647,Z6402,Z2647,Z2647⟩,⟨Z3594,Z7025,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7256 u28 28),(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R Z5061 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1951,(R (R Z5775 u114 114) u117 117),Z1951,Z1951⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6602,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4224,Z7564,Z297⟩,⟨(R u57 Z1253 57),(R (R Z5178 u84 84) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),Z6758,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4470,(R Z7748 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5357 u90 90) u114 114),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2415 63),Z6204,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,Z6869,Z3390,Z3390⟩⟩,⟨⟨(R Z754 u80 80),(R Z4937 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1805 107),(R (R Z5528 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,Z7309,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,(R (R Z5086 u84 84) u90 90),Z1083,Z1083⟩,⟨Z1976,(R (R Z5858 u114 114) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4286 u90 90),Z7599,(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5220,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6066,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3207 126),Z6799,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,Z4564,Z7784,Z606⟩,⟨(R Z1656 u80 80),(R Z5395 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2507,Z6252,Z2507,Z2507⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z830 1),(R Z4960 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1846 108),(R (R Z5575 u93 93) u114 114),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2685 56),Z6492,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3696,Z7102,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7149,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4996 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R Z5659 u117 117),Z1873,Z1873⟩,⟨(R Z2744 u61 61),(R Z6536 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z194,(R Z4124 u84 84),Z7387,Z194⟩,⟨Z1128,(R Z5122 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z5960,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4354 u117 117),(R Z7688 u28 28),(R u71 Z370 71)⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4688 u114 114),Z7852,(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2629,Z6370,Z2629,Z2629⟩,⟨Z3563,(R Z6982 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7213,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5034,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u117 117),Z5715,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2829 56),Z6570,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z270,(R (R Z4175 u84 84) u117 117),Z7520,Z270⟩,⟨(R u56 Z1200 56),(R Z5150 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2081 u120 120),Z5998,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4404 u93 93),(R Z7733 u28 28),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z5340 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),Z6168,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4914 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u114 114),(R (R Z5495 u114 114) u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2652,(R Z6410 u28 28),Z2652,Z2652⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7266,(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5067 u84 84) u114 114),Z1044,Z1044⟩,⟨Z1956,(R Z5819 u117 117),Z1956,Z1956⟩,⟨(R u56 Z2879 56),Z6620,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4240 u117 117),(R Z7578 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5185 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6032,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6765,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,Z4486,(R Z7753 u28 28),Z493⟩,⟨(R u16 Z1614 16),(R Z5366 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2429,Z6212,Z2429,Z2429⟩,⟨Z3428,Z6875,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4941 u90 90),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1819,(R Z5543 u93 93),Z1819,Z1819⟩,⟨Z2670,Z6450,Z2670,Z2670⟩,⟨Z3653,Z7063,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4068 u93 93),(R Z7333 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5096 u84 84) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z5886,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6668,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4298 u90 90) u117 117),Z7618,Z334⟩,⟨Z1373,(R Z5233 u93 93),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6076,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u63 Z3228 63),Z6804,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z618,Z4584,Z7803,Z618⟩,⟨(R u1 Z1663 1),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,Z6898,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z4967 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6500,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7158,(R u1 Z16 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5008 u117 117),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1888,(R Z5681 u114 114),Z1888,Z1888⟩,⟨(R u62 Z2781 62),(R Z6545 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4140 u84 84),Z7495,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),Z5974,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6722,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R Z7692 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5308 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨Z1726,Z5457,Z1726,Z1726⟩,⟨Z2633,Z6380,Z2633,Z2633⟩,⟨Z3569,(R Z6995 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7238 u28 28),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5043 u114 114) u117 117),Z974,Z974⟩,⟨Z1927,Z5733,Z1927,Z1927⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6577,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z289,(R Z4190 u90 90),(R Z7525 u28 28),Z289⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5165 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2093 57),Z6006,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z6747,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4408 u93 93) u117 117),(R Z7739 u28 28),(R u12 Z452 12)⟩,⟨(R u63 Z1557 63),(R Z5345 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2388 126),Z6184,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z6858,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z4921 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5513 u93 93),Z1765,Z1765⟩,⟨Z2658,Z6420,Z2658,Z2658⟩,⟨Z3619,(R Z7043 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7273,(R u65 Z65 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5073 u84 84) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1963,(R Z5828 u117 117),Z1963,Z1963⟩,⟨(R u56 Z2888 56),Z6632,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4256 u90 90),(R Z7588 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5196 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2166 108),Z6048,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3199 126),Z6773,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4496,(R Z7760 u28 28),(R u107 Z538 107)⟩,⟨Z1637,(R Z5374 u90 90),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z6226,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R Z4946 u90 90) u114 114),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1825,(R (R Z5560 u93 93) u114 114),Z1825,Z1825⟩,⟨Z2675,Z6464,Z2675,Z2675⟩,⟨Z3666,Z7089,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4082,(R Z7355 u28 28),Z141⟩,⟨Z1106,(R (R Z5105 u84 84) u93 93),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5906,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6682,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u90 90),(R Z7633 u28 28),(R u7 Z338 7)⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨(R u107 Z2233 107),Z6092,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6808 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R Z4633 u117 117),Z7815,Z625⟩,⟨(R u1 Z1675 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2576,Z6284,Z2576,Z2576⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4972 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,(R Z5626 u114 114),Z1854,Z1854⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6508,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3737,(R Z7130 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,Z7165,(R u65 Z20 65)⟩,⟨Z938,(R Z5015 u114 114),Z938,Z938⟩,⟨Z1897,(R Z5689 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2789 62),(R Z6550 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),Z7501,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5133 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z5982,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6732,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4380 u93 93),Z7706,(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5323 u90 90) u117 117),Z1459,Z1459⟩,⟨(R (R Z2320 u46 46) u61 61),Z6144,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u80 80),(R Z4904 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1736,(R Z5469 u117 117),Z1736,Z1736⟩,⟨Z2643,Z6392,Z2643,Z2643⟩,⟨Z3579,Z7010,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R Z7250 u28 28),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5057 u84 84) u90 90),Z982,Z982⟩,⟨Z1936,(R Z5748 u117 117),Z1936,Z1936⟩,⟨(R u63 Z2839 63),Z6584,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z293,Z4208,Z7533,Z293⟩,⟨(R u57 Z1239 57),(R Z5170 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6018,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6753,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z473,(R Z4448 u114 114),(R Z7743 u28 28),Z473⟩,⟨Z1574,(R Z5352 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2394 126),(R Z6194 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,Z6864,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4929,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),(R Z5519 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2662,Z6428,Z2662,Z2662⟩,⟨Z3635,Z7048,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7281,(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5080 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1972,(R Z5843 u117 117),Z1972,Z1972⟩,⟨(R (R u56 Z2899 56) u64 64),Z6646,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4266 u90 90),(R Z7592 u28 28),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5204 u90 90) u117 117),Z1358,Z1358⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨(R u126 Z3203 126),Z6794,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4524,Z7770,(R u16 (R u12 Z551 12) 16)⟩,⟨Z1650,(R (R Z5378 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u108 Z2485 108),Z6240,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R Z4952 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R (R Z5566 u93 93) u114 114),Z1834,Z1834⟩,⟨Z2681,Z6476,Z2681,Z2681⟩,⟨Z3689,(R Z7097 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4100 u114 114),Z7364,(R u12 Z161 12)⟩,⟨Z1118,(R (R Z5110 u84 84) u93 93),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z5930,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z6702,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4324,(R Z7650 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1386,(R Z5264 u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6102,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3302 126),Z6813,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4650 u114 114),Z7822,(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5423 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6352,Z2584,Z2584⟩,⟨Z3524,Z6927,Z3524,Z3524⟩⟩,⟨⟨Z866,Z4981,Z866,Z866⟩,⟨(R u108 Z1859 108),Z5636,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2729,Z6514,Z2729,Z2729⟩,⟨Z3754,(R Z7135 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7145,(R u1 Z6 1)⟩,⟨Z882,(R Z4987 u117 117),Z882,Z882⟩,⟨(R u108 Z1864 108),Z5653,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2740 u61 61),Z6530,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4121 u84 84),Z7383,(R (R Z191 u76 76) u84 84)⟩,⟨Z1125,(R Z5119 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4344,Z7673,(R u71 Z364 71)⟩,⟨Z1391,(R Z5288 u117 117),Z1391,Z1391⟩,⟨(R u108 Z2282 108),Z6118,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3318,(R Z6819 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z654 16),(R Z4675 u114 114),Z7841,(R u16 Z654 16)⟩,⟨(R u65 Z1701 65),Z5435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z6364 u28 28),Z2620,Z2620⟩,⟨Z3547,Z6965,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7204,(R u65 Z25 65)⟩,⟨Z958,(R Z5030 u114 114),Z958,Z958⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨(R u56 Z2826 56),(R Z6562 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z267,(R Z4171 u84 84),Z7515,Z267⟩,⟨(R u56 Z1189 56),(R (R Z5144 u84 84) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2078,(R Z5992 u28 28),Z2078,Z2078⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6739,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4396 u93 93),Z7721,(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5333 u90 90) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,Z6162,Z2346,Z2346⟩,⟨Z3351,(R Z6846 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4910 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1756,(R Z5488 u114 114),Z1756,Z1756⟩,⟨Z2648,Z6404,Z2648,Z2648⟩,⟨Z3596,Z7026,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7259,(R u1 Z41 1)⟩,⟨Z1023,(R Z5063 u84 84),Z1023,Z1023⟩,⟨Z1952,(R Z5777 u114 114),Z1952,Z1952⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6604,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4228,Z7566,Z298⟩,⟨(R u57 Z1254 57),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),Z6759,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4474,(R Z7749 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5359 u90 90) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u63 Z2417 63),Z6206,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z4938 u90 90) u93 93),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R u107 Z1808 107),(R Z5530 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2667 56),Z6444,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3647,(R Z7058 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u90 90),Z7314,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R (R Z5088 u84 84) u93 93),Z1086,Z1086⟩,⟨Z1977,(R Z5864 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6656,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4288 u90 90),Z7606,(R u71 Z329 71)⟩,⟨Z1369,(R Z5222 u93 93),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6068,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3208 126),Z6800,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,Z4570,Z7785,Z609⟩,⟨(R Z1657 u80 80),(R (R Z5397 u90 90) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2509 57),(R Z6256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R (R Z5577 u93 93) u117 117),Z1847,Z1847⟩,⟨Z2686,(R Z6494 u28 28),Z2686,Z2686⟩,⟨Z3707,Z7112,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7152,(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5000,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨Z2772,(R Z6538 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4126 u84 84) u90 90),Z7390,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5962,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4355 u117 117),(R Z7689 u28 28),(R Z386 u80 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5299 u114 114) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2306,Z6128,Z2306,Z2306⟩,⟨Z3322,(R Z6829 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4695 u117 117),Z683,Z683⟩,⟨Z1718,(R Z5448 u114 114),Z1718,Z1718⟩,⟨Z2630,Z6372,Z2630,Z2630⟩,⟨Z3564,Z6986,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5036 u114 114),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),(R Z5726 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6572,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z271,(R (R Z4176 u84 84) u117 117),Z7521,Z271⟩,⟨Z1203,(R (R Z5151 u84 84) u114 114),Z1203,Z1203⟩,⟨(R Z2082 u120 120),Z6000,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6743,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,(R (R Z4405 u93 93) u117 117),(R Z7734 u28 28),Z436⟩,⟨(R u126 Z1546 126),(R Z5341 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),Z6172,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4915 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u114 114),(R Z5499 u117 117),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2655,(R Z6412 u28 28),Z2655,Z2655⟩,⟨Z3615,Z7040,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7267,(R u65 Z62 65)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨Z1957,Z5821,Z1957,Z1957⟩,⟨(R u56 Z2882 56),Z6622,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z311 7),Z4245,Z7582,(R u7 Z311 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5188 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6036,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6769 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4488,(R Z7754 u28 28),(R Z519 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5367 u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6214,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3441,Z6876,Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4942 u90 90),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1821,(R (R Z5545 u93 93) u114 114),Z1821,Z1821⟩,⟨(R u56 Z2671 56),Z6452,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3661,Z7082,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,Z7337,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5098 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),Z5890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6670,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4300 u90 90) u117 117),Z7620,(R u7 Z335 7)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6080,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u63 Z3229 63),Z6805,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z620,Z4624,Z7806,Z620⟩,⟨(R u1 Z1666 1),(R (R Z5406 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6270,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,Z6899,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4968 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z5611 u114 114),Z1851,Z1851⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6502,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3715,Z7126,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,Z7160,(R u1 Z17 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5010,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1893,(R Z5683 u117 117),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6546 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4142 u84 84),Z7496,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5130 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6724,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4372 u93 93),(R Z7695 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5315 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6138,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z6837,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u80 80),Z4704,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨Z2635,Z6382,Z2635,Z2635⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7242,(R u65 Z33 65)⟩,⟨Z976,(R Z5045 u114 114),Z976,Z976⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R u63 Z2836 63),Z6578,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,(R Z4192 u90 90),(R Z7526 u28 28),Z290⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5166 u84 84) u114 114),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6008,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6748,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4414 u93 93),(R Z7740 u28 28),(R u12 Z453 12)⟩,⟨(R u63 Z1560 63),(R (R Z5346 u90 90) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),Z6188,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z6860,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z4923 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),(R Z5514 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2659,Z6422,Z2659,Z2659⟩,⟨Z3620,Z7045,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7276,(R u65 Z66 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5075 u84 84) u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1965,(R Z5833 u117 117),Z1965,Z1965⟩,⟨(R u56 Z2890 56),Z6634,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4258 u90 90) u93 93),(R Z7589 u28 28),(R u7 Z317 7)⟩,⟨Z1341,(R Z5198 u90 90),Z1341,Z1341⟩,⟨(R u108 Z2173 108),Z6050,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),Z6774,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4506,(R Z7761 u28 28),(R Z540 u76 76)⟩,⟨Z1639,(R Z5375 u90 90),Z1639,Z1639⟩,⟨Z2454,Z6228,Z2454,Z2454⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4947 u90 90),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1828,(R Z5561 u93 93),Z1828,Z1828⟩,⟨(R u56 Z2677 56),Z6468,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3670,Z7090,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4084,(R Z7356 u28 28),(R u12 Z155 12)⟩,⟨Z1108,(R (R Z5107 u84 84) u93 93),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5910,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6684,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4313 u93 93),Z7637,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1379,(R Z5243 u117 117),Z1379,Z1379⟩,⟨(R u107 Z2241 107),Z6094,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6809,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R Z4636 u117 117),Z7817,Z629⟩,⟨(R u1 Z1677 1),(R Z5418 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2579,Z6288,Z2579,Z2579⟩,⟨Z3519,(R Z6922 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4973 u93 93) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),Z5630,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2722,Z6509,Z2722,Z2722⟩,⟨Z3739,(R Z7131 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7166,(R u65 Z21 65)⟩,⟨Z940,Z5016,Z940,Z940⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R u62 Z2790 62),(R Z6552 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,(R (R Z4166 u84 84) u114 114),(R Z7502 u28 28),Z247⟩,⟨(R u7 Z1148 7),(R Z5136 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z5984,Z2052,Z2052⟩,⟨Z3018,Z6734,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4382 u93 93),Z7712,(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5327 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨Z3335,(R Z6841 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z703,(R (R Z4905 u84 84) u90 90),Z703,Z703⟩,⟨Z1740,Z5481,Z1740,Z1740⟩,⟨Z2644,Z6394,Z2644,Z2644⟩,⟨Z3589,Z7016,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7251 u28 28),(R u1 Z37 1)⟩,⟨Z983,(R Z5058 u84 84),Z983,Z983⟩,⟨Z1937,(R Z5762 u114 114),Z1937,Z1937⟩,⟨(R u63 Z2842 63),Z6592,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z294,Z4212,Z7541,Z294⟩,⟨(R u57 Z1242 57),(R (R Z5172 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6020,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6754 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z484,Z4451,(R Z7745 u28 28),Z484⟩,⟨Z1585,(R Z5353 u90 90),Z1585,Z1585⟩,⟨Z2401,(R Z6196 u28 28),Z2401,Z2401⟩,⟨Z3385,Z6866,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R Z4931 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R Z5521 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2663,Z6430,Z2663,Z2663⟩,⟨Z3641,Z7050,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,Z7282,(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5081 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1973,(R Z5848 u117 117),Z1973,Z1973⟩,⟨(R (R u56 Z2900 56) u64 64),Z6648,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4274 u90 90),(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨Z1359,(R Z5206 u90 90),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6060,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3204 126),Z6795,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4528,Z7774,(R u16 (R u12 Z557 12) 16)⟩,⟨(R Z1653 u80 80),(R Z5380 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2491 108),Z6244,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),Z4955,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R (R Z5568 u93 93) u117 117),Z1837,Z1837⟩,⟨Z2682,Z6484,Z2682,Z2682⟩,⟨Z3690,Z7098,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,Z4103,Z7367,Z164⟩,⟨Z1119,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z5934,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z6704,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4328,Z7654,(R u16 (R u7 Z343 7) 16)⟩,⟨Z1387,Z5266,Z1387,Z1387⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6104,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3303 126),Z6815,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4654,Z7825,(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5425 u93 93) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6356,Z2585,Z2585⟩,⟨Z3531,Z6948,Z3531,Z3531⟩⟩,⟨⟨Z875,Z4983,Z875,Z875⟩,⟨Z1860,(R (R Z5639 u114 114) u117 117),Z1860,Z1860⟩,⟨Z2731,Z6516,Z2731,Z2731⟩,⟨Z3756,(R Z7136 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42989 ok42989)
