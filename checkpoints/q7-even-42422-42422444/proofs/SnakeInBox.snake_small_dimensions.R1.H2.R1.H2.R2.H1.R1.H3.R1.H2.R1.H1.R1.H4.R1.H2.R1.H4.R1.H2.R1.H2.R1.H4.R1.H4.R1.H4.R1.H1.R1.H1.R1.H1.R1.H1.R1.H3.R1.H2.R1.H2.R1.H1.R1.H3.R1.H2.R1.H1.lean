import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31887 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100059182333963) (lf 548869) (lf 548869)) (node (lf 1333091880732508196) (lf 1026915279751708712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107619411) (lf 1144039658134208570) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 107763280150566) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 116553870163979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 1117012562409111592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 139646433149000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 12282224791) (lf 119856096297046) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 1026915279752052780) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 1026943867054456918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 6272640667264605274138) (lf 3440955) (lf 3440955))) (node (node (lf 14966841503) (lf 85767678803996) (lf 14966841503) (lf 14966841503)) (node (lf 125358554259650) (lf 1144014369366655030) (lf 125358554259650) (lf 125358554259650)) (node (lf 15235375275) (lf 118756651761676) (lf 15235375275) (lf 15235375275)) (node (lf 3482023) (lf 8191246178216592326704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 126450682626055) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 4832313384) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544182333624451366932) (lf 123158187999296) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711884985) (lf 107763951239216) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214731789) (lf 981890277923356683) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 819749695953223724) (lf 3959840787) (lf 3959840787)) (node (lf 999920078253867162) (lf 123159530176596) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 7010510422517748121612) (lf 3326235) (lf 3326235))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 100060390441014) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 9371981937213971415130) (lf 6778806339) (lf 6778806339)) (node (lf 3375433) (lf 8191327230915257237530) (lf 3375433) (lf 3375433))) (node (node (lf 6644097059) (lf 10469572636) (lf 6644097059) (lf 6644097059)) (node (lf 126457663250566) (lf 12885426234) (lf 126457663250566) (lf 126457663250566)) (node (lf 1958063) (lf 84672461881366) (lf 1958063) (lf 1958063)) (node (lf 3219847) (lf 999913478834339920) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 1008900883591462956) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1116998268757737512) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 8265123235300205346880) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529086) (lf 108864402407486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 14227767307) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1144008871808286764) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 125359358771296) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 10469310492) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926222913568) (lf 8412580088802280210486) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603336999258325028) (lf 16443015204) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 8191102056431446442020) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 139648446742556) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 139646433034298) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 108861986488346) (lf 974931) (lf 974931)) (lf 105562176487435))) (node (node (node (lf 80999653353768227677749252) (lf 981884783653765174) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 16643981352) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 15033172040) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 118761215164496) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046450943836164) (lf 16643981323) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 8486484175180238897236) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 999881586956828694) (lf 3244337) (lf 3244337))) (node (node (lf 990895282651824268) (lf 819740897981153308) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161584323) (lf 123157516910646) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 134704671424600) (lf 15504007335) (lf 15504007335)) (node (lf 3539297) (lf 855785095410728998) (lf 3539297) (lf 3539297))) (node (node (lf 30239321546787) (lf 8486511165991677591580) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972615) (lf 119852807929914) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 15972810784) (lf 1859795) (lf 1859795)) (lf 954848888546885639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 100059450884136) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 12885491776) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 118758396592166) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 123151745236999) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1117015860944044072) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584816600607743361050) (lf 1117012562409111624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 8191048000041778364428) (lf 3227925) (lf 3227925))) (node (node (lf 14564139159) (lf 125353654517846) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244527) (lf 8265123224305089069100) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944727638820388896) (lf 1035953265466703958) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 7305676349792728727578) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732817) (lf 1035913683047759900) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026937276495052932) (lf 9150566945342316298294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15168258218) (lf 9932374036) (lf 15168258218) (lf 15168258218)) (node (lf 3473779) (lf 891817192172601406) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409392645) (lf 819749693805658123) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 119852807700520) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 139650862661696) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007675) (lf 118759067680816) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1144019866924613643) (lf 5436088337) (lf 5436088337)) (node (lf 3422855189) (lf 9150404810258172526636) (lf 3422855189) (lf 3422855189)) (node (lf 1810525) (lf 139652204838996) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 7453250294686092181516) (lf 3473693) (lf 3473693))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200551833775) (lf 981884780365168694) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 9371972933313251541088) (lf 1876195) (lf 1876195)) (node (lf 3490121) (lf 101166881308704) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 1008892084880998428) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1008911876090232890) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718439) (lf 96767089967126) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 7969885257028256448574) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 5771952168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 9371927879724791709760) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310257855) (lf 130854635290686) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 1138774) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8412580083304722071596) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 126459138850916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 765693303332274196) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 12214403126) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789605) (lf 2007224) (lf 15369789605) (lf 15369789605)) (node (lf 3490135) (lf 7010555471708161441828) (lf 3490135) (lf 3490135))) (node (node (lf 6778363941) (lf 8486457122796149047324) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 15033172026) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 11006148640) (lf 1007667) (lf 1007667)) (lf 126452897726475))) (node (node (node (lf 95118293049477) (lf 1026920779659116598) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1008922871206674472) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 17046683720) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 130856380121176) (lf 3514795) (lf 3514795))) (node (node (lf 10537312389) (lf 17046790270) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 125355869110316) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 9150593983432754987092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 7305766419586253045782) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 139650191573046) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 82472767504396) (lf 16577781959) (lf 16577781959)) (node (lf 3457381) (lf 8191210143922015158310) (lf 3457381) (lf 3457381))) (node (node (lf 30239724199971) (lf 9150620974244193681436) (lf 30239724199971) (lf 30239724199971)) (node (lf 53331750412361) (lf 136347495612474) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 12349374500) (lf 2040053) (lf 2040053)) (lf 981870486713761799)))) (node (node (node (node (lf 1335429) (lf 5771689995) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 100061329932328) (lf 11745468587) (lf 11745468587)) (node (lf 981901281160872082) (lf 1008911876090298432) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144050661371723958) (lf 12349423658) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302663) (lf 136347495383051) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1117019159478976552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350171) (lf 1117015860944044104) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 891789696731185164) (lf 3277079) (lf 3277079))) (node (node (lf 118759605059732) (lf 139646433148939) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956087) (lf 8486511174787770613804) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961617) (lf 1144050653250650198) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 8781415875692177211418) (lf 3440961) (lf 3440961))) (node (node (lf 10625756950164884652048) (lf 105563585773596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 9150593966940080570422) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438291535) (lf 12349243412) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 999903583229689918) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 11543085063) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 105557948629032) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237781) (lf 8486457142587358347328) (lf 121510599237781) (lf 121510599237781)) (node (lf 208915397443676) (lf 13154844740) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14027202705) (lf 123154362794056) (lf 14027202705) (lf 14027202705)) (node (lf 20669825044) (lf 11543199788) (lf 20669825044) (lf 20669825044)) (node (lf 6510321749) (lf 15435874390) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 909828289194442764) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 1035953267681312868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287656606) (lf 1116992771199549494) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859779) (lf 9371981942711529554020) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 936853181466918944) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 1144000075715379228) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658452038) (lf 589882) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 140203773452495) (lf 114359276273686) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359103) (lf 8191327250706466537534) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 864791188308672523) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 126450682888232) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907479) (lf 9371954901322555981888) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204243140798) (lf 118760409858116) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 954857684640268332) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701903) (lf 139653412798566) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 972858889278324756) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 1144000075715117084) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 1008906378532159542) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808365639) (lf 13288562758) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490139) (lf 891813892295540772) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565637) (lf 1008892084881113116) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 17046683706) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 1507360) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 774704907143184412))) (node (node (node (lf 774704907479523466) (lf 1144014369366392843) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452267) (lf 1144030862041055272) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1035944469373550664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 7305577262904345001996) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 981901273039798283) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 954857684774584364) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144036915530023070) (lf 9371972926716181774420) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 765696601867157530) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 8412535038512355262492) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 3408231) (lf 999900283755282474) (lf 3408231) (lf 3408231))) (node (node (lf 88859811084653856798556166) (lf 94561892663336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513262256791027728) (lf 1035947767908483130) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523817079) (lf 111061680865316) (lf 8523817079) (lf 8523817079)) (lf 1026906483658555399)))) (node (node (node (node (lf 1597575) (lf 123151745089547) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1035927976698888232) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1144019866924679232) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 114360618450986) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 7084369473998944649260) (lf 417827) (lf 417827)) (node (lf 122610245066907) (lf 1144040757645852744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 6493992581253686394892) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 1144034160575987723) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 9150611975841031946284) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 8486529214475047567450) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457347) (lf 7453340374375221149722) (lf 3457347) (lf 3457347))) (node (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9150620988537844842550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538181550126) (lf 114359142055956) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473785) (lf 999906881764573252) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 94563771711499) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 981890277923356712) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 1008911876090413120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376365244) (lf 14497022040) (lf 16376365244) (lf 16376365244))) (node (node (lf 1812111379) (lf 136348502523976) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1008900880973905964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 125358956118106) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7453340366678639755276) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 9933119508) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424597) (lf 6272640672762163413028) (lf 3424597) (lf 3424597))) (node (node (lf 2751766563) (lf 123155772080156) (lf 2751766563) (lf 2751766563)) (node (lf 14698537163) (lf 123151745351738) (lf 14698537163) (lf 14698537163)) (node (lf 1712305) (lf 10335027226) (lf 1712305) (lf 1712305)) (node (lf 3506559) (lf 8191264204709729747014) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 14630469672) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 9372062987713613070400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 118760544075846) (lf 3195139) (lf 3195139))) (node (node (lf 5704425491) (lf 15301959780) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 1026915279751938092) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 1026937269984608340) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506477) (lf 7010456384819777716246) (lf 3506477) (lf 3506477))) (node (node (lf 990878240020267148) (lf 8264916049926136627228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 1144014369366540342) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 16443621486) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 1071957877390688292) (lf 3408225) (lf 3408225))) (node (node (lf 125355399856260) (lf 8412697168098940895260) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1026937269984591930) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 13556596768) (lf 2007219) (lf 2007219)) (lf 864776894657298443))) (node (node (node (lf 253963) (lf 4832313355) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 136347495612456) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 123151745466440) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 1035944471588290644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957843482) (lf 8486457131592242069548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018385) (lf 1026940568519524438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 972862187813208090) (lf 3473719) (lf 3473719))) (node (node (lf 12819095707) (lf 864776894657544220) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1008906378532274230) (lf 55531042054213) (lf 55531042054213)) (node (lf 16644882660) (lf 107761535320076) (lf 16644882660) (lf 16644882660)) (node (lf 3244399) (lf 936849889374634032) (lf 3244399) (lf 3244399))) (node (node (lf 1035927981061849222) (lf 954857684640038952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1035951066443415610) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 130852890460196) (lf 8523800679) (lf 8523800679)) (lf 1144000076588236828))))) (node (node (node (node (node (lf 155659) (lf 3892641803) (lf 155659) (lf 155659)) (node (lf 162730472685604) (lf 1035922479140667432) (lf 162730472685604) (lf 162730472685604)) (node (lf 5839151171) (lf 1117019159478976570) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 5771837451) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1144034160575987752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961290) (lf 1008926169741606984) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 123154362794070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801250972) (lf 1035922479141011500) (lf 105565801250972) (lf 105565801250972)) (node (lf 12986944728738600517712) (lf 1035951066443415638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 6494019610548032061466) (lf 3473723) (lf 3473723))) (node (node (lf 999903581552459926) (lf 981870486714007580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 116561454579844) (lf 8265123229802647207990) (lf 116561454579844) (lf 116561454579844)) (node (lf 15973761226) (lf 130851279847436) (lf 15973761226) (lf 15973761226)) (node (lf 3359091) (lf 7969930285327948841008) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 126452897726504) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 475176) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200348022960848916) (lf 125357211287616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521802424) (lf 108863462883376) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 125358553464916) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 828755799320117260) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 1026943869671735392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 12214288438) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913024067) (lf 9372063002007264231514) (lf 6913024067) (lf 6913024067)) (node (lf 3408201) (lf 765702099425329184) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 954848888547246108) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 954868679756480570) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718439) (lf 10066591766) (lf 17114718439) (lf 17114718439)) (node (lf 3375485) (lf 999917876880851032) (lf 3375485) (lf 3375485)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 1144019866924613672) (lf 103915728511117) (lf 103915728511117)) (node (lf 65427317923927) (lf 8412697187890150195264) (lf 65427317923927) (lf 65427317923927)) (node (lf 14093884496544902398014) (lf 114361960628286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 14228217940) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 126458870415456) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408169) (lf 7010456383720266088468) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875817996) (lf 954848888546983964) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 8486367065097252634678) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568224772871192612) (lf 16443031590) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408215) (lf 828755800930730020) (lf 3408215) (lf 3408215))) (node (node (lf 2751766533) (lf 954848888681562140) (lf 2751766533) (lf 2751766533)) (node (lf 6376005711) (lf 14227767354) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 114359544709146) (lf 974899) (lf 974899)) (lf 1105931))) (node (node (node (lf 9887580933094851559428) (lf 1008906381149601846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 17046683688) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 15301640264) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 122059750096976) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 16644137080) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 11543429164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612367) (lf 9150566961834990714964) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 6272631657866327261206) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 118759604838488) (lf 16577847527) (lf 16577847527)) (node (lf 3375461) (lf 891813892429758502) (lf 3375461) (lf 3375461))) (node (node (lf 56627600613411) (lf 9150593952646429409308) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714439) (lf 123151745466426) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 91270471270436) (lf 1859763) (lf 1859763)) (lf 954848888546885643)))) (node (node (node (node (lf 1106053) (lf 116557292929064) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 864791188308672552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 954868679756546112) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 122056931524646) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 123151745237003) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 1035953265466703912) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825607806998102042) (lf 1144034160575987784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 765688905285763084) (lf 3162391) (lf 3162391))) (node (node (lf 14564139157) (lf 126452897726550) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244511) (lf 8412697176895033917484) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212121) (lf 1144039658134208598) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 1116978477548388380) (lf 53330676293661) (lf 53330676293661)) (node (lf 125358554259588) (lf 9371927874227233570870) (lf 125358554259588) (lf 125358554259588)) (node (lf 130857051963562) (lf 90169885884436) (lf 130857051963562) (lf 130857051963562)) (node (lf 3506547) (lf 909831590682116158) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 94561892663307) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 125351036928040) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510330785941) (lf 954868679890862144) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007725) (lf 122057602613296) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 1105992) (lf 5436219409) (lf 5436219409)) (node (lf 20669939748) (lf 9371765739143089799212) (lf 20669939748) (lf 20669939748)) (node (lf 6510321755) (lf 14630469718) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 8191120057635816423436) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833759) (lf 1008906378532044854) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 972874282441244704) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 1026906483658915868) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1026926274868150330) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 12349259798) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 8191246185913173721150) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 119852807815208) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641470487) (lf 8412724209487914467392) (lf 52232641470487) (lf 52232641470487)) (node (lf 140203773386943) (lf 108864805060676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 9150449846254446313516) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 136354743648356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 101165002129428) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 1026906483658653724) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 954863182198407222) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 16443228222) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067))) (node (node (lf 6778298373) (lf 9150539909450900865052) (lf 6778298373) (lf 6778298373)) (node (lf 7449731147) (lf 15301640250) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 11140382752) (lf 811091) (lf 811091)) (lf 85764591550475))) (node (node (node (lf 6346382602072256233604) (lf 1026920777309929483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 116554004594760) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 116557292945492) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 126455380754476) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621479582) (lf 9371954912317672259668) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424565) (lf 7969849206241004863510) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 819740899860201500) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 84671790792716) (lf 16577781927) (lf 16577781927)) (node (lf 3506533) (lf 8191246172719034187814) (lf 3506533) (lf 3506533))) (node (node (lf 56628540137507) (lf 9371981903129110954012) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750363153) (lf 139646433148986) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 104464611000356) (lf 2007269) (lf 2007269)) (lf 981870486713761803)))) (node (node (node (node (lf 1597573) (lf 119852807553035) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 981884780365135912) (lf 11611234467) (lf 11611234467)) (node (lf 1744981) (lf 1026926274868215872) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 107763548586026) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 139646432919563) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1144040757645852712) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1144037459110920264) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 972854491231813644) (lf 3293463) (lf 3293463))) (node (node (lf 118759605059732) (lf 1008926169741606923) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956079) (lf 9150593961442522431532) (lf 69823350956079) (lf 69823350956079)) (node (lf 1013431976714764496) (lf 8412724223781565628506) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506497) (lf 855785094605422618) (lf 3506497) (lf 3506497))) (node (node (lf 10625756967207516225564) (lf 7822284264148849655836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630151028807) (lf 9371954895824997842998) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291503) (lf 104463537258516) (lf 69826438291503) (lf 69826438291503)) (node (lf 3408249) (lf 1071961177267748926) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 12885426216) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9150539929242110165056) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 13289062470) (lf 2007261) (lf 2007261))) (node (node (lf 114361021636748) (lf 123154631229512) (lf 114361021636748) (lf 114361021636748)) (node (lf 1499191) (lf 954857684640153644) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 16643981398) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 972878683977744396) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 1117018059967332363) (lf 1286173) (lf 1286173)) (node (lf 1144019871287591070) (lf 1144014369366425654) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859747) (lf 9372063008604333998182) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 972881979022753824) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 116553870278714) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 118757322850326) (lf 140203773452463) (lf 140203773452463)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 100064618414134) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 136347495497768) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 9371972915721065496640) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 122058944790596) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7748434236364146507923) (lf 15033171979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 94563771940908) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938767) (lf 139654620758136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 999900282278887444) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 774704901707366428) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115490054320) (lf 1026920777310076982) (lf 106115490054320) (lf 106115490054320)) (node (lf 61029808365607) (lf 16443375696) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539291) (lf 936849888569327652) (lf 3539291) (lf 3539291))) (node (node (lf 94569074278532) (lf 1026906483659030556) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 116554004594746) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 12751192096) (lf 2023669) (lf 2023669)) (lf 819740897712504843))) (node (node (node (lf 774704907278172292) (lf 105562176487482) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226791) (lf 119852807929896) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 1117009263874179144) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7969660049559096819724) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 981901276328181844) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8043735273822407524396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 9371981933915436531796) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 101165404782618) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 8486322014807327686684) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 9150539923744552026166) (lf 46734143692867) (lf 46734143692867)) (node (lf 16711999717) (lf 93467883945996) (lf 16711999717) (lf 16711999717)) (node (lf 3424615) (lf 855785096081817648) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120685952352403462) (lf 864785690750451752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206735) (lf 1117012562409111610) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 114360215797796) (lf 8121147495) (lf 8121147495)) (lf 1026906483658555403)))) (node (node (node (node (lf 1204363) (lf 125351036780551) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1116992771199516712) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 116561118134336) (lf 51132995510293) (lf 51132995510293)) (node (lf 25233924184) (lf 118758665027626) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 819749695013699628) (lf 417811) (lf 417811)) (node (lf 122610245001371) (lf 1144050653250650184) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 828752500785184780) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 1144034161448697946) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 9371972904725949218860) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709823844560) (lf 9150612001129799385178) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227975) (lf 7969849208440028119066) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 113263053914246) (lf 9371981917422762115126) (lf 113263053914246) (lf 113263053914246)) (node (lf 1958119) (lf 118757188632596) (lf 1958119) (lf 1958119)) (node (lf 3506553) (lf 936857586492899398) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 981879282806915079) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1008911876090232872) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 1026926274868330560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 14899675230) (lf 2089087) (lf 2089087))) (node (node (lf 5570207763) (lf 139647037456456) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 1026915279751823404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 126458467762266) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 7969885229540465754124) (lf 3227941) (lf 3227941))) (node (node (lf 51129237069845) (lf 85765799608348) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356162593) (lf 864791189785149494) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162274341) (lf 16442900502) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473749) (lf 6494001601647080685604) (lf 3473749) (lf 3473749))) (node (node (lf 3020202019) (lf 125354795368476) (lf 3020202019) (lf 3020202019)) (node (lf 14698504387) (lf 125351037042746) (lf 14698504387) (lf 14698504387)) (node (lf 15973613744) (lf 91269800181786) (lf 15973613744) (lf 15973613744)) (node (lf 3539327) (lf 7969930297422576746566) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1400971) (lf 100064618528822) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 15033172008) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215052822) (lf 14227767368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 122059079008326) (lf 3227907) (lf 3227907))) (node (node (lf 1946329093) (lf 15436144742) (lf 1946329093) (lf 1946329093)) (node (lf 135802505322647) (lf 1035922479140896812) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862875) (lf 1117009263874195540) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 8191048005539336503318) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873428) (lf 8412490002516081475612) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97322144410151951708749891) (lf 116560447045686) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400238163494748198) (lf 134702523777060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 7305766427282834440228) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 8486484144393913319452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1035944469373550650) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 13959299104) (lf 2023651) (lf 2023651)) (lf 10470088732))) (node (node (node (lf 385035) (lf 475143) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 1008926169741606952) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354476007636) (lf 125351037157448) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 6493947545257412608012) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 1117009263874179083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104749883086422042) (lf 9150539918246993887276) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018337) (lf 1035947767908483158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 999883785980084250) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 85766739279900) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 1026920777310191670) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040878283) (lf 108861046964236) (lf 16040878283) (lf 16040878283)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652230) (lf 94563771711528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 1117015860944044090) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 96768163708966) (lf 8523800663) (lf 8523800663)) (lf 94560953106443))))) (node (node (node (node (node (lf 286731) (lf 105557411561483) (lf 286731) (lf 286731)) (node (lf 162730942472230) (lf 1116987273641295912) (lf 162730942472230) (lf 162730942472230)) (node (lf 5839151123) (lf 1144040757645852730) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 111061815083046) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302673) (lf 119852807700491) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1026943867054456872) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 1026940568519524424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 7674539165976971395084) (lf 3178773) (lf 3178773))) (node (node (lf 12416376981) (lf 123151745466379) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 1116987273641639980) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 1117015860944044118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 828755800259641370) (lf 3506491) (lf 3506491))) (node (node (lf 35736342749213) (lf 1008892084880883740) (lf 35736342749213) (lf 35736342749213)) (node (lf 125357547602052) (lf 8412697182392592056374) (lf 125357547602052) (lf 125357547602052)) (node (lf 15973761194) (lf 82473304375316) (lf 15973761194) (lf 15973761194)) (node (lf 3391859) (lf 8191327243009885143088) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 136347495235595) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 116553870164008) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200349672429617172) (lf 126456722931776) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1040507) (lf 111062486171696) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 126458065109076) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 120407194837147) (lf 1035951068658057312) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117039) (lf 954863182198292534) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024035) (lf 8486529217773582450784) (lf 6913024035) (lf 6913024035)) (node (lf 3424585) (lf 101166075904032) (lf 3424585) (lf 3424585))) (node (node (lf 11476967587) (lf 85767678918684) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 105558888153146) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718415) (lf 90170020102166) (lf 17114718415) (lf 17114718415)) (node (lf 3391869) (lf 1071978769453793374) (lf 3391869) (lf 3391869)))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 589864) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775720983) (lf 8486484164185122619456) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544365527102) (lf 118760007204926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 1106006) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 8043645201829859950636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 136354475212896) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7305604288900155785236) (lf 3457321) (lf 3457321))) (node (node (lf 10478164980977407000588) (lf 85767678656540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 9150449851752004452406) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603340847750348836) (lf 16443064362) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3424599) (lf 7010528450110397169700) (lf 3424599) (lf 3424599))) (node (node (lf 6778331173) (lf 8043735265026314502172) (lf 6778331173) (lf 6778331173)) (node (lf 7449747535) (lf 704570) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 118757591285786) (lf 1007715) (lf 1007715)) (lf 9060401163))) (node (node (node (lf 9887652990688889487364) (lf 1008906378532012043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 116554004594728) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 15435874376) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 130855843250256) (lf 3326211) (lf 3326211))) (node (node (lf 14295408787) (lf 17046683655) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 119858310889516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612319) (lf 9371927890719907987540) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 8191120063133374562326) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 126456051843126) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 1103500669115629636) (lf 16040911047) (lf 16040911047)) (node (lf 3391845) (lf 972878685722574886) (lf 3391845) (lf 3391845))) (node (node (lf 56628003282983) (lf 9371954881531346681884) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040845519) (lf 125351037157434) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 93469494558756) (lf 1728691) (lf 1728691)) (lf 954848892238331932)))) (node (node (node (node (lf 1138821) (lf 116553870016523) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 100060390408232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 105558888218688) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 130853024677926) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 125351036928007) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 1117018059967332392) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350227) (lf 1026943867054456904) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211543) (lf 101164465258508) (lf 3211543) (lf 3211543))) (node (node (lf 12349259924) (lf 136348502523990) (lf 12349259924) (lf 12349259924)) (node (lf 69823350956091) (lf 9371927868729675431980) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212113) (lf 1117019159478976598) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 7674611231267590848538) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293649) (lf 1144000075715264540) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 91269397528596) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 936853188446388286) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630618117) (lf 864785690750451723) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 136347495383080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 8043735284817523802176) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007709) (lf 130853695766576) (lf 1007709) (lf 1007709))) (node (node (lf 11879456909) (lf 116557292929096) (lf 11879456909) (lf 11879456909)) (node (lf 20669939732) (lf 864785690750566444) (lf 20669939732) (lf 20669939732)) (node (lf 6241869909) (lf 15033172054) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 828759097855049740) (lf 3522845) (lf 3522845))) (node (node (lf 981871590655615114) (lf 1144037459110920203) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 1026920777309962294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 9371981940512506298464) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 107764488110112) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 1035913683047874588) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 1035933474257109050) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718415) (lf 107762206408726) (lf 17114718415) (lf 17114718415)) (node (lf 3506557) (lf 7969930293024530235454) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 1144008871808172043) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 123151745351720) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 8486511185782886891584) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 111063828348996) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161207443) (lf 14630469643) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9371810775139363586092) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690001999) (lf 139653278580836) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 855765297221861396) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 1035913683047612444) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304824) (lf 100061330079798) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099004218327990436) (lf 16443277380) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 855785095276511268) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 9371900838335818137628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989319) (lf 15435874362) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 11408850976) (lf 811059) (lf 811059)) (lf 85771235426332))) (node (node (node (lf 702640716170477700) (lf 1026920779927552054) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1008922871206674504) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 116554004594699) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 9371954918371161129118) (lf 8486529211176512684116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 8043600157037493141532) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 9395503116) (lf 15503777959) (lf 15503777959)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301))) (node (node (lf 56628540203047) (lf 9372062967922403770396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513254010252492816) (lf 1008926169741606970) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007253) (lf 107763145932836) (lf 2007253) (lf 2007253)) (lf 1008892087498440732)))) (node (node (node (node (lf 1204359) (lf 119856096297000) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 1008906378532012072) (lf 11745452195) (lf 11745452195)) (node (lf 51132995624981) (lf 1035933474257174592) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161176) (lf 108863060230186) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 1144050653250650152) (lf 450611) (lf 450611)) (node (lf 121510733373595) (lf 1035953265466703944) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 14497022102) (lf 1008926172627337306) (lf 14497022102) (lf 14497022102)) (node (lf 69823350956063) (lf 9371954890327439704108) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709958095064) (lf 8486511200076538052698) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 909828290133966874) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 864776896133988380) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 8486529194683838267446) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493358686254) (lf 107762072190996) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3424633) (lf 891820490707484740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 954868679756480552) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330671253) (lf 9371900858127027437632) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 13557497930) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 125353386082376) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 94563771826220) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 17046683734) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 999900281742016524) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1144039659006836836) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588483047582) (lf 864791188845625398) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 16442818572) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 999903577189629984) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 10469687324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 5771952186) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958097) (lf 122055857782806) (lf 1958097) (lf 1958097)) (node (lf 3408255) (lf 7969930296323065118788) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 12214951990) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 14227767336) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 9150620994035402981440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 130855037943876) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 15033524320) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 981879282807144492) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 981901273039814740) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 693636808134836246) (lf 3440941) (lf 3440941))) (node (node (lf 121506572181645) (lf 774704902646890524) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1035927976699035702) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 16443441240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 972878685588357156) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642914) (lf 1116978477548617756) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 981901273039798330) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 13153894432) (lf 2007267) (lf 2007267)) (lf 819740903416971292))) (node (node (node (lf 253969) (lf 105557411708939) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 123151745466408) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 1144030862041055304) (lf 15101272277) (lf 15101272277)) (node (lf 3260685) (lf 693631310576697356) (lf 3260685) (lf 3260685))) (node (node (lf 47832447049751) (lf 1008922874092453972) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909034) (lf 8265096202707324796972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690051161) (lf 9372062998708729348180) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408183) (lf 855768595756744730) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 9150404801462079504412) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 9371900852629469298742) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040039) (lf 96766418878476) (lf 2040039) (lf 2040039)) (node (lf 3457383) (lf 882806693846089776) (lf 3457383) (lf 3457383))) (node (node (lf 819750800901554310) (lf 94562832187432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206673) (lf 1144034160575987770) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 118758262374436) (lf 8121147479) (lf 8121147479)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335435) (lf 125353386082344) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 1144014369366392872) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429731908) (lf 12885606464) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130777) (lf 12349472816) (lf 16712130777) (lf 16712130777))) (node (node (lf 7600842271574581133446) (lf 105562176667712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 14227783764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7010501415318493364236) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1026943867054456839) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 9150620983040286703660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 9371972930014716657754) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 8191210137324945391642) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 9372062982216054931510) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2089199) (lf 122055723565076) (lf 2089199) (lf 2089199)) (node (lf 3539321) (lf 972886383511928902) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 981879282806915083) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 1026926274868150312) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 1116998268757917760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 15973417070) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 139646433034251) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1035922479140782124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 136354072559706) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8191327223218675843084) (lf 3309861) (lf 3309861))) (node (node (lf 18143888187405) (lf 864776894657396764) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603340847750594628) (lf 16442933274) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))) (node (node (lf 6778298403) (lf 126454307012636) (lf 6778298403) (lf 6778298403)) (node (lf 981897982089117834) (lf 126450682888250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 12349292570) (lf 1007735) (lf 1007735)) (node (lf 9060024331) (lf 8191291228506517274698) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1663115) (lf 100064886964278) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 15301640232) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 704584) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 130855172161606) (lf 3260675) (lf 3260675))) (node (node (lf 5704491029) (lf 15435874315) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 1116987273641525292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 1144030862041071700) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 747680004065984534) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651873420) (lf 9150359765465805717532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13356277955) (lf 12214517814) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012120989734) (lf 101166076616740) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490145) (lf 7969885242734605287460) (lf 3490145) (lf 3490145))) (node (node (lf 125355869642884) (lf 9150566931048665137180) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 1117009263874179130) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 14496235552) (lf 2023635) (lf 2023635)) (lf 10469212171))) (node (node (node (lf 647199) (lf 475147) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1026940568519524392) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 126450683002952) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 1144030862041055243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 981879282807259180) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 1117012562409111638) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 10469457948) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1035927976699150390) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878251) (lf 111060070252556) (lf 16040878251) (lf 16040878251)) (node (lf 3309935) (lf 999900284157935664) (lf 3309935) (lf 3309935))) (node (node (lf 8486322024707295297670) (lf 981879282806915112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 1144037459110920250) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 12349390886) (lf 8523800631) (lf 8523800631)) (lf 94567328481320))))) (node (node (node (node (node (lf 548883) (lf 9060286504) (lf 548883) (lf 548883)) (node (lf 162730942472228) (lf 1144008871808172072) (lf 162730942472228) (lf 162730942472228)) (node (lf 14698586323) (lf 1144050653250650170) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 114360350015526) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 119856096297018) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 1035951066443415592) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357895706) (lf 1035947767908483144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 7969687071156861091852) (lf 3195157) (lf 3195157))) (node (node (lf 14563860629) (lf 125351037157387) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 1144008871808516140) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738332016672) (lf 1144037459110920278) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522875) (lf 7010528444612839030810) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293663) (lf 1026906483658801180) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276495052932) (lf 8486484158687564480566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973564586) (lf 84672327663636) (lf 15973564586) (lf 15973564586)) (node (lf 3424627) (lf 882809992917844030) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 139646432772107) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 5771837480) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530437) (lf 136352327729216) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 114361021104176) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 100067571941522) (lf 8486322023603420708908) (lf 100067571941522) (lf 100067571941522)) (node (lf 999919527894007962) (lf 136353669906516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 7305676342096147333132) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 1035951068926492768) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 100061329965110) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 891803990382395424) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 981870486714122268) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 981890277923356730) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718383) (lf 91269531746326) (lf 17114718383) (lf 17114718383)) (node (lf 3416479) (lf 7674728344649111994430) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 1026915279751708679) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 116553870278696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106488855) (lf 9150566950839874437184) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388959) (lf 122058542137406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161191059) (lf 704523) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 139653010145376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 7969687075554907602964) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875768844) (lf 981870486713860124) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691389105) (lf 9371810780636921724982) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789637) (lf 16443113520) (lf 15369789637) (lf 15369789637)) (node (lf 3473751) (lf 828759099465662500) (lf 3473751) (lf 3473751))) (node (node (lf 3020201989) (lf 8412670146501176623132) (lf 3020201989) (lf 3020201989)) (node (lf 5302214727) (lf 14630469690) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 130852219371546) (lf 1007699) (lf 1007699)) (lf 123154362793995))) (node (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 981901273039798312) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 16643981384) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 122060286967896) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 17046683659) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621479630) (lf 8412724220483030745172) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375413) (lf 8191147084731138834454) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613))) (node (node (lf 56628540153895) (lf 9371972895929856196636) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 126450683002938) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 96768029491236) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85767678558219)))) (node (node (node (node (lf 1204357) (lf 9060401192) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 12214255656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 981890277923422272) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 96768432144426) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 125351036928011) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1144039658134208552) (lf 12953460881) (lf 12953460881)) (node (lf 122610379350219) (lf 1035951066443415624) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 855760899175350284) (lf 3227927) (lf 3227927))) (node (node (lf 14496743572) (lf 139647037456470) (lf 14496743572) (lf 14496743572)) (node (lf 35738356211743) (lf 8412724198492798189612) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179345) (lf 1144040757645852758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408193) (lf 8191120065332397817882) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976808796176) (lf 864776895194464284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 8486511180285328752694) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 94567060275244) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 139646432919592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237829) (lf 8265096213702441074752) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 12752191550) (lf 893021) (lf 893021))) (node (node (lf 14026940557) (lf 9060401224) (lf 14026940557) (lf 14026940557)) (node (lf 169328146415636) (lf 94562832302124) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241869853) (lf 15301640278) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 855785093665898508) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 1144037459983581280) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287656622) (lf 1035927976698921014) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892579) (lf 9372063005305799114848) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 108863999754272) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1116978477548503068) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665412) (lf 1116998268757737530) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383)) (node (lf 3539325) (lf 8191291221909447508030) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 100059450884107) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 125351037042728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 114362363281476) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 14630871130) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 11543314476) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 136354877866086) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 891794094777696276) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 1116978477548240924) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304816) (lf 981884780365283382) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 16443293766) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 882806693040783396) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565667) (lf 981870486714236956) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 16643981370) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 11811553312) (lf 679987) (lf 679987)) (lf 774704900767711243))) (node (node (node (lf 774698310208405636) (lf 1035927978913873974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 1026937269984591944) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 116557561380948) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 139649520484396) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 9150611997831264501844) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506485) (lf 7969930271034297679894) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 8264961085922410414108) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 90169349013516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 972878685991010346) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 819749693805658152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513262256791076880) (lf 1026940568519524410) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1026920777309929512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 46734814781461) (lf 1116998268757803072) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 111062083518506) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 819749694074175532) (lf 483379) (lf 483379)) (node (lf 122610245066955) (lf 1117018059967332424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 6272631652368769122316) (lf 3162395) (lf 3162395))) (node (node (lf 14497022100) (lf 1117012563684425818) (lf 14497022100) (lf 14497022100)) (node (lf 69823216705591) (lf 8486529189186280128556) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095056) (lf 9150593986731289870426) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209168) (lf 8265006121918684200988) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834057990211) (lf 9371972910223507357750) (lf 47834057990211) (lf 47834057990211)) (node (lf 1648386740299874350) (lf 108861583835156) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 94567060389932) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 105558888153128) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 981890277923536960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 13960151120) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 126452897726536) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 981879282807029804) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305051) (lf 123159932829786) (lf 15101305051) (lf 15101305051)) (node (lf 3293473) (lf 7305766414088694906892) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 105565330604086) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930162520133) (lf 16442884116) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391829) (lf 999917870841004064) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 119852807815226) (lf 13893198019) (lf 13893198019)) (node (lf 1958065) (lf 130851950936086) (lf 1958065) (lf 1958065)) (node (lf 3441023) (lf 7674755370644922777670) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 954863182198259723) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 704552) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 9371981922920320254016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 114362497499206) (lf 3187075) (lf 3187075))) (node (node (lf 1946329107) (lf 15301927012) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 1008900880974020652) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 1008922871206690900) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 6272586621870053474326) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1116992771199664182) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 16443490398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 999900283352629284) (lf 3375457) (lf 3375457))) (node (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 1008922871206674490) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 13288128544) (lf 2007251) (lf 2007251)) (lf 85765799510027))) (node (node (node (lf 647185) (lf 9060286522) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 125351037157416) (lf 16040583343) (lf 16040583343)) (node (lf 16711885013) (lf 119852807929928) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 6051225687487578062860) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 1026937269984591883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 8412670155297269645356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051105) (lf 1008926169741606998) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 891797393312579610) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 9371765730346996776988) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 981884780365398070) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040037) (lf 12349177868) (lf 2040037) (lf 2040037)) (node (lf 3539303) (lf 891813893100847152) (lf 3539303) (lf 3539303))) (node (node (lf 1035923583015338118) (lf 11543085096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159329751184) (lf 1026943867054456890) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 122056797306916) (lf 8121147447) (lf 8121147447)) (lf 1144000075715018763)))) (node (node (node (node (lf 1335443) (lf 125351036780555) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 105557411708968) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731860) (lf 119859653066816) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130745) (lf 104465416306736) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 105558888153099) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 7822239236948668891180) (lf 3959840803) (lf 3959840803)) (node (lf 999920078253867210) (lf 119860995244116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 1026943869403299936) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372719) (lf 9372062976718496792620) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 9150621008329054142554) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 7969885237237047148570) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 9371810766343270563868) (lf 3422871587) (lf 3422871587)) (node (lf 126457193447558) (lf 105557948629050) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958095) (lf 130851816718356) (lf 1958095) (lf 1958095)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 981879286095626284) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1035933474257109032) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834291348) (lf 1144019866924793920) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529118) (lf 107764890763326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570224147) (lf 14228185172) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 1116987273641410604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304989) (lf 139652607492186) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521685) (lf 85766739132444) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 8265006136212335362102) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603340847750594596) (lf 2007072) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3539285) (lf 7305658340891777351716) (lf 3539285) (lf 3539285))) (node (node (lf 3020234789) (lf 136349911810076) (lf 3020234789) (lf 3020234789)) (node (lf 1695823) (lf 136347495497786) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 107762474844186) (lf 974947) (lf 974947)) (node (lf 100064618266635) (lf 8781623070961850581072) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 15435874344) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 14630469704) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 114362765934666) (lf 3285391) (lf 3285391))) (node (node (lf 5704425477) (lf 16644104312) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 1144008871808401452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 8412697198885266473044) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 855766396733489174) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 9371720694350722990108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 1103512761998884906) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 8191327236412815376420) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1144030862041055290) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 14898937888) (lf 2023603) (lf 2023603)) (lf 10470121500))) (node (node (node (lf 647215) (lf 1138746) (lf 647215) (lf 647215)) (node (lf 35737416572945) (lf 1035947767908483112) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909905947) (lf 136347495612488) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 119855827861590) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1008900880974135340) (lf 12953559197) (lf 12953559197)) (node (lf 53332555800609) (lf 1144034160575987798) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 954848888547131420) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1116992771199778870) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040681643) (lf 114358605185036) (lf 16040681643) (lf 16040681643)) (node (lf 3342703) (lf 7305793455477668479024) (lf 3342703) (lf 3342703))) (node (node (lf 26940786663461) (lf 1008900880973791272) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933443) (lf 1035953265466703930) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 104464745218086) (lf 7986798679) (lf 7986798679)) (lf 100064618266664))))))
set_option maxRecDepth 524288 in
private def p31887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22839c0bd008241ca877c16321dd43661ea90d8a17b189c85e46438c4a190a804c05b20113fee02d8ffa9fbf012c7ef43bd80ba0ef2039c05700e507d602481f483f301240fc41f7809207da0fdc04903f5085e02d82169fb3016c7ec44398bda10e2081c047020501ae02b806a80e3015c038454d8bd6153221fc5ed087d10ee2f6843a886f17b421b443d8bda10f2311c5e90c453f3e02c8fce82570164095412980b204a2097c059025d0e7e025839e8743012c1d04fe986ca3fa20fec04903f9424e13b9092a1df014405c813502411cbe29880248e131bb436bc7810dad056617e824682af056431b815689a71cbc1f7431d89aa134c384831c8747012c1d150af8b3a194a34ed0af0d3943b62678afc8e5b1c2c39646978f3e1a5a0eec1dd03e543ae05b80f68713008c1c450e983460762873c0ff01a54396042808909e11b2e365820e8cff0f5c2dd40818cfe0202840c0b107ae02724bcd08100c925864b0831112f1436602490d8a16342c40ca50e386ae0ed2870c05b04ca027286fc28d0139437601e8384a0f3020483c80f885b30b6419b468187ae13c233cc0810d021d543be85988caf020432b8678a0cb419404050db815e093a86cc56d07411a0e3418080a1af15c40ec50d58cf20202869c1dd03e11c2638480808f0b1e9c3c285d0a1a30c3450450cf85160d3a866c4f307ed1c2633f877b0e11432e347869a8da31d5436850c9834a092a38fc70b0e3d42068408080a18f00d411d90c5834a074a33dc67b0101430e8558340a18302b414850bf834641da848c0392121082e179820aa17b12ac20084c7090942ee2638d288d8b42843628798a17309f41a050b7861a0cf285ac0d508ba043a859c7b50dff1e9c37f50b18d1e1aca857c77b0d9d42b60bc827306650e6e02583d506ba0e6a33bc6d10eaa19da855c7950e2142a630b90a78c621e4c3d387a48d8b1e043628200a14b1bb4851c7810d8919a6334873ca00b401428250a18be2185a818c7b50e9b1e9c3a646fda0621bf23cac7970f29427e3408080a13b0ba41a647378f4e1cda84dc2970559190e2fd84cf0c85426614b82aaa12f05e419b5095853a0c5c17b47b18f661ec48235051852e4142849c3d9013942460d181d2a11f0a5c84746bf808619fc35f80810b2207ca837c20d0d97020483786ca8d931e7c364508f8556409c17b508d8f661bf2845c099066d4226155907fa08a185a037c05700dd19c683f8670a10f1b2c83fd07f050142163d086708dbb1b741404fdb8ba218c47ed8782a0af415c321466d8cda1ec481550678a7e1d8e2e890670ec5420e3d086caa10319e43cf866e8cfb19f4040471b8f1e1c6a83fc7a10dbd41f602e83d3013941ee83c80808cbf197c040468f8f1e1a3a83cc68f0f1e19f232fc65f0cfd1b9604086810506198e33186e48d171e7c345507784e6012416381f4a0eb1dec34e4691838a340232fc65f0d2203da036c05700d941ce0b580f6a0e30ba41a946998f421a62837c7a10cf541b63578190a0cb4194340412d80b204b2835c085052141a6348877b0d7d1a1e35887a10d0d419e3d98782a0cb07bc360c6630d81077636080810cc61a020eac1d500220772098c059019204c236ec0810dba1e7c33c5063810a021c19b50618be2190482fcfd30c294176025835d073d416e00990598046074a82bc7b10cda1e8e3d18630a0ab01640984fd58be23f52198c3e10a250cbe1988097065d414e04c83328df7168c327466b8cd61bea828c2f70dfa19b43c88616a04f409c37e41ad835a06bc2f3504f8c0a413623b904b8bd20bbc31146698cd21e6a824c5f30c29411e2f8902aa02f405c37e50458f261ba63d386e88ccf1e5433387110679410e13c833c8caf195c39783eca08317fc1ca8454a07f0f9c2dd503d8c1240ee2f482ed0c4540e60c08333013613ba81bc6090bd20bac31150359fd600920ebc1a5006a075a819c5fd0c8540c6336870d067d40be38686f38f661bca816c18b067d40ae31286428dd71bac19f86670e2140a63d890278f661b9a812c2ad1fdb18c47f686eaa0470a54810c1e705711e1e3c385d0a03f1a9c39cc7970e711d2e3a587b30d454076302864ea0371d443af8704a0331ecc3a550178f661e4280ac6670dee0aea809c4850ba21d3c3cb8786a023115439a87418f661d02807c7970dd5403614782870139402e17f8638a01309bc10b50078c2a140c802c7950f2e1d6a801c5fd06220ae2800c4611fff0fec20e4ffd801e00841c14ffb834a08e410b4ff985fa2ac27f0c3651fc13fde042808909d13fd617e86389fe7012c1cd45698ef61a422afc55f0ad2179a7f8c08f012a00927f7c6310ece3fb63cb87a89fd7069c0d485e69fd3012c1ed839a9fcf18142734fe587ca02727f1c5e90c0a188a7f0c05d07b60ef2275c05d06be3f821cec04b06ba0e72273c4eb0132139a7f0c3d307793f7e1ea839a9fbb18c419e87a50f4e1c3a7edc7b30f453f660d582169faf185c29f87930ecb1e9c3b24fd58c2e19047e9c7911fa31ecc3d84fcf81a204aa30cc5f70c313f36204840b00493f2e314829d060e0bd20fec1ab04da07f27e4c4ab0c4e131c20084829f8f3f1c233846918213f1e606847118713f167e28b4d08e22de27e2c46708d22d4261ecc3d189e119460b4fc383ce08027e0c3950759) (ReplayFast.packedGroup 6 0x235423688c2a40f21642368866a40b015c02c84bf02b9480e3bd87b6a307460c3c45201a34610728ffc63706a53b0e2ce85ba9cff3b0c09e8e7e9cdf04d409b8e6e9d2704e474951fd84da06ac0fb51fb84ce47ca8fcc5bf0b9611528fbc6e90ebe08a415851f5836206cc2f351f3834607da8f8d061060201b28f7c14f047a01ca8f6c0bd20f147ae05180a71ad947a627d85011cc5479e056823700dd47960bc8128a3c717e432051e187c60e828efc265046647760d282168f631ec43c848d791560de446b5031a062121215fc3bd0b150ade15b85c3057d476e134832ca3b31d743d250cb80b609bc04e5079808241e2090c16b0242432c07c51d7807a152c0ec51d58c1e179a8e9c2510336086c10651af82ee032408143db87b646ba83dc16520f603ea8e8c17904de0cb28e7d00f0e2142068408352a39b154422a51cb860a0d32840d0810a35472628f853ea38f0fec22f841ea3830fec8e050678a3e419a8e2c4cf0c8614148e1c75d0f71470622f8643083e1ce43db51bf88f246f625f8514a37712f431c51b9897a10da8dbc0c3025146d62038436a36709c47fd51b188e646728d7c365074546b62e68542a35717a41c5c3010c710e061c08013071546a601e838aa34f00dc1af8382a34b0a5437882aaa3471cf43d251a18996467e2558504a33b12e42038438a33713542455199880e10f28cbc30d05f1465626784670a09464e14a831105754646380900f2135463e2319187083d46362948582a3171d6428151898996121a8c3c73d230b1e6c30a51838e72107a8c0c5f10c2945fe1378332a2bb12cc8ae517d880e127a86fc28521bd45ee8ac85baa2af12b48ab51798b4e169404e83f50a2d45de2d3809ca2eb42ac19f517381d610e28b8c0dd028945be231915ea2db0c1419f516ba11a1a8a8b4c10b02b5459e31885bd0c29459614585baa2c70c148b0c59d0c9d0bee14b82faa2bf429c30a515d80a2013c0c58142a2b742f43a787950c2945661eb83f50139455e1fe8488a12f09bc84b5155801e074a8a9c5590eea1c6216dc18f05b601828a8c03700d9453e01c81d89db73b6c0b5914e9db73b6c76c81731e393b6e0b8816d02ea3b6a8a7c16f02da3bb2337c029008202848a6878f0d1619ba8a6c13d00c1452e2f581d8a29314bc2c15147897e05828a2c177019204a27e7c4991f9d450e03082db032145060b882b501ed44fe2a583849f7b00dc037472f8a661cba7dcc3d709dd3ede7dc83c3079a3eda7dccfbd07823ee2121c2430c7144f62608638a2771834326513986d20d9c2f346cb80a6096c17986caa26f1dec3a78482a26b0ff42415133898e0642898c04702fa0272897c3490c7144b62d6864ca25716742c3512981360fda893c18106594496019806ca2470c04126508184d206048404fe583023f9235dc19b041a1aec0e651218a5e162288fc59f013944760608102a23700f41c1509382fa011c84951198322018c16dd0850d610b5616d82d50bcd3f9613b8fe487c30f841d051178a52162288ac35d22270f847f95111852e0bd233bc21d0ced443e15586e90e1e0cf2886c5010321442e07c91098ad21972883c3d507ed44161228638a20715dc0ea510180460e1287fc5e90c7141b638b906ca1fb1c1c2e850fb815625e287cc0f92196048a878d0f1065943de00b81d2a1eb00d403641db9fd6076a1cec3e3073943ce33286e6a1e309dc32650eb87aa0e8a871c64b04ee0cd286acfef0a8525e61288978a1a7152c1c3509586720bc2847c035210f02bc0365061815e01ba33bc0610cee083261ec2511879415e3188715067d41461b183610bcd40ce099806c9fab1bcc3734fc784a2086c61ec19b12f3421c10646bb8d761b323d9c7a50eba140a3d7c67100c10b7616e85df05c90c760ba831c8f5b013c4bc47ab8086434a3d4c62520ad1e9e2fb90508d7f098435f420b80a6082a3d0c05521c51e7e3128fd48f2f3f1c61e478f82ca43aa3c6c629211d1e1e31490948f0300e40e9477f8c4a41823bec6252065122e313848a890f189c24344838c4e120a090c051024107be02181ee80cb013c032420d80a60832091c051024501860278060873301141cc41f3808607ca0f8c04303e103f602080fc81f3010407c40fb808203ea07bc04101ed018e0278062841f014c10743b580aa0ed231fc6250c7d0bd631482f48913189c24444858c4e121217dc62905f50be631482f885ef18a417b46418c4a1902322c6250c891dee3cb87868ee71e5c3b947458f2e1d12392c7970e491bde3cb86f68ecf1e5c3b3475f8f4e1e32369c7a70da51a963d386a48cb71e3c32d46bb8f1e1aea344c78f0d111c5e3cf90d48cab1e7c32a47158e2e1c52383c7170e0d1bc638b86f08db71c5c36d46c78e2e1b1a356c7170d591d763af875c8ea31d7c3a847498ebe1d2239ec75f0e791ca63af87288d571d7c355435b8f020d6a3bac7810ee91c9e3c087268ed31e043b446658f6619923b7c7b30edd1c2e385877e8e671c2c39947558eaa1df235ec7550d791ad63bd86b48cb31e8432c46b98f421ae2318c7af0c611e963d686308f1b1e94318478b8f5618c23c4c7a90c6117463c685d08f071e2c2e847198f121742332c7830ba10d6e38c835a8013199400446618cc2002232ec65d0011196e32d80088cb3196400446558caa)) (q (ReplayFast.packedGroup 6 0x18a43c2918aa38301246fe51b38016005c0ec47478e4e1d1a8a3c57703b1448632685b51f4143e604a808307ed1eae12987aaa02712ec0b04f49898210da79cc3e307450b6613982d89e470d7c1de4ee78c1a193a24cc49920a93b960208173213d3b2e1b685e6819b03340814ebf82d602f409a90f89cd739ac2ca4eb586fe00e42a64e77a2ea186a497c14b236d249e180815d228e248e061905492371e4c3b2853c922b12bc313829d0236404a484c74b028523d62d1860b0c9923ce74b82ac91df173415748e98b82170c91548e3897e145a46ac60d0646194220bc5cb082e150a464c4b1238122ce29491172366160a436c52904221612433c4ab0996120a42ec58d038209f4118485586220cfa422c475233920fe01b80728ff3017402d91208d8f1db436382008fcb1e2480782aa85e711dc311401b803621fa0afc74108ad006e179801b02be216402e805b0bb616220afc15f11c51f4618286fb8c161bea2c5c2231d45006e0af88e31192006c17f82f3011e022c2c586050fa213a432685b706a51f4617f805700b212ec0ae458b85fe0bcc046808b066e0d3200dc85505e6023c046808b00b2219c274801b0c0a0cdc2c58f171f220c5c911811b0ff1162e2c58915099e246a2c5c4c709aa24ba00dc2f30c4611dc179808f0116219c274805900361f9447a886d11e5006e179885510ce1f4441f862308ba023c04584e900362354267885c8037180c14e801b00ae3ad42c588451ecd162e1fd862900ba016c22b8ee50e8608743c28ee70a3a16dc2c54845811a022c02d82b51ee23e4410e83371efa16dc326483f811a00740fa47d1811e022c2748059108a1f4441f886d8236131c78b486790aa0bcc02e8059245221b447484a3094a13141fc88330c46230c7a28629116612c443348b388ba180c14e862900ba016c4598575124e41043a187850a3e445c49148e991aa20cc7a284a9245218a446188678f4a1cf4433486d811e022c02e80590bba181427784a690cf471c06e87de90c34764282485988f2188a0afc15f10a91f56884878e82bf006c179883302be1f542fb88590fbe3d149148ebf0c5218c43af86f10f26426c30a80d508ba044242ece7f11d12166461883302be1f5442e87df096a0a742fb862900ba016c02c85890bc21474252885890bb20cc0af88d5096e12a414e85f70c52017402d85890a3a21667a288c31fb60ff446747d59cde216443347838f061cf420e415f9066015c02c885d0faa218417f815e90c321743ef47d58faa216417987d50bee18a402b805b0fca12c423686150f261ba43af9099045208847514859853a18a402b805905fe05740ab84a901aa0ab43788f450c611f56279862900ae016490587d505fe2184903885909621e9439e815d02ae12ec06a922c90c30bfc73b485d906618a4259886d11de482c42c87a324524064430811b217a2172477c86d096620cc31489090b1a1d7c3c98ecb0c32119c4774ecb906612cc31489090b1a1d7c3c986310e0e0a749148ecb05ee046c30c846712013b2e91483051d96046c7914ecb860a48a47658f23a44613cc047808b09d242ba765c833096618a4484858d0f46406485e88c8926b13a432949098bee12cc314805d00b63d143af87930c2a119c88b890890db12cc419862900ba016c2368ec11d9617dc30a87930f221d7c7e8858d1cfe161c49a886d1dfb163c3204ecb88da12cc905875f0f2618542fa885c9d83017402d91169cdb3b2c76081371cd93b263c986e921350bce1798ec89dc71bc43ce86149d933a2c4194ebf895e233a006c057001a016c00e81d904993a7629f8e978ed21bb2745c2fd00ae016c145824a9cf70a5415642f385e621fa73bc05700b2057e26080eb02bd39be17f92049cd71d5484f4deb862e1e7a436c86d062e24d2179c05d00b60bcc2db858685e70bcc31b808d01160d3c73f8336902b3fb484c42f380360bbc4718f3905e51f363c983498dd24262179d20900ae016c02c83491bd60bcc77e805700b2087c10d8e7a85e70d0c1a487cd023620541798e6a9bd70d0c1a487cd0432003400e81d31cee046c74b881505e70bcc73747cd8432003400e81d3011a07d402b805b0faa1f340df8e771dc60bcc74e821d1e91205610c800d003a074c1a48343011a07d4908922910c237ac40a4e6b80b63afc735813702723b22735cebf00ae016c73581351d153a5e02b805b1d2e04dc791520980ba016c31c85d50b113d1602e805b0b1a485279cc2ff00ae0164902815702ba035407584a90976426c377873d2412230c91788ce9bd7016c0df8e771dc60bcc6f54ee39e8a3b8c15a8f38a45f0ff420f522d883e0ff4430522980ba016425c9228a457107c781c2ad1dff1bc439f4efd9cf2088c7814e7780ae016c02c8e771dfa087477f5229880e129200dc08b0036040a913c2fd00ae003402d801d1fea452c12652258f161da429e4ebf80ae016c02c8e791de204f475f522392360c5c4305221849a487e006801d03b1487615d92130c2d485688b88d89d9b18a43af4e7f80ba016c8954e6f80ae01647378e7e9d1f17dc90a4e6f9cde3b3409c8e8ea4371bfc37a5219a02a1eda73fce7f1de9485e90982baa42b0aec30a92138cd61e72908c01b001a03c2905c05d00b61634905520f852e4092906c4cb0909482e88b886ca413) (ReplayFast.packedGroup 6 0x77469c8d8b8096042c7194d39809623e472c49378b860ab247ccdc505ca23e4494490f8f2624363748e7a91f311a448141dd809607746cb47c5a3e218e23dfc01900161ef623a8382834301246c6826104a6367c2db8d8e833f06840cf866488a7185433287908843366c1d48d9883bb36240248d8d1b3a011c6c28d371b22012c01f801900160594087845d1a72142c287847908ea366443183c1074a02a41c390d30a8e362c31c819908a6367c2aa8261084215bc305860f0f7a364c15a87bf03b9114e023810f0a1e366443184750032002c1c380a9074a0f0423c845d1b0a114c1ca85710841114e2c780491b1a011c6c2803f0f8a24347158d930f3e192c4874421926e23e4485844d08a6461c2104d3988ba011c6c281651a7201246c68d9d1a6e371404a8091009600fc17287c7120613bc274892908f60e5422684530722101c492860b21f2366405486150f2614bc2f3856f0526192c3c28d930342097c15a81dc9b8b025404184f30cf237141fb8d988e3b1c7438d85690cfa000c07c4dc589e63712101c6ed2146080a6e2c09501060fdc6e247298e521e6a6e2c67905ca48cc6e28e60a46719e4918c10b1c6d48b628f853ca457152c8a752238dd20ac2869c0190016434a33cc04b0cf2165c7195211886611ea902c04721c53bde070841308f53a462a591b29d033a0477b81391d213a0609e81351d01451e2e785c308a941962f586389cbb17c431f4e2b856a097c83d459785ca165c6e2c47108ca24322cbc6790096396c3e180491c06011c6d783e907d60254048803f1cb2042c6cb8dd7016e0594277863b1b8a197c34182b50e16390432585971cb93716024804b1c06098412f8e5d0c963902439c30d208d19e61d283a905ca025404886791ca238c4729887309d2101c25c810b087921ce1d283a90f9311ec728467985ca21cc23d8019001621cc1c3854b0ae20ea41f483eb05ca399c6fa867924211ef604980911c5519e60248e09008e36cc31d880b0f7a192c7dd88f90f9224dc33c861b02ca1e6c3ae91468f7b01247048199008e36cc01f8e450c9e05c415a825f0b6e38a40ff87bd20c921ce1d483e907d6025404880470bda21cc7338db3242218ec274919d097218e44978dc500a205ac2ce86798092382401f8e691f76098433c480b809238240238db30c1a191c30586491f76202c7224e2b86860cd2439c42f086617b41f38639240a21cc1808e2b101148563c992078dd20aaa715c09501260244041800b002e0a440e985bb1c5613bc2d188c5072a236a715c0491c1637dc0ff8e2a90e710cc217920510e61f6a453c1c5213121ce0488083086611741728015001604a4439806d115921ce6c4818b114e21cc764cec90c3548162f686390122020c00a800b05fa0bfc03581290fb622de4568d891ace04dc6c348ad915a35b409c8db8915b04f409a8d6a913b07242c6854490df10cc44e48538f8a41e23ffc26104a638f42db8e1c85cb0b943ff862110a611dc0258e330032002c1d2886e90a71ffc45688530c4201244038575116e443e0f38dfc915b011c3ff86210c3a01241718293116211dc45688af221e1bbc02390e30559476639b8759228f12c4282510f8962011c39e91c721c70354086506987f64102793c2fd05160d4a44ec047021921be7938e3090c7012c407cd97074a3652405c2b510dd1ffe405804b10c641a417687ff101e227472c47ff8092002c00b8e090aee07646fa85750ffd218e733880b90c640f44054edd852a443a405cedd05ca012c00c800b0aee202c1d483ab070a392a793c577070d3b7617290e30096012445885011e4e012402388af088e3b72871c04b0092216e1d48e0285cb481417682e510c6216c04a808307ee01247034931926222c423089029263117c23588ae90d343cc1554863902e201c232880e90b7202c2ba886308ca47623ffc1c510d2079c49842e5a40a0bb442d82e5240e1ffa7dfc1ff1c513bbe74b82aa8fff012470485750ffe451c73047ff8ffe208c77785b51f77012c73485551cb13bbe048804b008e3bbc7dd82b50aaa3eb48718fbea423025404884eea28f0124704800b002e16e48a3486390c6079c492520b8096011c6d78da51b6e36a4904c55503fe208a8a3ce2903fe451c6fa489d8aea201c1ca882290b70b9444e885a9017214c2ba880aa40f0bbc9024f6990c624940f38816913b012c0238e671b6a111c72d485ba40a024c0489207113a0bbc17683351f4a216a44ec90f0126024402482ef05da227419a885b06223da2903c6050c9a16d4731520585ca41a471d51d99216216c0f3880ea0d3025404886230c0a13ba07ec1f320d203f27d2c0471b6a0ad472342e58c420b9404a8091009213bc7b382e523b2024404a84ef0c42012c7d085b51f3e15547d251d98c420b9404a809108ee13bc00c800b0aea15dc45b88f912620e1c1bc8f98a3830c443be918b867a448638a87ba916b12ec31c481d9dfe426a405c1e7116d0b96302845d08ee188489091c10c0a15d42bb880b0032002c1c3881d05ca22dc47c893106f238c2172c1e705ca22d240ec04b1c650b962aa8049008e38f41ca864b05ca216a405c01900160e1c025880f100e202c411881d1f2b0e541bc8f94916b012402388af115a22c445b88b50bfe0fec25881e70a3e214c17188770526))) (q (q (ReplayFast.packedGroup 6 0x3e434786b30106002c054819e80d7012c0238daf000e00246eb8165016e03e434786b321f2395c05488db032204cc09e806b1af5236e27e867880d7012c0238daf02ca02dc07c86930cc6236c0358e1491b702a402580471b5e059405b80f90d1e1acc0248e0301220054029825920f20fa40c88129026a3702035c083001601ac10c80490096380c45f82371bde388c0ff8253014e0a023e3c13d0f8d22fe041800b047601aa40bc053033a19623eac0290f8f028403144518c760cd20f1c04721690026025800908a2395c0f18e590756392c3e3851a8d370384344c6890d351f1e00c800b097a0e0a0f1c007001211d402581e31bad1b7e09e911883c7012c0238daf016e0124701803f0032002c1c18e4b0062235c2b887c311b622fc40481e306e6079c3ea4451801213cc02580471b5e353c00380d50032002c6eb816503ca144423a83830f8a392c6bd8031027a0fbe050911883cb011c087419f832204cc09e806d1af5002604a808307ee012c71980471b5e1b7c72c86210096395c00380471b5e1b7c6eb8d8709fa0f0c22584510152059405b80491c06354449487ff006218543c8819f0f8e00fc004891f0ae224947b488170566079432f400986ea0fbc39980089b0f012c0238daf0dbe396400380d5012a024472d82e50cf213a423d8929080e12e42fa843d06e21ffe30a8729075d1b7e222846508d20b944944007812a020c00383f70dbe012c3ff8d859c6638c41d28e368fff1b7c3ff4d67809620de6ea8ddb074a375a3ffcd9b106d1c7e1d28e06872735fc1d28d7881f738841d28e26800f0e4c00380fb0216362207dcdd1000f363436f8393000e012c0b480fb1a9238cc71883cd074a0d5471b85110e3e1ffc3e28d768fff00fc02780a10ffe1a0a38fc04b1c66011c6d5844f079a1c7c1cc85550b6a38f207dc393009603ec0858d9681f70e4c36f80fb0a22042c41b4863808e36b40d0c3a51b6103ee1c981a1000e363407d8638906f218c6cc41a1821634da07dc04701f6042c6c240fb889e0f340b488371b0e18dc31a803f0016005c310810b1ace06840e9804f01423fd404082f10ad20acc07d4d878016005c12281d2906f113c26286370a2e0f340b48083001647c431b8517106e16e40858d8e906f029c12991b30122005441b83011bf204a46b38d87009e47b26c6c393009237f40858d8c9bf30054005847501e121be11180648dbf0e4c00c800b070610cc4378007012a020c023847507ee36146c486df1b313716023816902e6368a6d9c0491c0e02a46e542438126020c8978243052121be437804b1b2d07be0cc81ee90df21bc6cdc10b07253656334861a9b171efc87c49318122005482a486f8032002c437838292171bc4158486f90de0e4a475c0190016108621783828727242c00c801500160e4c25f84bd070610840788d9a901717d430a4421802a002c078804b1b2e0e9c6ca4393a1f2242c00384c5084214641c984c50a32202c49883a908820e9c47584351c9d242e00384c51b16242a6cfc617208a0ab26c5d0f9000e360e26285148843012c2108d969217144c1c9880b08820ea448184fb1bb5202e0238ddd1cc236cc36fc4fd089e240a1c9c4c50096011c6eb8e5923d236bc222890283bb16340e482b11d2e1512003cd8b1016077402580070dbe396472b83ab0726392a36fc6df1cc20e941c98e508dbf0ea41d383931c9d1ae63d890a08727367c28d402b9c6638e41d48e36800f362c0238115101607746c58e2b1b8a39a4286804b000e00ac91787c51af60e9c6bc402b8096012400c800b002e434c1c287c51af635c42dc85b5245615c46ba8d83241235ba003ce6900960124023803f0032002c00b804f000e380c6d38dcb074e16e42da844702ca02847008dfb1c1a0e149158257079e15dc6f1907b04460acc84a86e4800f39a402580190016005c00383850a6a0e4c6eb80a1245616e46f78e23033200ac0ff822304a6073414086b90dbd0e4e0058019070a005c91585b90b6a15c490584471216013c01f83930aaa37847168df902ca028412981ff04461b72003c04b0b7216d40038e6b1c96155472a4e6b80960e9c7358e22800f012c2dc85b5000e388438ec3a71c45001e02f804f0096011c01f825323d639ac7258dad1baa39542238165079e41e438e8007073139ae02f91eb0096011c00b83a7005a36bc6eb81651cd6450c10c82230f0237ba735c091009600540058133026e03c46e08fcf237139a6286804b0092011c01f8e591aaa36cc7048ddd02ca1f146c0804f014216e42da8e291f7639a412983cf1cd51f16041800b0f8948be0258d551a9e0e9c6a647ab83fe1eaa8d9c093002e086410b91b31ade086c6b95211a0fe39ea8d9c21d04463792869c019001617b42f583869c57012c7338e5b074e394c28a8d9f8032002c21a83829b17202c0ee8d8b0a1e042c71d4d8b83ba202c6c58d9f021611d41d288f91c61134e38b84d29b3f48c40ee48d791ae22fa6c5cd8b03b9364e8fc85569a7312b491748f98032002c1c1480b9b8a34e44058d931249202e40582e503ba48446e28d39009223e46fe8e31074a38dc2dc85711c3a205c0ff91b31bd123e6405810b03b9202e69c8dc5012a024447c8e671b262494277880b1b3b012c024852f0b4615ba6c9c3951205210618088409a73) (ReplayFast.packedGroup 6 0x192c3df84ee86af059405b8083007e002c3bc8df883e3079400b801900161ef40f842e58cce186a0f8c009000e078c0f280170256067c1e090d3016e07c46ec8d6d00aa23ac12f867907d605cc227907904a6090c6e7425f801202540488903072a113c4928ddf09de182c6ce41f1800e00240f181e5002e04ac0cf80190016236c4818395124a15c41c241e98d8207c20cfc0b7009200fc00c800b033e013c0148d8b1cbe381c6ed83c706ae059409e80a10706104c23a847701c21c5c342868b0caa07a43c7419f9b16376c6bf819f1c4e23ac8698242833f397c1e380550092381c05b82530fb6113c73187bf11d6434c04a809109d20b9423d8427094a078431c412b802e079400380b70012035404a8083009200640058d8b07060ef4209842f08ea097c7038ddb02ca04ac713819f04a6029c6bf806f00da0c040ad849b1cc60f3422788528257002c00b801903ca0e0c23a825f085e362c86981e30256090c6bf425f80122344462844f0cf104ae0058017003202540f28383085e104c1de8d8b0012001c095819f805211f405b8ddb02ca04f407086850d161a5c6cd81231cc6126c6e1412b800e005c86981e503c601960528029225e024c0488083002a188431c829104320c0403282f1025219cc159868f0cde202207dc0290092372c129803f0f5a088c7488dc880ff126c095407782ca001c05b8009009200fc014813d01421f5436f908511b60e4470382531c4d005e0f281e3000e002404a808308a203ec00b83f70f8601fc03b80b70a1e11d412f88d7033e17ac03e419f8106002c8f8819e84bf05940248e011c42394c12980a7089e0f3483c419f812a00641de83430c6a235c38f85290f8a127416582c10bcd01fe05b80830092002c69f8dcb1b9e094c03f90f90a1e377c0b983cd089e41e48f891ea80ff025404183f700fb144431c4077816e00fc12f8355033e01fc03e8077079e1de435b87c70cb216d46f047c78b6a38b235bc5b51c91196604a808306761ada12fc0b7012a020c024803f1c0237547108e3f04a60594053833b0f8d067e05b8049007e00c40cf8dcb1b9e374c129817122820ad432f868d23d6196440b81991b9a431c6e4419f806202dc024803f02ca067c70f8dfb22820ad412f868d0cbe196440b80a10332383c6ba90c71bcd067e0b28031016e02540418049007e029c0cf8dff067609543e3c7790d6f43340ca419f814e059405b8095012200fc129867d0cbe1f6c0cf865b03d6113c7d2850f09de1bec411401780121f0c2288007016e024c024803f002e1adc6ec8e051c9a38940b283550062029c1298391210a196440b81991c2e37c410b8219047645346be46b78012079407d8451000e020c00583c70d6e47c43e34809a0e636e23e3c7c3016e0254041804907ee143c23a87c71c0238847298253089e37543edc165014e41e23e3c63701220054005801711ae1c7c498849f0252178418087c183a6153238fc0d5115a055c3ed46b783ca03ec04a808307ee144423a86390bd6235c6a646638bda17a423d439380a2013c02980930122005400b818f1ad635cc10b83010251063e041800b23e103ee004818f01f6013c028839303c2370c1d28dbe81f7063c004871f08a203ec1298d67014e059400380b7007e0e443318e4f0d6e0d5401888168d6f00fc7278e1906aa00c432c81991be608e4035418f80121c7c22880fb04a6078c6b380a702ca001c05b803f0cc6393c1aa80310d6e1f043bc8391031e205c32c8133027a38640cc8393117e37ca3e0c05300a21f0470c8dc305d216ec1a7859d212d1ade38f8253014e024c048801506720cec72186b700aa014472f8dc320aa0cb4199849b0b3a0b2c32646b79c9e00c41aa81650e3e02dc01f8391210a205c32c8e19033237cc3e390c707250e4634683910cf5198e004871f08a203ec1298d67014e059400380b70106002c1d288db0cc60ce419d8e3f10120644099813d00da0e4a331c253014e059401f8017032a1acc35b87790d1e198c02991410506384c71f8219201120260b280b7007e1acc3bc868f00a601443c78e131b7e0acc8e84717816e1c5c3428ef68ef31acc357868f0e2e0e461c880f88b3304f416dc0a105b51146004800703c616e42db8e2b079e1c7c2aa8d6702ca02dc00587791c9e02a42288053009e384c8f38d7888a309840498091007e197c34182b3056a1c2c71f8599068e11423bcc00903c607942dc85b71c561c7c3108d6704f20e9446f87791011237e0058053009e38648f38d7e8ef3001c004803f0ef2237a715ce65074a39523bcc2610aaa0f3c05b83550062067c3bc859921421e648518207033219742b48d9b22821ae238fc0490e3e38026fcd0330321370620885e68d7b04f409a8e8683cb001c06a81e4839b1af40e64d9b82e6113c07c4d97844601826c7c17301ed36361bc84611f653626041800b00dd236e27988da9b0f23ac31c4d51861a1ae2494c4550e92461248fc8db0fd91f1604980910659078e902800683c3024400a814f0251067e34780b70f1e078432d406b801643da025c093010644bc14840098096001c0238d4f1b5e02dc00481e31cb2375c0b280f90d1e1acc035819f1cae144448f80a10f89247e28884f30096011c6d781651a9e064409e87c58f8a35ea0cfc4f30096011c6d78165016e)) (q (ReplayFast.packedGroup 6 0x13fe188924309fe13d419f91210ef9490e18886191c921e4427b8fd10ef9490666084b3137548fe61084b3132148f666384b3138148ee0c58854a47312e4203803d007210f291bc3111fb9199e3338616a46b0c4476e52338802336a918c3fb19f948be0e481c513e548ae236905ea42b12b465c520f83ea15ba8f6c6f123d9482e2358379083948263b38710a40b0ff49004453852a114a8f8c4d51a0147b62e182aa9b7f062c6df51eb837e29aa781cf03084947a60e28a06a3b3133c31f51b3872a11a48d94dc588c20fec6e251b3a36618528e3c76f0f2146ce3cc87750aad469614a86010cc9385e70b8ce6a34711bc23689a8a337246c3d6518f87f646266e28e7a9df33be430c51858c0a19328a6c6012151450e1f3858f0b7545060e4913f852a0aaa89dc3fb083d3b2e1b58eca9217242c318511983920ac21b6c02300260db287cc0b1052140fe13c903ea1ef469431850f38bae12821b6c36d06be1f02869c3830a99433623690c381ba218a85ad0b5136612cc65050b5896212d44dc50959d2e0aba819c76b0eda1bc439e9033055d41ee13c824691d311b4431c8e910c5417e2318cac9b7f0c446df50338b9e108a813c5f30c2d3fbe06e88e91d2135ae1e98d6a9fb707148e44fd981ba48427e7c6ef0de21cf431885c708453eee306865090a7214c2114fb388da33027d2c4cf23b21eb27bcd1a30849218626788609ed30ff41fd8cf89e533fbc29f4ef9852a485277bd09b055a0a545964e93846a16ea748cd8b0c2939ae02e8fcd086e10e41af80e7004939a62678cf89ccb0bf487f4e5fa02e0bea72ac307120522ee00388ba9173001c45c4e4d800e2252724c311120538b608d82fa901317d44044e2b82f20cca712c01f20a9387e06a82ac9c330a541574e1788ce3362706d0c30c29382e2fe83110c8138162fb86169bf7437c2dd4df981ba37626f9d027222137c6314920e9bbf0c3485090172221376684d904521413756305856e91d723ac3db4dd3852a43cc73d4dcda0521902431c6150f261ba439b88629b8b3bfc20f4dc3a42a186a6dfc6eb1cf5237e31288de9b771e4c30d49378ebe1e243c9900f126e185a6dac18b028d36ce8d184229b6318846e84d9d8dce0aaa6cdcf791e5213f47be4d978996133c66a4c6b88ce11c46354d8ba4461e4a6c4c6052259340e26a8d029b0f132c35c4d7d868242ac30b491f87f6247a6b8c01303b135b62e986389ad70f7c2dd45978b2e04526b4c2fb204e42623d8c7b10c29359e1ca87fe98ff133c282495b81ba1eb249cc3792001024622f80dd031602443d6409381260092498c45d0c45247e06e891e924f42ac8164925a30e107248fc5f5231d243e487861892371cfc3788e7a920745d430c48f983a21532475c7952141237e3af87932141236e020907a91af0c343c648d181ba109477f82b0918b181432848bf88d611b422f8c7e915b02ac36e486fa1661902431c41f10a7173c15648418c4a17c48af4823a14e186a40bc4cf00ed2026233915e8fdb12fc49347d5807a44fa3e3c17f020519de05186768d9705b436547a78c521e9a090c0bd02411f16014914c8f8710048cd47a189564622105c25b04150f1e1e387a0833f05ec0cf407f82f601fa16cc17d05b11efe188877c8f5b12c48e3478f815e47c22b0c0410f1d03460bd80d08097158402547ab84de3fea3bcc17b1f9d1c7e1368fd88e2f014402982fa8dbf0f9435ec27101391ade203869781d610f2345c1c9045d1a161918ee68cf307042c691c884cf099c0fd4673803e003c0ec4671834607e232cc3bd222d19562f282e28b2f447408b44ed815e01c224cc3e50302192c2764451807203c2210c4ad096a26da1f5c6bd1d263be21e7c4bd08710e4e2ff85f50bf634ca1c8cc6f01ba26aa1abc37914890346068849884bf12dc12ac4070941090e0bd91b683e302941e287ac80ef17c403b41e58aca3ce20f1c0d1093a41520f0c33322760cb20cfc3dd093613b20c7c18f037e07144ad418f927207244a54083897e0e2a035c17d0669018617f834c8097176c2ea85e1035a099c0fb403f8be6147c48d8616802b0a547ed40098a3e185c3c987650f0a18ac29e400783ca00540238d3b000e00fc00490f91b0e218a003c03f002a002404a8083000e0dc41fb8862800f00fc0238015012a020c6d18dad000e0fdc6d84007802a011c0f1800711b63a446d2804b1b5201846b481e11b12368418081350fd9018646d8007027a088c420891e809718dc31a80470486012c6b48301027a1fb201fc19f008e005469d807d031e0e4c6b48047002a067c004850f1b6a37141e68da3000e00a4050813d008e01246d3803f0b7236a4129867b210a365c0308da5043201aa0cfc009002a1efc431412b874a398a07dc4ad07fa1072048c7370eb2142203bd05f0c7d01960cc87aa802f19c4437401583ca006400580170842001c00481e503c604ac00b819f002a029402783c107ce434c03288f900ee373c048817301f50246003800903c6079400b812b033e11d42cb825e802b002400381e303ca005c095819f07820f9c869804903e236cc6e58e051ae2236c02a88eb002a090c6fd40158092372c0b280b7002a024407c90790d1e09543598dff032204cc09a91e51b7502460248dcb012a02442278e0b06ae095412b8dff1c1a) (q (ReplayFast.packedGroup 6 0xbec6038bf522b62faa44ac795268121de8d38067060200dc02b8f23269a22ec00388b9115e22c444a8877099e35429a6c4c1013a39ac092843302b54d2e092815aa6930c042f588b5102f15dc40b534789aa410299fc641268e18fa40bc5eb060244f440b533d89823f3401280e70871205e2cf8f710422082418085290bd616dc31c84bf26924d2c12781b7267a22fc2c78817179e4c7c6134817a3021e4c374909900ee205c2658bc8a67b4d14675d33f267a33aa9a5c05b00ce01a411d815521a6006404e811705e2040408753498bd60c0431c84bf08f54d1e705830d1656132c5944d2b8c8a478c68f84cb1a554d165e88cd3052e370a9a1d09917bd4d0630d8cd29a0b179416f486f861a21bc17c4c6d9a0a2dca619cc6d182e30cc2358c4e98db31b4237846d18214cfe64d8cf508d634ba99ec46f08da324a998c30d26614cee18682f4a673133c2658a72a6334a4c98c5337854e414259ccba3062e2ce299ac311061a2cc2999c30d05ea42cc322533197a613545ea532f87f62f82996c6f70f6d4cae07d8bf2a6530c3443b40c7897e43fa062c0c5018e179a993c2a505bd4c9682a8156a64712ec24f532185da0b7a98fd099061a37ca98ec297052a2caa98dd29317512cce89f8b32a61b1f348505029a052382a7d0d0ff09760ef27bec1e720053dc61808f710b6e091a7b8c571039e4c34294858907be017418085eb0b4215dc2db8639049612ec260815102aa019c1de801900420dac04e8f7122624c1a7b8c4e70306040429485eb054e3d9e30885e69e2f132c65e46cb9f223e7c7d08f671e2e3dc47be8045078202ac0ce86caa63330446208c4d187213541ca8f9ea62f0a5c2368dc2a62b2a240f38d2aa627019c0ae53118bea32d23f6c09d00ce1fb2924c61721424922987c30d0f3d3b761838edca61b17ac04148eb897e18e2364c8eb1cb91abe36486aea61705f4983530986221dfa983c47b021d205e65b8cbf102e32aa982c4bf1fe92bc6578846f08c62b4a578caf108d22b42981c2a9084549ee0e4927a905f001c41753018bf2343297fc61123e94bf62568b5ea5f70c4419e52f987fa0fec61b52f78f6e382a97ac3f30a354ace95987a2a5e74484320504b88f2412a978c37918cd4bbe1bc8c5ea2f312fc8bc864ca4670ff4919466d898a19b2974c4b119454a1614a92e925093816378879d1c094bb68068352a5d311749748438a5d70c14747469786e21a5a974c0d5204949de93b853ea597163496546578152195a3d8c5f10f614b9e26786b882bf057c3c852cb83921e243b3900f05620aac06a85cd259610f28adc46722b54b9614a85fd0ef54b8e3218cfca5c31e4430a44538bee114a59dc79316754b7e2fe86031a0d4b7677f8422a5b74acc37352d9a01a0d3a96bc37918c121a614a8868a06317ec20084d5206240aa95fc8c5257e13a28f4c1c923d1496e0e2925aa59b130496652d5898e32d2969c2950c061dea968c4c50f514b3e08c815aa59b41342ee92c6a5970dc42a150ed899643b2964c7bf205340a489f52c781d611dc21c52c589fa3e32949c4cb252508be0e4889d045e1b6c3b652c384e24072960d1cf055915660f38558a57f40741f288c4a57b0f7427452bb852a072474e82aaa2db13148b688c491932c7c4648b04a2b717d48ad52b981320fda95bc58f098a461249ac09b04e224d295ac60b0c9d4ace80c8484a5630e547a85059807a41641c14f319e621292957c01f00461042956c27d23814aae04484eea5531d7c3da863ea30f17d48c39000a54f0a54812516f8bea45ba952c29505754a8e26288f4a54304640ab51d58022008c1c145278bd6149c8ea5167a2ce1bc415585c90b86457a906c3fd24194a7e2e482aa9157001c45549258b9e170c492505f8bee17cc5b84ceb99d611c463a4d05972211ac5ab4cd7852a17dc15c4c6d98da30ba648c27d067931b62388c0a96db2db42378b5098d730fc60c904118ad22fe63688bf18d64a7a636cc6d20be3242636ccd719d211a46364c9199221184682529f99b61194639529d8be217dc2f98b9a8f83008c009852b0f813eb61ee83df23093cc61ee84ee89f313e47d785011e6913e627d84f91e613e0e27e8f829e673ccc7d684fd1f612cee30a85f70bea2cea8b3c79d22cd4a6e04d84e8a4e71304939529988ce11c4640529781d6058294ac45d087d387e1fc85cf1c3d4a4e2678c36a317462c3205291837e0aaa947c4d51cb94a36705831123154a2e267846700ed387e70f843ca51306dc844527388ee49ca943c1bf227d4a162fb915ea40b189c90252838e1e0d02936c18b24da051a7d2c45f1f494a0611182b0a4ff1ba43a1527d88aa1d143a7527ba14249e67eb87930b9a481a93bc5c31ddd49d606a845d1b16186a939c0eb087d49c606a926f88ee4672936c6a70d5a403c31885c90559472674b91c8a4c71634931526ba4461ed2934c401090539a62658e68a4cf12ac65c52658622190a4ffc1c9038a27fa477d00f11dd498e0e490f6a4c307240e28a04a4bf13542658d04a4bb130434b52598be2496292dc1c913f949662fa8cfea4af12ac4a3525588ba457a6bec18b1af9494e06a8144a4a312e42038437233a493e1af924d80760e12925c5f1249317cc6684aff95ae11a457f524788d23402922c1bf1509490e4df84b31989) (ReplayFast.packedGroup 6 0x256863803503a6008c98d858880df18fc260809501d610f403785e10a9901be01a85eb02a618fc2608095087a101c88290610a2e439403741538c7e054c173c4c120c9054e31f84c1012a15c40a78153060210f421f83f90bba17842f28407081211742a684e7073e06dc01a81d3218e068c45985850766163c2da85b705ce0c1436588071a5e326c58f8a951a6631646918d1104fa0e542638f80900f34ac3da87bb0dd21d3438a8807188e219c6274807900e42644338bf28d97186c3bf879126461d0445842e789ce117417386cb05be2ccc5a58d2f18b2366c6e84b4ba4be33f42678d169667139c30d87930dd22ccc7e993189667426459942e785ce0bc2417cb6d08e22d2a403d21716251f06417880719223932375c6eb055518fe04a8f710f8212fc31f845d0a364184980c03517d549fe2c785848c7f025431f8beb8a52153251bc6ff0f0a11fc17b463f9ee200d40e980230c7d0e4e1c9930085cf0424173463f8f8212fc7b885710bd600d40e9852d146e00d48308517098a074c00f90c7036e10447f585850bde163c31f8beb0c2a348c6998cf5180e326c68883fd213249fc8204a37806a41840e9801f218e06dc25f88eb02a6145c28d84c509ba28dc086810326aa068c0d38035269a0b7a51bc4c5006a074c0d181a7218e06dc1788109146e3fac9aac5ef0b0a163c31f8beb0c2a334a31fc0770c7e1ed49aa86e921322f725f5c7930f221ba43a09099180a2f7c5e0906917d54d563da87b70dd21d1484c8be9180641a45df4a378bba4d34173487784e607da3e0c7c11ee20254294854d246622fc01a806f269202b40429061077206dc86385850b1e13bc23d93451c8a21dc7338a372302309a51bc7930dd21ef243bc47b1f0a0c3443b90a10f3e1e741868715157228dc876c79f061a2f2251bd0ed099e42e451b4ab99572133c55a51938bfa464a9a0cc07060e2e723e0c7c11ee20254294854d006a4c6c919533f861a0cfa99acc91239e4262991c7930f3a1ba438a833d213228bc13e8ac0a63701bc962c089077948ce294918d0b1206948f747c19ee202543e052318776463290bcc9115113e1679b8fb106763e127e9c5f121423f4c99f50ed89fa389c19d8e429b37366c19d92c49ee314a47b850d1a46648c46714fd5a27e3f548c94fbd824a12827b8c0950a9a08ec6a84b57a1422d463c986e921322e825a5cb4b16a211b45ab4bfb8be2485c8c041838202060a04ac57101292ebe1738305021e03549358640968b4cd45a24a43861a2c8243bcbfb099e2fa23ded099175e2ea204ac09504323dc443b84bf0f7a4b8c8d347bd8f7a21da50eca1d145e0c1c52147bd897e025410c8f71006e146c2a3888b00461ef243bc095043217ac43b91a71f7a0224791840704323ef4044808521d931060df8d68941731048688a0a90ef025498d887705e208647de80850982151c2f5888b003e18e40a9810302194c6e43b82f1252722fc51dc47b1c7122be3e3810c911747bc8c64889915e37a243bd341012a08647de8085011213bc445805f1112445c104918d0b1e309c669887717f62a240df931e90ef334c43b8c3914c21ed4369935491134d0404a82191f7a021404484ef1116027c159805f24921e4c36988890f2e445c104918d0b1e28ec3cf831d0d9128ee9aa8a62911322249a0488b880e4c8a444c09504323ef40428089098213bc04f82b318d6445c92487930dd217ac104918d0b1e18e43cf8077029e128c18e929326364d3c51d431d90ee0c34189888917c62fb4445831c98d7298c0df9344916322c46355355837e09f41155353837e08029a8c47117654d3e0df9098a69b01bc9a4c087010a0cca9a0c095043200dc7de8383010e008c10b9116a66706fc51951ef8b12168410b4b0d95ae11b45684095812a17ac58691a71f7a02247918fbd010a02242608f7123de4b8e23a851aa3df101c876c4c109de12840a78638a0931e4c37f919715613fc61868f3298ab0a8c62a4f71806e4182735cadd162611ac57d4e5f82fe0452586c547012a17ac8c685890b1e16d42cf85a116192c5688890170c352c3610b8023041200dc7de8383010a130431c91ef09822c3428b851b09e2109c2524b0d89de128c5868aef1cbe1b245828add08ca2c4a586cb0721da2ae45898ddf158d2c1e58a8b0d098e2c1a72fcaef00ee2b2c55f8297266522be4578e1c9aa33dc42c24c55854a0092626c3d707ed28de53c8a27261e28da620c311062e287a403c007100d30fe13a81f6987318fc32285f918060c3462a4baf899e2f125a2cbaf062e2d12608c30d205642cc17c48b198a230fc2638c48912b0fdc2dd48778996133c67e8ddf17c103262588ca8812b00dc9a483010bd614a48c6858510da23ac1d983db234e0d7c10491fd0426130443b809501320ee41ee8ff11cd645fc44a80e709820c04458815b01920432458d16902120bc408c80cf05ce17bc4588d51189a30e46208e5f182135466a890a1184d35463c9874d0f42307a458c8b11aa22fe45dc8bed17c6397e1ca84d51cb5354618682f90e021c1c3ca87bb214240ac92f8d16916322c46a890a1179d35463c9874d0f422f1a458c30d05f21c0438287070f2a1d443dd90a10f424b8a44ac0e7112922be0ff8dfc912b117426092cf112a34b45fe8d2f1cbe412244ac8950e02))))) (q (q (q (ReplayFast.packedGroup 6 0x40ac08c84c504bd070e1cf8407163a2afc5658a0515ba0c343228b05072a3c5c0e1833d0e221c941d741c38372070c13d8677075e44448468720845b081c5ce800700324c641078529124a17c430a879d0e2a08b43c986e91fa63edc74c422d8be21b1450f81bf045924964928e250be218543cc8727157a2abc55a8f43872a0eba78bc4751d753a662f8822d845a3a42492caad0d8b3764116c0d51089083e29483c90a9a45545d78f17231a16d428b851b086613c40bd8156840f14a4107854d036e14a45ce822d0d8a2d5c850879d0e2a1e6485187930dd23f4c511827d040d1b1685087930dd23db49ad422d8d8a2bb2107c371000e14a498c8b9d0032439482c931b0f822fcc107822d0d8b309c5e7830d14c21abe0df9334845b2afc5658add052e2c740ab81190936055428b870107ce2c143928fc0841f13cc09991810f261e7436986e90e2a3dbc7a189250c5e3f4c511827d217232440df86c51d3208b40b38313033a028410786af03213f4e18690991bbe3dc610d833c924b21048c087930dd2249484c82211bbd24965e18fb7124a0aaa7b7cac31edb2ac4712cddf061a082493f877e800f001c635cc6b15dd34ae313862917e9001e2b8800696db166c2c2412584364442005c4cb15cd001e294800b26323894003800b173a4c646138125222e08245b68aec824b309c2948125080e2bb45e78645037e2982322c30d263e235c84c820902321b9c2c284a11fa2163c262864496db2f3c1868b6d0e1e1bfc8884b6d99222982092c37f1edd001e00381248d6f06945b641258a52153400593190d6d001e5ce9319001634ac7b68007222e4634104858f0efe0c347db8f70800f2e748c0879d0e2a4c6400580071a563db41bf8f6f0772101c02e852900323f4c2c2858f0b6e16d42d08077098a04942504fd384123dc46ef8fb7837e288a7c1c63d1e993dc66ef8bc923021e443a08bcd17622f146e184cf072a451a7b7cfd3175d3db65ce9319001634ac7a1d1810f262e843748f2ba6664262695c5291a5638962a686b78d6e0f261e491df1f6d34ae561854b1a562ebc2038e249a5746342c78d2b0efd38965618529175e34ac7124e4d84124442712d1810f223f443bf90470b1e13142c284a1041204648244d2b861a2ac25d7d1551b352a5e186933491930c3464841d3994e12c4662400b8016074c669458b9eda162c7a143939c4a085a0e9c5710a52002c5ce93190032439454b80d50f8206dc919803921223f4c86281d30b0a069c2c785b50b42393423d8393098a49ac61c439381aa12842ee8393119234ac1788105175d232655f8afb16262b2c18688c88f8314a43e08bf2952f4394294800b173a006454b92331e2e4c8c2da85a102ae39360cf8e2b08f633145e78ff1184d34ae7b78f7b043a3aca54bd0e50a52002c45c801917e62a5c02e80111e2e3e0c98d47c18a9a00ec54b40079c9a001c99487c0819303246634ab980ba3dc254bcd2b21a51ef6188830d152d055618682f68017002c011801306da074c5f9400ba63217ac005863911662fca005d0e526a2002c9a288bb02aa017429480190a9a434c008935880174d445ce852921ca006400593230b1e16d403b861b0f223f442f88641036e1e4c374847b0f7a0c3455c90ed099e3cac13e8a26a6b742645565323a64606942c2400b82aa0174294854d21a60044005935980763e0e99185b50b42055c092c1251f054d5e01c8160a6ab12c460d5351a1ca35aa9a2c1b72689441604d9104a69b43142c2426b84ca09ac2c250e58a5243945f9836d0b6e434c2c2932b80224c961328216a633130425d8b9d26324c6e7db931aa64716ec2c283f7010e085a95cc08525714c6e78b815517e53dce7b98eaf04463d327c1c0b301393cae7c18f2aa0d7025c8355319a1ca4552985c00f01d24c9290bc5b723194556294854d0b6e46342c2835f04ca0ef4882c08905212e762f582ff11d60bfc2f5913d05fe17ac5ce86389f6f48cc0aa8f178b3e35ac8c64b9d973a00647db82ff0516092c1a7826f060a3c9c25d81b705d2425c19b8157010a02640c0810b07ee15c48b288bf0b1e44146628cd31e2e399a882d29d0f3e18544588792912b021c04d8894a1cb477c863c5290b6e1612810c17920a93ede25d8b9d1f6e03a47e9d0c507913ede25d8b9d0032055c7c0905502ee4c1a7c0c01f22a92e7617f85eb173a18e27b8c35f0049366e1af8d339ad60ef25ebcd33177211bc5eb4d3388da4d42695c35f0a992fce695918c973b006417f809509762e745f98d2b8a5247bc68bc0110046434a5f9c01905fe025425d918d173b0db429483c921a60ef40088b6d8136085a365c0b701f10f2629485850b12167c0aac36d07790256145824e80df0f247db401980de0bfc2f5913d00de0bfc2f580950ae218fc25d84bf17d60dc401b91a707063ff401180190a560d8444580670516091c1a78209231a0c142c7859f21960c8445f82a70bce17bc0aa8b6d0dfe44445e841558f3e19043da86ff0e6e44449958bdc812b01bc17f85eb11d601bc17f85eb012a055431c409580de0bfc31f84bb012a019c145834f0d963c9c174930b066d2db637a87930c2a301c54a8d33173a2cce14b902091631ba4403d09917a11b2e04d827707ee459204ac03503a614b404a463f85fe41920a9c36b0779) (ReplayFast.packedGroup 6 0x4e1e3148fdca70b17b4180913ca707072493b41f58bce15bc0d681f4a203004488041f584e60b4c0fa538182361e329bfc1c524ed4df62d49184a4270c5c2fb8b33242642821f2c3e507ba45229bdc4bf097632da770c16b02c605bc77040ab814e02ac6ed5379808201146d74da382d6058c6d153778346453a93dc5f10b1a49ea9bac5ed097218e29b9c4cb1cb94dc62fa84c7200d4dbe23a843ea0c318dc1255011957607144f84ef3807610da746cfff07f640425b6c317053a0bd209ec52f16d904e609e81391d191b8637082809da300cc8304d058b36452262bc6350c66056a09ec13d1d192eb62ee8d049687315c5d6831716853b3e30081e71efd3b1e1ea83a090ab448442a4ec5896a1d7a738cec51ce139ce7398ec7026e3b42762cecf026e3b12746ce8d026a39f209cc1391de54db60e281bf15491b8e35a86e2a6d702f4091536985fe05729b3d1f5042d4d961ee8f2286c70d8c1c25363a3ea40229b0c5b906a13b660b38ed8a6bf17dc2fa8b4ca6bb12f423a81170a2a043c21c82e926b705fc06652e3897a4b8a99bc00f266d4d6614e82f69cf3014c0288e78a66f00841c250b18046008499b509582ca42c407b4f63a12a227215acf63056a3e22886c301018d3cce054910c89f313e4799426d92de25240f389e0835706ac13681f4a6830f441e28502857b010402182bca2130af49a0804122111b2e347865b08061b2a93cc4b709b6128213ac27503f549de93c85bf24ed49e693c8616a6a3037425a8862a33f131c8cf46698cd2202a9a6c0d5079d4d1626291c0a6830ae415e817101f1480e901902aa67b0f741de53358b1e1dfa999cd6b0b3e160a994c59f0b094c8e1908350a63718dc28b50cf85fa433a90cc03d1571406e80d84849fab17f47ea472b8bfa48643be46d18da21caa3fec05b00ae09243fe53198172058c09141b3842e06cc2c1530b815e0f4c036801307794b1e2948584a58345dc38752978b3a161212ac4b904a94a0e23b8fe2a503079c2ae47238e6e1c8a935c4bb21fd481684d8eff0f5923a625888e8921b24343da51f781aa48428bfc58f22fd46d6890933e8a0f1e7438a879b0eba063428380ab068145fe1d98582a2e713048b951778dfe42428bac50307ce45928aac11b217943b606e8e7aa1cb12ec8055091852e0bda0afc15f10154166260900aa0930bfc0944ff1896a10927e9ce0b265a400a7dbc629052e199270fc6e90c520a5c332875f0952387a7c2cdfd0aaa38ca7bfc29d060e0ae27b7c59d23193db639b8ffe80df13140374f1789824b1a3e2c0a10f8934ae3128d2a9d3312e48da4e258c120bb442c465f8082197a6e6c1650d9534ce6998d518c56089c8fb92829a671d7c3c4870f201e4a041a04d178a06470c8154b1d896e2c72675c6050c9a09dc46245b38c1616cc3274c6d87ea2d42635c0dd2135316680685ba986700ec1c14c0388ea0f3a5f9d1750c2d2ebe2d29176973b137c8964b51864e0c9404e4b1d89b6145a56ed2c1267d2af60c584b30a092ad62c2871f0add281616585e6919f03fc17148bb895a233a45cc101022922c6256920481270234049482f82ae46bc086481787fa108a3d9c18106651c9662d84b118c11c861e983f6863b20bc6364019880e102c82a40078032001c180831d09824a5a18ec571063a001c34bc30120c90c7625f831d0976334c23d88bf09ce2d2c7334677a682316218ec0070602419425f831d25250f262968d16863b12fc1e48beb036e1c9485087930dd20c7484c8bd6863b2e7425f83c917d606dc39287210a561a5c23d84bf0976139c5ce82f10566001c6a888170cee08248ef8d6b0b764ae41fb917f013e391418e8f848e4b33ac458879324961852390c00707922fac5ce854917d612ec6a8867723be34ca34bcc3316a246021e4cb9d0976001c1e4835f0ced0f265ce84bb000e00641e44677902e46321e4c383102e46341de80992615097e26787b2841f03ac23a851502ae034421c40e9861a373484c40078bd600645ce9319000e11741e480e911d6097c45c820e84bf2e7439288bb0792001c22e9319003217ac07488eb041f14a41079229233a46d401d814b06fa097c28d84dd140903a61e480072632006422e85290cee146c39092330d2e16d4074934c8f83168413585ba8e4b0f2439281c30f81281699e9159042a24962d085848f8300645ce93190792083c392c3c9000e117498c80190e4a19dc294854d2466145426286c90b1e161486280390d2d1c961e480072632006482c867708ba1c863e08bf30d2f145424d81568cef439498d46458be641fa1e4c3c90c8a001c22e80eb2339191645f80068793191429483c90a9919165ce80070032191429483c922aa2ebc98d888b003e19dc343c0eb02ad19de22e814b20aa05dc0874645a6324192003c571000d08b623a8514840f1a1c0704155852e05520e1c0eb1089001e6358207000e4c645ce8019041e101c34b820700322e7498c8007041e14a4099822d0cee48cc1b681c3247214a4862858524660f6c0db84070a52309c3228c03177e28b413e8be9072a152c2db8f7e8cef14a42a6837d0266070c1cf8407184e1c8414b8645061a06fc5298a910bf21c9419e870f0e1a1bfc7e8867702a91c961118f17072a29e2390c39f18062efc51681bf17d20e5423a8f5c8cef)) (q (ReplayFast.packedGroup 6 0x23426a1c59d0d093506878865098330c1c18b8c189a7b0f4c1de4d378f12171429e477796661ddc2ac4d3585fa4dd2693c033210d33ee89c839e99cf16245d4c3df1e452dde5a58d2e80af137402b4b45838a2cfc1584afd8c1618142bc4acd9b92373c0ff8dca9583139c0c086fa9203071414b908891ff168488f47ed8b8a3f5a2e1c5f519ee1fb425e85ed24b22b342fa85f716ee17bc3278323186e2b0419483050c9a138448085f319f623fc2e185d915fa18e429791591d251fb62fa8cd524b22b342fa85f716ee17bc3278323186e2b0419483050c9a138426f890111fe170c2ec8b4515fa03743f64b45a4b22b342fa85f716ee17bc3278323186e0ca4182864d09c2240447f85c3055a1ba4387833d04f245ea3f6c7ed139d2d0e180815a967f3a5c2a04acda4b217d42f985a319f52b062fa8a72955b33ec2678d14953305ec95e48db987e161240ec28b06951cce2698e5886c746341b185828e5b2e749c8809c8e1312d406e881d08491a86115870905551a767f692868ceb029c36e43c3857611143be43b596da1e1c106869d02450b7e2f185db05bd0296053873280c70bfc1a740018786029424081230d4241d43968675076a000403147c5806e2ae23dec2f10c42043a0d6c1ad03ed1cce12b867c86d30f6c87583690b051cc61ae81e4857f19342ed858282fb0f14131867c81fb125c15f400582fa040a001c003000a03f234ac5b501651a4e89c8fde8d1b4644848467f8602402233bc30100ce05822eccc91239e4a422b0c43922e646da280c09d175e19fc89644d39ca20e9473043ed8b1a2bba07bd027238e03da09cc1391cd90f065a18c05060e2e6a1dfcb9718a60c1c6004387859a2d0418b8baa859b0c441868b2c858f2d0c188830d165d09061208a99155a0c5c56642418f7a2aac1838ac0846f2d1433b420b8c322e5a0a4cb3f062e2ea207bc51f0ab5015e25d8fbc8093029c7e340479a7e0a2c02382b30e61011e1458219008e01242dc83870e62354c69d80a902ca015c0868d37058e19bc05b85611a9634d434682370482420c6a28d410336339c10583bf078634f434a817b1aad015e14583871a7616e46a98731059a011c02480f70ba6176431a828d050a042c17081490ada47ec0fb805700460efc1d141498ba617641c3828b0e620b3408582e11a7616e46a98047009203dc1468d4f0782015c023863523f616e4166804907d9015e0b280a90bda015c11b8733029235140998d3d00a602f4839865f0d1e09743598d5903223f9427e8d5687db0fb40c083e50d290fb631985e90d250e1e26982cd8b7218cc28d82cd272a3582166c0470c6617ac2f4828b05e20b346aa810f26ee35042dc851b1aa60fb41c340a18bd643a2023cd430142011c269c1091a91011e2f485ed1aaa22fc02386330a3614541f9817f0d2902863e280430432236c69d8d3502ca013c050866f1a6e042c6aa85b91aa614042db8d5904c20f1426941f184c207c23e2c24111b61f146a048db8ba6176414582e30e611f166af82370b6e349c2dc86331a7635146a9908500a602a41e2810b11b61f146aa50859a7635146a98d3702ca014c05483c51aeb02dc32f4d5f8b6e3562693c25904c2357a673c0531ae91f1628d83ec8e6700cc07846b5807603c234ac5eb0c6a0a3486f90e100ae488207cc16b0ad241d435a80f92266048a349c5ed07e3145c23d43ed8bd617a41f68ce708c6349c0e28a8887db17ac2f485ed08be119c9cc43878a021a420f9c447196103de07b85b91aa503de145800f0e6203fc69d82b30bd619cc6a080b5004217a42f68d3f07da0e1c2bc85b702ca03dc6a6854f1ab21a4c1d286c11a9e15b46a18261033207ca1f6cd3f05161cc415980b507da03040618d3b1a7a05ac07b86950e660fc2398c5e905e235221f8c0a907e214046aa810b1a910fb669f80a90b6e35641e287c50e620fb23e2cd370baa086484287c51a6a08dc2c251fba3fa47ec12653b58bd617b41c0449182f612440964b2b861a0c4459553b3819e04a2521c31114854ec65ba8bdf060e30d29d7d22f14794eb61eb92b909dd4eae17682dc8d371a6c0915123891e4d921c4c01107113a0625a8ca490d317dc4344e73899e1152738c3fb08c6107a707c619202e3f2a6f3c3eb1ce5221e3138629110d230e02b805b224522ee45d88c290ab21543df4d7584b6197a56ec29715b9121620084849ae73a047384d6f80ae016c6b98de71ade086c6ba4de7843a087c6f3408b811a022c00d832c9bcb017402d85889ae735cc6f282231c1d4ea610182ae9b1707146c590a09d2716747499296a74f008c01082a6a74b130431f4c2f985e12cc4c953a38c5e4dfa4c2c98517da12cc4c14985895e12ac4c248f986fe23e29d0c24d273f02b403652f3861a4bcc99f539d8536035c156404ba3fa012c2c2539b8eca481e90385cd0a814e6667781c514dd49164f381c512a12c3e2fb907f227d27fe4ff9245161d1a463488a74a72f173415547778cd61dda9cac5e90bda22fa673c5eb0bda339c0e28a68a14f429c81353838b1a4e0a3b1c7630a7924962ea8924a72718cc0c0851499d317dc5f949e393c60374674539187ea146a9c7c0dd12914e361c08d4ca71714bc2c25353838a4c322acc6010ab142968529352a0f70c1c7e5833d041241ea9c4c067049d) (ReplayFast.packedGroup 6 0x1452a11c62917614df629786070bd24df4325914905b63fa40fa4e4b9c021554725542187f6460aa0fc4c5200d507617f8352a83713148de4f53898a0f9c8034343868618e20cbc0dd2335064e7928f5709fa3d4a03ac19700ea064aa0cc59d22c9505e25b8638a33312e48cc541588fa0ef27b8c3071ee23f2a3c7c15b0f1e055a7d4c301048d3bb67d48eeca81b119c40553dd852a4f72334c4630cd212d4a065413860a39da7acc6070c451c76710871d1c513cf67a88f3d0aaa3d62a08c4bd0a25503e06a843ea81b118c7ff4eeb9f523baaa05c5f30bee28627e7c5830b1209c49b34db39f9e0ab42e485cf1b655026260843e93cb275c4e884d513c9501e25b84bd08213a6e10d8e9a9d07013c02a8e82a80b179c16dc49707ba054a016c02d05b545be4f689dd09aa27520bec0a902f92e062fa8b809f573f3421e4fa99f56113c2228fa89f573eac2238fb09df71004616440d881e10340124ee181e6059477081731df53bd632784f0932f26cc4df89b5084245ba4c9c46308da29d24c7c4510d6a1532498c60905da24c44c785751335263e30482ed132a0bcc4c98623131e0e542bb8999132e0de41d7c73b0e4e0eba179c2ed0c120bca4cbc99308f2265c4c7893913293b7e1fa85ba9db307843294ed58c4a18a46034db9872a35ca6d1c19d04b208326d0cda31b7205946d041718a66084c2c2416b9daa05ac0b281711de93b5676a816302da3b7a76aced91da9034e20780d28dbf016c36f499f82f24eca4b0c961133e2632a01c51f038a15028f8d1f11a51320626584c719011f363e68614a80311bc2368ad6a1ef189487b53ff839220529fec26f04ee16129fdcca7096a26fa251c3b909454fe662685ba940b315450244a3896e136425141318262055a809c15702c212ec8104131a02604c2774c1c91ac13a9e029804f1d4d110622084451dd14fde665858d15d94fd60e291c9114d4fce18089bea7e30f94274472388c2400439183aca7df183426d8650a7db084c0da53eb8b3a19329f4c5f9099640aa817d02f067d4b060cd906ea437062c08d86fc9d9f4f4c90d8ece8dfb0c1c37e93d29ef7290c5e04f658b52452275fc30d215537367aa8f7b03fe3d926cacd9524150efe26583be8d1f4b0419f44c9860e0a7430c89031d1e1e4c3ce8169016e373437f87150d1e3f2c9ac833d0d66014c12881351d7e029c3ed84c903214f9e88b92c727cb0f7c1de53e38c6e1ed49f0cd8310e54f7e14e93dd9c0a0ab2486c90d0f7d0f569ed810e866318dc1ea8330a1570cfc85590a0a7b7008400980f0a7a34f4415853d7841204f296dc11b25b6426a80dd01b26b14f464c680dd17bd25864b0899fa7a24f5c4cf53d99ffa1ad29ebc31712c503de2f980f6a7ab2f24259897ca7a70c1c9ac53d1861a0c1c4bb4c2f83164cfa171c5e305c5265e61784b50962265a9e7c3790e114f369a8897ca797331c4e08c7719514f2660d93511321401680287bea78f04dc39953c5826a4cfa157ceff055d0efe18687b0870f0e1c1df53c386ae1292067c0cf025d4f0620084d508a94efe18b8642a77b0c5c3be4b818bee17c45c049298bea10042638928a7772d2c691539981ca03b4012520b8962482a8ecc5fb23b14b9631292e4926b025c49a5171896a45c2959c4bd25654d2e2ea939883af08ec0eb41598516056298cc135263145f617493229cf312e48be4177809e39e2098c177026148360579150946f18a451b4c399cba30e28d9c5f523653fbe25a8fee812312d404840098be60022107c4bf041d08be2c6822e8d1716343454935864a24d204ac2fd0129433625d934a991712b49064c77896a43321aec35d06ce10f235ecc771916133c64143e38b0616241f186bca77307540ec81a520c12a6624d8a98a06b00e481a53b7808205c484f4e57806e0d7c1c24e4f82f2432a3d7c3450c711cce05187ae8cab177432a44d38e66134c1d483a71c9d1cce3998e4b0756395a9ccc5db0bc633ea9bbc27303f5345e2678d16a3871bdc15c5005a3862af2599c6011665202e802880aa6070bbc79352cf8516372c04a420583ce081284ec2ff21394af60c58854a503180c1ca9280a24317ec18690b7224240aa959c4730871496625e84731c4a4476066911d0871420625f82ff210201828b9c47522e54886257811b256547ee06a92ce8ab3147c2ac51f9860a3eea116c4bd045946ee2f691baa38f147c2ab41dba472076a8bdc4db2309207617e881c835306a42a4914e9fe303747f84e1f9c3e00fa20dc41b007d387e1b890270f26387c3c8513982d2059c3d842bf813a138c2d682bea267138c896506f80a641ba88fcf8108a143c69d39138a1c30a5c15742e385c20b8c13981aca05f40bc15c50c98bee42a2843c1c50a7d4216314829d0f0941ce39b93030f0913d635c84f509ee39da29fc78b0c621da4378853e9fdb16340e487650dd214fe9cb853e9fbf14742df8efd9dfa16127ebc7cd23013ef623891809cdb4dfc5104e6188ce202a72cc17f09dd373e18686429b97075486481d89b931cbc2c44d9382ca06422e8c51f0bfe17422b3c56704e916c630584df0b6219326b0c5f321111dbe2ff87410ede364a6afc5ff23f2156a1abc129025e05ec24f421d86ae297202fc05f043a162a6a5d1391fe53516139912686af0d5c52a48d1896a))) (q (q (ReplayFast.packedGroup 6 0x1f4443485ed097a3fd486f829d039235848338c86a1bf1674305852f287e3412833c40709b649e48578119060a1e32434d35f169e072486f845d0f991f462f684bd1fea2b5426d822c8ba3002490c917b18c601848b984bd0bda00247fa85d120ce0a74434811b226e10040e48d610fa21e3289bd423244215e2434c59d28462694a1c840110d2358428e91371359419e9af942312ca2d3414b81c9080248848338b548ba34d7ca11895515a62a6c200922115b6147c2e891a508ba4b828bdc0610bda002425e8ff518c62abc0e4917b176e136c47a88d5177a2c8414a8d60a2f701845da85ed001212f47fa8c63080245ea90cc3231f5545ee55781c9284616746a18b21052a21a46b0851d226e2ef282cc5ed20b145e6182834ea2e7083c03040098012319a70fd44318c51a3e27085148013002460445d18bea0a5c28f85d0801301846318e1f0012510c5d8868f22f12b0647a8ac127e11a3e3178c610316167434784b91ef23174262940c8d1f31840c5917318be3b9c08d868ea2f34e144d0409188ce0242004cc631c3e018423a90df176200240508c6480130a5c2f980091b3e0fe49a64e1f98c64dfc5224c7d8a3e17cc70f47d18fa231f28b9cc5f18c22ec490d8b48921324242445159a87a3f8289bcf650c1650fa80dc37101aa4a52642c06121be12f45dd8c7b16a6321428a8401060e12bc08d84c52035437e25e9424a1973b2409f8e76a17f25ec2598bb8a10326842598c60a0fb060494d832c81170c8c0458b50a06b1384328500d898210e421f8409070a00dc0b04fe5a1620e122e8c5d10ec61bc41b8940f213527d60e489f49f9b508c5aa85d11699352e25593708d1f0c143474aff95fe119c569478fa74e352a0adc17902b5083e260820f22e603ac23a94090a36145401b80d10f1d3eae37d85789da326bc23189a49ccb02b40384e4f9d2e500a455c8ab1f551b7e45586de881b22ac2064dc9915640d26b2c8ab273128164558a0487c722ac1f14c719156393a637c8ab210131664558dc88e5b22ac39648ff915623fa62bc8ab20f91f1645587c498ab22ac90c4501915614025a8c8ab16a12ebe4558c58963b22ac5d74ab991562ae257ec8ab22f12b664558c5495a322ac9764a4d9156432a523c8ab21bd202e45591588ecf22ac7f243919156403204ec8ab013900964558024857f22ac7e64091898e202a030cc5b226e018415f8091115618dc30291331cfe4584193900d05de0d4a030c2bf012201843028d431cca45849be944318ca31741fd94230722454c5a443919762508c10e942b1419018663d82bf00c22ec489b859d22f632341c892048123316c89b8bb1057e018463187670aea22ac25b8605226617a42ce8e7f22c24614272848d091e2934895936321be16ec1f38c5d181202444d0476798c62ec40309137057e511c7bc8575098a293462e942307f6117c60489a118ca2af428f85ff0eb60a5c3bd4061a26e0afc5d8806118de12ec8d58ad10aea291c6384061857e44dc25d91ab0c0a44cc3b382ef00c22b64191801a95b322ac17f82ef00c20c9c9764767a26e2ec415f944709762b6463084b12356508c2ba9443159e1e243b38c650cf208749164a4d98f20fec5264ad9982618142f4863922c20c041828a4f052e176456c47258e7a39c220bc26f22c10afe62d8c570e4a105c89b8e7f1a860afc58e88bf18c62bf4a2192b718cd2bf64558e7f0b3a0bf48b292b907ee02bc96c92ed012a42fc57e85791eca31b6297856f9fd215ba58ec8ab1cfe136c8578c6d1639315e89b8417051f22ac17f84bb0b3a39fc31c85d30baa44cc8b0864d0b062d4424d828f18ae4c4c9b48ed10b75105e20b8d6518ce318463b89a0857f22ac04d808901320afaa21c58d159d3de62ce90af0c9a17742ed860d0942474494b4d65a88e44da392c4b51341105e89b84bb07022ec4a238725117e11ec63194431aca18e41808acf0b1a508c3c492011ef21d9c0e48416a88722fc392942318e64b5c62e829728862022a23c59d09b650bc2bd90af0bba183494b91d124f14adea11935f22bd454e0e28d9d8a3e0a548d28d9c948f511c52350fd8a3e43f248ac51f053a18040f38915256e454aa25cc8f16aa486c4d650fd853a180487e93d2949b0a5ca118c8f149a31e4a24c8a70de21742a23c8a7288b3a5c33c52a388f2146a84ec323213948869519220a88714ec6e14ab58a5e2ad2a20c2090b0950fe7f48ab4801317cc14b90890a76002289bc3e518b6318c62f84ad07fa0284632851f0c0a16748c29161098a0c140508c651762317ca118c5d0bfe0a5c89b4dfb91562e748ac8dfaa87b09bc0d9912d26c550ae28f829d0c021d8a86dc2ed1fc53f86895942b252d0f962bc80a1915623d437d81810b46182c2978d05027a0f947f0912d077a432c6ea8ab503ea004c14680a10c6a436c2dd51378ef644dc38083b305ea0824895520f8a5e34141f28fe1077a008c907512d8bba054c16d912ca8770bf41a9530186fe3ad421e52f180e620fc9804c97831607143754c7398e64bc464b457b896e136c2f085db093e15eca175439839226aaa1bd02d157a50d618284c5215d50ce2949296a86312e423994248e5f22ac397542f89b6193215fc3b9057d50b654c8582a85714c499e52d991564b62a14cc5b284f03744d0542589b6) (ReplayFast.packedGroup 6 0x12bc53d52cf82aa4f1484d52cb88de4d4295bd2fd16b525be4b784af170534de30b87930f2a1d9469b52ab8c524322951c5cb0845499e06a9266a537079c88448eb8bd623aa461c8c3148e4e2404e49978c5e265a94ac46919394a2630988be9387270c4e4839513454a1625d9064861f10048d240f5861e03d415d5279860e4f4c09a8ce8a4cf0dc48cc499f933e179a931c7750ab5322e97c8c8a875b1e6c3ae87990e4e140c22483aca4ab003c0815221838a44fa90dd20d0b75225613381fb04ea225290ac4b31045480e14b8b22a017402c4b3407b872a01ea8d0d215136d0d9e1cf8367086d43be17e9312925317ec9e0407b88ce24a203cc5bd00f1000e03d800281fb0f7407e4d4b88ce352a4cfc5df133d3a0e0bc812c9cd712fc9514ce780a23a0a1e1c5fb07851b2e05f86ca8fdb339c2c247778c021dda1b5c625240503e605e80f880f318ac3f6405f84f2017a001c079000503f61b580fc8ac300642b048158c522052586ce6b15eb2c34a00847115e93bee9338cc0933f17944cf92789a73179c828842d1865322e77d8c2a968703ac2608b4298df34e48d090ef191504566378a548183045406080049f9b3f344dd49978842265c2578c9ea4333e2c4a05215895626e27c5c4af14b13a0674089bc932f18b44cb4e7181ba39c2734c5f50bee2dea060c1170182045263dce6918f500067c68f8b1f223c4c0008eaea39f17dc2f98b94991f426489f8b2c87830bf46478158858f0b1c1e0513789ca39e283ed21519453ece89b8ca29c2f3ecc70b4d038be641f2556caad0996340a8ded2e9198145ee614830717a145e65b084b116b545ce4b384b316c145664e084b51951453660d84b51321452652d84b3128144de25a89ba9ce70fec739513196b612d44b350fd94aa12d44a0507d8bea17dc5be5067991e091a81ac4b501ba3c0a63ccc792339403608d8d68933f136c4cf8650a01712bc5af4fcd895e32e27bdc1bf1df13cde37386f320053c8625b93c29de70cdc1a7472598d6037439286ee8ceb18643ce871526120f4472492fb02d219d2552c12515493ba604b929a8b4f038c30684bd190a11d43964329a58e445c2d683bc81ff00d49ab40e38652169c77340d381fe038c0694c0d897e402a4c9c99318190b5e16182d702253af625b8ebc9da30afc6b28c029d7b137428b4e6d895e32ea6a0c3f507e644c264bcebd1e4204dc79b48dba3fa236a61fc1f7187e21b264ac10105b9323e87a824a991b131c6964c87899e2af2642c60d065640d2092d1810f3a1c543c986ff061a3f5c09290b69907342469287ad19d931ee8f88d12836706cc2c34a69a71e29a263cc4070972030e9e180c3094931be2588a5a98d302149554c1985fa4b3a60ac5ed080e179a609c10f0592045a606ca6508ce29a25dec32901392eee4bd818b17712d66779843896a717c425584cb200d076e20381da969f060404e40918956024259ac4af25b52b5625b9424923f12d448f48cf854a233a26cd099239e42da093c4d90772127a069c12701a5076e2f681da855f0fec06e82af083d2946267940c949f0a549444a4b9462319a524cd830f51290e1e886dc946326ac5d88c6326a62912510c3bb0b0526b635e84cb09aa31e24d5c00918d12696265885492cb08247ef49559cde31bc8de47d1a8361ae22e8ced1134509a61348b3504d230645cf42699ef60c1c5218b5880c315bc8a4400980c20024827800900c20bcc2e88061001218144aa87d104d1255600485d112a909a66a0859d22c20cb4043826927f12556302859d22c241f48c2493f8b3a45648b045d180c212f42e885ed041e245618186388ba3018400482f30ba11f4627288c502f209522e8c061001217443e886050bda11dc74c919d216203b41c247d185e625549c285750fa224fc4d5829d122a303c6418a4b060e325a48ac11b134a24544b249ab941a2d3c5a68297114e10043788fcc8fa31f4459049a789d235024d2d44b1829245608d94231d9e24542008c0c92cb508c5188a0d1492294420090fc92ab12f4239943105e62552434c6050b3a45848c2818110d124fea11897b135a26944d3893f052e1004a2449558c0a1a3c6a088698b3a39fc8b08fe104de37ea3e8d423176a2edc5de8a210802454a2e8c061270a00246098bbb135615d464a85d1191a062c63d87d105e62d4a3e8c5ff052e0c1c81781e7149d174603093851356002423982f319090026633800900c2318c2e887d1288634d462f47d188fa0f922e8c00924321f442e88c6300120184434813312aa323c4b284b31cda2b54a11926295ab2b5425c8c869cdb508c5a78a9b080e12e49654965852e437c4b24c8fa8462edc59090bf080e12e4942495580c217b4a118d351fea2d3c25490c890d300243e885d118c60184a118869169241644aa908124c5321ea118ad5080e4a12434cd35270a269a3e8c7d1243200223e8c7d118c6508c4348c87023612bc64787a3211a4d6418286fb229a508c9318ada991f508c9ff8a9a990f21a42e88c6328462d246438955135212ac9314c878ba2321c2558c60990f018400482ff169217dca1180eb24aa40324b2cad71dd2323a434c0090fa201842f693851fea12a4434811b05160bf4a1187a3211a45e48484869a84643244b247d19cda318a2e8cc63001245ec2e8921900c2)) (q (ReplayFast.packedGroup 6 0x90422e831d233a35941099296848304ec29485eb0c26109c25c85df04820bc42b392970c7208d444445df9a8a51ca120c13b0a52109c12084b917d60df476085eb0c26340c1788e8f252e511c31c8f7927da4524749823d098a2a641f390071aca04e44a442418972101c2949137048212949d98c14884f04ec5f5831d86fa0ca410881b58b3a50fc8c6413b8ae22fac30983710bd604ec0da85df107e4a742138ff115ea0c740df8b0e884f43f430b87930dd21cdc21388df148a11bc538483fa88e22fa2efc1b517d63acc1e48529291a366c8f744278c5e2954237942710a506d60da84b90bd624520dacbeb0ace184c1788eb329224a7430b87930f3a1bfc38a888917d652442f58ec10a520df41bf85df107e0bc453184270ace14a40da832f141608248888f72a9231674a46459f860646ea09dc61305e204ec2cf8a3a9ecf18bc7b3459f8b3e17ac7f8c303282d3d9e52a8fff1fe22512759c5b72919167e294813b07922faca46859f1e464fe273cc47b022d04ee2d7813a9ac7184460a413b97d60df42948ec10bd604ec2efc5e50bbe3f3c1de809b011202649b3944a884f0afc7b3413b8c26358c94e86150f261bfc3748beb05e214a42f584270275358e5f5859d291a16be18193748b5b2fac29491d51ffa520c2d785ad042e4da2120ce79231904ee1978beb107e358c7aa8eb31f1e09044b0942f043e08a44118b6917a239ec09d82fa884f109c7b353ed8ace4fb2a47c6111b814cd699a92c6a91b4634a4485bb220a3c8aa45d1fd111152262da84eb231936b6097812d003e025c10b8daca90f11bc07d54858b1a2a72821c58d13ed3dce5058f732086287a863d325218d3dce5058f7313e1520e963918d042e026c7915481a81e11a4134547f8a2a05fc087547d84261fb27a2c5291e8951ee2da84d282bf17d40af4bbd86562ef2a3cd08f20c1514e0398071001e514aa21c59d288644aa298c5310b3a50fc8954e2387b63ce42c3485b83ce216a701ce0303fe388aa3bc59d0c1651d6297806080b7167402d54738a52182c2d48060a8e319243258dfaa8df12c457045b3864a16ca90ec5f7053a4872142c087050a09bc833546b8c1616a4a358f64a8db26fc2578cbca8d7510c7fa532f87fa4cba747c5e30bbe513c10892969a1b259c7478b2c973334345bf85ff1731343630086031a192b461a6832722662b42a34c58d195d519e1de918ca8cb07e40d581af252d264e4c98a8914f2117c53754638b3a44ac2c185db082d51862ce8529258e4634a3083b9010e0fdc3e05461a3ba0f2410b54558206043aa02c6270c522ada95ac5a9271623d495a821128a94d5e305852f11ea50147b24e27a6ae389a7a2cdc10a99105e20b944e84ef09dc5104c739e8a31ca6d6cdad27f1517e04c812ca89f1674a279160a8bb0dbc012545b8bc214c41c2843ca8b30ca41af91169cf3191c73c54579a4e146aa2ac4e1065905ee810905502f6194aa29c085025116b600980110b5e16b410b83bd0b1151462c285870a620ef2a27d1270c9951369b285829b8341446e0544b91fe16121b7c40d06dd51260bf914504a938ae1f68ccc944338ac3d984a080b74d7c02d872f14420092a21c48f0c9950fe99e83bd0ca602640f0543d8bea17cc6845409a45250226a2c5a90c1623d46a2864e9d1f2e148aa8b7a97fb008c69e493f8b3a24fc3264b2b853a0c1c747414997fa2cac0a452518b1a2b9a63cd25118f1348e31286271a4550e62c68ac2a8131cbc60a405780ae0272334c961164a503c3348236a7ff4564a04914c873b0f6c1ce858297170c1c5c551c387b64ffc01191c286630cc41d054319c7e50c47224e5f80fe0d5a2cbce5f0b2d50c61d38e40915f22bc28b542fa85e0c5c1888ba0a85f2c8c1868b36a5532584134940f1b720b1a628c0b301392ff65fe8c51060e2e4a8e1c53127f119062fe864123861eda5bbc62525512ab65568b76a8570ec43948614a763328c2c68ae0a74302642cb436f87760dba900d3a1048d3d16a15942f19dd2ce69008ce3095e272a592d3b116720c341888b2490673d14419542f86f2332aa15c379194d50962f08de5057d506e47f935ea81f32d45ae8311183950261889130a80312cc65b53ff87463ce41ed809b03654fe68f7858286c72ae48f78362a777008425c83bb278542ee313862917dd347685d8d1c9e430eec7904f319e621282556caad1a42131c6874b77955a34b25a5cb4b16ee4eec2638d10a7e30de457053c586f232829e0c54b0af14e66042833684031e648518c8104014e3e56d81e715354ca69948e3e990332045a4538987b63ce48c6480f901e3662809d013069d4df62608380956b166c55a53299c820e947214daf9fd247848c64dada6520ef22b3c1ab0ace4b1a0d0cdad034236ba9b8c4bd1fe9380670183a71c014da65f58ab9222d394e09e92c70af104ae729812b1cb54d7e2c2858700ba1cba7dfce091f7e37d2703c3250a01216e42d8e069903079c63249ada6be381a35ec9ad0d7a3204649535f9c020e947014d7f9af235fc1d28d7aa6af38841d28e22a6a338dc1d48e32a69b0f848f09184a40312d425689dca117026c845478b8f161da41bc853d0b96480297ecdb11bb94be6657846319454bb65e384af12f94ba660f84af13214b86306942ea5b712bc4dc52d99292) (q (ReplayFast.packedGroup 6 0x1a6a102cbeb0b5a184c00082050a5215aa2d6c00109761a5c1024567966e2c8c6ef8b688403184c00082010ace14a45f5856b8fda08445f5807b036a001a2b3c00104020ffe1809284840308041ff85f70c2e1e4c3ce86e90dfe1c5489f89f714463dc4519455d8c26001a216c0010c2623ac17f830117d6001ca23949087ff000430983ff0982001c9d2938505e22fac2b3943328c60dfca4894471ef22a6444491e70d0d0ffe0008613040a0c042b883c903f22fac294807b000e0bc4444928504d606d2102c3c90002184c102838f97d601ec0038229a8c25242102c0010c2623ac17f8beb0a524fe48638007288e366a100c0010c2601ee82c82ff17d617ac00388b50b3a52248b285ac800301ec1008b5b00f60804000929518b5000600082290ae201ec100905f0c2a1e443798a55194a079c1028cd6845301ec1008a551ef62b82100c22908c611bc1008b4c845301ec100913110c603744b342018ae201ec1e481f900020804114424185fa0a2c04a81590422454490680851d863bca114c5f70c2e1e4c37482951b3e03743098941250e255c14591a3085908062fb82010c2e1e4437987930e6e1ba414a8d9f01b2037406f862f00f60f242b880010bd62fac1b88241071e3ffc20e80fb04520ffc7b3913f052a17dc94381b90aba0bf4a0b89832426276a2aec9bd0f9e4a6a1c7c46f1341080614a857100f60f240fc80010c2608045f58371117e0e3c81a8940871f184c1c7828b085b11ec7df438f9ef617dc30a87930dd243b44ab420180f60f242b8800117d609041009159096a43f4740921312f90906a19856b05164c92100c57100f60f240fc80010402210411485f70c2a1e4c37490ed0bd625047bd895705fa0a2c7df807d1d8508a62fb86150f261ba487687910de625444f581e71ef6335c4af8205860a433a100c61308de17442fb8fd881af037496e90ec80f7035c00082fd085a0a2c03d834f060a3f1422e85f7052a185c3c886f3057603cc8fb810e80f7000406b815904020a2c69a857105fa10b41a7820516c22d245b28b5f00f62d72102c30503562b3430d87910de61e4c374857119ae079c6588cc3197626f48ad81351cf508062b8940b01ae000469a820114b208148b283e71a96295a102c6170f223f442c793730b3a298a100c42d14b5035e114820501ae09e42b8824108e2119c10081bf15a50806100902718c9090606b857104ce08a4102842d071e185c3c986e90a522fac1ce85b916c24a1c56b885b162108a62168205044f296c2388a44840b08a454e8229044e035c2b885f70c2a1e648518279040a2baa114c2271ef6186c3c986e91429089e4fb8a0f000210b406b8571281618543c982272292245433442278dd239ec06a913f1cca17ac114894117d6360421781f1a25e07c206bc42d0f8e15c406b8227142215742de85f30bee45cc120455d8c2e1e4c3749287252245cc2e490a8844f000406b82270c361e4c2ae895709663b3490a8ff90c4e4dd4572455d885a2b9a113c0d70f8e10b4113438f8be617dc5c742278c36411450640d78ae21f1c2168653044e2bfc22e8571085a11c44ac8aa310862c442948beb0bee0a54908902701aa036c06b8793233a1ba46cd913f0b0606e42c7838e844f06fc2ae84711902159c9788f3b044e3a522aecb6119861914943438f83ce1e4437987990eea1574940838f2211194e3e3861b0f261ba451d87910de618bc2b8842d15722b5c54d938f15b617dc66b8305155e484c56f8ec30b3a3d4c3294ab98f8e186c3c986e914761e443a087990eea15c42168aeb153a079c5719281072a163c6af85bb098a20fa51dd287142b4d3c5914a1195ce11c4a11908121922a6a506c1bf250e45cc8b349158c52288a3e3c42d0ae2502c5228a5b08e245243e383e7283e20fe95c852917d64ccca4485b507ee095496380870252007c10b47c7885a296c2dd858f1d86298c9458a271bd62842334c823219228542388a0c885b10b42dc92e2885b00043098ec117d60df41bf92e31da24d7421685710bd615ac2da92ff258d15ae29493331d8216747618edf29122d4426d90ae8ac7237c41184278c5228ba134c305222109068648b8f08e22d520f8c139228a0432067c9b7136a3f244dc40018c260bc4120800129020cbc71740018c2609045f5832f06e22e0400082f10c2a1e4c39b8e2f27fe2c947ff940e81973ff48ea8383081a3c82000c2410002184c5f5852905e215c41ce8611182a07c421980cf019604320f8c32f1f1e3e7409dd40f04d20e5416340cf9c7210cc08691450f8e0952000c24117d604ec309832f04320dc429485eb000247547fe82a7025e3d14a47856b0ac60bc48c6866906be13ac99e91a715723e447578f611f1a3c4c7c9802702de010c0f8400197d60df49f38beb06fa14a409d88f90c26090419782130002109c27382f11f1e3e8ca078149098e133c6248b8b17e900065f5837d0a5204ec47c8ec10426009405a82bf0482184c2f58433085e20fc2b8948905e20e7430885e7019e032c83284e7065e3b6c11e82351b364aa409c8000907f04ec1098beb06fa14a447c84279d823b4218ec637049d090621382410c2620fc18e45df84b21aea213c241063a184ca2382f114750c7609d8beb28b208440dac59d036a0d7c8c6424182762fac2948ec106fa) (ReplayFast.packedGroup 6 0x50cc2ce85830c9a448c16d869726cd03ee2ae807a817332c42338cc280f7000403d860d017217ac7608beb0a520dfc1be8ad90bce305415f9459042624fa05acd65233101ee925807b0c2602d4092816d0f2e185c3c987910f3a1ba437f8fd10e2a03ec233846917724b3c4d440fb81f64cfc967887309f6274207dcbe308e22ed205ac125000214a405c8ec117d60df41bf8ad9249618543c986ff0dd2044c10c839d0a6a03ec65a8bd10e2e426484d80d5005e05d4963842d240206d42db91510c6e101c60a8085013e3cc408c914502520d3417d9379021a02d40cd825b0d760b3c1068acd1c061b3484181670cb60e5c33d417595b2082410982fb057e009408c90e681f701ec5f58371017214a41bf8113024a492c30a87911fa21e4c37f86e904320e7407d8227258e10b490081b50b1e454431b84070d921e7c8ec8085013e05d426b8f31023245149bc822921320bec18c92c084532ee46b38bf8844f01ec05c8beb00023b041be837f15b2044c92586150f261bfc3cd875d024a0dc407d8209042647f415f80251aca439c08c82fb14462e841148227046a2b343ff83951312062c5fc42278c2a1e6c3ae8227099e2af44be422992f6321c5dc42278c2a1e443a08bf9072a24a49ba8bec81f72f1414b80fb1839049605c8113097a2fac1be837f1d823b4423a8213085a06d4a2b8844822702e4925807b0c26049418191bb02da1e5c30b87930f221e7437486ff1fa21c5411486170f3a1c543098797044e23240894229956221cc99f92cf09f62562092c0b917d601ec18191bb249618543c986e90b5e06d40928228836b14a40da4229841208a2092c12514c64d3c5e841258c2a1e4c3748113024a3caa089ca2312fa2f240898ba084532ac45778ddf158506d62c48ba9258d044e13e8d7c8173000405c807b0c2614a45f5860d0bd6038c2ce9161036a160c32693d9288e0b6c23d85e705aa0b0408940b981724a24925807b0172185c3cd875d04524f2464e8ca91942321c4d94229a49602e430b87910f261cdc85a822907f63ffc1b8854d0a3a3edc9e64229995a31dc4da40fba6760c34104933481970fec7db40b997d602e49ec8ffd000203ec22e82290c6e51fc06594890a35032e5f58ffd02523b0406584a3006e10b41089391013908a62f59417058903ee03d8beb01720dc41e4852911b636bc92586130c2a1e4c3c886ff0e6e1d04168863705c652244cb82290a2e4d942c48209046a03ec1c742e3a49618543c987370dfe2fac1b880b9079214a446d8daf1d8201ec0658037085a082411a838f05c645348ac84b51bbe25f21c7d24b0c2a1e6439387930dd20ee421785271bbe4d0c6798a71071e31d2293cddf19b910be5e98bb31e862f6a1dccc35185628d45d18c3118164c341c7c3951c050b8e20e8fff0b9e0b8c1dc838e885b4b1c2db82488773082499d8cb4871f430c4c042e3a1862652168d24b0c2a1e443a087930e6e1bfc03d8beb01724f647fe83710a5217ac30994170fda265c0978209045203ec1688bdf19ca38b44e642d1a49618543ce87150f223f445f5861305a2469c8c6858f0efe4cc461c42d1849e09e485b88b712fd03ee20e80fb1ffe173c997933b19fd0b162f58117021e0b141688f44845330a46458229185630b46189347181508a620f80dd132102e61718beb00f608a405c434585b6160a05cc2e30a52184c1e488db117e02e2194d12d0b050c7e04d905285c701ec5f591d5060614a42f590c727f2505c6cd42e19c0637ba16ec5e105c505b694c816d1925081617f907083e313040778160827310d408b40cf85d20d4203dc571000214a418f8beb06fa3b041bf8ad9040a01ec174845d0272033c1ce948909ce4d4435e8e3a82730ba445c813882db11a46834139880e305425c860d0ac23cc203dc57100f5033e191860d0d0a235419482e11fee05fc36f407b85ba0004294831f17d60dfc10285eb0c26350c03d924b027216dc9cf8583076618543c9874d02da10bc21981f1019d05b600082e91c7104e65f5831f00020b741bf837d0a523b042f5813928fa50eca128a05219d04e6000861317d60c7c6a1807b0a520df492582dd291216ec2c78d9b0b1247f40b68dad25e208241a883050efe18543c983450dfe10cc888813913190d163c986ff2222373451142dd97d60c7c1be8ec100020dfc56c84070a4e12e429485eb0c2601ec832838f068a44bc2db858300960ee416e944907210e3e294861317d60c7c1be8ec100020dfc56c8407266634d403d8c150c1a17bc25c820505d245f479884ef06a2046441f83050b76163c3bf8615069b1e4c37f909117a10c7e309807b17d64f64102816d0c2639e205cc47b0c260e3c5f58371218e3efc05c420597d6000410282e9063d0816000820505d20d3218fc4bd0a523b042169489063e16dca268516885b12f418f85b70b72145c2c18ebd07ba2eba18fd33326460d4418f809d07ea4b8a1a6c5eb181a4bc42948ec107924fe48638d6b06a20c7c8048321258e1a5404e42058a522fac2f58095006e3c9c86790d305820b2c828420186460d320b6c2e9000102e687e861b0ac61e4c39b8f66800310b41028beb0a52000410081330c2615c403d82e7000e0c04a4892970412340c7e286150f261bfc374847d08262c8c764909905f6444401780b902da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35406d85390a7606f48ce8fb708ba307460492e723b2133c20183ad0636503432d817c814718bc5d08bc9031629445e240178452005c05184bd024e4dfc4a081470c1a15ec0af86291f16061641185bf2036194a0afd2ed0f2e189c5e341478452005c17180a3824e006c2cf80a30c2e1e4c3c886e9028e1a545e841478832426a051c5f50d2a32d200bc01711be08a405190a10f3a1c543c986ff0dd2006c0a393a3259e288a0a3d2e90d8a2e82051c01b27061f1a00bc229082a1634317812721421e447e884bd0566006c000841b08ea4f845e2801708d22ec200bd0a10f261ba49ce84bd0f223f4423a93e110fa1d3400b8189030a145463c84c5178e1b243d892690802098c1e5865f02bd005e25e90a10f223f4423a93e10f261ba435285f12156383418982790b5203546c582b1028e072c05180168b5311d425e8845180610fc5e385e11b364a3c2c78582883742843c986e90f2217c45d08dd90833426406a85391f6e0fe460144158b1a006c3e34229845242d420c8415045242d4093801b08364f2c306859d0c9a13142d48c1b1942062ca068c9c8b5348ac86144218316504c8b0441b8b1a42d44c889b9138225f44d9846d0c1a0a5c2ce91610c36370c32683050f261e6c0e281bd098a0b9437f875d0a0643ec8884415845242d400d88df0b1a42843ce87150f261bfc37487c70fa24b3c5e18c77179108a6093801b0452453420a9159083612bc25a8c9f17864fbc56a830508ba432a20dc62f12fa26cc21092e115aa16a422e89bd08363b2220ad0a10f3a1c543c986ff0dd2105425a92cf1785105685087911fa217c4316897d13660a5c6ec877f082a1992114c12700021fb411484198b7e106432980dd178618a485485f5193910664be89b30c52194c20c88228453163435d87df04521a563068c850b3a39fc34a47df95624ec42178ae28d771f7c4e089570c1a321435d47ff81ba0ac429d88528fdb237c2c6801b0f8e006c3e890a10f3a1c543c986ff0dd24b3c5e1891f17891f4660d8df917411f1e850879d0e2a1e4c374899112fa42dc99f8ddf26a642640538c3c8af717b4203857b133d1e5e2f6865301aa16fc1b890a91046429c2fa845d087617949ab8be68eff377c18689648d77167434ac0e31bf61932162c5ed26ea24fa093c6950d760b14093472d8dd24882093c01b0c260bc40e2937f1ab6049c392ce8f16464d5c14b8d6116c91b2e2a785788d771a5435d82c516d11aee34a90a10f261ba4910869526a62c8a34dc13d035651da34bc20926751a5650785f7003628cc30b87930dfe25049089279144514c629892968d1f259c06e8b5a8b7f34dc2df85bd24491a1e5b48c2913822f442fb8295060e33a43d381351b3d19ee2f084a08cd3025c137944a80f70de403d4653926e16f42e48d9e8c8b0a5c15745d1880e4eea2d8c7791cbd16be25592da81fb178407e45ad8b36483a2b5c68f0e59158e02086ca8a4f12bc48444a38c5e35421e0c28b078110be25a8724855f12d4157442d88da3652191c5fb1a2d01869f8803e80370004030801b0c260a3e14783e4858b0714587401b8036018416282fb8646433a162c061003616743098001011605640d5809522ca02bc88382cf0a5e3752045c08b0b4615e2045ce8b0516459476f83f316a23eaa00dc0611a86006c045800105f6044c8a482c485f7049c9bf42c5a70627c495589ee84830a5414b8a0882eb437c2bc412782ea3814a42408b80c2350c000801b2482022c0898a2b2556285a045c0011cd200045e58617052e1e4c374929115d1006e0308d4300c2006c09385b10df6168c193808b07223b7a093c001059d018603082c505fa049c12082fb072e17b489e439794c6331c5e88ca9038a4c5a17dc24100c2049c162815904124f2c69a8a6313822f4465f81c5201909061628241260a175417e828b02b2433c1cb933304220c8446142e3a6fe298a120c061058a0ee4114d15913822f4465487251969049e030822880af39bc25f812700ad0186162815900c20b8c1458205219e0c1413783370f3e163c95c85ba80c3090416281590412018485087930dfe1ba417d8d35085a288c4a08e2d14b110b616293531e4e48841748b2285f742843c986e9085e0bec5118c6b12810bee9a981c517ae3fbc4be424180c242843c9874d0dfe0004162809502b208241088f2705d210b417d8241094646646868b6d1795128e17d84a318ee261c5b6896689472f645b68b6e80c30184162442f97864d4c52a4061812a3a2c0ac828b05fa00043099071219e06ac182826f0f3e163c2dd8d271a8215e4087852f0a2218e42e98060885b44949cc90ce877317b49b8439d810e4e641a74397a60a12fc17e941d00c6091c1379097066e45a49c9438fa6e6450c5a942e382b20a2c17e82e300c60c1413783210d72230c26283f311c50d36145820486330bf4145907085f72e345b68bf685c712fc17e8159219e3c9c182909722d21f42162c001058a0b8c715938326fe281a171c2c524f627dc93d935315610b1600082c519990b467f48ab4858b00041628ae8859f184c2bc42c58002297485087930dd24d3c5e5425b9d2e2272114c0011999089e9d191bc82eb4884a424125a78a3302089d04314b903ee9288cc080f711bc8c340018ae2000407d807b17d614a430685eb01c6) (ReplayFast.packedGroup 6 0x85c00f91d50206239c21988df11d6111c65948eb94a629e42328a8891cf23945488a53129e36e453c48e5916e25d44ae89d5135e27a40df839503ce3cfa46fcfbf14c1236691793af037e2b2246ad1eb15ed22e60e289f4835706ac9c288ad8c1e0b420d5c0eb00ae14d4682859b027a06ac45684c1087a395c30982f1105d22b62ee94748e4b1c94a4144819c6a38ec2408dbc913b347c5c481e715011f7e3ef8c7b1a15225e2cd85788d2f173434b8fde9117393c453478f8f1e3fca433c087010a0cb2114c7930f221d347e8822890b715948f047df98f63472223c7df10b607fc70184471b4d216e6f784471b491f7e3ef84471b5111062208eec90a7282c50e48418fbe0e9c710483f9d96505c1de48239fee3132404c1ab04ce09223f6c08722511f7e7018f4a8fa30f848f0864c8f8f0c1440e47978a52263a0bec4cb02f914b629681cf0a990afe25e84751da20afc1be84368f0712d473843638a520f24869854d00420d8a3bfc1bf055d1dae2f5860d0b3a4584a19864d231a0cac9b183dd092f125c274472fa3ba512a392c57d0afe222a362c1a311b51aee20384b90a5230542e8930115b11a9635281f68d1f1a3c4f346a5a55e06b2347c0dd19e11a1e8198544895712cc25581228ccb0374537465f95f603744ae44198b1a1062100c2fd0401167e26785fb23961ea2213c625084d03be1bc859e81cf466407780e70e5e5172329c58d0ca5097e312825e8b3f0e542ff8fff1d1a1cec26287750b3e19322bdc57b0a79194e0e48f288c5b0fec2ff87828baf11ac2fc8395099e3a322bdc5c70af61daa2dfd46f15cd16be306893e8b5732cc1ca8cce8833189420c45a9826a42f220cc1c9083116868d085af2801167e2c791c685a30b44682457b8e7a482a0f8c06903e1159e3398450844f089c08a4531a71616242d581528a030de460d44f587ea19a46a044cd8202043220dc32b19290c2e2ee85e1061510663c488ef1e51105e1e58dc8882b13f44ff43cb804635c2147d09b23f6424202bc08b0c2614d41478056864b0c9c1928b510a02176c9994057811614d402b801b063619cc1cbc28b1a6a018c8108b4280af14d404583ad0516006c031830500ae0f2c2c7879f072d0f2e33982ff051605c40ec80690072404a02bc67305fe003414584bf010603fc2eb85d522963064999802302e2084c03385a118b2015c1de43ad8a6a0c6a194d38315650c6e0ea801a8617105c94b430986e21502171c51f23490b160e4940484534dcc8bf8866830b25bc259818483af4b642599256830b12ac4b6408b8a6a022a0bec4cf139d051e1bc9486824f18943138a828117051c0458017036e2c3c00b81b727062d844b38b37153a31dc5ad85ed024e2d9409e82090e4a2c8c6ef8686828f051c0afc5f7149e005a0a3c08b002e2d844b38147027a34142cd81d503ae459463b8c1916b6004c91c8d3c828f06dc0938b648117022c00b81b7161e005c0db9277290a051c5b2813d256a08242b34147802e06dc093d2031ac1022e00b8613024e04f4682859b03aa075c17e828b011645941088c191dbe315c0098d3d219e12dca0b84dd212e43ca093c017036e49dc00b81b7161e005c0db8b65290a409c1dc87930d1e488a00bc01b0002005c61189bb024e33040c59241028e057c6668caf08ce503473b84c523f1051e00080170036308c4dd812719822d8c0a38ccd031649046578467281a50d4481414798ee328c0c58dbf257a392406a84cb08ba467465c4127802e00040be8fb31f9a049c0af814682fb049c000801702be33344dd88d90b4e328c97c90c2824f057c000801713762d8c6668caf123e328c9ee80d5180621142ce812682bf006c0008017184626ec85080911795051e666860d0af5049e2f0832881b7274c6e789868147119ca1b40918f261e7437486ff0e2a4b3a00bc01b002e08a404880a301b64dfc093862918fa45242df8823030a194c1b8845d0972035421d80b9225a3d92093d3d502be16fc933865281b72f44663923d0c52202465a40a3a142237c3c9879d247e4f5437486ff0e2a0c3496784f513710246051801b002e08a409380db02fa051c25c80910c1a0b14171860d01c602848b08531060a082488887010dfe1e543879027205a330a171cbc9014245845e68305124e409a162cba1183e02848b0811b184a0c148489017204d02466148cc7197e062c04841478c5e08a42f6812700360b1417181470c1a038c73f859d0c724584298864d065608d47fb8500828f049c306801b0452051c914860d0002038c2ce916122660c141958a47013a16ec057824918f2082422e8b14828f2f242ce91611ef20c14262814717890b8e00d81270c5e0b142c68cc703160b8c65f8091812232d2171cbd104524c440c5829711ce239430b8d9f1afa1e4c3cd879d01aa1ba43ae8715233a229c19f8cb508ba0c2c184940d0a12133445642c5984230a45d0860d052e16748b0864d060a131460e85f51cc250346cf8793026a45da0bec01b132226e44e0860d0b3a45843268305098a26d40a3c62f0bea119c333903f200d036e18183ed0c1a0b12051c58d002e08a400d87c721421e7438a87930e9a1bfc37480db01464b3c6108c1f22aa307206dd0a10f261ba49ce879d0e2a1e447e886ff0be218bc05192cf1bb2426438b88971842)) (q (ReplayFast.packedGroup 6 0x142c25b86370ae214a499983a10a96389c41b812b015605a40ca81b4847b042c6c241b5a0b6431432c4195809615c429493330742152c71386c5135a094c2798219036a0ce40ca41b58432012c2b8852926660e842a585770bd613cc6c2810b05e2042415981a1101e02dc33790951afe239411d82cb058220fc88b418382fe15dc02585710a524ccc1d085eb09e618e40c1850f0f823b0c003823d0a961b1471389ad106e02ac12981b504320bf445987b31b0a01fc08488e502d606560ca86e3050506d602585710a521b142bb8ec3000e16ec76092f101661d9c47f84dd036a48ca11ec23d02fe060c28792e30a5215342bb804b0a1e3b0c003933321a63ff49ec88af099a0d8479084f0847b14a42a680010aee012c0bf81830a1e3b0c00385eb0c724b8c08583c91ffa4da4135823d27e60afe2d888b684d705fc0c1850f25c60d8a0c1c1830b6a145a0c1c5eb0c72012c2949333258e46342dd81830bd618e4963826b04724312135c17f0a5248c423a90d2842b31c43d5854d1b360d7c12a838282ff012c0bf851b0b6a4b1c8c683f50a2a14a49998ec104d60eec26e809d10da085422d82bf0705116e29490c50a9909ae2da918d258e17ac31c8529030752241de854d04720db20bfc04b0ae214a499984bf096e12f40bf92c7231a16ec76f91fd26160ef4286802103063b0429484f50f2e043a0c1cd9b0a9a15dc2f5905b11be060c09b417f897a12dc25f804b0ae214a499983a10b3a16d428c84f102fe043c9ec93db28f6519a025c26b051616dc025932b258d012e90b828b06da14a476085eb0ae216e42db804b08b6434c25e87af0a2e06d41ee84dd072109ae90b852904d616e422d854d06be4b8c1c1445b8b6e4b1c47390c484d7004490b852904d617ac52185b7218e4b1c041823508b6505c4d48a40948714a42a688e7218d116e2bb800f0022485c13c85eb18aa1f1401d80010b6e431c9638235282e04bc45b916f08b5290629483bd1e460db4473854c9477003c0108f8121a528d6882933293df4db44f781c9142d21868f48a8f037e2c6a3a4c18f13fe062c46c43c58a5e510212fc5fb099e0fec22f862510c2508412f87a516ee1ea40b380a90e920f141318d7508ad08a61fe8228943b03744ef4a1b9f0a38f2508c4bf002d090612082ac8d1329840f38b6681c30384344931880ff126c03f8021267928361fb86af897a0e0231fc2951e6e39ea2dfc5770701105e90f841689b318148c291270c9d089e38788c883a7482433c4115837e2a5a064c0c90c7e074a064c227022a06fc11385bf1422045413e8a1b22f2182450684d90d5e458c0644a1b844e16fc508811504fa3b74506463f844e184c9c18a1b237a1e4c00086e9036e426450645bf8b7e089c85a84a90c7e4e0c8de46c78d8e19e22dfc4a9216a0bfc87f81d2844f28342df8a1b044e1e4a50dc1d32512186a113c6e903a642640db8001044d2856304932094234d546104a0d979212c45e145bf8b7e42d4504c4a92355281e230906893eb336c3848be88dbf293436f8ef493d312f49b749b58c5218c43838815036e3f74888827904123ea24d4c09909be3b624cfc73d2545265e2f58c0c932b189491b498d8a960e024bfc57718c525d64ba80dd16e5111e2238fbe88831104775497b94c206fc57643d787ae2d3a4b7c47d09cd259e9308a8d037e2c624b2c1b70001257e8b5917092b318c48f690a8926f37cc84d477d8bfa0ae4996877c9253079c943827d214924068da8dce8fff1cdc3748ec5096a1ffa11bc23710391ae618b8b3286931e4c0db83488ccf0c344808ebf1bbe4e0c3cf86b90cce029c0b4825d14850d3e86785b90b6a0d3c9638ffb034a025c3c08927825222da481c5771206247e0008c6692131c543788707259d240e5d881b7056a15dc2b890990de21e741488c6691df42645e04183830618e428b82390b6a394a0c1cd6b00ba4184108818301390a4630b90a1052123ae60b8c89193626bc5df811b11ad23969948e27067620da148c5f3193106d609b836d1a7a4cf41de81b507be022404d85bb05d20a420dac0890a52017404c944b01360ad42bb91dd042e00041e481b50e5f11d4a0841b5969638ea09bc05d036a152409b905b0e4b0ef404d808901321cba09bc577046e06d415a88e50aee001c40e872521ea38bc4b08d771ba204dc6de48e78b6e08cc96347258aee0ad42b885eb01120ef49d386111d9508de86782f0836b0ad42bb800700022fac791808922a206d404a82f1046e38ba0dacbeb056a15dc00381b50a52000447285710bd61c940d888e70c2234e2473cf23011245441ed88e691cb15dc00388df91be008409748dfa8be0ef2417c0b71b1d1d1e267912088b7262c4ea89ed22422672219ca41145a0c3454a42b5a8660ad40d2854b22c2181485783dd0c1a01742f591df1d8610cc178845b0fda433c8ee445b8a1a136c7fa905b267910ce76191610c0a18342ce90af0866143c2cb4433a57213a491880b525250ad629491610c0a50cc37d860d03fa42bc1ee83db00ba15340008f230936139426d82b5148e0e4413290c105e229842cb847b086620bc47242b586e2458430286fb0c1a07f485784c50bde3b0c1f387ed07ee02bc15a88df05e10ad64448a9114a6286c53c88eb072a3f0415a874708b5237e0fe8063219e) (ReplayFast.packedGroup 6 0x20fc91187b51c321bbc39e88df0f5a07742cb8f590c46190c8ec8305103a075457c88c300e9237e7ac8cb091b707742cb883f0c463d647f18d251a1234c426788db1f463f9c74c891b1905236e6848d2508ca318a461ce991fcd07762cb883f1eb240dc1b888c30aee237c0ea81dd162e2c0c56d8a03038a11947aa41dd8aee0dc441f8f59206e236c461857703aa40dc7ac883f0b2e0dc446f81bf03ba318c7aa84651a11236e50c88db1515237e5c78d251622236e14a81c91ec5230e2bb838105fa04e487f48af9a1e2e6c67989eb19320fec25a84612311165e81b85970a2a14642dc91fe90db27ac06e8cf286c30d844f0434b8b6e0d42133d37704ce0d2a434cf59206e079c6fe937704ce0d4241fc0d5022d20de06e8970902f342c5f2830d1875203e02581d4901706fc58047cd98c611c43e6480988d2342a3e6d24718c51ece84d8bc88f5707fc6f647a98c0a269a3cfd34d1b091e5e14a92c9062247040ff877c8ecf1884444473b8c62435437893968e5f42645e447279a42100468746538a3e194a2d4c5a9233d1c9628f9221038a3a72363c27d03821b1a0e9c1d319211c8e06e86c5838a0ac45a2899f0ddd195e7ee88150c6209e40db87071c9a091a2e8c765038a481a1d7d40f28623172077c5f50c2a1e6c3ae8c7f2516133c89c85930b22195c28140ed94aa182481d80ed150a11740648a4512720de42ba873b150e1c9c7a140ed8aee032422e8575148a03b42e880ef14e22a4c1fd920b06f20e541d740ef948a18240648a5501de297a2e8c577019203b452282ed0aea11745458a8f072a4d3479785d1098a13f48c285b51f3517465358a4515160e542ff821d1d1903b6522857501da29142ba8a5506f2175c52f40ed951629ac10e85d681cb03b407285d115b25022334c5f7254907c618081f085bb176c16e408d811a19a2358cde528951a6618093128d2f0a9c4344689895a44d2337c4ad102d19666818b988c231384a38436f80460dba2d8c52928b516ae17f901285bb175416e45518602230a06bc4b501ad03d630180f48a6f11e471285970a2914b6177847912a908962598223044a49b2295c5b51046193228bc5fb07f60c346e787a906d61ed429b8f6c870b48e41c24511861a1a5a285c28b2916056213ac4dd0aee15c417882750a5a07e46fe850b17d606dc5878b8f0be6185c3c986e9263a0aaa285d315172109d62b885770a9609d46fe850b00022e440f38cce8a170004544427583fa099c13a88091f52486a26ec4dd0aee331227ac54b22a2025226ec01b036e2c3c5b044db8f9a2f22266c67103fa0562100c2eb0401116e08d8bc8885f0cac52343d58a5248cc1b6872484d31674a19918d041209a415a43838cee43bc06a81190d190d8e74c927523310d8606e8ca086bf06dc00b434f8c423872018c2f3194100a601480311af10a9e25b82a68597346c0e28a80857f42c492642a789b6145426d88f508f20a0e0258578842b242431841b58aee001a0cad0991785060e06e8db282ff333c3448dfc82d71384071880a819f17e48c540b38a56153203acf831ead012e2948ec100964ccc0bf8195006a085403a87c11d7a314203ac5eb042a505c23e81b5009615c4059924b0a5205fc0ca8577000e00e401a81b70306003c00884f307ce16d4963918d0f56240c141845d057e042430a87930f321c9c1818339019e085c1a78611054e025c2f3904907f205ac165835f1b6e378403a86b10d324dac6e3435f876215441ca896b210a2602165c989261a27aa15fc35106050a0e25b8515021e045c26e810305d20c0a10ac52902fe0654009804b26660ef40c19232816714a40bf8195009600d40c1801326663b0410a85b5016623fc75e83bd246508560bf8577009614a40ca81b5000e00d40c18013001e4ccc2f592c7231a16ec1de94170f5626fc1a78302836b06540bf80130a52012c99985eb286616748c683bd056a1eaca0b4195809615c42949333074205fc2bb80010022236c53082e10b56319a0c1c183009605fc0e885290a9a00dc0008577049e4fcc31b83710bd6020c47c93fb0ae2333c0098c33002230fc0079333074206541f385b5231a145422e89f5116e4794481839505c21c8c537419582fe074402585290a9a00dc98d824e8307012c0bf81d10a52153401b80010aee093c9f98637002623e461985eb0106003c15f417f830605fc2bb8529032a240c2c490c5123d06560c1857700960654761800725e216ec0bf852926663b041418a3b131e0854059851711fe12dc0bc81b5000222dc4d742838aee012c761800725e216ec760872f042b02cc3b34195830605fc294804b26663b041fa85b5258e4634862890306da09bc1eb90d3042a46ea0c1c17f009614a49998ec10bd6020c0c183f50b6a4b1c8c6886d120613d41eb8215282e46ec03e83d50779060e2f58083009631742bb85bb1d86163c0c181b7032a0a0c8679371060a0a443cf89b1178210bc63a4291935e2efc9c08c88850706540c181b7009616ec2c78ec30bd6020c62e85770ae209ae47582910f261e443748fd111de4a3c607930f176d06560c181cf00963b0c29487c11d8217ac25b9417081a3fd44598a211205060e2bb891e82ff15dc0258183097a05fc2b885290792236c0009333074229842d582e082ff012c0bf81830a22))) (q (q (ReplayFast.packedGroup 6 0x102e2dd87c121810fa606881f107d10b7e0bb858103e2034416f83e98aee0fa216fc051009e13f42dd87c1218239d20bbc05100a63c3c0bb840b1e1a4b1c06881f105be0fa2205c3d328a2161425d867a85bf014402982de87d301440278053114624b45e488431242465c38186d70d1505de02880531e1e0f7c2c7817701a201440298ef1069613f47868383815e0fda1a5c05100a6228c4968bc910de17e4198c57511b90b7e27e8ef081a303442ce918481a31814068916082f30bb478240d185be07c406881790c96014c0288f110b0a0144029852f0a6623741ed8f090aaa21dc78041799f5a18142f4857f203a060424b936281a30b7c30281f10bd205e42bf9185203a03449b1417985be054454c88c519d605e4117832c85bf07c42f482df029e0c840f8805100aa014c785826f0b3a06ca190c60522c105462f4814f829e054431c42df8c0a17a402a804f00a63aa467382df118a4074068857d1f9d0b7e302804f00aa014c7548ce70bd24d8c137817901a216740f0422f809e014c1768ea283e307c49c288c1119a014402a91570ea61c1c0e0c71710f9031e8cb887c80e344340268479018e013c0298e25041e46fc26282df00e2220443c888308c207042b9888f06f208ba16fc05100aa014c4168835107220ac41487170c061c146088751109a455c153883c850f20a42fe8c1084b321d44278893255a200a0e0c8791106014402788dd06620e5475d814f1e3d01c602880531ad207240df804b103d0136038804d02b711e403a408d809623da026c04d109601c4027805311221c5c38186d70d160962039d1570e9645c2026c071077223ec02687050e2e2242026c04d0fea014402786ab22e101360e08071260a17540398305097e0bfc026828b26662244138838301aa02340ad809c84b3012c49941c1904a212c03889971266070402880531ad22242039c8910e2e1c0480790cf10964d3c412407180e201cc12c88e084e3464438b4259919a01d423b82130ea61c1c38b82130e9e1d1439c8881110621e41fe84c72416281c12c888e8427014402a91571f9223b2039c07100a20154495891300ea24142008477019212243a987070e2e2f22038c21311c24c0c2f480750c4218748728051009e01cc03882df04e239f42f09097093a0d2c2c14271a6ce0a1c3f6827085bf013c0298ea280e3399440e807080e74394028804f00a601cc75194531e0901ce872871f00e6025c1908bad26cd01ce38f8051009e01cc99382df175a04a49b38e7d09da1f02039c051009e4d8c804840f002204a40398e7c855b15dc44742598ae62372109c8d311c2096415683e909660fa43028051009e41341098717052e1c04382900f0d5645c4948880c842718148268051009e220406e9171203e084a1f4c7d70e2e0a5c380900f25221f2a156c5e921c9096630285e9009a439412c82ad0f9d096682784b300a2013c1f4814504b21a9a1f4c605009a037441a82ad85de0bf456842598e72403c03a845d1cf60ab42e7841f10ae080441a421390f222043e3888283e312ec8d5419d914222a415388a281f3163457540bd81164e0c02b813303e22b3c54e8ae70bee185c3c986ff0f221bcc23885f710622b0c5588e0f1efe4f4c72a8b2b033a368c12c8163031a02f4367906f20ea03e41f484ab200d07c604593850859009620584070812084c0f88024885b03242168ca118c201ec656442d8a6a28c43968379085a172c236861b0f261d942a081b711d61e7438a80c90dfe01ec045938315c60c045ae907b17891cb662d8b5b08e218643c98b5b0e5a2952475c0c900ae306c02b8c0900f63072473c3270516381a472c9bf184e062c66248df84260762461c31109f1084e0118533042616262c293e50b1121a6007801f21ad20fe7bb8f8906763cba138c2710b75202e0f38f6a8d03101c3404727837e07144ff9011240a2bda187c627061d096e12d91408b2f0de4391453da772093a20cc54b007a30640ea4267838a202a03ac2ef00e907960f290eb22c90306133910e80eb15dc0608f2714ba15dc0ea8075206e106443489ee883315dc060859700ea3d647f1903710d2318c5bd8b9711ca2e32060c6230bba03042cb87270aee01d441f8f591fc640dc79381d51186071446f853d083219e43b686f11c322da229ec1c51fc614f454d8aa1155623961ca84cf08ca3d741f08f5e91bf237c33c853d1545237e0e2876d0de238645b048db8b1a4722461ca6308323c9c4fb453d838a0a540f393a8818340dc2bb853d18c63d6482e80c126c200aa29ecf271eb2417481b853d00ea147c29a8371107e07544f785410eda1bc48708b21164e0e546f7453d852a01d428f8371107e0ab45a286ed0ed214f429a8f270225207683183508f8f118489d41dd9c02382203ac5770c4617742cb81dd0e4e20fc7ac8fe3206e01d410c81d50f8e2e6c6988861052a16346ae90248f8f10646644727895210dc06440759eb201d47938a0280eb165c41f8f591fc640dc03a8b7d17362e545c78aa7038a2cbc87086e71fa21f1c32140758b2e20fc31185ef0bb63d647f188db038a488c70c87b50dce423403a8d2d17920c5c88882091df901d646d81c5107e3864377873d03ba165c31185dd1eb23f8c46f87ad00ea33cc78b8e9913d62ab43938d21166a301203ac8db038a) (ReplayFast.packedGroup 6 0x23602a814b11c20144027808d22ba050c0a08819095e12d406a881323622032046c6a7201e0154039880111c245042bb881e80ab06fc13e80730296000c028804f00a608ac36a86d9201e1aac8ae917100aa0ac4432885701aa2114038407391c215dc03981c9037e207a039c03100e6075447082ed1bd101ce2bb88e080ab0a54027805304fa06fc350404d898e3f2420085ff072a119493e403180061f740468031009a015448988a122ba1a8c846871711090156026808d11c201cc02a80c71146227c7e4874f201e0bcc4288805244215dc45240c7818e12bc04688e100e6014402a8111120a1004244874f201e0bcc4328819244215dc4904111895e014402a915d03161a8c35590190e2645b4243407382220234018804d028a03740398271110905164788ca11136084c3a5915c80e7014402a804f00e50446018800300a201543f587e322ae1d4c38387170fad02360188003011a04440a287eb095a1f8a0a2c4af096a23c2088c8e1011a12a42398515098a00c400181110fae12bc442411191c2000c026805100aa1c5c138870501aa1d4495983f909161fac450813f0dfa0542046c8e10062000c0288055011a12f42398515098a05143a98487110a04441384145811a00c400186ad0e0e1c5c028804f028a1f5a046c05100aa023435386a3201e40640a788e10062000c3f588f101ba39ec0a8ce2510bd0236018800300a2013c04687eb22e223c2046c8e10006014402a8e25011a1f8c3e987cb22ae1d3c807922102a102360288055011a053e8ab8489080223b2046c8e11c4a1d3c807814f101a215c910808c829f01440279170818f00c4001805100aa013c06389190fee053c03988fc829f053c063892d00061fdc0188919095e014402a804f1222100424487530d5a05160a2811181aa01c2063c14f11a6031c088804d113212bc470804d00a2014c0bb87530ea21c1c3dc9197110613548188e250f7e0b7a0bbc05100aa1f0c463415180961fca088c1510ea204420a8c031000605443f541118e0a04420a8c05100aa1f0c3f3414f82960134018805100aa013c0a789191152062c29384011221053e028805501a2457435190190f42031e4668031818e013443a814b029e23840a88031018e45740c586a70d5a1aac80787610e2639ec876833f01aa0c1446284c5157a11748ce8880829f054415388d2806300c40a780c71125054606380311125053e06382a717922384063814f05e6213a0a7c14b018e013443a888122ba037435387390f5a220a063c031000618a406387f7054e1fbc38b8707029e1f8c06486310e2e1c0439c88e1000601440298d690fce117c7ff853b0aee1fca0a7c27101aa49bc47040c791c2031c9388270818f053c028804f02a20a9c0638ca082a300c4028804f018e23f20a7c031029e4574351908d0e2d053e23e88e100060134028804f033a1f6425987170e0a1aac8b8814524e2226a063c95f0e2d00c6068803100a2014c0a5915d0d464234063414b80061f72018c04d113221f40288053232e1c143558701201e000c3ee88e100a2013c8b8814b009600c413a414b91c2000c0a5892111ee11e463c414b914e2064470800308f231e440641118006013402880530fae465c3ec40d1809a2262038c4bd25c611d44f48c03241a13ac28a877919cd000e470804d00e2034400182ed00a201540278eb102a23c52068c87d01a2000c088832f0bd2014402a804f029621c41838f19029e3ae20a5c0d100060444197805100aa013c1868f1902a23ae2088c05110ea22a445188510f0e1c1c3dd93bf113d000e0288111098a052c001817710ea21443c390b3277905de0f88111098a052c001817701a209640288053182235a42fc85fd039223742b9886a82ef014402982871055000e0688111098a07c40bb8003066105de0f8882d10ea0144029834a8007052c028805300062f248cb86ff044e2062001c14b03e2000c38f80d102220f740bb870f0f6a05e44648dcf102105e64018179192105de028804f00a61b4c37f919710062174156414b83e2000c38f80d102220f74454884d112605dc0a58179860a39649d5414b80a2014c0a582f882ef224c42688a900a221c4183935902971bfc3878c91104d000e06881f1045e07c40288053000620b41a5887480070344088819f00a2014c001814b065e213c1888f0682970144029817880071314028805318220c342fc85fd0bf63c1c1978181066609cc7828f010592000c76b411180a604440a58177009e0544755434b9ad206fc402433180a2014c416882b109a30442fd88388297052c19842df90a20c34427422f909a224c02880531882209a0a5c54f022205dc06883db02960d2c117891102a23a9c1ca88bc845f014402984cf0bf2220c437889e829704440bb80d10a9e0f6c0a8804f00a63a9c2aa8e9f029642b4752414b845e052a0f1cea10aaa3ada0a5c63d1152224c1838870822305dc08881f10bd24ae40f187ed042e0e4c9b3801f24d6182430e814b28a904462c0817703e215fc2f487c10b76085c00f8023146a41ac7d081e3029647d4304861d0c3e040c088417782ee15fc0bb81f100a2013c2c082df1d120e0c20542df85be014402783831cea125c74384fb07d1125e028804f0c4239f21c1c3d307050b7e0bb858103e2014402782df1d0a)) (q (ReplayFast.packedGroup 6 0x4669804b0aee00046628577000200a402588e5184e32cc4808bce812b012c01485770002309c472804b0aee00041828095067e3314659870d1fa2190c6694095812a01bc5f5860d1d823dbc2ce86bb26ca193204ac04b0aee11ec0378beb27b2304a037c57700520bc40258571112a00042bb857102fd013e05c87930dd2013684c93d0805b09ac62e4029851600a417e85eb0c720ba48ff4029a19e00b48b28029009646348318720805b00b401481b50aee13d48318236805b3c9c0268029005a15c42bf85b523fa06d4025800523c20a2c19c8219135a51ec7138043021202ac12990cf03423a0c24c8ee1025601bc101404da19e0c140148b490aee06d4002852920c613d42a681b7161e0a42016c02905160bf40ac824b036a43d483190ce800b0ffc2f582fd219e0a140148e8b000a056479383c103a2073c2a48085081a445c19b83bb1409001600285eb05fa18e414591fe800b0ba4867802d07fe34d40258577009e01342f0840f0a9a00141f4404f805a3a2c0e881cf081a013601490cf212e0ffc17e8285009a15fc253404d83020cda016c04b22ca4ae4793916507fe17ac17e8639219e0a140148e8b0a5248c48c68337009e124c0e88a048053122c0148577046d00a601484ab05163b0c2b8802d009617ac7fa90590aee333c8678327025a0c1424584cd09ba3b1c02781b7211e3dbca4483b30522025445b8cb30862013444e81dc812b277402689d4809f02549068bea805b013c1458ec30516018c745804b064e04cc245828b067208647b7859d064a121ca448577258a02bc45f802102f6040c7288d811b4200b46ee404f8bd6013c7fa40299d1615c4245804b09ba17ac7fa84a905160ce410c8d3507fe50641f38f6f064a121c2bb8495015e196445f8095083212bc01483eb137e185c803879b0eba14240b485991b0112be2f594191fea34d41ff84af0aee082424583050096137426c893716622fa48cd8bdc89b35064745828b1a6a0c940578095036e012c2bb88bf0ae2122c32c8e90895f0a2ca3c81588957433c18280010ae2012c24584dd036e0a2c76183e70c26196430b87910de61e4c37490990956352c6588a2720462c9a255cb291452408c5f844218c1a108224ed3850349019670587bf07a20c4414a87150de219ac19e833f227e400c053816900c9125e0e482ed05e63574064817889170bec0d2437d90da22ba1b6c2ed119d05e60e48178868f259484c40f7872a03da0d8d0250b9e460a059c37d016502d691480b4834b012c2949433034a0db40d8854d218a477491c893483630db46a181a520b23dbca1985eb06fe0ad4804801f036200148f283471b3609543249408868f0d1c3d7843502190db60d2804b06da1daca4894331ede0ad48e8826f224e09521b6c1a51ede0db4a1985290a9a28d48629239077906967b794330a52122c2a681a520120ad2245c04b0aee50cc2b893c109163b0c1e490c689171fb48ea8216890f15dc025847a88a34f345e1416d88e2328205cc0b90c2e17d48508cb48173114430d8613117e186c0b68e7f08ba185c2f985ef01720b44560938501ca46720b6c61b214205b2194c32917b1114602586130d2a05d21f7c1d5002d050623581410f1508c65168a2b270627c20b3c62f06820cf4118816707dd102e4ac85bd0b9242221f4c6b5260d03be3cb8fd50896454a001c00301dd0e4e001910a84bf000c12f43918006199a1a7c0030ce90d2e001906c8663000c9db40a58006029216fc0030ac5019600180648593000c3ed42ad80063b92143c00320f109d6001865c84e3000c34140818006020212cc0030cf908be001909e8457000c33042278006196a10fc0030d7d084e00186dc8407000c37241f191de4c345574093812607da0e0c301097622d46b685d5285a19320cfc4df0dbd067623b807482f3163429f41778b1a4aea0a2c605028a17a449f414b8c4236120a2c69726060514302814a828b051473f8176828b0bb40a24177a57e18140bb809b0112169447384d882ef05dc310814482ef01d43d4406d80da4ae4270815080db01b441181518b6a4612036c6050bd22e7423c88592096020c1fa8e250b7216d480e9185149a14340a8824928ae01b492a87bc82a319cc2288005021d053e1fb8c4d1b11052e04b91610656513a0a2d28318be14d41c08575269a32ac64f8f951975050e87680dd1b8905061bc85c50c5615ea088c01b05f60752068c6170f261ba484c8bc6818f037463b82b10b8641fa046c34f1c51017e2c5805f043e3d1a039d18d091e18e2038c4e309ca0e4202acd25150a079c5c640538c1a2d9a028cb7f221e29e2018c4d10b221b22001c031000601543c986170bea01440298883102201cc4834031806201c40014073838a35a2038c571204e237202ac6ff0381013e02584c2806321f43c986ff0e2d000e068803100061fec0a580310006013c421915d0d4e1ce4470805510520bcc41a895b1071015601880030296013c421915d0d4e403c47092210aee2122027c0030062238402588491c4a20a42ba87fb11ba48840e281e70405000e0a5804f00a601cc02a808d0316206400186a90dae012c345881e800720040a58051009e000c8b8880c8007238423c814b0006014402784bd0a2a1314063881300e212bc92940c7a3620a9c06a890d104d) (q (ReplayFast.packedGroup 6 0x1d7407c8047000a328460d9437136505ae2e5835f0a8103ee02980b90f3a1c543cd875d001203ec002800d01f2011c6508c1b286e271a07dc00d001203e4064886301ba03ea097c987025b0d7c84c40fb808e26ea029c047001a022c0298b6f171a20dc4744053808e003400480f906be3be2023c047000a014c2ce91610c9a513c1378fe1000a0034023842d02ba014c2ce9161289e09bc09e91cf0c2e1e6c3ae87930dd219340c091db1d860f9c49284c5019212ec70b838b0a0601c2023c053001a011c07d9161065639fc2ce80e3097644cc0e08699013903ee05080ad82ba0b3a023c0530b3a1934262815d22c20cac73f80e301721e6c3ae87930e6e003406481b307ba027407d80470ebe126c31485c717920ca45eb841f0a0603541f38157015a3b0a07dc00d02ba014c8b0832b060a167432680e301721e6c3ae80c9276216740d983dd000a057426284e9093603ec236850307ce3b0c13c90c105ca055ca1c80d51756481461d40f988de05b2023c0b9025e1e4a006c0f900a605ac05c8793025a038c6428053173a012c25f83010aa2020c0068047013a03fc0338dca82d72e7415380050b3a4584326945109c2219c36f412d854e04b445d888710661d7a096c0e3190a014c5ce80f9097e0a9c57e809d02d63b0c2d780ad0c6a04b20becfed15c104be3af840b058a42ea090c5250a46073411540f9802e03e4407404f81721e4c374804e81f30a9c0299161173a39fc2ce864d09c218447f08087149901867bf8f710bbe383a029c05300c20484153860d025e03e4237846318be189c256817d02fe4e0c571417f88c62c045bd9469219105f6029806101f2118c09781210c1a174c041808b13a62dec5f280dd27bd03e60978053024218342f785d301f2020c0458017036e3b8c64740f9825e014c30680f902fa3be45b1417d8c1a0484153805301f23be4a42817c81f3176c2ce8583252e04bc029806102420a9c306860b0bde174c0db8a110c7205fc0db801707660a9c30a87930e9a03e465c8689098a42bc4718bfd0cfd03e630a8791039250148af94850a7203e4571830f15c905fe83e84ad24b505f68b38ef9256d04be025812080c304840258121054e1814306860b00c2333c8688b7319de04dc5374061994618342f7812f0c2a1e4c090860b0ba6022c25f838b00124ec47f6806115f104be30681210ba604bc04584bf07164e0c578412f8c1a048415385d320fa2dbc66f8627161e43240db93b114220e2c00b4121825e014c00281210c1a306c216815d16de176c94b82091c1e2f62090c60d00a610b4097812102ba00141fd860d1ed22dec61d817f1df10486064812f00a6183421681210bde05f430a87930dd2057465c8c8f02ff06dc00b860d0bb64a5c10486050ba622d4180817f157606fc118417f9c1e2d8a0bec60d000a2cec30680050ba61ba439b841f01ba0574621899909760e2c46c8c8e824305741fe80050bde18543c987370e9a107c6608c2307fa037430685db0b3a160c1d9848909063f242628b7b09920484857829525d5014e029815d80560692029c0530c0a332a029c0530c0a2984302860b199e04dc0ae83fb194d05763028cb2826f454c315872480a71814029412f8c0a22fa02fc58b00be3a6c7564005800a00a40d28004825b05744918160822319cc00d407193fe1cba002c2cf022223d42d9860b0b5a0014096812f026e34d4038864703b6005a038c005054e1a1402b87cd026e001434280571cd234d4153807113fe136a038c0050d0a015c09782a7248204b4002868500ae39a430a879b0eba04dc9148071098a140c1f38ec2826f04bc09684c5000a0a9c0648017036e04dc17d80571cd2385c26d86150f36433c3ae864b22e905ee84c8ef91659054e1c29198825f12ec17f812d09ca138c0978137244e35b458e8b510c9d04de002831a825f04b4002812f00c6192c25d82a721ca17542c18a9921de0c6a097c289063504b60028613019723d42bc4005800a0692055c5ff019501de0b9828680e7216c2dd402d937205f44e0402b805a00ac014804b0bd601dca198f6f0b3a0ad411982111ad63b0c95c83f703c201cc7fb40778aee00a401581b70ae201dc66780ab179d02d623290408157309c66985f901d24c7c2c782091ca501de0258029036a01dc2b8802b036e49243cd875d0f261ba484c8ba127aa02ac62e8bc117764652055c47112fa2f146438bd080ef15dc014802b0a9206dc2b8804b17921cbc37386f1211a1e741349249052e333c6278d2f267617e4074820924fd00b62b8802b039e3b042bb80290a9615240e8804b0c6e22cc11c8daf286616142da802d06de02d4206827708f6134c481404fa1321142016c02b0a9208e42c285b50b1e50cc2b88daf047e4ccc45983010c6e073c61f8ec10aee00a42a581d1036e012c1de8153005a01dc027832f026d01de455823d086d013e1808021025e09140db847b117e4f6c6f393f3009e01dc0be89e4812b13947dd406f9dce10bc2dd402b8aee15c4025800100de025418082e7000e0ffc1e48a61117e11ec30680e30fa214ac0fb8fbf0b6e3b9c63385eb09a600ac2a38ffd0582370204ac5770002012c66285770002319c2bb800100de02540558cb31f761314773858f0096490c2b88ccf00520e54232876f0eae239428240ab8aee) (ReplayFast.packedGroup 6 0x65a076c577188500b60e9802d0aee32e2016c1f103a6051465f802d05e615d4064800901da06040c289c51942062c4808bd4830b074c0a28cbf06f21c8c4eb85d713b5060666a8597139d03b62bb80ed14e500b60e98145197e18940f882310dda1b9c37886e90ed23f44379870f030218c40c281d7052a1efc801802d03ce080c2ba8d14830308c4374870f0dce1bcc7e881d3028a32fc31281f10b1a2d7c14a83110bfa1efc705919320060cfc19e82bd07a205cc13080a70302084c05f859484632d7c0e98145197e07c4910894714f64ce495e4211802a03ba101c145197e48ec50985751fb62e1a0e9c1d303e3030460f41d3996e32f40e981f103be02e43ce87150f361d744c1898503162f8423380a318fe32fa0f8c15d197e00247de879b0eba11c42d089b7031631fc65541d383a606dc65e90990dd21c3c378879d0dce3f4405c81df02ba32fc7eb933f09f621ca0e9c01703e24264374870f052e27740c58c2f0dd632fc182830703a645820f8c017059627740f8815d197d07c60c5890119f9077e0af808b1709074e3068b88832f012c5f740d1a6a627f2060c0c1197a001465f85f106be0342060c197033a032400480c100ea1174175821103a614d40a28cbf1a56139c2ba817903be33546cb8a6719c22bcc0e283951eae3e7c1e581e483bf01d422e819d0012074c0a28cbf032e0844064837903e21c243918a2883a701d422e8197033a0024108820303a608c490280dd03bd08c62bb8bee8423275c6508bc90aee4f3c68941979c4a03020a1c58f078903060a180c11979050e00b81b7161e2d7a060c07508f215dc0a180c1040633e45c2819713b1080e0ce857719bd03060ce80c905de080c5b58145197e18942ba8ce10ca62bcc17e80c114cd080e0a18145197e0674064800900ea11741bc81f111a240d40e28295142507c64e785d70aea276a0a1c19d019200244eb8b831942050c67b41e18aee2e120efc57713b1074e2bb8cf883a30c5c14e87010e0e1e5437b87bb23020f0c67c41cd814e16540c0c70b0eaa09c41568043056d0566053810982d2084a052c3ab001101ce0848073001202942e993b51a9a0e9c6a785b507c24364a3a410980e600240ac85bb1aa60ea41d58d4f0e623532039cd55014a17b42f480731a9e00249da8d4d074a04246a94073814a0564331850f00e50426287847a814b18cc2f485ed039a355c08481811a7607446a7844f014907462f685e90bd60e046a68c73001a002422e83e7071a07445c0942a83a302e439483b0814b353c1e6804502b2351c2f585e90bda0e0469f8d4d02d20d542da8d59014a1c6c36583988213352431985e90bda04240e6cd550a2a22fa0c0c1810c6617a42f683f11aa906862b28578830318cc22e8513272905ae41b8b6e82b316dc2f585e90af2174ca3a85b90ada17ac00485ed1aa6353c1d2938c81eb0c4437a870f0f6a400c07a833d0f7e382c13080a709ae0d2a004c0090aea05aa077c75f0c621ed4032400980123192060c54f018100260d089ab02d60604981800903a23022004ca45001206042a78c0902d601d4145815923fa1d9a004ca45001231740b5857718c6508c0e280ef02d640f45a4400998ba05ac2bb8c63030200242f49423038a03bc0e98301116a07345a441d383a6077c0b5862106723d5c81c8f4d1e4a0c345dd41df98ba133c63041d388f205aa0e8ca4502d615dc6319423036e19cc1e581d303a2076e0f39235205204dc3cb8fd501de18fc13d827f0b2202ec03b41d382d615dc63181810a9e18dc1808245047231741cf8bb1061a06dc28f85f90f1a229c44580e902321b9c1b8858f1fa23edc055935f20560fe401c8449087a35cc4d141d1969205ac2bb8c630a3e17e40c081d1270a44349358c5b18c2317c1fe84cb17620c3414b836a83a326840b581b721fe074c0e882f318b5074662f816b1c4a07420e9c4b709723184a14818b15ba2ec20e8c3fd03a2037415886e71f6e2f220e8c18b18ba073e06e8fa4830305ac2bb818118c6508c5228e1f210d07360b5860905da216427386bd1ead02fe0e285f9026e079c14a8311039a3f5491a80ef205e164c2c880bf0591073618882950bf2147c8f190290f6a1edc3dd81cb037a1ba43c286f70ee61c542ab8e7b0176464c19f8359089a05941c940158c621bc43af87b50dea17e428f80151c1639ec18891930f7e415c4ca80bb0b2616440e0c44b059106862bb816a801305ac2bb80088307147c18b829d0bf2079c35c877d0dea1be484287750892156a0c0c62f02d606042bb8c630e4a29120c0c18102d6060c0d08b210382389485f41c1941205aa0d0c16b0aee318c14b8a450c5e3f6c0e28eee830705ac2bb8c630c5e2abc14b8a4511723bbc7ed4181830205ac2bb8c63148a19e43b686f104324d3c0ea8b210c12060c5cf904b092d060e33c876d0de24a44149816b03a61b1c18281df14290606522816b12fe18bc392417f9fd20f8c297934a8007119c001416b82d6292a0b6c30d051d05ae633816b01721e4c374816d148a4d3c5d8416d82ba319c0b580b90f261ba40158001036e07c20b5cc67169200040db8b0e81f712d40c14053838a4a7c843400d8c2605742bc8571001a002407c80470192014c05c87930eca1cdc07d816d06f205ac20e416d801a02e43ce87150f36))))) (q (q (q (ReplayFast.packedGroup 6 0x11c3098065034a15c4294800120b605bc75a8781218a069c6b1858882df152c760919907a901de2da8d3d23190196015804780ee011c004806100ca04fe039813e80cb01940b7846f032e36ea0b7c00d16ea49ec54f406582de17dc30b879d0f223f443c9800d02fa0de401f8fed00ca2bba0b7c5f70c2e1e443798fd10f3a00341f693b108de05ba0cbcfed153904fe09f808a818342dc10d933a808f018405e808b032e070c023407b83d208aa023c00900c2011c60d837908de02f40cb82a7038e18543c98b3718521d9460e807b0c5e48b461280c11741071e2f885f7168d065e0048061008e005403b800d183611bc0a3873d0f36460430c8b46827f020c05e407780c202f4107808a80c3011c6118b63032e17dc023815f00c201dc07587cd0c2a1e4c37f94630616497472b8bcb060e4a849ac4061801204fc5b181c7163620242fb81431df2243c3c987910f3a00bc0df86ff0de61c540308c00838f2d8c0e387cd02861e443ce8fd10de605ba0e3cb63032f057c1078076827f00240cb815f12e22e5c5968091027e46020cbd38500ef011c004807702be25c49658b6e80ef01dc611416f921e3be401782950bee0af438a86251c924c2418887b117f6019497d900307a2095c0b4855303d6029c12c82df08a501de039816f0266003403b845d08de03e45b78cf115ee2f6425f819727c618e20cbc4bf0dd21bfc6478fcb04364d1428a4077801a0e1c0a187930f221e7437486ff0de61c546478ef7005e0aa403b8b97154a2cb203bc33f067a029c00685f70cd2335c15e816504a607fc0308bd9180201dc98487b103070f441a5416f801a0864180838702de050c3c987910f3a1ba437f8fd10de61c54647833d036e09e4123820922222cb44468c010bee019466b87b1204607b41a7416f80e6020c07c4145814e084a0a1d181041504fe2348b7a824711d4a3f40d182361a3202bc5a908b5011e18d8057001203440238017036e048c2388135961e2e32091c017036e001402b81231df22e5a091c017036e015c8c087930dd2323a023c057024600240688111072e03e406891810f223f4402b804719810346039930501a1048e0028ccc81a3015c00b81b7161e2d8a040cb0f16dd011e03982ff05160e3c45a8015802a020460f4015808e005429680d081df361400440d181a203240238009196e327c2bb8cb9028a0de465f8cab0bae065a068c047259a0052040c081008e051465f80d101de189446580bf14b103be0cb804681c3189410840d180e6011c0408145197e189400a8b5f1c4a0bcc064817901a22c249bd838a81a302040238145197e2d7c71282f3019200242ba8c9f19564bbc2eb8cba818f0a5418886ea810332e42bb804780e6005465e8081197e011c24e9385018e03442d78b8481a3020465e8015197e011c9c2938315c9031e00a8081197e32f402382b3018e083c05e40c7802a020465f8cbd008e03bc2fb9385082612740998c4316162fbc14b8b0f060e48746cf81c70f4e2fcc05b80e0810332f400a863b0102031c0038b8517de034468c921314f9034665e80c701de020400a863b000e2e145f7829d18860c4409e820903a20bd203bc29506224b9c27f846d10c62fec72493090f6203640c683d100ed031e0398cbd0102005405e8083018e034455b40c7a70632f2040c0c7010203bc65e812324f62b12091ccbd018e02042f8812310760e4455b4123997a4e0c063c63b018e020465e80b90f261ba40778b0b18862fbc9a79099052e0122040cbc7197a02e43ce87150f223f443cc87750f261bfc37482b30be2005409981231d7e42dc9878873014e05a413c825707a202041048fa9036e4262091c0ef183d0206186933b05f21734150829f02461a7c83a8755043e02042ca80450ab5049e850879d0e2a1e447e887930dfe05546ef8ebf10e642dc987816f04ba029c1e8906e81df049c65e80ef00ae0d3400a4127997a0eb4077ccbd000a32e4063c0070029030685087930dfe37ac0a18b6c805b1b9c7e88d830f7d0056016804b03e2031c00a8d1b14fa38940f085751a32030465f89290d2e2c2a060c02d0096031c00a8d1b1c4a078423c85751a32180453e81e7052a27640f880c1026a0c4431f84bd205e04fc5244015805a07c406080c701de2a047128145142615d465f812714fe486400a40ef8182031c0778183199e1c940e98b888307060c0e9c00901de031c48b80c1005a074c2d38d2328da421a0e9c0c713ba2ce42cb8ce2830703bc0e280c7171203040c190f70d3632fa0c1c0c728d903be0f880c1005a38940a28575197e18940c18b8713b639b40774183828a32fc312802d1c4a0304392900b210d04d64ec8b8519be346406e80ed83ce18fa060c0c7018204d46238ba701da030401680c7188e389459e8145197e15d451c8c45030630da09ac135018e32f209ac577026a065e2ba8cba826b074c52c802d1c4a18ac0cb81350fd2276405f896c832f18ac594819717dd074e65f8145197104d60168e2516be17e418682970269065e0e281da826b3b3c0f3863f026a40ba0c0c3790011031e4db8181002e06dc0638c9e830300b40c0808b01721e4c0c2c017036e1ba43b29223055603542e6830913d101263ce87150f261bfc99f90b700924cea0c0c02d0096077c05c87930dd200b400b81b72132) (ReplayFast.packedGroup 6 0x11c025800b0002001429480b90f261ba484c82b10e5e01341148ab28017012c0058016808f012c00b81b7001a057492487930dd20ac400580d5002e416c00686130012000488d9389161a11ec56182770fda43e438e8c131bba0ceca18400b836e003482d9389009200240ae905b0a52162400584e7218a0dfc03b812a801b00342b88046801b183c168800d0ae204f42cd8d05010601e406980168117000c6788c1b0116271a033c8d501ba063a006c00d054614bc033813d042e1fb43e040678ae2003409e809d1a0a166c30780a902de027c2b68009017a034c00b806726fa16e46c240d3879608cc69e85ba817b184c25d937504fe11ec16b40a99a0a166c006860f0a5e0b0c2b74067827a027468287f9001a0a941518017049e019c03487c515b20d941db83f701dd027e682859b18d90036456800d0a5e183c032809f0a6202740418d0502de005c1058869280d027e03c813c813b08e4180801680f3020c0f88239002d00362b8809d015200349eb809e801b15c4001800d099e32ba006c00d0ae201e2054c571017214bc307806507f2027400680c90006385c3cd875d0a9e04f42cd8209013e140c1f39165199a1e6c3ae85050a0602a43c887411fa2000c2f88e5d208e098c9a08595102e1d541988456813f000c00680b90f261bfc37486131a522f243978297267609ec625409d8a5e183c03283f901721e4c3a68003182a005477d8d0515820ecc3ef8482811702445ec40798006333202bcbbd012a0272024c7d506c500fe0018a5d000202e43c986e9068e288a018c031001a1572018c61304b100968cc8014800701e404f93850116005c0db80b90f261e6c3ae874d00f2027c0128003006234d400a803f12fa2f445e292ed244613541dc84851792119c02b4031802e06dc5ab8c28804b000c03c809f000a4e1401f8ba0800700c40018079004a027a018c003006201e404f80bd178a2f249c28467084225f2001c03100062f42018c031007f022c00b8349017100c604f938500f1009634a93850115000e00190a126a60a5c024930c800742843c98079013e000c041818480072f2403c8bc508ce42843cd875d099e2af44be81ab179a00c49738315062602f4159887b0f261d94283822f0d8200941b8803f28064e6c31781ef01ee000a012cbc900f2027c5e2846721421e6c3ae84cf157a25f443f802524b901e604f813f028e034c07c809f010602e43c981b700f21ba43ff909912f9034e07c81b701721e4c00686e9100e03e40a3853501fe487c06940ff81f206dc0a380b90f261ba4397846d009d034e05c8793036e1e6c3ae874d0e6e1ba404f83010e5e11b484c82ab2736488c43d829305360a641bd837701aa09d483a8c6f002a12ec06990cd02c203fc33b823b2835051e07c81b701721e4c374819481f30a4405c87930e6e003400481e9002a051c60d829d01f2328465483bf17850a7614880b90f261cdc00481e9002a051c60d800d013e005c18086ff0dd22844654816d178507a604f8017060207a2148c319013d0a2684c8bcc845303741148953050f087c00a409f875a027a12ac49f0029039e12a8014813f0a1c0738e7f013d039e9c18ab127060a2414e80b9053e0a4204fd383053a02e43ce871505221bfc3b2800d0b3a183407182370356101c77391330366070c1828bbd07b64a5c04f851d0a66039c1b8854115862ac40e2833d1f8e444214fc6e9052e4264453804915dd0a7629a8046852314d4147c7930172011a144d3831585002e00a800b160d0a1e29a83ee850b0acca17917a84ff159c00b427b836e006c66581c514c109862308008844b035413041d9844a34cc936417d82fa0762139c13303b9089631784a31b6a1a9c355900f0e260ac4112834084c31a3484d81190dce19b4250423d85fe05ba111c0dd0d1907769f981e8833f18840ee41518fda07da00ec479003a436c0a8860503a1054600e819f0b6a00740a885be833f15dc12e41518aee0074926918509c24964087401d847a00742da901c803b007430285750fa1007600e815104790076004823d1fc616e413d801d0c0a14342b58009047a3f8c2dc827b003a067c34b827303ba27da0cfc71d04f63f8c03a8605044602bc1308515033e0a1413f821b1c360e9c70a42859bda086c70942238e3a0a146f682231af10a1613f82231b020e9c6bd427f9bde0e9c6fa401d803a41dc0ee8d6f0ff908f671286050a3209dc26f823c84f71a5c881427789a60022135c4790a29067e15384e1033d09a604e8a4d2585098625f8605015e349c2868651230a0f648498bbd0f7907760ee8fbf05c221041d387aa84bb1abc28d4259893a001a039c0731fc9092e03990f0848f01cc15f424580e60e2a11fc0730d2508f6039878e835b01cc0d6423780e616ba118c0730d4908ae0398416843f01cc872421380e651aa108c073127d082e0398eca840701cc67d41f580e6157a0f8c073282d07a603988b483c301cc1a1408380e6020a0efc07305a9076e0398dc883af01cc3d741d380e607d20e8c0732161071e0399362838701cc9b340c580e6031203ec07300f9069e039912e832f01cc7fa417d80e63faa0b7c0730c71019603985e68003011c0328001131a011c2b880010a520194006802b20b64e2451d8613000e447c025847b0012134c95c945480cb)) (q (ReplayFast.packedGroup 6 0x15c0b7806f1d8e16740cb93eb00be015c0b7806f00b601f48b0882300fe025406180270b020b4c032405b8bc20d12013c05f032e4fac04a824300ae05bc03f823900de39fc03e91611046038c1eb80af0b7216740b8821901861604062806500b60b0401388891b7a38f46e88d771c3a095c9e34095832e458402f93eb0b3a02542c182db00ca077c160810c812b015c0b7807f00be01bc03e819727d6208c071802b034217842c093c3001e16c40d6933700fa0db445f816d0f9101fe02f805702de01bc73f819727d6458407183d7015e16e42ce802b03424a5c124912b23e601fc0d488b7038e15e2037c19727d639fc2ce8ec300de08d41ee912a80af017c0cb93eb092218dc0718e7f0b3a00ac0d081c32266025402b848d00de02bc763824f23e615e4339822b116e071e4de82ed1435070e01581a10af2017c03e82f30985065e306805e82bb02049fa804680af183489980e300ad053e5e489ff10290256146860d22662ef404a8a4680bf053c02f815d0c0a01f4102414f82ba01d423b815d0aee0e0400481a10c0a01d402f807d0c4214ac3cf414b829609da02fc15d0c0a44cc2ce8e7f27d64584272805f252e160c134826f091e0b6c43381970385017e0ae860527d613948b08e7f2266178402f8269038e219c14680750c4250ea02fc15d0c0a4fac272916100fa510c0e98ec300be053c0cb886683a7075c8ed405f82ba15dc0ea8605288644ac8b081d300fa3b0c0a7838310ce0784444805f13ed0816a278ee927d505760d0819b008e04b40e9910f05e200a409592870dda1da433c815d043d074e0d0946480d306fc88780688343168c30586fb11ea341429782db1fd2074a050c68d179101f600e804b043e01f40148695256a066c28f8083054e00543138127022a03e4096840101020a54969811b060e1c0417b407d854e005400e804b043e049c11b812b080204b40e48211054e0054313801d0c1636740cd4063839204aa014d0cf0516018c2dd8029112d018e031808305fa3a2c14583f520ce09bc6a082fd00c6020c0f880cb00fa0a0c0878d0527b634f2031c21303421fb495c828b040a018c01482170af2028419b41a1851600a406583810341084e065802905160e0410981a188f60682109c7ed2572032c17e802902de130c14585790426341462b943b05d20e720d0c5bb034209da065c31905fa46ec14580290196225c2dd40cba19e032c845906307ed032e69a80291046032a114c0dd01f107660c581d8800300044f1421f8002332a10bc00104e5077600081dc80a30004028420b800225d20f7c0010cc907a600088e48357000432f419b8002333a0cac00112cd06160008432830700044bd417b800251b20b6c00118e505860008ed482bf00049fd415380024fda0a3c00127e5050e000925e827f0004921413580022fa2097c001194d04b60008b66825700045764127800232ca08ac001184d04460008cc481ff00044a740f9800226fa07bc00112b9036e0008a8881a7000454a40bd80022bea05cc001162502b60008aca8153000458f40a38002334a04fc001180d02760008d1081230004697408b800233d2040c001179d01e60008abe80ef00045ee406980022aa2030c0011339013e000898a809b00045164049800227b2023c00114c100fe0008b048063000453c401b8002275200bc00114dd003600089ca800b101c00a4003814e095c0c14001800600c4000400380020034001828b043e006c08888df00d200e42d54003802e00540028047007e000c61180031b0e0c345e54047801a020c000403f801a0864001891d1792312c6ef930d0336049a002c003000a333200bc003000a33340018bcb0006308c00084bb051e000400683010dd21bfc0b6400d800a00040da8005000600fc18d8ccd17962ba408a8c22800b00340564001808e013405c879d0e2a1e6c3ae87930dd2012400080050006005c0db872f21322eac5f280a3130d01360008049000a057c006800316822dec4b88b95171a409c3cd879d0eba1c5405140018006018400086950093000c026804902be2dea024c003009a0034a1e8049002e06dc02784630101013e00b81b700063be40b58e9080930134024800100060ee400b81b7009e119c09a404f800601340a187930dd2005c0db817a809b0124000800301721e4c3cd86e90e9a1d7402683b9009e005c0db909905621cbc69a8be508ce16a400a404f800604ba026c0b90f261ba400180490c2601344c3827b2131013605c87930e6e1ba4001804d025a2f62026c0030f0631ac5f240498092013405c87930e6e000c045804f130e1e0c5f2404f8172022c3c986e90006426c635868f00ee2662026c04901721e4c3748003009a013c0968baa809f02e43c986e90002013c03b8091179212f400b81b707960ac406a816f0472054c60185e10b1101de05c87930dd2000410c803f00061fc44c390990372049a027c7911fa2000c06d879b0eba000c04884b3031646545f2404d800604b460040498006057c5a08971172e01240488b2c8093003400190271729011e015800180020fba005c9d301ba3362000c03f001606fc760800d002e0f5402392390012000486280b9258e1e4c2c786e921320aac2e6828923662f12023c04b007e002c0df800101721e4c374909917ae013a005c017036e) (ReplayFast.packedGroup 6 0x52027c04b043e42640e480830255013614b87150e0e4cfc85b81552676029c0b1825105021b8c0c84049822a012c10f8001004e01bc04f804903c2091403c81c9009a0aac3b691ac809b1b6c38a804b0266189410f84f30392446439d80df02ce09f40264049800201bc07d804e80030454097800101ca060410f401b818604d2006c0e503290006013806f00ca003409781890002017c00d8049121607640df80fe809318942e4813d01a6012422f877e80370194013806f02da18943af87b50035017e01380a90356017c7d2803e8363009c024804f04560a5c060401b80ca08bc00d8049018749940614189801a012c0ca806500fb084c037807d121504f6312809c8003009c048862500ca01bc00088bf03610036032802700de058409e808b00ee0854006413d804e0584032806f027a1e2439c814703de1eb409a414780de01946f8802702c201940378146827b009c0b0806500de04f40eb814782da037418681470cad04f6013816100ca01bc0f78bc90f12012c807821f0562071402640e3804e02a4061803e8157079c320406f80de054c072806f02a6012c088812f042608a4040406f8102038c0998219004e18ac055802b043e04bc051830d04261ffc0378add126e1c3c0de81c5031225e485b406f861a0a5c15587ff263e1b9c3da8209027a3f7c037819a81c703e4071822382760912071c0290102009c051812f01c60454088830d0106088c07c40e3899618bc14b802b043e045407181268447046c1114231883e3bfc3d9422f81ba0762115d09903de0ac209fc357027d08a69028126844b4bf46ed819f1bad085e65884d51919002671880091c65084e114812e82db05b40454211852a17f4817420ba49a10da102c027248a08144b889df11862662102c1c5128108069cd86c3040224f44b18fc3133508069cd870f12c20cf20f8c8d913fe21844f78749134907be02780dd00ed078600384bf0276087c01380470222020408a80a30366229c98f830d0dce08247e8813d27d2066a02ec05d027d07760ee851480c7018c15541df87be50520eed2f5029d001e013800681e3004400f80f083af01946f8416d81ba012207ec0fd0386056c0258029043e06540d581d50b1a0e040b685451e9e1db417486f1227e082a0e9c1ef01fd071e05e81bf002d070e25f823c81fb0354013822d25c6300c07e86808377274c4c389df13ce1d1c4cc41b980ca242a0dac12504a906ce0e2821e8353001409284388287050c04884c70139069609580a30c4a05e20d0c4cf02be2af2004c3a50011067e1d48008832f0dd4004417b874e00220bac3950011057e232800882bb11ac004414f88fa13c20a5c47d0821050623e9054802b128400a413f894a005209dc4bb0029049625c8014824712dc00a41138aee440207ec4bd024503de300902280c324c403040b5882602d207ac57704b1039601381b481c7117c28b40c38962097a05ac065019212b417f81f1002902ae0148114812b1a74023407f8ec21c5485c804680fb1894036c027014501960bd815f080e04fc601806500da183c0af817b24520392036c06d024e17ec0af817b080e04fc254812d01020c5c112884480e30c4438780f5067d0196032819a80db04fc0bd82a70145019609f862f0096057410f405f81ee062c056405b996227ec3298a7680a70024a07813b164a36341c3402780ca017c0388577001206848e1802702960bcc1c0402780ca014c2ce805f01c606cc03881a1238618149f5857703aa0024013807d0b720e0c089821100b60eec24d81ad02ae2224926819e80cb01c40048577004e0684180938524d60e04036934d0295014e02f8071001215dc01381a100a60c049c2926b07020bb4036879e80a70194038857700a60bcc651405380e2014c314807d00fe421c17980c880ff01c42bb81d500ca01fc17989f880ff01c403e849680a701940388577034201f403f82f301922f645ed8ab3144a014c33c407f804e4e145e1406580e200242bb807d0826032404a806502822f2a032c07100fa0684032802700fe0c0493584130192038c30289b505da0c14118841b257d025603e80710aee009c03f830124d6005420980c9001204945e488b1102a1184348407f80fa104c0648071001215dc0d0814f028211ac03f8095157606fc5154095856618a47668df10f121d0c06f80d90e7202ac5008b17108e2c040dc80948157036406f81bb037e2a2c40d8a77012b17fc1fd839520821164800882f06e615a413a407f80e2002403e8577082603240a7814103aa0684004881517fe0bb49a692b117c901c603881a502e901c6013813303ba00ac1f2406f8156049a032c065022a009c84e805e80cb0194037820100bd01be0138065270a002402b8501183646ac254806f20023072037c73f0de22e8484c81c51465019630285770342075402f80e31a8623640328321060a16749f581b3238601bc5d590990dce4234888820901fa06b41768f3c80df017c6a180650aee23640378a1f13e6236c84c406f80be350c032857700fa01bc0389445158d01be302857700be350c03293eb098a23640048ac31fda19e43a1876d0de24a4484c85cf016a2e92032c1a11849015e08a85771845014e3b686f100a5009e02f802701c618342ce8d4327d606cc181816f091e0842013c1a100be))) (q (q (ReplayFast.packedGroup 6 0x56c064806a80db0004027805b004e109c024815b019200ac377873d001a0174035ca6d14d63c9c32989f880bb000403a845d00b901a6000805b0092013c03a845d128a299451387090302019e0068a7680b700042bb805b009e01ac034806700d637a2033c00102b6012413387270092019a035cf2703a9016e02481c500b601ac8d48e3080d7071402d804907023d3a02dc37100b637a2034c02b0a15016e01581d50796079402d80ee80cb06043624063943a328202fc0fd009e0124534405d9ffe256c0c0894a80b70004013804f0aee15d479381d50b720d4402d888910ee0b6402e810c80b700042dc8351060a3c9c2ba857707ce056c0008027084e013c03a845d0092032402d805f064632845e489ff0c8a252202fc027009e25445178297000201d422e804910c20abc538400f801e249a02ec04901e101662fc85fb196101560c08f0280a30e8c077404f809e000417f83531e4e056c2bb8027050e16e40ea8049070225bc028821d04ce064c7ab8ca125ae47c2027c00102b6009c027828680a307547a78f2d1f2e10547cc404f92de38ec026c4c709aa331a025c4d509962742024c19d0001011e1cf80ee807b07ec0fc8097003e040a01bc1e7042d00ce6d58e33143607ca014ce3f1c8205ec72240138b7e0002003c0010066001c31185dd027200a2003c00105e615dc019861f000e004c0398028800f00042ba82f3097a17942158203000e033408740338066000401b8125097a009c4b784c100ea0bcc2bb81d5007a07c46fb403d89964b5201bc001024a12f4013896f05e615d42bb889500aa07544ff91f11e8100ce013800105e6049426084bd00ea00cc2c6925107da50e4a428ae312ae132c0af90048067000429a84c100ea0bcc0928627097a12a40f8853e805715d40004029886e10ec7a48013005600a2018c94b147a2a1450b8dbf151d00ae0068d270c6e16e429e4029800200a430386090c3e09dc9d083a0805309dc01481f5040500a613b885b1fd2178c2c1401380022d64009802b087600a42ba839e80572d6401b803d063a16e40008575000200f45ac8037063a12f4260812506fe10d413c802b0c4618dc126826506e201d417987bd0002009c4b7807501e601ac8d788b7040a08044f389991faa25c2015c0010c3e045a014c03b007200cc13b85b9063900362bb8000800f10a495c82768003001c0158000800f003408a80010096009c051812b000e0034093811103d203e403f81a0804b016402e4007800e000200bcfe9002d00060128029270a0002014c08100da087c01481c9001a045400090990dce3f4414b830d11ae176408c8031007f17ec81584c509aa039a014c00d004a009c10f8001015a01e401f80a90052083c05c4029852e373c3da86e900c50096006811501f2020401380a30002242418687bb024e17ec6e7902b02221314116400d804e000482c80650002032c00681a5043d00362b8800c8037049409f400d8052066c00d802520b60e7c006810b00bd0036006802520b60e7c023854b04ed011e013800d00960004012801b01ea011c82d839f03364ae47dc91b701ce050c024804c804b003400080b3073e066c0238025024e05d40c182e91ea10096000800d00962254059839f03360094034805102ea3d42012c001001a012c44a8027003602cc1cf8105021601340928024809b050c4b7804e804b069c223812680370004006804b0336006c059839f004a0494023806f034e0ba444a804d05c101be0cd812702ea060c7a8405f809a38ca012c001004e0034025896f0286006c059839f0336011c01282e9009f066c44a8127025a05d4405404d82ea049a024c2e9004b049c0ba8f9e80370004006854b004a416c91981df282a1adc7294017800a06d2006c19b0002032c0ca821f0a3e0004065815320b2019401381611e52087a000c027002e058400080c9001a00a403782e9025602540964017802e070c000401780960004014819501fa009c0b0806f0371003600d8017001a06dc03e401b801a000401480e503a9005e00680010052203c064400d8036032400b80010052009c0378049037e071c05480b90c4a00340d592a701c500360008029001901260268d5d0036032403780491215013600d80c90002009c03782ff102a027c5e4859f02690126064806f102a07ba00dc12f002e012c0d9806f0096087c00080fd016a06043434017800200a401380d30c4a01bc00b804b01fa06540e181b8802f005c01883fb0002009c069862500de032406d89932306167c17f81d280030454024801b009a000403780c90c521e8c8468ecd0e1e0a5c0138815009e022c06080bc809f032403788150c521e9439e87a3211a3b343878297004e013c7ff845f161a0304048404f813a030401f401b822a0124064802700de058400d8076809b045402480c900de04bc026802702c2006e3af87b5013e006c5e4404d80de045402480c9004e058414b804d06021f9432b8185005606ca026c12f028e0452024c12f022a000403780490dda1b9c37887691fa24234040804b043e18a43188065010601b409581c90a22150a024c04b043e009c02488a701a60454025821f0092229c31484f3000201bc186804f00ca1d7c3d187a50c621c3c846873d02aa046402f80dd0362013202fc4230cde0fe42e0812325a2) (ReplayFast.packedGroup 6 0x3bc02f801280130034008802100660f2c02f91a9073e03bc0048031020e364402e8039006a0404064845d006e003c347806300160184097833b064500e601080c5008e05f2008c03300be008429a91a907960e7c07780390022011e87480471759004601c85e1006614d401083cb00be46a41cf8031020200445d693fd01590046008815101dd00e60108535079600cc062805f23520e7c07785b902fa00d40188107020200dc00780610072011e071812b07ed00e641f80870302270a01bc03503aa0c0409840318796487c339810d00420b7406281db00721952010c02b006200cc01e810700b6017c010800d008e00dc6c88053027609140ea8055111100de023802b006200cc01e8dfd235e041c02d805f00420034013896f00fa055c0298ed3006e01da03ec08500fa03ba042c383090101f672b848080430e7c1d080210132040a039c3a1011202640bf405181ba0072018c02b0062011e01380a9022e38ba018c07300620034028807d03aa0f2c12290dd008e02140778f390b75021601380730fda4ae487585b5013e0212023c13b001a437414680470e423134240814d021901f6006803300fa01cc0068051111216e401980cb01de092c1cf405183f607e404d87ed004644040284055804e16dc02a40318066017c018405581520212018c00d00e6032401590e3006201dc01380550172007403c87e11392273431280be80ab00cc22e82950122466c02a80a2812302440328d0a812301bc0768cb080ef00c4064803308ba01d40328077004e2e5a03bc0650122028c5bd809d0316073a018c0c90066117403b802700620604212873f0de20902029cdfd00661174013805300ea05ac052818101ba1744136896b12ee1d0c0ba85fb1ce5029606e897280a7079c658836106fa133c3cb805281472e348c78d008123274c4b8919b13bd01ce02d80338066028c048802b1d8e00341f983f500e6283428a40a38122143409340918056028a042ce2f143603ca039c0731c7100ce71c800d0056024404280c51c6e16d47638073112a4ae499b81030065028e0428e36810f3e1c7ba833b1e590216043808520ba38ca043ce39014a38c2042c19f1c7101ce719817b1c6101b67218e45033e3902029c0b901ba030a01dc03b018a034c048403b801a00ea025c12d01fe2da201dc089004600ac1d1804b004e021c0fd80850146007c01d8129028204ec12281d50ac20e2413b80290162045c08a80e502ba3efa01dc089004600ac1d1803b00970fd412e8276807702140158089004e13bc00f810300460e8c08780d500a600ec13b807302660e2427e80eb01ce331c5e4811501a2012a029c01f010a040c013802b010e07ec051808900460e8c00880b1015e000401480fd00a64ee403680db022203e40ee814f009a325c0af811481fb04940148447022d01ce7318e5b033e399a02cc01d139100ee71b8d99021600ec07e851925c64f6c9ec911304ed00ee6cc8059007638dc06680d3001a01ca02cce371b32042c0138059001a044a02cc27700560162089ce3701a602a40898fb51f4e03940ae8114822702a4721804981ca060407a4031809200c202bc04900ad0006089800080a701240294133844a0002097c049037504b60248284811b0234000412b80920c7a093c5370001049602483ae824701243de41178092214a08ac04902910446024940e81ff0124a1740fd9cd60002030c04900c103ee0248a0a81f301244b040f580920e1a079c049058d03c602488d881cb012459240e380924d2206dd2730001034e1768000819b187c00040cb8c3a0002062c6090001030e024899a8183012459b40bd809228f205cc049183502d602489908167012461240ad80920cca054c049065d028e024832c813f012419a409d80922d0204ac049147d024e31080008123188c000408b80922b22041c04918a50206239800080ff012450f40398002068c01c867101261824062407d80be0e0203cc01d138d01de00e894280eb00744b4406f80923072036c007000a082c0d4406b804e298a034c96f003501766d88000803700042bb801a802f445400b401b80ba017c0928005086e4cdc00d81a880bf11dc000405d8002001478b405b88f2000202cc00720ba0d9a00dd24f0035007664e8059003a016c0248ca10c76306c0c580c902be2c948e2405b804e00040248c1b003a32840c5805916ea0a5453885771946071459286ea803b000400e805b14e200040248059003a016c5928001003a2dd402e80f70aea33ca02ec0010dea1ba491085771945016e64e805b00ba013c024800118361e5c26a8123098a09aa02ec05b193a2954024800118361e5c91084d5024611e4016405b96b601660248001193a306c02c802714e23894650818b1202289202cc00100b2389465040598092000464e815f183615dc2ba8059157a1d643ad86e90e8a057c65181c5114e0aac5ed8175228d016601384cf1951013e000857714d5012600082ef0002016c024815b019201d422e8069009e017c65083fb0461013e03480010aee0004036802700b6109c024815b019200ac027807508ba01ac1fd805d0e6a1d0403b8059099e01bc22a817902ea2a2a03bc95118d628ba037c0010e823f4402d802b00ea11747938059099e47644f88a03239a3eda035c0010056016c01384270092)) (q (ReplayFast.packedGroup 6 0x3c2fc801b038a006406080e91645006e00c802d141d006628f85350a9e060412d80190036003c010806f13f6005c81483fd000e088c06e801e804317443b885588037060428f802714c6071402340198c020a541fd803d026e245200bc00f25ca4bda004c001003a2732003c3111cf61b9c3748fd10de61c3c70587bf23260cf419f800f07a2095c0b981cc800b066403d4001804e00b402f8007000213cc05480050012005c4b784f90032043c95c911c803300ec0024017800e000427980a90352005c03693ad02de039c95c892e8013006c0008111098e13cc4b780010222057c7334005806a001c00084f3015210dc2f2800512de0024088815f098e399a004c02509f10006025800d0056006400080a919623b1c0048081004200ec0144021810212f401f8514801301bc5e48b791a0e0a5c68092df0012147c06791e325e603a43bb80230f762424010401980024b8c5e48b791a0e00340158d011962147c004877714e9000600c80a9006600d40038001086e1794012c23f0051000601c8033000e00d405481d10082001401281a900023592020c96f009a391a01cc4bd0102145401c803b007f0f3c9ad810e807700d400682468073020425e80a90a2a00a4040839b222610248dc4019a5c62f240548413263a01a402f803b003200e408d811d023e331c26a803f1f623cd47d787b50dd21cbc3d9802f040e3cca01ccf1b1e3a424426a8443088a1c0480a8b928033001c9718119235e00e422080d506ba10e400c80991fe500ee97180e70352046406a803989f2028201bc1c5006e40a200ac02b002a003c6644015801e297c00780b3002a00de188800f244207143cb86e7018e48d41e886f302d2095c0e64011812a280c2c681c92282038406392c9095213dc0088a86806300ac5ca4015801e00ac5b2400f8a9e003c006863b001200b400a80310152153c2c789ef022e05c472081f9006d00c60068015005a00242a7863b0b1e00c404e89ef02e207e405482cd007100c60e28015802a00b431d800d03aa153c33880330b1e05c48a791d7015200a472580310091005601680330a9e00540fe81f903f606bc01d80970d6100e672080378aaa37fa00acde30aaa37ba004c5910b2617e431282950012147c00a80370622011402181e7008100de14a85f90c4a002428f80370f0a1bd415e813725ca1c0417186e70e32005415985930b1e03ec03f82b905762db484c909b03d6155405b8209041a072c2c386cd0766089c0cb835a806f00cc00a8009052a153c1fc80390172001c0378439086e100c20280d5006e0dc482e88f301aa147c2fc94030a82072c0de81751cf64de437686e7044e1dd484686cd0ab6368c5b6807e808f2cfc89f4041808e464c02e80530e1e1e142258054807b060428f826107f618b4317876280730fec03740158082002631d8009002a003410c8295056603c405e82ab0dce1bcc07a80f6802b0034159863b01520c4400482950bb208642c885930bf2153c0ea8a2b007a400c8c985530aaa014401c801504123d6c01a824b1c45014618882950c4a1c0438386ff201e1dec3dd870f1cf602ec3df833f03820cf200ac311052a176451582b30c4a1e1c7b8803902321c3c10d82210f0a47049c383f908fe13142548014807b1bd437b86e90dfe1c447b8913e80130acc2a7863b0b1e01440f3805b062218fc06a80a9001200f46ff405b801a0acc0f3854f011605c40fc82b30c7602a407a8dfe80a3014400680bc80a301440334053867e014c19e405186220a542c885930bf21894006881b008e400c8c9855300ba133c26a844b150a1e1402d80711ba603540d4805080bb215402991c080ab164403780410b2601140f38a5680a705940a240478cd61bdc3dd871120560cfc0ac833c808b147c14a83110bf2084415c877d02d21bd437c86f70dd21dd438892210ab60cf402281448083147c0bb4039942e02f47e58a2a8013048c0044037820a002201ac0cd001100ce04980088063001c21f402d81a60022011c1ed04ae1902010c51f004206f40e580a70046072414a85fd005a010c02282bd24c61be2016c0a702120082011c169052a17f431283d109a2382c3da87b70dd21e1437b8e7b23260b7c3598d928043147c18882950bfa4b243df877d0e560dac42a81bd0392072c010401f8a3e0c4414a85fd039607240de818f003e47043df877d0e560dac42a80218f6a07b40b280a70dd239ec16f86e0803f147c1888021003e0cf2010c2950bfa189438787110f0a1bdc8c9844b1289007e18882950bfa0acc31d80a91276007c705864125e61ed40f681690dd21bfc8428a37076a02ec73d401f801209e42c7825702e21ccc0fc85bb06d2024c014920d03c5000e05a82951282000c06392c9227e3f548149235030e063426886e70082095c13886f30e163df42ca4013928207144dd4003818e4b247ea9029246a05a402080028023016c0164009804e00cc02d800880170604666400980560034019805f00260024019805f00210026004800b0b7237a444491fd003e0fdc0578c69049238ec43089ff099e099a00fc0210066002c2dc8ec70012017c062845d01360f4c6f48031111247f40fb81ad1c22007c011814b1c6638d404683c70da2474a018c03300be004c008c21d1c61002e005800f8742023c039400b8066) (q (ReplayFast.packedGroup 4 0x640078001002e009c004802d002600dc00e4001804e003c668802d0032003c00a80011516007c14a928d205207fc7e94001805a005400080190302000c01b800f16c9000e312802d001e28644108295000e17f49468e0b20523f4c00880df01b2094c3da8223000a12b41fe852120e5000600c800f0016009c01680030056000401080dd00ca006a010c00f129a25cc01b89ea80030004740401d80022dc200bc00119d9004e0008a6c801300046794003800200b400e8009000601d2005c00100f200640168013004e007c87680170dce002c7e880151c15007e0078030802f003c06b83fb005632c2009c02d12e2005c001c0130005006e000800f00b2298c4a68a1901ba001a00cc00f005602ca007c00f0032015a007c00d001d005e01389e6801f00b400b80190036003c00f8b62803700640138ccc802f008400c801b00d6003400b802d142d005e006881b017a003c10c8e0b20521ed437490ed1cf6252c01780d9044604841fe8016804300b4010806b003200340138b1b010624a45cb4021803200840068a5c804300340108019005a2d8a010c00f00320a540f38fd300ad007e14a83110155006e000804f0033000400c80b90036003c2fc801f038a03a45e1401f8002006452a401b803200040138ca8803300b4013801916d2) (ReplayFast.packedGroup 0 0xd0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31887 : (runProg 6 (evenMask 217) (s31887,get4 s31887 0) p31887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31887 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4131 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5067 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z5576 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R (R Z6810 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4383 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R Z5170 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2310,(R (R Z5679 u100 100) u107 107),Z2310,Z2310⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z525 76),(R Z4592 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1546 126),(R Z5279 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,(R Z5796 u107 107),Z2472,Z2472⟩,⟨Z3593,Z7320,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4970 u93 93) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5480 u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u117 Z2764 117),(R (R Z6727 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3830,Z7715,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4169 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1083,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1083,Z1083⟩,⟨(R Z2160 u58 58),(R (R Z5601 u38 38) u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z3117 116),(R (R Z6831 u4 4) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4439,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R Z5213 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2344 u125 125),(R (R Z5710 u38 38) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,Z6962,Z3449,Z3449⟩⟩,⟨⟨Z620,Z4651,Z620,Z620⟩,⟨Z1585,(R (R Z5419 u93 93) u100 100),Z1585,Z1585⟩,⟨(R u57 Z2515 57),Z5831,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3652,Z7392,Z3652,Z3652⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4991 u38 38) u100 100) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6748 u4 4) u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3868,(R Z7760 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4226,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5125 u84 84),Z1114,Z1114⟩,⟨Z2194,Z5625,Z2194,Z2194⟩,⟨(R Z3233 u64 64),(R (R Z6849 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4515 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5234 u93 93),Z1368,Z1368⟩,⟨(R u126 Z2393 126),(R (R Z5732 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5974 u4 4) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3716,Z7498,Z3716,Z3716⟩⟩,⟨⟨Z877,(R (R Z5011 u38 38) u102 102),Z877,Z877⟩,⟨(R u7 Z1984 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R (R Z6772 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3923⟩⟩,⟨⟨⟨Z268,Z4340,Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,(R (R (R Z5656 u38 38) u100 100) u102 102),Z2244,Z2244⟩,⟨Z3325,(R (R Z6874 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4547 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,(R (R Z5258 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2437,Z5763,Z2437,Z2437⟩,⟨Z3547,(R Z7199 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z704 u80 80),(R Z4952 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5457 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),(R Z6554 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3764,(R Z7588 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z919,Z5037,Z919,Z919⟩,⟨(R u71 Z2021 71),(R (R Z5551 u93 93) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z6792 u4 4) u68 68) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5088 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z6814 u4 4) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4393 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5176 u84 84),Z1222,Z1222⟩,⟨Z2320,(R Z5685 u100 100),Z2320,Z2320⟩,⟨Z3415,Z6929,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z582 76),(R Z4600 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1555,Z5285,Z1555,Z1555⟩,⟨(R Z2480 u64 64),(R Z5802 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,Z7336,Z3610,Z3610⟩⟩,⟨⟨Z772,(R Z4974 u93 93),Z772,Z772⟩,⟨(R Z1763 u102 102),Z5486,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z6733 u4 4) u68 68) u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3839,(R Z7734 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5107 u84 84) u93 93),Z1095,Z1095⟩,⟨Z2167,(R (R Z5607 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6835 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u26 Z1296 26),Z5220,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2348,(R (R Z5716 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3455,Z6976,Z3455,Z3455⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1597,(R Z5423 u93 93),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5842,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3658,(R (R Z7434 u28 28) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),(R Z4995 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5514 u93 93),Z1823,Z1823⟩,⟨(R u117 Z2862 117),(R (R Z6753 u4 4) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3876,Z7778,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2200,Z5631,Z2200,Z2200⟩,⟨Z3256,(R (R Z6855 u4 4) u68 68),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨Z2403,(R (R Z5738 u38 38) u102 102),Z2403,Z2403⟩,⟨Z3517,(R Z7070 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨Z1643,(R (R (R Z5443 u38 38) u100 100) u102 102),Z1643,Z1643⟩,⟨(R u116 Z2590 116),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3722,Z7513,Z3722,Z3722⟩⟩,⟨⟨(R u26 Z882 26),Z5016,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1992 7),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3955⟩⟩,⟨⟨⟨Z290,Z4346,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5150 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R (R (R Z5662 u38 38) u100 100) u102 102),Z2250,Z2250⟩,⟨Z3337,(R (R Z6880 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4552 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1426 76),(R (R Z5262 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2449 u107 107),Z5772,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,Z7258,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z5463 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R (R Z6714 u4 4) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3780,Z7602,Z3780,Z3780⟩⟩,⟨⟨Z928,Z5049,Z928,Z928⟩,⟨Z2035,(R (R Z5557 u93 93) u107 107),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4155 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R (R Z5093 u84 84) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2131 u107 107),(R Z5591 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3069 u107 107),(R (R (R Z6819 u4 4) u28 28) u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4415 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5185 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2325,(R Z5691 u100 100),Z2325,Z2325⟩,⟨Z3427,(R Z6939 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4619 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1560,Z5293,Z1560,Z1560⟩,⟨Z2491,(R Z5816 u107 107),Z2491,Z2491⟩,⟨Z3616,Z7342,Z3616,Z3616⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4980 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,Z5492,Z1770,Z1770⟩,⟨Z2842,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2842,Z2842⟩,⟨Z3858,(R Z7738 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4209 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R Z5115 u84 84) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2175,Z5612,Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4486 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5224 u38 38) u93 93) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R Z6995 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),Z4674,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1602 u93 93),(R Z5429 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5856,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,(R Z7456 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R Z5001 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R (R (R Z5521 u38 38) u93 93) u100 100) u102 102),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2868,(R (R Z6759 u4 4) u68 68),Z2868,Z2868⟩,⟨Z3880,Z7791,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2208,Z5637,Z2208,Z2208⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6859 u4 4) u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4526 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5248 u100 100),Z1377,Z1377⟩,⟨Z2409,(R (R Z5746 u38 38) u102 102),Z2409,Z2409⟩,⟨Z3524,(R Z7078 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z687,(R Z4920 u84 84),Z687,Z687⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5447 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2625,(R (R Z6003 u4 4) u68 68),Z2625,Z2625⟩,⟨Z3739,(R Z7524 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z909,(R Z5022 u107 107),Z909,Z909⟩,⟨(R u7 Z1997 7),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4056⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4367,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5156 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R Z5667 u100 100),Z2259,Z2259⟩,⟨Z3373,Z6894,Z3373,Z3373⟩⟩,⟨⟨(R Z491 u90 90),Z4559,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5268 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2453 u107 107),Z5778,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3570,(R Z7295 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),Z4960,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6718 u4 4) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3786,(R Z7649 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z940,(R (R Z5059 u84 84) u93 93),Z940,Z940⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5561 u93 93),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3019 57),(R (R Z6800 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5097 u84 84),Z1076,Z1076⟩,⟨Z2151,(R Z5597 u100 100),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6824 u4 4) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4427 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5209,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2334,(R Z5701 u100 100),Z2334,Z2334⟩,⟨Z3443,Z6948,Z3443,Z3443⟩⟩,⟨⟨Z599,Z4647,Z599,Z599⟩,⟨Z1568,Z5301,Z1568,Z1568⟩,⟨(R (R Z2505 u80 80) u128 128),Z5823,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3627,Z7364,Z3627,Z3627⟩⟩,⟨⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5501,Z1791,Z1791⟩,⟨(R Z2850 u56 56),(R (R Z6743 u4 4) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3862,(R Z7745 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4219 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R Z5119 u84 84),Z1107,Z1107⟩,⟨Z2185,(R Z5618 u107 107),Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4506 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5228 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z5726 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7003,Z3489,Z3489⟩⟩,⟨⟨Z657,(R Z4904 u84 84),Z657,Z657⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨Z2567,(R (R Z5959 u4 4) u68 68),Z2567,Z2567⟩,⟨Z3710,Z7489,Z3710,Z3710⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5005 u38 38) u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u117 Z1911 117),(R (R Z5525 u93 93) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3885,Z7820,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z5652,Z2213,Z2213⟩,⟨Z3319,(R (R Z6865 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4532 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1384,(R Z5252 u100 100),Z1384,Z1384⟩,⟨Z2429,(R Z5755 u107 107),Z2429,Z2429⟩,⟨Z3533,Z7179,Z3533,Z3533⟩⟩,⟨⟨(R Z700 u80 80),Z4930,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1674 1),(R Z5453 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R (R Z6026 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7530 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5030,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5545 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4375 u93 93) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R (R Z5163 u84 84) u107 107),Z1182,Z1182⟩,⟨(R u76 Z2287 76),(R (R Z5673 u100 100) u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),Z4570,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1471 u30 30),Z5272,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2459,(R Z5790 u107 107),Z2459,Z2459⟩,⟨Z3577,(R Z7303 u80 80),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z745 71),(R Z4966 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5474 u107 107),Z1726,Z1726⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6723 u4 4) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3821,(R Z7692 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R Z967 u84 84),(R Z5063 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z5567 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R (R Z6805 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4135 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5068 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u57 Z2097 57),(R Z5579 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R (R Z6811 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4387 u93 93) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R Z5171 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2316,(R Z5680 u100 100),Z2316,Z2316⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨(R Z545 u107 107),(R Z4594 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5280 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2475 u64 64),(R Z5797 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,Z7332,Z3594,Z3594⟩⟩,⟨⟨(R Z754 u80 80),(R Z4971 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5481,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6730 u4 4) u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3833,Z7723,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4170 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1088,Z1088⟩,⟨(R Z2161 u58 58),(R (R Z5602 u38 38) u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3120 u128 128),(R (R Z6832 u4 4) u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4443,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),(R (R Z5711 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,(R Z6972 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z621,Z4652,Z621,Z621⟩,⟨Z1586,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1586,Z1586⟩,⟨(R u57 Z2521 57),Z5837,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3653,(R Z7399 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R Z4992 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5511 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2856 120),(R (R (R Z6749 u4 4) u68 68) u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3873,(R Z7763 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5126 u84 84),Z1116,Z1116⟩,⟨Z2195,Z5626,Z2195,Z2195⟩,⟨(R Z3234 u64 64),(R (R Z6851 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4516 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5236 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2396 u102 102),(R (R Z5733 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3509,Z7059,Z3509,Z3509⟩⟩,⟨⟨(R Z676 u30 30),(R Z4911 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,Z5438,Z1633,Z1633⟩,⟨(R Z2585 u58 58),(R (R Z5978 u4 4) u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3718,(R Z7502 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u26 Z878 26),(R Z5012 u107 107),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u7 Z1986 7),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R Z6774 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3931 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4342,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R (R (R Z5657 u38 38) u100 100) u102 102),Z2245,Z2245⟩,⟨Z3326,(R (R Z6875 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4548 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1391,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1391,Z1391⟩,⟨Z2441,Z5766,Z2441,Z2441⟩,⟨Z3548,Z7203,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5458 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),(R Z6555 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3775,(R Z7590 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z921,Z5040,Z921,Z921⟩,⟨(R u71 Z2022 71),(R (R Z5552 u93 93) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R (R Z6793 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4150 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,(R Z5089 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z5588 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R (R Z6815 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4395 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z5178 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2321,(R Z5686 u100 100),Z2321,Z2321⟩,⟨Z3422,(R Z6934 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z588 76),(R Z4602 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1556,Z5286,Z1556,Z1556⟩,⟨Z2481,(R Z5806 u107 107),Z2481,Z2481⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z4977 u93 93),Z774,Z774⟩,⟨(R (R Z1764 u100 100) u102 102),Z5487,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6734 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3840,(R Z7735 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4199 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R (R Z5109 u84 84) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2169,(R Z5608 u107 107),Z2169,Z2169⟩,⟨(R u62 Z3181 62),(R (R Z6836 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4470 u38 38) u100 100) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5221,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,Z6979,Z3456,Z3456⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1598,(R Z5424 u93 93),Z1598,Z1598⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z7440 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R Z4996 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5515 u93 93),Z1829,Z1829⟩,⟨(R u117 Z2863 117),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3877,Z7779,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5130 u84 84) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2202,Z5632,Z2202,Z2202⟩,⟨Z3257,(R (R Z6856 u4 4) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4521 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,Z5245,Z1374,Z1374⟩,⟨Z2404,(R (R Z5741 u38 38) u102 102),Z2404,Z2404⟩,⟨Z3519,(R (R Z7072 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z684,(R Z4915 u84 84),Z684,Z684⟩,⟨(R Z1654 u128 128),(R Z5444 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2602 116),(R (R Z5994 u4 4) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩,⟨⟨(R u26 Z884 26),Z5019,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1993 7),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z294,Z4347,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,(R (R Z5663 u100 100) u107 107),Z2253,Z2253⟩,⟨Z3339,Z6889,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z479 76),(R Z4554 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1427,(R (R Z5263 u38 38) u102 102),Z1427,Z1427⟩,⟨(R Z2450 u107 107),Z5773,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3566,Z7261,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z4957 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),(R (R Z6715 u4 4) u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3782,Z7615,Z3782,Z3782⟩⟩,⟨⟨Z932,Z5050,Z932,Z932⟩,⟨Z2048,(R (R Z5558 u93 93) u107 107),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6797 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4159 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R Z5094 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2136,(R Z5592 u100 100),Z2136,Z2136⟩,⟨Z3071,(R (R Z6821 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4419 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5186 u84 84),Z1235,Z1235⟩,⟨Z2326,(R Z5692 u100 100),Z2326,Z2326⟩,⟨Z3428,(R Z6942 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4623,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1562,Z5296,Z1562,Z1562⟩,⟨(R Z2501 u128 128),Z5817,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3618,(R Z7353 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z781 u12 12),Z4981,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1771,Z5493,Z1771,Z1771⟩,⟨Z2843,(R (R Z6739 u4 4) u68 68),Z2843,Z2843⟩,⟨Z3859,(R Z7740 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4212 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1103,Z1103⟩,⟨Z2177,Z5615,Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4488 u100 100),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1341,(R Z5225 u93 93),Z1341,Z1341⟩,⟨(R u62 Z2364 62),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,(R Z6997 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4687,Z652,Z652⟩,⟨(R Z1603 u93 93),(R Z5430 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5868,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,(R Z7457 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5002 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5522 u93 93) u100 100),Z1871,Z1871⟩,⟨Z2869,(R (R Z6760 u4 4) u68 68),Z2869,Z2869⟩,⟨Z3881,Z7799,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z5642,Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6860 u4 4) u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4527 u38 38) u102 102),Z436,Z436⟩,⟨Z1378,(R (R Z5249 u100 100) u107 107),Z1378,Z1378⟩,⟨Z2412,(R (R Z5752 u38 38) u102 102),Z2412,Z2412⟩,⟨Z3528,(R Z7134 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z695,(R Z4923 u93 93),Z695,Z695⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5448 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2626,(R (R Z6010 u4 4) u68 68),Z2626,Z2626⟩,⟨Z3741,(R Z7526 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5023 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z5542 u93 93) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z6784 u4 4) u68 68) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4063⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4370 u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z5670 u100 100),Z2280,Z2280⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩,⟨⟨Z493,Z4560,Z493,Z493⟩,⟨Z1461,Z5269,Z1461,Z1461⟩,⟨Z2454,Z5782,Z2454,Z2454⟩,⟨Z3572,(R (R Z7297 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z4961,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,Z5471,Z1714,Z1714⟩,⟨(R u116 Z2694 116),(R (R Z6719 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3787,(R Z7688 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z943,(R Z5060 u84 84),Z943,Z943⟩,⟨(R u120 Z2064 120),(R Z5564 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),(R (R Z6801 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4165 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5100 u84 84),Z1077,Z1077⟩,⟨Z2154,(R (R Z5598 u38 38) u102 102),Z2154,Z2154⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6825 u4 4) u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5210 u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2336,(R Z5707 u100 100),Z2336,Z2336⟩,⟨Z3445,(R Z6949 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z609,Z4648,Z609,Z609⟩,⟨Z1569,Z5302,Z1569,Z1569⟩,⟨(R (R Z2506 u80 80) u128 128),Z5826,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3645,Z7366,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5502,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6744 u4 4) u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3863,(R Z7749 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4221,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5120 u84 84),Z1108,Z1108⟩,⟨Z2186,(R Z5619 u107 107),Z2186,Z2186⟩,⟨Z3211,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z396 1),(R Z4510 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5229 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R (R Z5727 u38 38) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,Z7018,Z3491,Z3491⟩⟩,⟨⟨Z659,(R (R Z4907 u84 84) u93 93),Z659,Z659⟩,⟨Z1614,(R Z5434 u107 107),Z1614,Z1614⟩,⟨Z2579,(R (R Z5962 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3712,Z7490,Z3712,Z3712⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5006 u38 38) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u117 Z1914 117),(R (R Z5526 u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z6766 u4 4) u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨Z3886,Z7823,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2214,(R (R (R Z5653 u38 38) u100 100) u102 102),Z2214,Z2214⟩,⟨Z3321,(R (R Z6866 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4534 u38 38) u102 102),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1386,(R Z5253 u100 100),Z1386,Z1386⟩,⟨Z2430,(R Z5759 u107 107),Z2430,Z2430⟩,⟨Z3534,Z7185,Z3534,Z3534⟩⟩,⟨⟨(R Z701 u80 80),Z4931,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1680,(R (R Z5454 u38 38) u102 102),Z1680,Z1680⟩,⟨(R Z2637 u52 52),(R Z6362 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,Z7532,Z3760,Z3760⟩⟩,⟨⟨(R Z915 u90 90),Z5031,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),(R Z5546 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R (R (R Z6788 u4 4) u68 68) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4078 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R Z5165 u84 84),Z1187,Z1187⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5674 u100 100) u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3384,Z6921,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),Z4583,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1472 u30 30),Z5275,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2461,(R Z5791 u107 107),Z2461,Z2461⟩,⟨Z3579,(R Z7304 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4967 u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R Z5475 u107 107),Z1732,Z1732⟩,⟨(R u117 Z2757 117),(R (R Z6724 u4 4) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3823,(R Z7693 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5064 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5570 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R (R Z6807 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4139 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5071 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u57 Z2099 57),(R Z5580 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),(R (R Z6812 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4391 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5172 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2318,(R Z5681 u100 100),Z2318,Z2318⟩,⟨Z3412,Z6927,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z575 76),(R Z4595 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1553,(R Z5283 u107 107),Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z5800 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,(R Z7333 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z761,(R Z4972 u93 93),Z761,Z761⟩,⟨(R (R Z1761 u100 100) u102 102),Z5482,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6731 u4 4) u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4183 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,(R (R Z5105 u84 84) u93 93),Z1089,Z1089⟩,⟨(R Z2162 u58 58),(R (R Z5603 u38 38) u102 102),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6833 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4447,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),(R (R Z5712 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨Z629,Z4654,Z629,Z629⟩,⟨Z1588,(R Z5421 u93 93),Z1588,Z1588⟩,⟨(R u57 Z2522 57),Z5838,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3654,(R (R Z7401 u28 28) u80 80),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4993 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R (R Z5512 u93 93) u107 107),Z1819,Z1819⟩,⟨(R u120 Z2859 120),(R (R Z6750 u4 4) u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3874,(R Z7767 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),Z1119,Z1119⟩,⟨Z2196,Z5627,Z2196,Z2196⟩,⟨(R Z3235 u64 64),(R (R Z6852 u4 4) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5239,Z1370,Z1370⟩,⟨Z2401,(R (R Z5736 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3512,Z7061,Z3512,Z3512⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4912 u84 84) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,Z5441,Z1634,Z1634⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z5982 u4 4) u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩,⟨⟨(R u26 Z879 26),Z5013,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R (R Z6775 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4343,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R (R (R Z5658 u38 38) u100 100) u102 102),Z2247,Z2247⟩,⟨Z3327,(R (R Z6877 u4 4) u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4549 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R (R Z5260 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2443,Z5767,Z2443,Z2443⟩,⟨Z3550,Z7235,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5459 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z6614,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3776,(R Z7593 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z924,Z5041,Z924,Z924⟩,⟨(R u71 Z2023 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R (R Z6794 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4151 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),(R (R Z5090 u84 84) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),(R (R Z5589 u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),(R (R Z6817 u4 4) u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4397 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5181 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2322,(R Z5687 u100 100),Z2322,Z2322⟩,⟨Z3424,(R (R Z6936 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4614 u107 107),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1557,Z5291,Z1557,Z1557⟩,⟨Z2482,(R Z5809 u107 107),Z2482,Z2482⟩,⟨Z3614,Z7338,Z3614,Z3614⟩⟩,⟨⟨Z778,(R Z4978 u93 93),Z778,Z778⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R (R Z6735 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,(R Z7736 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z5113 u84 84) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z5609,Z2171,Z2171⟩,⟨(R u62 Z3182 62),(R (R Z6838 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4474 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5222 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R Z6982 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u93 93),Z4671,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5425 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2542 121),Z5846,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R (R Z7445 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z4997 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R Z5516 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u117 Z2865 117),(R (R Z6756 u4 4) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3878,Z7787,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,Z4251,Z194,Z194⟩,⟨(R Z1127 u118 118),(R (R Z5131 u84 84) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2204,Z5633,Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6857 u4 4) u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4523 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5246,Z1375,Z1375⟩,⟨Z2406,(R (R Z5742 u38 38) u102 102),Z2406,Z2406⟩,⟨Z3521,(R Z7073 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z685,(R Z4916 u84 84),Z685,Z685⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5445 u100 100) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2611 u118 118),(R (R Z5998 u4 4) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,(R Z7522 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z887,Z5020,Z887,Z887⟩,⟨(R u7 Z1995 7),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z6781 u4 4) u68 68) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4348,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z5665 u100 100),Z2254,Z2254⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z481 76),(R Z4555 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),(R (R Z5266 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2451,Z5774,Z2451,Z2451⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z4958,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z935,Z5056,Z935,Z935⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5559 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6798 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4160 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z5095 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2143,(R Z5593 u100 100),Z2143,Z2143⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6822 u4 4) u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5192 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2330,(R Z5693 u100 100),Z2330,Z2330⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z4624,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1563,Z5297,Z1563,Z1563⟩,⟨(R (R Z2503 u80 80) u128 128),Z5818,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3619,(R Z7356 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R Z4982 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6740 u4 4) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3860,(R Z7741 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R Z5117 u84 84),Z1104,Z1104⟩,⟨Z2180,Z5616,Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4490 u100 100),Z387,Z387⟩,⟨Z1358,(R (R Z5226 u93 93) u107 107),Z1358,Z1358⟩,⟨(R u62 Z2367 62),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,(R Z6998 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z653,Z4692,Z653,Z653⟩,⟨Z1604,(R Z5431 u100 100),Z1604,Z1604⟩,⟨Z2560,(R (R Z5954 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3707,(R Z7458 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z859,(R (R (R Z5003 u38 38) u102 102) u107 107),Z859,Z859⟩,⟨(R Z1897 u53 53),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6761 u4 4) u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3882,Z7808,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4328 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z5645,Z2210,Z2210⟩,⟨Z3317,(R (R Z6862 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z440,(R (R Z4528 u38 38) u102 102),Z440,Z440⟩,⟨Z1379,(R Z5250 u100 100),Z1379,Z1379⟩,⟨Z2413,(R Z5753 u107 107),Z2413,Z2413⟩,⟨Z3530,(R Z7173 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z696,(R Z4925 u100 100),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5449 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R (R Z6014 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3756,(R Z7527 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5027 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5543 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R (R (R Z6785 u4 4) u68 68) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),(R Z5671 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3376,(R Z6917 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z512,Z4564,Z512,Z512⟩,⟨(R Z1469 u30 30),Z5270,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2455,Z5788,Z2455,Z2455⟩,⟨Z3574,(R Z7298 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),Z4964,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,Z5472,Z1715,Z1715⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6720 u4 4) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3789,(R Z7689 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5061 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2076 120),(R Z5565 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3021 57),(R (R Z6802 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5101 u84 84),Z1079,Z1079⟩,⟨(R Z2157 u58 58),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u116 Z3105 116),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4434 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5211 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2339,Z2339⟩,⟨Z3446,Z6950,Z3446,Z3446⟩⟩,⟨⟨Z615,Z4649,Z615,Z615⟩,⟨Z1579,Z5305,Z1579,Z1579⟩,⟨Z2507,Z5827,Z2507,Z2507⟩,⟨Z3647,Z7367,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z5508,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z6745 u4 4) u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3864,(R Z7750 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5121 u84 84),Z1110,Z1110⟩,⟨Z2187,(R Z5623 u107 107),Z2187,Z2187⟩,⟨Z3231,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4511 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5230 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z5730 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩,⟨⟨Z663,(R Z4908 u84 84),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z5966 u4 4) u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5007 u38 38) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1919 u102 102),(R (R Z5527 u93 93) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2938 57),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3903 u84 84),Z7834,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),Z2242,Z2242⟩,⟨Z3323,(R (R Z6868 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4535 u38 38) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1388,(R Z5256 u100 100),Z1388,Z1388⟩,⟨Z2431,(R Z5760 u107 107),Z2431,Z2431⟩,⟨Z3545,(R Z7189 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z702 u80 80),Z4935,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2638 u52 52),(R Z6363 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3762,Z7548,Z3762,Z3762⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5034,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5549 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R (R (R Z6789 u4 4) u68 68) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R Z5166 u84 84),Z1193,Z1193⟩,⟨Z2295,(R (R Z5675 u100 100) u107 107),Z2295,Z2295⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z519,Z4587,Z519,Z519⟩,⟨(R u126 Z1541 126),(R Z5277 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,(R Z5794 u107 107),Z2463,Z2463⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5476 u107 107),Z1746,Z1746⟩,⟨(R u117 Z2758 117),(R (R Z6725 u4 4) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3824,(R Z7694 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z969,(R Z5065 u84 84),Z969,Z969⟩,⟨(R u57 Z2089 57),(R Z5571 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4142 u84 84) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5072 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z5586 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R (R Z6813 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4392 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5173 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2319,(R Z5682 u100 100),Z2319,Z2319⟩,⟨Z3413,Z6928,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z576 76),(R Z4599 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,(R Z5284 u107 107),Z1554,Z1554⟩,⟨(R Z2479 u64 64),(R Z5801 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3596,Z7334,Z3596,Z3596⟩⟩,⟨⟨Z768,(R Z4973 u93 93),Z768,Z768⟩,⟨(R Z1762 u100 100),Z5483,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6732 u4 4) u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3837,(R Z7733 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,(R Z4187 u84 84),Z35,Z35⟩,⟨Z1092,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1092,Z1092⟩,⟨Z2164,(R (R Z5606 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6834 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5217,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2347 u125 125),(R (R Z5715 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,Z6975,Z3454,Z3454⟩⟩,⟨⟨Z632,Z4656,Z632,Z632⟩,⟨Z1589,(R (R Z5422 u93 93) u107 107),Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z7416 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R Z4994 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5513 u93 93),Z1820,Z1820⟩,⟨(R u120 Z2860 120),(R (R Z6751 u4 4) u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3875,Z7771,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4229,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5128 u84 84) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2198,Z5630,Z2198,Z2198⟩,⟨Z3254,(R (R Z6853 u4 4) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5240,Z1372,Z1372⟩,⟨Z2402,(R (R Z5737 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3515,Z7064,Z3515,Z3515⟩⟩,⟨⟨(R Z678 u30 30),(R Z4913 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1637,Z5442,Z1637,Z1637⟩,⟨(R u116 Z2589 116),(R (R Z5986 u4 4) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3721,(R Z7512 u28 28),Z3721,Z3721⟩⟩,⟨⟨(R u26 Z881 26),Z5015,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1990 7),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R (R Z6778 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3947⟩⟩,⟨⟨⟨Z287,Z4344,Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5149 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R (R (R Z5661 u38 38) u100 100) u102 102),Z2248,Z2248⟩,⟨Z3333,(R (R Z6878 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z473,(R (R Z4551 u38 38) u102 102),Z473,Z473⟩,⟨Z1393,(R (R Z5261 u38 38) u102 102),Z1393,Z1393⟩,⟨(R Z2448 u107 107),Z5768,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3563,Z7245,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4955 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z5462 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),(R (R Z6713 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z926,Z5046,Z926,Z926⟩,⟨Z2030,(R (R Z5554 u93 93) u107 107),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6795 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),(R Z5590 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R (R Z6818 u4 4) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4399 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5182 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2323,(R Z5688 u100 100),Z2323,Z2323⟩,⟨Z3425,(R Z6937 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4618 u107 107),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1559,Z5292,Z1559,Z1559⟩,⟨Z2485,(R Z5810 u107 107),Z2485,Z2485⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩,⟨⟨(R Z779 u12 12),(R Z4979 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1768,Z5489,Z1768,Z1768⟩,⟨Z2825,(R (R Z6737 u4 4) u68 68),Z2825,Z2825⟩,⟨Z3854,(R Z7737 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4206 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R Z5114 u84 84) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2173,Z5610,Z2173,Z2173⟩,⟨(R u62 Z3191 62),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4478 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5223 u93 93) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2358 62),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,(R Z6992 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),Z4672,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1601 u93 93),(R Z5426 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,(R (R Z7446 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z5000 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5519 u93 93),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u117 Z2866 117),(R (R Z6757 u4 4) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3879,Z7788,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5132 u84 84) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6858 u4 4) u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4524 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R (R Z5247 u38 38) u100 100) u102 102),Z1376,Z1376⟩,⟨Z2407,(R (R Z5745 u38 38) u102 102),Z2407,Z2407⟩,⟨Z3522,(R Z7075 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z686,(R Z4919 u84 84),Z686,Z686⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5446 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2613,(R (R Z6002 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3737,(R Z7523 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z897,(R Z5021 u107 107),Z897,Z897⟩,⟨(R u7 Z1996 7),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4055⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4350,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R Z5666 u100 100),Z2256,Z2256⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z4556 u107 107),Z484,Z484⟩,⟨(R u76 Z1439 76),(R (R Z5267 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2452 u107 107),Z5777,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3569,Z7283,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z4959,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨Z2665,(R (R Z6717 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3784,(R Z7648 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z938,(R Z5058 u84 84),Z938,Z938⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5560 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3018,(R (R Z6799 u4 4) u68 68),Z3018,Z3018⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),(R Z5096 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2145,(R Z5596 u100 100),Z2145,Z2145⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6823 u4 4) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4425 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5208 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2332,(R Z5696 u100 100),Z2332,Z2332⟩,⟨Z3441,Z6947,Z3441,Z3441⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z4644,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1566,Z5298,Z1566,Z1566⟩,⟨(R (R Z2504 u80 80) u128 128),Z5821,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3620,(R Z7359 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z784 u12 12),Z4984,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1776,Z5498,Z1776,Z1776⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6741 u4 4) u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3861,(R Z7743 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4218 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5118 u84 84) u107 107),Z1105,Z1105⟩,⟨Z2183,(R Z5617 u107 107),Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4494 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R Z5227 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2377 126),(R (R Z5725 u38 38) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3473,Z7002,Z3473,Z3473⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨(R Z1605 u93 93),(R (R Z5432 u38 38) u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2566,(R (R Z5958 u4 4) u68 68),Z2566,Z2566⟩,⟨Z3708,(R Z7483 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z864,(R (R Z5004 u38 38) u102 102),Z864,Z864⟩,⟨(R u117 Z1909 117),(R (R Z5524 u93 93) u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6763 u4 4) u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3883,Z7818,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4331,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z5646,Z2212,Z2212⟩,⟨Z3318,(R (R Z6864 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4530 u38 38) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1381,(R Z5251 u100 100),Z1381,Z1381⟩,⟨Z2418,(R Z5754 u107 107),Z2418,Z2418⟩,⟨Z3531,Z7176,Z3531,Z3531⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4926 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5452 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R (R Z6018 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,(R Z7528 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z913 u84 84),Z5029,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5544 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R (R (R Z6786 u4 4) u68 68) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4374 u93 93) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2284 76),(R (R Z5672 u100 100) u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3378,Z6918,Z3378,Z3378⟩⟩,⟨⟨(R Z514 u12 12),Z4567,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1470 u30 30),Z5271,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2458,(R Z5789 u107 107),Z2458,Z2458⟩,⟨Z3575,(R Z7300 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),Z4965,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5473 u107 107),Z1720,Z1720⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3792,(R Z7690 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5566 u93 93),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z6803 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5102 u84 84) u93 93),Z1082,Z1082⟩,⟨(R Z2159 u58 58),(R (R Z5600 u38 38) u102 102),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u116 Z3106 116),(R (R Z6830 u4 4) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z334,(R Z4435 u107 107),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5212,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2342 u125 125),(R (R Z5709 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩,⟨⟨Z618,Z4650,Z618,Z618⟩,⟨Z1584,Z5312,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z5830,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z7379,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),Z4990,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5509 u93 93) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z6747 u4 4) u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3866,(R Z7751 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4224,Z88,Z88⟩,⟨Z1113,(R Z5122 u84 84),Z1113,Z1113⟩,⟨Z2188,(R Z5624 u107 107),Z2188,Z2188⟩,⟨(R Z3232 u64 64),(R (R Z6848 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4514 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1366 u28 28),(R Z5233 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z5731 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩,⟨⟨Z665,(R (R Z4909 u84 84) u100 100),Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R (R Z5970 u4 4) u68 68) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5010 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1977,(R (R Z5530 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z6771 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3915,Z7845,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z247,Z4339,Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,(R (R (R Z5655 u38 38) u100 100) u102 102),Z2243,Z2243⟩,⟨Z3324,(R (R Z6869 u4 4) u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4546 u38 38) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1389,(R Z5257 u100 100),Z1389,Z1389⟩,⟨Z2435,Z5762,Z2435,Z2435⟩,⟨Z3546,(R Z7193 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z703,Z4936,Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5456 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z6490,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,Z7561,Z3763,Z3763⟩⟩,⟨⟨Z917,Z5036,Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z5550 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z6790 u4 4) u68 68) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1199,(R Z5167 u84 84),Z1199,Z1199⟩,⟨Z2308,(R (R Z5678 u100 100) u107 107),Z2308,Z2308⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),(R Z4590 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),(R Z5278 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2467,(R Z5795 u107 107),Z2467,Z2467⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R Z4969 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5479 u107 107),Z1758,Z1758⟩,⟨(R u117 Z2761 117),(R (R Z6726 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3825,Z7705,Z3825,Z3825⟩⟩,⟨⟨Z971,(R Z5066 u84 84),Z971,Z971⟩,⟨(R u57 Z2091 57),(R Z5572 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),(R (R Z6809 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4130 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31887 ok31887)
