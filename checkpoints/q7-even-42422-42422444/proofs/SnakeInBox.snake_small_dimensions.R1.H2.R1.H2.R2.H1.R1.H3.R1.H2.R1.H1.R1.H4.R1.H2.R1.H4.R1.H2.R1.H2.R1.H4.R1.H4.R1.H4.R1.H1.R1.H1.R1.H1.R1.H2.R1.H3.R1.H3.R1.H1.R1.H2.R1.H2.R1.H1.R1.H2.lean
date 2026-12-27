import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889888475185176) (lf 81369766215700) (lf 57349)) (node (lf 88858040197222780681601030) (lf 126450682724392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153092) (lf 136347495432250) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007667) (lf 1103472078591655956) (lf 1007667) (lf 1007667))) (node (node (lf 110511187435657) (lf 4295442443) (lf 891802892078989348) (lf 110511187435657)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 116556688949312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105533) (lf 1130511269615927332) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 900819985864507444) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 1008918473831350348) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1130525565012131902) (lf 3211559) (lf 3211559))) (node (node (lf 172045) (lf 981868287690752024) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 100059853570102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846534) (lf 16845283350) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178841) (lf 7010555456314998652936) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597573) (lf 116557561364520) (lf 828759098391920660) (lf 1597573)) (node (lf 3288670247) (lf 109955995090984) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 981901273039798330) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 137998642118676) (lf 2056371) (lf 2056371))) (node (node (lf 24740152582149) (lf 109960491499584) (lf 8781559997477323096102) (lf 24740152582149)) (node (lf 16040452267) (lf 981879282806980652) (lf 16040452267) (lf 16040452267)) (node (lf 135254830104774) (lf 136347495776320) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105593) (lf 1103489671985922086) (lf 2105593) (lf 2105593))) (node (node (lf 3556941829) (lf 123154631311456) (lf 3556941829) (lf 3556941829)) (node (lf 69823350956063) (lf 8456192052) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 8412724220483030745172) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 138002265997386) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 8486403077401597247512) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 1035927976698970166) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621351947657871400) (lf 1103472077786349576) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3506533) (lf 666609712141336588) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 104465953177622) (lf 4630585349)) (node (lf 783720904639398026) (lf 136347495432232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695949) (lf 1035953265466703930) (lf 1695949) (lf 1695949)) (node (lf 8121147447) (lf 138002265882646) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 9060728896) (lf 122058139484248) (lf 647215)) (node (lf 3691421747) (lf 8265042159511796252716) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 9150539933640156676168) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 1130512369530224682) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 126453166358630) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 109959619084340) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 8486511200076538052698) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 7231790284410349322248) (lf 3162431) (lf 3162431))) (node (node (lf 3422904355) (lf 981868290106933272) (lf 3422904355) (lf 3422904355)) (node (lf 4899528713) (lf 8265096208204882935862) (lf 4899528713) (lf 4899528713)) (node (lf 7315693645) (lf 1130514566271811592) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 76971719704588) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 125353386082356) (lf 101165405241370) (lf 1105927)) (node (lf 97318390292621) (lf 1117004865827602472) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 109958276907072) (lf 1745107) (lf 1745107)) (node (lf 140754200461496) (lf 1130514567479771162) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7600842271574581133446) (lf 981896878281670732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161687) (lf 8412697176895033917484) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224362949183415074970) (lf 1035937872572366920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 134702926594110) (lf 3277079) (lf 3277079))) (node (node (lf 3959644179) (lf 83566776451096) (lf 3959644179) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 1035947767908483124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024039) (lf 9150621011627589025888) (lf 6913024039) (lf 6913024039)) (node (lf 3227975) (lf 6272631650169745866760) (lf 3227975) (lf 3227975))) (node (node (lf 55528357437477) (lf 981879282806915112) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 1026920777712959542) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 1130494775330652172) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473789) (lf 765688908372852748) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 7010456383720266088468) (lf 548869)) (node (lf 88859811120685952352403462) (lf 100059450884136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 981894675969933370) (lf 13758980293) (lf 13758980293)) (node (lf 111830139851395718072385586) (lf 1103475377126588436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900803497552822404) (lf 116557561364538) (lf 828759099599880230) (lf 900803497552822404)) (node (lf 3154468903) (lf 1117018059967332392) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364932) (lf 1117012562409111616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 1130514568150859812) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 1008926172627337306) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115739) (lf 100062672109620) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1026932872340865100) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1130514570298343492) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 900803493190172696) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1008906378532044854) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 138000521404464) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 101164197281800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 125351036780555) (lf 891813891221798932) (lf 1597575)) (node (lf 2751766537) (lf 125351036928040) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 1117009263874179130) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 134701180551190) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 116553870213131) (lf 855785096081817648) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 94566456131628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865737) (lf 8043699260418551283784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 1103492970520854566) (lf 3195139) (lf 3195139))) (node (node (lf 83572884127876) (lf 123154631475296) (lf 83572884127876) (lf 83572884127876)) (node (lf 96114251527134608856825886) (lf 119852807749684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348696) (lf 1008922873220038740) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506485) (lf 134706147213400) (lf 3506485) (lf 3506485))) (node (node (lf 794655) (lf 7822338305145354944536) (lf 794655) (lf 794655)) (node (lf 12027736546106338197510) (lf 7527172402059630149686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930564976683) (lf 1103475376321282056) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 6272559594774731063308) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 7305649328194964455450) (lf 4630683653)) (node (lf 1417261) (lf 981894675969933352) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 126450951569466) (lf 1679561) (lf 1679561)) (node (lf 16712130791) (lf 138004682096662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 981894679258415176) (lf 7453376426261984362564) (lf 1302673)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 8486484168583169130568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 136348502573176) (lf 5972893719) (lf 5972893719)) (node (lf 6644359235) (lf 112157300195380) (lf 6644359235) (lf 6644359235)) (node (lf 7315693637) (lf 8486529214475047567450) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8191020976244990836744) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 1008889887871205400) (lf 12013838499) (lf 12013838499)) (node (lf 5973286921) (lf 9150539923744552026166) (lf 5973286921) (lf 5973286921)) (node (lf 1941709) (lf 1103512759717183496) (lf 1941709) (lf 1941709)) (node (lf 3375481) (lf 828747003226963980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 136347495333899) (lf 7453376403172240179226) (lf 581639)) (node (lf 103915728511141) (lf 116555346772008) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 981896874993221696) (lf 1794259) (lf 1794259)) (node (lf 1007707) (lf 1130525562596212762) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 112159515033676) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 109959619362888) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 138001998348358) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 1008889885857579032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 1117015861346893920) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 6272640657369000624136) (lf 3195211) (lf 3195211))) (node (node (lf 88253503491431971867082756) (lf 94565113888808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 9150620988537844842550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1130507969470382092) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 9060122664) (lf 8781343814799604269076) (lf 286739)) (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480325) (lf 109959619084346) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 101165002874900) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 126453166161978) (lf 891813892429758502) (lf 221195)) (node (lf 7449468967) (lf 126452293746728) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653250196) (lf 1117015860944044096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975227999) (lf 1130534359360454692) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013756563) (lf 1035947770391609434) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 109955995090996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 9150621000632472748108) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 1103512763743715396) (lf 3260715) (lf 3260715))) (node (node (lf 778271) (lf 1026904284635594776) (lf 778271) (lf 778271)) (node (lf 8412670172896167502018) (lf 1116992771199549494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040425) (lf 138004682154094) (lf 6913040425) (lf 6913040425)) (node (lf 3277151) (lf 8781505937789120135176) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 882786896731209748) (lf 1335443)) (node (lf 58827831894059) (lf 8456192040) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 119853881704506) (lf 1958095) (lf 1958095)) (node (lf 958549) (lf 134701985955862) (lf 958549) (lf 958549))) (node (node (lf 918828891648401546) (lf 125353654517824) (lf 909831590682116158) (lf 918828891648401546)) (node (lf 91880723694654925561987088) (lf 9150404810258172526636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287234073) (lf 918844282260521032) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 1130525563401519142) (lf 3260675) (lf 3260675))) (node (node (lf 116558434312324) (lf 1117018059967332363) (lf 116558434312324) (lf 116558434312324)) (node (lf 12819284142) (lf 136347495432244) (lf 12819284142) (lf 12819284142)) (node (lf 1859683) (lf 1026937271729553492) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 630578716099051528) (lf 3424567) (lf 3424567))) (node (node (lf 794641) (lf 8265096191712208519192) (lf 794641) (lf 794641)) (node (lf 15503843527) (lf 8486403093894271664182) (lf 15503843527) (lf 15503843527)) (node (lf 58830516477995) (lf 134702523547656) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539307) (lf 7231790286609372577804) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 9328656436) (lf 747682206444732442) (lf 11074084997)) (node (lf 24741897609229) (lf 109958276907048) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843401) (lf 8456585274) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 1130496975293464602) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1035937874518523976) (lf 999906875724726340) (lf 1433739)) (node (lf 1387172460461703188) (lf 8486421102795223040044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825607806998102042) (lf 8486511190180933402696) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 1130507971886301232) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 918817891967893528) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1035947769519194202) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 882780298318888968) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 83571340296216) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 981884781439172662) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 666609718919331852) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 693631314334793740) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 1071941381092212762) (lf 1122313)) (node (lf 103915460010125) (lf 1026940568519524392) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1117004865827602496) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 1103475378200330276) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1026915281496997932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 954875278302806092) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 138003608961118) (lf 3391773) (lf 3391773))) (node (node (lf 119857371897994) (lf 1116976278525083672) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926681079912863791333380) (lf 123153758814260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427854647335) (lf 1117018059967381604) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457357) (lf 7305658325498614562824) (lf 3457357) (lf 3457357))) (node (node (lf 94569074278532) (lf 3892740136) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 109955995140154) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958065) (lf 1130512367516958732) (lf 1958065) (lf 1958065)) (node (lf 3539327) (lf 7305793435686459179020) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 9328656424) (lf 747678907909849108) (lf 1106053)) (node (lf 26940786663461) (lf 100062672109608) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1035940071326974010) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 1130512368053829652) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 136348770959418) (lf 1071957877524906022) (lf 1269899)) (node (lf 12819243183) (lf 819749693805723692) (lf 12819243183) (lf 12819243183)) (node (lf 14899888326) (lf 1117018059967332416) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544902529118) (lf 1130500274633703462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3556941843) (lf 119856096591962) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 125351036928052) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8265123246295321624660) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 1130525565549002822) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 83571339952152) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 954863182198341686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121000009) (lf 134699301388296) (lf 8121000009) (lf 8121000009)) (node (lf 3514795) (lf 8781541966586139164680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 136348502523944) (lf 855768595756695574) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 123151745286184) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1035951066443415610) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 138001460477974) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 9329000512) (lf 107764488273988) (lf 385041)) (node (lf 11879702701) (lf 1026915279751872556) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987481624) (lf 8265096218100487585864) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3547567) (lf 134702523826218) (lf 3547567) (lf 3547567))) (node (node (lf 10256632912558071889926) (lf 1117019160485757030) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015575691422) (lf 1026930672914726964) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 1117009263874359380) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 630578720528236552) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 8265060179407863906358) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1103489669972656136) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 8191020978444014092300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 119856096297012) (lf 792718202718519322) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1008918473160097832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 981894675969933376) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1130507970409906202) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 1117002667811340360) (lf 1071965570348023878) (lf 1695879)) (node (lf 34638307680295) (lf 8265096202707324796972) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 134701986283568) (lf 3326223) (lf 3326223))) (node (node (lf 101165338624136) (lf 83569997578264) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 8486529217773582450784) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227973) (lf 6051225685288554807304) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 8486511180285328752694) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324303) (lf 1130488178260787212) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375485) (lf 738667310608580620) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869319544422404) (lf 1116992772206690358) (lf 828759099465662500) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 119855223881768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1026937269984591936) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 134702523777060) (lf 2056413) (lf 2056413))) (node (node (lf 1187977) (lf 1035944469373550603) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161190) (lf 94566456573996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761933) (lf 8486484170782192386124) (lf 761933) (lf 761933)) (node (lf 3244321) (lf 1130512370872401982) (lf 3244321) (lf 3244321))) (node (node (lf 221197) (lf 819738703521300504) (lf 221197) (lf 221197)) (node (lf 117111747289283) (lf 1117019159478976564) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 126452293779558) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7010528434717234380808) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 116553870114856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 123151745286202) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 1103512759985618956) (lf 1007735) (lf 1007735)) (node (lf 83572212318232) (lf 909804096448970764) (lf 83572212318232) (lf 83572212318232)))))) (node (node (node (node (node (lf 90117) (lf 1026904286984699928) (lf 6125012668180596998164) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7113965608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 8456241210) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 811091) (lf 1130493676355878932) (lf 811091) (lf 811091))) (node (node (lf 684626317392527492) (lf 9328656442) (lf 999889283538681892) (lf 684626317392527492)) (node (lf 3288719399) (lf 123153758814248) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 1008926169741606976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007277) (lf 1103490771363348516) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 1117009265149542484) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 981884780365135924) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 1130534361105285182) (lf 3227943) (lf 3227943))) (node (node (lf 761877) (lf 83569997725720) (lf 761877) (lf 761877)) (node (lf 125908377215173) (lf 900819985864540214) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 137999716098084) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211609) (lf 7305703361494888349704) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138823) (lf 119856096297000) (lf 792714904183635988) (lf 1138823)) (node (lf 2751782921) (lf 116553870164008) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 1008922871206674490) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130525562193559572) (lf 1859795) (lf 1859795))) (node (node (lf 5167489029) (lf 112159514787904) (lf 855785095679164458) (lf 5167489029)) (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 8456585280) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 1130511269750145062) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704687637) (lf 1117015861950873696) (lf 5704687637) (lf 5704687637)) (node (lf 34638576148527) (lf 109955995140148) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 8486511196778003169364) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 1130525565817438282) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 900803495471939608) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 100062672191542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 1130493675550572552) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 5682263784414951669772) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 918828891312324652) (lf 111063023042582) (lf 2483134469)) (node (lf 95669055742090) (lf 8456241192) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695945) (lf 125351439925306) (lf 1695945) (lf 1695945)) (node (lf 8523800679) (lf 16442392598) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 8456241163) (lf 130854232637528) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 8412616112101741101100) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 954873080621727816) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 1130514568553513002) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 136347495776267) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 981896874993221684) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1008926170412744794) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 7305577260705321746440) (lf 3244351) (lf 3244351))) (node (node (lf 6644129827) (lf 8486511163792654336024) (lf 6644129827) (lf 6644129827)) (node (lf 5973286981) (lf 8412670160794827784246) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 134699301928968) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 6051225687487578062860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 125353654517812) (lf 7453340374375221149722) (lf 73735)) (node (lf 103915460059301) (lf 1008922871206674472) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 1117002666804314176) (lf 14698586323) (lf 14698586323)) (node (lf 2056315) (lf 84670247796762) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1026932874555457612) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 9150620998433449492552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 138001461477438) (lf 3293463) (lf 3293463))) (node (node (lf 6107127827) (lf 83567179104280) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 119853881704500) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1035951068054077536) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 828752500516749320) (lf 3260743) (lf 3260743))) (node (node (lf 29139809902597) (lf 1008900880973791272) (lf 29139809902597) (lf 29139809902597)) (node (lf 99739700883462732043010058) (lf 9150611981338590085174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1130496974353940492) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506557) (lf 8191120057635816423436) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 94560953106439) (lf 7305604288900155785236) (lf 155659)) (node (lf 127005875298467) (lf 100059853537320) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 1008916274136809530) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 1130496974890811412) (lf 2023669) (lf 2023669))) (node (node (lf 900803498022609030) (lf 119856096297018) (lf 7010555472807673069606) (lf 900803498022609030)) (node (lf 4228243499) (lf 125352782102568) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364884) (lf 119855223881792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941693) (lf 134701180977188) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1116992771199516724) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 9150611993433217990732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 134703328460868) (lf 3162411) (lf 3162411))) (node (node (lf 253979) (lf 954846689523925016) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 1026920777309962294) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 138001460928574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7305766411889671651336) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 909828289731313684) (lf 1204363)) (node (lf 3288670217) (lf 126450682773544) (lf 3288670217) (lf 3288670217)) (node (lf 1695947) (lf 116556688949306) (lf 1695947) (lf 1695947)) (node (lf 2007157) (lf 137999715434518) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 116557561364544) (lf 101166881636400) (lf 774698310208405636)) (node (lf 1450033) (lf 819749694074175532) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 8265060189303468556360) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1130514568285077542) (lf 3219847) (lf 3219847))) (node (node (lf 116558434312338) (lf 1035953267681312868) (lf 116558434312338) (lf 116558434312338)) (node (lf 96114251527134608588390430) (lf 123151745286196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321437) (lf 8486529211176512684116) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 138004682096728) (lf 3522869) (lf 3522869))) (node (node (lf 532505) (lf 8412634115505134338072) (lf 532505) (lf 532505)) (node (lf 13490512067) (lf 7822320307239519846454) (lf 13490512067) (lf 13490512067)) (node (lf 61030076801099) (lf 1130496974085505032) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 6493920523659648335884) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 738675007189975066) (lf 4630814725)) (node (lf 26941055131685) (lf 1008916274136809512) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 1117019159478976570) (lf 1843405) (lf 1843405)) (node (lf 2040055) (lf 1103472078994309146) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 891820484265033796) (lf 1433745)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 9150566955237920948296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 1130534359763107882) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 136348771008632) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570650179) (lf 1117004865827602484) (lf 5570650179) (lf 5570650179)) (node (lf 7315693605) (lf 9150612001129799385178) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 693629111150755848) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 954863185017077814) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 1130534357481406472) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 7010456379322219577356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 136348770959412) (lf 891797394520850458) (lf 1122439)) (node (lf 97318390243469) (lf 1117009263874179112) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1008918473160097856) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 1130534358689366042) (lf 1007675) (lf 1007675))) (node (node (lf 139273) (lf 1117004867103031372) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 8486529189186280128556) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 1117002667207360584) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 16443179096) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 1026904284635496472) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 1035951066443415604) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 1035953265735155812) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 6494001586253917896712) (lf 3293515) (lf 3293515))) (node (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 1035927978309894198) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 1103489670241091596) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 882806691430170636) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 9328558120) (lf 828752501322055700) (lf 548883)) (node (lf 1035927981061849222) (lf 1008906378532012072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 954875276826345530) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 138001058529300) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 7114014727) (lf 909828290939273254) (lf 352267)) (node (lf 7449600047) (lf 136347495776296) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 123153758814272) (lf 14967005383) (lf 14967005383)) (node (lf 69826975227967) (lf 1103475378334548006) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161240211) (lf 119856096428122) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 116553870164020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424664121374) (lf 1117004865827848268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 1130534361507938372) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1035911484024553496) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 100064014319670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016393) (lf 1103458883646619656) (lf 8121016393) (lf 8121016393)) (node (lf 3318163) (lf 882780299661443080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 7113867271) (lf 891794095985967124) (lf 1597587)) (node (lf 58827831861283) (lf 109955995140136) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 1117012562409111610) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 138000520839190) (lf 958517) (lf 958517))) (node (node (lf 918828891447050372) (lf 126452897726528) (lf 104465953390654) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 94562295431212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 9150503904843137646664) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 1103512761730449446) (lf 3285391) (lf 3285391))) (node (node (lf 84022336846697872777953286) (lf 1117018061242564708) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819284126) (lf 8456241204) (lf 12819284126) (lf 12819284126)) (node (lf 6913040483) (lf 1035944469642133588) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 5682227753418909384712) (lf 3522871) (lf 3522871))) (node (node (lf 794689) (lf 8412670144302153367576) (lf 794689) (lf 794689)) (node (lf 8486430125394151096454) (lf 900819988146356278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609034) (lf 138001058430984) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162479) (lf 7305577262904345001996) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 109960491499572) (lf 7305676349792728727578) (lf 13221568645)) (node (lf 59926403964965) (lf 1117002666804314152) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646737) (lf 136347898544186) (lf 1646737) (lf 1646737)) (node (lf 2023607) (lf 1130500273828397082) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 1035937872303685643) (lf 1071964470836396100) (lf 1695883)) (node (lf 11363716796102272647188) (lf 918828889097732140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 1008916274808094792) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 1103489672657010736) (lf 3244303) (lf 3244303))) (node (node (lf 101165338624136) (lf 954846689523728408) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1117012562409242714) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 891787497707847688) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1116976278928293912) (lf 12013887651) (lf 12013887651)) (node (lf 110514207752328) (lf 9150566945342316298294) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 828752500785184780) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79790579942186610048679940) (lf 100059853537291) (lf 828753601907441700) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 1035947767908483112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 112158642372672) (lf 1744981) (lf 1744981)) (node (lf 1711434936395595868) (lf 1130496975964553252) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 1008922874092453972) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311026) (lf 1035922479409578028) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 794717) (lf 9150539935839179931724) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 138004682702958) (lf 3490077) (lf 3490077))) (node (node (lf 119857170497674) (lf 83571339853848) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926681115941660810297348) (lf 1035953265466703924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 125352782151780) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 7453232278088559411208) (lf 3490125) (lf 3490125))) (node (node (lf 125355869642914) (lf 4295393320) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 112155286831162) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941681) (lf 1130514566540247052) (lf 1941681) (lf 1941681)) (node (lf 83571943604235) (lf 7453376395475658784780) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1138821) (lf 109960223064104) (lf 828755799856988180) (lf 1138821)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 112157300195386) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 1103492969312894996) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 9060728890) (lf 7305793449980110340134) (lf 1400971)) (node (lf 16040468655) (lf 94561892728876) (lf 16040468655) (lf 16040468655)) (node (lf 16510599378) (lf 125352782102592) (lf 16510599378) (lf 16510599378)) (node (lf 14093884496544902529086) (lf 134702523793446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3556974613) (lf 1026943869403299936) (lf 3556974613) (lf 3556974613)) (node (lf 35738356244535) (lf 126450682773556) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 8412697198885266473044) (lf 15101321423) (lf 15101321423)) (node (lf 3211569) (lf 1103512763877933126) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 7822320290746845429784) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 981884780365217846) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8120999977) (lf 137997836271624) (lf 8120999977) (lf 8120999977)) (node (lf 3391845) (lf 909801897425715208) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 136348770959400) (lf 891797393312530454) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 125351036977192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 123152416636986) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 134703328296982) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 136348502523968) (lf 1071964475802632260) (lf 647185)) (node (lf 11879686289) (lf 1116987273641459756) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 8412670170690432434248) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 138001058709546) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856673923078) (lf 1117019159478976523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362592305) (lf 1035937872303685684) (lf 4362592305) (lf 4362592305)) (node (lf 15369789635) (lf 116556689129556) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 5682263782215928414216) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 954846692342661144) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8412634131997808754742) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 1130511267736879112) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 8781316788803793485836) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 123151745187847) (lf 855785094605422618) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1026932871938015272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 1008916274136809536) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477940) (lf 1103489671180615706) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1433759) (lf 1117002668079775816) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 8412670155297269645356) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675210) (lf 1026930673317609544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 138000521166896) (lf 3162391) (lf 3162391))) (node (node (lf 12349284488) (lf 1116976278524985368) (lf 12349284488) (lf 12349284488)) (node (lf 15235342531) (lf 116556688949300) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1026943867457142880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 7010456377123196321800) (lf 3342661) (lf 3342661))) (node (node (lf 29139809902627) (lf 94562295316520) (lf 29139809902627) (lf 29139809902627)) (node (lf 50032947060803) (lf 1008906379203444790) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 1103472078054785036) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391869) (lf 828753600296828940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605869320014209030) (lf 1116992772475125814) (lf 7453277329477995986980) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 1026943867054456872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 1035944469373550656) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 101166076616740) (lf 2056381) (lf 2056381))) (node (node (lf 1450129) (lf 1035944471856726100) (lf 1450129) (lf 1450129)) (node (lf 136901614297241) (lf 1116987274044571692) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 9150566957436944203852) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 1130514569895690302) (lf 3277089) (lf 3277089))) (node (node (lf 761883) (lf 83567179153432) (lf 761883) (lf 761883)) (node (lf 125907840311491) (lf 136347495776308) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1117019159881777254) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7305676339897124077576) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642884) (lf 119852807651368) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 125351036977210) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1130534357749841932) (lf 974931) (lf 974931)) (node (lf 900803497418096664) (lf 1071933684510818316) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 155653) (lf 1035911486239457304) (lf 6272586620770541846548) (lf 155653)) (node (lf 88859811120682653817520134) (lf 136347495333928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 918844280247222330) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 1103473178103300116) (lf 811059) (lf 811059))) (node (node (lf 7379382255801213173892) (lf 109960491499578) (lf 1071946878650351652) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1026940568519524416) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 1130512369127571492) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 116557561708628) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475160) (lf 1008906378532012084) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832804045) (lf 1008918475173527628) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1103490773510832196) (lf 3260711) (lf 3260711))) (node (node (lf 761869) (lf 1116976278525132824) (lf 761869) (lf 761869)) (node (lf 117111478853765) (lf 954863182198292534) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 137999850315814) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 792708307113869320) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 123154362794024) (lf 855785094202769428) (lf 1204359)) (node (lf 26940786647049) (lf 119852807700520) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1026937269984591930) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130534358286712852) (lf 1859763) (lf 1859763))) (node (node (lf 5167751181) (lf 116553870213127) (lf 882806693443436586) (lf 5167751181)) (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 136347898544192) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105569) (lf 1103490771497566246) (lf 2105569) (lf 2105569))) (node (node (lf 117108257235091) (lf 1117015860944044043) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705591) (lf 112155286831156) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1008922871877861460) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 1103512764146368586) (lf 3424565) (lf 3424565))) (node (node (lf 122058542669978) (lf 9150485864056349065240) (lf 122058542669978) (lf 122058542669978)) (node (lf 12027736542807803314182) (lf 1116992771199598646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084331) (lf 1103473177297993736) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309929) (lf 6051198665889813790732) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 12348751894) (lf 4630618117)) (node (lf 94569476931722) (lf 918844280247222312) (lf 94569476931722) (lf 94569476931722)) (node (lf 1843407) (lf 1117018059967332410) (lf 1843407) (lf 1843407)) (node (lf 8523800631) (lf 16845045782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 918844280247222279) (lf 882809986475393086) (lf 1187979)) (node (lf 3557187619) (lf 8486403088396713525292) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 8265123239698251857992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 134701583630378) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 136348770959466) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 1008918473160097844) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7453151213295266594824) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 1008889886529028120) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 8486457137089800208438) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 137997836812296) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 6125012663782550487052) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 126450682724363) (lf 855768597501820954) (lf 188423)) (node (lf 95119232770189) (lf 1026937269984591912) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 109959619084352) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 134700509888538) (lf 1040507) (lf 1040507))) (node (node (lf 1140957193) (lf 1035940071326973963) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 1035937873914544200) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 134703329247300) (lf 3326231) (lf 3326231))) (node (node (lf 6107389979) (lf 900803493190074392) (lf 6107389979) (lf 6107389979)) (node (lf 46734412128323) (lf 1117012562409111604) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927719) (lf 1117015860944126048) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 7010501413119470108680) (lf 3293511) (lf 3293511))) (node (node (lf 55528894308389) (lf 1026915279751708712) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1026920779055136822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 1130500272888872972) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539325) (lf 7305703363693911605260) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 7453178241490100633620) (lf 286731)) (node (lf 127005875364007) (lf 900819985864507432) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1026930672914726970) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 1103478675661520916) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 125353654517818) (lf 855785095410728998) (lf 1138699)) (node (lf 7449468971) (lf 126450951569448) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 1026943867054456896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 1130525563267301412) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 100064014286900) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 1026932873683042380) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 1103503967650562116) (lf 3195179) (lf 3195179))) (node (node (lf 253975) (lf 981868287690801176) (lf 253975) (lf 253975)) (node (lf 125907840311429) (lf 1035927976698921014) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121016421) (lf 138002266234954) (lf 8121016421) (lf 8121016421)) (node (lf 3490139) (lf 7453340364479616499720) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 101165002588180) (lf 1335435)) (node (lf 1400875) (lf 7114014760) (lf 1400875) (lf 1400875)) (node (lf 1695943) (lf 1008926169741606970) (lf 1695943) (lf 1695943)) (node (lf 991349) (lf 137999849668630) (lf 991349) (lf 991349))) (node (node (lf 918813498284261508) (lf 123151745286151) (lf 891809489148756016) (lf 918813498284261508)) (node (lf 35737416622121) (lf 7379517379178834346028) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 8412634141893413404744) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 134701315194918) (lf 3227907) (lf 3227907))) (node (node (lf 954846693886673028) (lf 1035953265466703883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251522628260181950494) (lf 125351036977204) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821471) (lf 1026937270387376212) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 1130534363252768862) (lf 3359031) (lf 3359031))) (node (node (lf 794649) (lf 9150503878454858579992) (lf 794649) (lf 794649)) (node (lf 15503794375) (lf 8265042165009354391606) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801067) (lf 1103478674856214536) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441003) (lf 828743704692031500) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 9328607284) (lf 828753601236353050) (lf 9463472261)) (node (lf 26941055131661) (lf 1026930672914726952) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173905) (lf 126452293746746) (lf 15101173905) (lf 15101173905)) (node (lf 16712130743) (lf 1130493676758532122) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 1026930672914726923) (lf 8191246189211708604484) (lf 1695889)) (node (lf 100067571941522) (lf 8265060173910305767468) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357895706) (lf 981894678385999944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 138001058758704) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 83567179005976) (lf 1677893641) (lf 1677893641)) (node (lf 6644392003) (lf 112158642372660) (lf 6644392003) (lf 6644392003)) (node (lf 6778560549) (lf 1035947768177016922) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 101164196741128) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 1026904286380720152) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 8265123229802647207990) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 666609718516678668) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 7305604284502109274124) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 9329164340) (lf 909811793030365210) (lf 1368199)) (node (lf 103915728511117) (lf 116556688949288) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 1026932871938015296) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 1103473179177041956) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 112159515197516) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 1026915280154820652) (lf 135802102669479) (lf 135802102669479)) (node (lf 761947) (lf 8265096220299510841420) (lf 761947) (lf 761947)) (node (lf 3293467) (lf 12349038680) (lf 3293467) (lf 3293467))) (node (node (lf 86871821664394) (lf 1035911484024455192) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 123152416636980) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780391) (lf 9150621013826612281444) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 828753600028393480) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 94566456066088) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 100064014712886) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105583) (lf 1130511268005314572) (lf 2105583) (lf 2105583)) (node (lf 3441023) (lf 101164465717260) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 9060171816) (lf 738671708655091732) (lf 548899)) (node (lf 1035927981531652230) (lf 1026920777309929512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738445) (lf 981896874993221690) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 1130507970007253012) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 9329000506) (lf 101166210547750) (lf 614411)) (node (lf 11879702699) (lf 8456585256) (lf 11879702699) (lf 11879702699)) (node (lf 16577716423) (lf 1035953265466703936) (lf 16577716423) (lf 16577716423)) (node (lf 69826975096895) (lf 1130496976098770982) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 945853788618653843) (lf 1117012563684425818) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11585104749883086422042) (lf 119852807700532) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 112158642618444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457325) (lf 1130514570432561222) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 83569997774872) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 900819985864589366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 1130480481410842632) (lf 8121016361) (lf 8121016361)) (node (lf 3408225) (lf 7453376393276635529224) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 7113867275) (lf 909808494495481876) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 116553870213160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 119855223881786) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 16443179030) (lf 2040053) (lf 2040053))) (node (node (lf 139271) (lf 126453166161984) (lf 1071961177267748926) (lf 139271)) (node (lf 11215908654132681342992) (lf 981879282807029804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 918844283602698312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 1130534359494672422) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 125353654730852) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819218590) (lf 954873077803057204) (lf 12819218590) (lf 12819218590)) (node (lf 7181475939) (lf 9150621005030519259220) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7010393326728413020168) (lf 3359035) (lf 3359035))) (node (node (lf 4362280977) (lf 8486457120597125791768) (lf 4362280977) (lf 4362280977)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 1103486371437723656) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211631) (lf 7453151215494289850380) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10000375941) (lf 112159514787892) (lf 765696604954247194) (lf 10000375941)) (node (lf 26941055082509) (lf 109959619084328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843345) (lf 918844280247222336) (lf 1843345) (lf 1843345)) (node (lf 2039929) (lf 134702523695130) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1035937874786959432) (lf 8781560015069509140550) (lf 1302663)) (node (lf 1387172460461588500) (lf 9150503889449974857772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 9150593976835685220424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1130512369932877872) (lf 3260687) (lf 3260687))) (node (node (lf 10268868744) (lf 1008889885857480728) (lf 10268868744) (lf 10268868744)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 119855224012890) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178821) (lf 909801896485765128) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 981884782781349942) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 137998104707084) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 1035927979182309430) (lf 6494019616045590200356) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 119853881704488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076869) (lf 981901273039798336) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105595) (lf 1103478676735262756) (lf 2105595) (lf 2105595))) (node (node (lf 1187981) (lf 1026937272601968724) (lf 1187981) (lf 1187981)) (node (lf 1107986675685277862) (lf 9150620983040286703660) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820749) (lf 954875279644983372) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1103489673596534846) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 819738698957897752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 1117018059967332404) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 1117018060370149476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 747672310840082440) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 109955995041832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 116553870213178) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105521) (lf 134699570364428) (lf 2105521) (lf 2105521)) (node (lf 136348770959367) (lf 891789697939456012) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 765693306419363860) (lf 1204357)) (node (lf 2751782949) (lf 100064014286888) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1117004865827602490) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130514567077117972) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 9329164346) (lf 7453376409769309945894) (lf 1663115)) (node (lf 11745452199) (lf 94562295382060) (lf 11745452199) (lf 11745452199)) (node (lf 16510501062) (lf 1117019159478976576) (lf 16510501062) (lf 16510501062)) (node (lf 14093884496544902398014) (lf 138001058676774) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704458261) (lf 1035951068658057312) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 7114014772) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321375) (lf 9150566961834990714964) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 1130534361642156102) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 8265042148516679974936) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1008906378532094006) (lf 1630279) (lf 1630279)) (node (lf 6778593321) (lf 1103466580228128776) (lf 6778593321) (lf 6778593321)) (node (lf 3424613) (lf 999873890375893000) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 8456044555) (lf 84668301131798) (lf 1409359877)) (node (lf 96218878664867) (lf 126450682822696) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 138001863180310) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 136347495432203) (lf 1071965575314260038) (lf 385055)) (node (lf 97318457409680) (lf 7527172396562072010796) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 8486457146985404858440) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1130507971483648042) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 109958276907060) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1117009264277127252) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 6124985639985762959368) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 981868288764755992) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 9150503894947532996662) (lf 5973286983) (lf 5973286983)) (node (lf 7315742797) (lf 1130512367248523272) (lf 7315742797) (lf 7315742797)) (node (lf 3342703) (lf 693631310174011404) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221666949) (lf 123151745187851) (lf 882806692369694746) (lf 13221666949)) (node (lf 97318390292645) (lf 1035940071326973992) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 1026930672914726976) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 1130511268944838682) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695903) (lf 109960491941960) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 954857686116761644) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 9150611991234194735176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 1130525564072607792) (lf 3211543) (lf 3211543))) (node (node (lf 101165338624136) (lf 8412490000317058220056) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161633475) (lf 1008926169741606964) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 9150612004428334268512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 7305604282303086018568) (lf 3162439) (lf 3162439))) (node (node (lf 55528088969251) (lf 918828887084204072) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291503) (lf 1130493675819008012) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 7305658327697637818380) (lf 3416479) (lf 3416479)))) (node (node (node (lf 84122371432581) (lf 4295442439) (lf 855785095276511268) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 1035951066443415592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 116555346772032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 1130507971080994852) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 116557293109332) (lf 1204243) (lf 1204243)) (node (lf 12416630936) (lf 100059450884148) (lf 12416630936) (lf 12416630936)) (node (lf 14832853205) (lf 981896877409255500) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 134702925807678) (lf 3195173) (lf 3195173))) (node (node (lf 1812111373) (lf 900803493190123544) (lf 1812111373) (lf 1812111373)) (node (lf 125908377182403) (lf 8456585268) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 136347898544234) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 765686709349597192) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 123151745187880) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 126450682822714) (lf 59928551710733) (lf 59928551710733)) (node (lf 974899) (lf 137998641578004) (lf 974899) (lf 974899)) (node (lf 918817895927611416) (lf 693635708220522516) (lf 918817895927611416) (lf 918817895927611416)))))) (node (node (node (node (node (lf 286725) (lf 1035911486507892760) (lf 828747003763834900) (lf 286725)) (node (lf 88859811120685952419553286) (lf 8456142888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285601103884) (lf 954873077803057210) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 112159514787898) (lf 828755801064947750) (lf 900799099506311300)) (node (lf 7449485359) (lf 125351439925288) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 119853881704512) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 1103492970386636836) (lf 2007229) (lf 2007229))) (node (node (lf 3422773267) (lf 1008926169741606919) (lf 3422773267) (lf 3422773267)) (node (lf 16644513944) (lf 1026920777309929524) (lf 16644513944) (lf 16644513944)) (node (lf 1008927827197329612) (lf 8486529206778466173004) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309863) (lf 1130512371275055172) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873453092876) (lf 83571339903000) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907571875973) (lf 981884780365168694) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 138000118751274) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 855785093397463048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 125353386082344) (lf 882806691967041556) (lf 1335431)) (node (lf 3288670245) (lf 123151745237032) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 116555346772026) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 137999044263958) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 116557292929088) (lf 891813892698193962) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1116987273641361452) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 7822338331533634011208) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 1130512369261789222) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 1117015862219309152) (lf 117108257235077) (lf 117108257235077)) (node (lf 96111964126363120197550110) (lf 116553870213172) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338137) (lf 9150593983432754987092) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 1130534361910591562) (lf 3473717) (lf 3473717))) (node (node (lf 532511) (lf 900803496814116888) (lf 532511) (lf 532511)) (node (lf 12027736546106405347334) (lf 100064014368822) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930565173291) (lf 1130494775062216712) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342697) (lf 6124985642184786214924) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 1026915282369413164) (lf 108857557303318) (lf 2483200005)) (node (lf 95668988559498) (lf 954873077803057192) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101173961) (lf 125352782102586) (lf 15101173961) (lf 15101173961)) (node (lf 7986798647) (lf 138003608223766) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 918844280247222283) (lf 891817185730150462) (lf 1187975)) (node (lf 3959873587) (lf 900814490588217388) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 8412697192288196706376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 138000118513706) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 9329164394) (lf 1677910025) (lf 1677910025)) (node (lf 5570617411) (lf 1026932871938015284) (lf 5570617411) (lf 5570617411)) (node (lf 7315693667) (lf 1008926171754922074) (lf 7315693667) (lf 7315693667)) (node (lf 3309887) (lf 666607517547266056) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 954863183674900534) (lf 4899512329) (lf 4899512329)) (node (lf 1941733) (lf 1130525561388253192) (lf 1941733) (lf 1941733)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 9329000500) (lf 7305793443383040573466) (lf 319495)) (node (lf 103915460059277) (lf 1035944469373550632) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 954875276826345536) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 137999044771866) (lf 1007723) (lf 1007723))) (node (node (lf 139277) (lf 1035940073810214988) (lf 139277) (lf 139277)) (node (lf 11437512780695877238806) (lf 1008900881645305900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 1117002666804592712) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 134703463465030) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 981868287690702872) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 119855223881780) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 123153758896224) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 738665111585325064) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1035927976967716918) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 134702523580428) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 792710506137124876) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548875) (lf 94567328481320) (lf 693635712381304852) (lf 548875)) (node (lf 819750800901554310) (lf 918834384642424872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738501) (lf 1117002666804314170) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 126450682773515) (lf 882806693175001126) (lf 106507)) (node (lf 4228243495) (lf 1117019159478976552) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1035951066443415616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445858999802391134396) (lf 1103512761596231716) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14161191059) (lf 1035947767908483083) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 4295442484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 1035940071595622476) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 1130525565414785092) (lf 3244331) (lf 3244331))) (node (node (lf 516127) (lf 1008889885857677336) (lf 516127) (lf 516127)) (node (lf 125908377182341) (lf 100062672142390) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040457) (lf 138003608412254) (lf 6913040457) (lf 6913040457)) (node (lf 3539291) (lf 855758701897170952) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 855765298966937620) (lf 1597579)) (node (lf 58827831877675) (lf 136347495383080) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1035947767908483130) (lf 1827023) (lf 1827023)) (node (lf 958565) (lf 138000118136854) (lf 958565) (lf 958565))) (node (node (lf 7527046280383705464964) (lf 123154631229504) (lf 891817192172601406) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 8412535047308448284716) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 8486421118188385828936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 137999850078246) (lf 3252619) (lf 3252619))) (node (node (lf 116558232961156) (lf 125353654567012) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015575691422) (lf 7114063924) (lf 105015575691422) (lf 105015575691422)) (node (lf 140752589668572) (lf 9150611997831264501844) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 5460866824533992112136) (lf 3408183) (lf 3408183))) (node (node (lf 532497) (lf 8043735262827291246616) (lf 532497) (lf 532497)) (node (lf 15503777987) (lf 8412616117599299239990) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1130500272620437512) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7010429357724455305228) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 9060220980) (lf 7305658335394219212826) (lf 10000343173)) (node (lf 59926672416811) (lf 1035937872303685672) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679505) (lf 136347495776314) (lf 1679505) (lf 1679505)) (node (lf 2023655) (lf 1130494776270176282) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 1026930675532202056) (lf 8781541999571487998020) (lf 1302667)) (node (lf 1387172460461703204) (lf 8412634126500250615852) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 8412724213885960978504) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 1103486374122078256) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 900803493189976088) (lf 5972893705) (lf 5972893705)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 9150621008329054142554) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 855758700152012808) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 1116976278525526040) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 8486484158687564480566) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 1103463281961631756) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 100059450884103) (lf 8191264180520473935898) (lf 1630343)) (node (lf 130304007577741) (lf 1008926169741606952) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 112157300195392) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 1130494776941264932) (lf 1007709) (lf 1007709))) (node (node (lf 401425) (lf 981901276328181844) (lf 401425) (lf 401425)) (node (lf 855785096552530086) (lf 9150611975841031946284) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510321749) (lf 8412670172889455689804) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 16845832280) (lf 3375389) (lf 3375389))) (node (node (lf 981871590588432522) (lf 83569997676568) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 1117015860944044084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1035953267077333092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 7010510420318724866056) (lf 3440973) (lf 3440973))) (node (node (lf 125905692565637) (lf 100059182432296) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1116992771602710582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248936113) (lf 1103490769752735756) (lf 17248936113) (lf 17248936113)) (node (lf 3506559) (lf 855760900920426508) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607272) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1035927976698888232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480269) (lf 1008918473160097850) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 1103489670777962516) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 136347495383051) (lf 999900283486847014) (lf 1155211)) (node (lf 11879702695) (lf 136347898544168) (lf 11879702695) (lf 11879702695)) (node (lf 135254830104774) (lf 125351439925312) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826438225983) (lf 1103478676869480486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 119855828156506) (lf 1220629) (lf 1220629)) (node (lf 1548460) (lf 123151745237044) (lf 1548460) (lf 1548460)) (node (lf 15101321435) (lf 1117004866230616140) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 134703462678598) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 1116976278525181976) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 918834384642506806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912811049) (lf 1103463281693196296) (lf 6912811049) (lf 6912811049)) (node (lf 3490145) (lf 891787498916200456) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 9329000488) (lf 1071938082557329428) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119852807749672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1026943867054456890) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 16845832214) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 9060565056) (lf 909834889216999492) (lf 253969)) (node (lf 11215908654132681310224) (lf 900814488306450476) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691792317210304249880) (lf 8043735289215570313288) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 1130500274902138922) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923090) (lf 126453166194790) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015575691422) (lf 1008916274136809524) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 1035944470984310868) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7305541231908302716936) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207314849808) (lf 954846691000483864) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 48933166964805) (lf 900819989488533558) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288167125515646877738) (lf 1130507969201946632) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244399) (lf 666609716570521612) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 116557292929076) (lf 8191120065332397817882) (lf 11074117765)) (node (lf 59926672416805) (lf 954875276826345512) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008919579920498832) (lf 954873077803057216) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147481) (lf 138001058578458) (lf 8121147481) (lf 8121147481))) (node (node (lf 1433735) (lf 109960491778120) (lf 999907975236354118) (lf 1433735)) (node (lf 1499191) (lf 918828890439909420) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1008916276150272072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 1130514568956166192) (lf 3293455) (lf 3293455))) (node (node (lf 12349284500) (lf 1035911484024356888) (lf 12349284500) (lf 12349284500)) (node (lf 13624729795) (lf 116555346772020) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1117012562812010586) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195205) (lf 74772696449032) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 8412724203990356328502) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 1103466580496564236) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 7453223273088327909388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 100064887128118) (lf 7453250307880231714852) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 1117012562409111592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076821) (lf 1008922871206674496) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056429) (lf 1130500274499485732) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287311014) (lf 1116987273641803820) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 761941) (lf 8412697194487219961932) (lf 761941) (lf 761941)) (node (lf 3178785) (lf 1130511271360757822) (lf 3178785) (lf 3178785))) (node (node (lf 221205) (lf 819738699360550936) (lf 221205) (lf 221205)) (node (lf 125907571876035) (lf 125352782102580) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 1117019159479009382) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 8781397851398063046664) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 112155286732840) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 119852807749690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753462198448) (lf 1130525561656688652) (lf 140753462198448) (lf 140753462198448)) (node (lf 83571943833624) (lf 8781541968785162420236) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1335429) (lf 112159514787880) (lf 8191120062033862934548) (lf 1335429)) (node (lf 26940786663433) (lf 4295442472) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 112158642372666) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 134700107235348) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 109960223064128) (lf 891803991590617126) (lf 1155085)) (node (lf 12819226795) (lf 900814488306352172) (lf 12819226795) (lf 12819226795)) (node (lf 16510599366) (lf 126452293746752) (lf 16510599366) (lf 16510599366)) (node (lf 14093884496544365527102) (lf 1130507971215212582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801155093) (lf 1035951066443415563) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956087) (lf 136347495383092) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070927) (lf 981901275455766612) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 134703731114058) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 8412616101106624823320) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1026920777310011446) (lf 56630151028807) (lf 56630151028807)) (node (lf 8120770601) (lf 1130488177992351752) (lf 8120770601) (lf 8120770601)) (node (lf 3457381) (lf 1071931485487562760) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 9329164328) (lf 101166210138134) (lf 2483101701)) (node (lf 783720904639398026) (lf 7114063912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190349) (lf 123153758814266) (lf 15101190349) (lf 15101190349)) (node (lf 8121147495) (lf 138001997414422) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 136348770959424) (lf 111063023157322) (lf 647199)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 954873079279550536) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 1130511270018580522) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 126452293746699) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 1117002666804314164) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8412724223781565628506) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 828743704423596040) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 9150566928849641881624) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 918834387998048310) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 1103492968507588616) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 891789696731103244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 123154631229492) (lf 891813891624452122) (lf 13221798021)) (node (lf 103915728511147) (lf 112157300195368) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586579) (lf 1035937872303685696) (lf 6107586579) (lf 6107586579)) (node (lf 136905708437688) (lf 1130512368456482842) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695919) (lf 954875280517398604) (lf 1695919) (lf 1695919)) (node (lf 65425170161703) (lf 9150539918246993887276) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029609626) (lf 1026930674659786824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 1130534360165761072) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1026940568519524404) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1026943868799320160) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 693629115311538184) (lf 3211591) (lf 3211591))) (node (node (lf 29140078370853) (lf 954857684640038952) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 1008906380545622070) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1103473177566429196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 747674509863337996) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187370117) (lf 9060220986) (lf 855774095059959844) (lf 110511187370117)) (node (lf 1433647) (lf 123152416636968) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1117009263874179136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105565) (lf 1103489671851704356) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 116557561544788) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 100059853537332) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 8412724216084984234060) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 138001460691006) (lf 3162407) (lf 3162407))) (node (node (lf 6241345549) (lf 954846689523875864) (lf 6241345549) (lf 6241345549)) (node (lf 117111747322053) (lf 136347898544180) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 137998105485324) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 828759097586614280) (lf 3539285) (lf 3539285))) (node (node (lf 56628540153895) (lf 125351036878888) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 7114063930) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007699) (lf 1130488178797658132) (lf 1007699) (lf 1007699)) (node (lf 954846692946640920) (lf 101165002047508) (lf 954846692946640920) (lf 954846692946640920)))))))
set_option maxRecDepth 524288 in
private def p37766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a406151d9851a0aca8ebc2a300da4756175820ea3a70a8c036820f05d63aea8e8c01f23a11bae3dc86eaa3a319ec33b82a3012e472413a91cd0155473e76682251b65473606483349d033a046d183bb1d09472e1178a310baa28aa8e4c1cd048d3bce19989e11de546ee1e58394a32b06f4049841308163c4c793804b0686005a8aec55f075127861758330866727847488eb5043a465419946b3853e0cd2199ceb522ba3b7c14c86b3066a0ccc8dd82611d960a24049806703463cb48c2919f81861b4c357870323911ace75a83332376457476f82611d960a244f08e91037645c40758dcb009a469c0cf8e491cd60414198806b00ce0b5c100870501061acc09f86e1026545764f08e911d6a06ec8dd8097066619ec33b82ab04ea0a7c1238031235239ac048919f01de45728cfc29f2376025c123802722e210748c280e103463cb28aec28300ce030c36986af06621c0c16b820093c346ec8b8833304ca09ac02b8ecb1dbe024c14089e101aa06240d1819f1e5a3924735918500ca03bc06186d30d5e1c0c8ae8eb5233e47268c991c785ae0cc28cfc21f1b96020c09f919ea2f30a8c19a49e1a2f2466473591bb066609947658e4903262782406c80d0dfd45e68cc8e6b23760ccc1358edf00ae45c48ae8eb5043e372c779806b010605448bc515d80da0a8c0e2915d041d47160c98132a3870a8c17a51c18d4e1b6c09a51bf8faa1bfa8dec06b010546ee6fd91bd033e46ea8dec333234e46e28ddc1791cd546e633d867704f209f404d829f236946de13e91b5838e091a8d7c7d50eb946ae3eb86d0a34f0a6419a433386663bca8cfc10500ca46ba8c4d18902f2025c6fd4333a34e0ccc76f833501920af2199c1fb1d960ccc1258e91049a37ec02b8097050219b48ca91ab1b9602ac064917702e20b5c1758e6b1c923ad408281bf233d46ce08291b1818646be36991ad8d5e1b7c09a51ab80ae025c07880aaa353067c8b151a7866607ec76580cb01a20a6476f824b049a3a446fd91a580ae02aa8cfc067028e087c099820123171b843dc8704a2bf04cc03988458db620363ea86bc866720341998334901b203442243338666457c15182991d6a3b7c10c81f31d21211633688450192067c8c541fb813607ea8b5c40b07e527864f080fd020a45aa4f0c06506620cd416b827f054604f475a86e3037e08044ecc6b50e0d2036336861f0c2a2032199c66d0c3e18544f08333101b068c0cf8f2d1cd61314793880ba24e1282199c9e913b2203c0fd8ecb046208cc8af83330b7614d4405880d0cda27844f6919506320cc419a82d705460a6475a8edf04021c0c35786d3233e468e07780c2a3430134041519f8cc646141ef869f0b6646763f587dd0f55466e38380c30d6a1b5a0fdc29f048507ce0f9801f03f546663369197813205c28cac18d1c91464e0df8200a3230ac48c7c0c30e3246363ea86cea31739ac8c4c17702f238946fd918780aa02aa8c2c66d084a10848c1cf1d224e3c9a8c0c0d501ae0ce28bfc2990bed457e8af8330a2fb45d4748517b8c3e44128bcc1771c4945de06480cb067145d60e2820e811301ac044517380da0a8c0e28210a2e303240658334a2df008401a81f0a2db014c87e516ba2c639aa8b4c0f1010d459e34d86bb8fce1aec8b2c7d90ce5458e3369161813205d28afd15d0cee187c30e86150c1a15542c190ff09392b8630f8615076610e424d4333a2920cc41998aef15c245761758ef295c319b45708aed0c3a18544ae91271e4e0f74567858315d6164c2238ac292bb187c30a849c86670cc433a86150c1a197479582fb12ba052472443318666036c198515b81ba0cd2399c63906fe141424446b98d721cca89fd13f0e6945660e781d10c51455e31e9142a2ab1f2c391c7dd0e45454e155833ca2a3194c8a7c6350d42196a8a6c1cb006d452e35d874aa2932b940d98ab8a28f191434e51458e961cb63f4872ca287199434e51418fce44fe3f48720a2270b44392c67322261c9232cc62d0cb11f163e286088ef31f3c3bc513d80b607d289dc78d0f321cf289cc7750f0f1fa43c351378c6a196a89ac7cf0e4944ce01880330a8508fe14f823ea2630a74120512f8c8a0c7c171512d803a00cc1c9512b80d603dc0415129821a04a2883c357220d449e04e843306ae0fda330c6a30cc14496094803103ed000600380010506080c891c2b322431bfc3ea8718a23f03240668522a23b192c32f47418faa1d0288dc06f0c9e0eca88cc763222f1ee437051158ce61e74889c7cf0fbd072e0e481cb0c511266327849900de10cc1d951118c96196a887c43d01c1443630b86230935442e31a8660a21301ac07b8086a20f027421983eea20b185424d449f893e186424c452d8a5a14ac34751039b8213146e351018936126432790fea1ef02741a890f6a1ff10b403783cb069e0eca87ec06b01f20f4404350fb80d610b41e783b2a1f301ac07c83d1010943de204842b07dd43d6339833d0fb61f743a650f389d619a41ee85bd21e31324877c6730f0e43b63f487d88f371f743cd425984b21c5633987150f7e1f82875c5030d1d43a633484eb07ba133a873c4e7099543963e490e38fd21f9a0b7c11302dd438631186190b0e1604152820ea1bf18b4320865888cf11942338036a1bb19ac163831b061d436e0e6829d042d) (ReplayFast.packedGroup 6 0x1c84306861d0cee452a3a5c4d10c1a187433186770662362c3a582c706221cd43f487211cd2452e5be82cf03b207942ab8d729cd3198c16383110e721f3c39884d1251608848974e218c820b8c110833c961314248bd4a03a3f21c3a41ac2ab0ba617da3a5c33109a2362c3318b0905860c4439a87e90e421d2c1678833844e0cf23e6c7cf0f99143636b80c289a328b454a84d1063a28fa268c50d09a220dc3368e27033e05c2286c4d10a1a25640a481411cce46a471047778fba1dda286c4d1147e0cc416b8a2d152a06343368a75106a188430a866310660cd413f82a305ea0bec94b8a9314061cd439f862d0c7a0b0c3f487530e421d2c3f882d1067a1a7407f80ef0a1920ce3368a75152a19e433a819f034639a4285852f14fd1f6631982c305a1134626882ab147e28b4331914b24dd134672c8d8b0cda29d43318ed109a2092493e8ebd049e4a5c39a87e90fb219cc27384eb14fe112c52f44d19da203bc72c8e39031a19b453a8a95106a198c4198ebd050249e470a80ff252e1cfc26887530fe24a5294bca2d0cc649ba94ac69b0d3e1914286c50d23d920ce5168a95106e188430a8663045a0c4c39f87530fe21344781869b054219148e482f91431134639f87530fe21e3c3368a75152a198c419842908461a742fd84d090670a1c41a8833231d4a4e1fb8efaa51b091c75e5289a51a4a246285291a51a2ffa947ce4f1cb2188430a8e2705f20b745c7928da51a0c6c1928ca2a51b2fb418e8ba2a51749cc8a5c33d22961cd2944c31f171d4a1e11d870f0e1a1f1c3eb87030e364a168c9831f056d4a0e16182cea5033bec2118f02a4fb026493e527f833e0ce293ec245048600c406d9162a4f70f1c0208076a4f3026493ac66d24e949de04c866d007a385493ac10b02e549ce1638325062149c620980aea4df0c441618a028fcf1fa43f39156a20739442d78e608a1f440c6cf416782ce143c734526d88620382935c28105063a52934c43d0a45499e0328dab1d82051c1e0807aa4cb013c92e5235884a108491a52638afa12828d4c10b235149860e281f0a30f03240679186a4bf497c6e981771bb1497e0c081791bfd48ce3199232a4bb01ac07c8082a45348a41538335034645ea919c2c32465496e0c6818b1c4d48662c5912724314966099810501fe37fa92bc23724ab030c8d5870ca4530aac914525381e2020a8b4c42708461074035922d0d6e37cc1e7804d22d149463369127245a38fc01d814700e5493e3368ec3224e3b028cfc067050e467a926c0672326081c2b78ec0a4971f1c3815249820a47b2923c219043e368a922c1771c15490e37c92418f8e1b0291fc66d1b82449c6de523d83f647c40778e2d031a48f28f8c08d0122024c7278e95033e47c291ec1fb1c5a48bc7799237050e0cc416b91eca477019409a52398b5e3aaa91bc66d0846109c91aceab224e3a9a8f6c06523d948be07e8105245d48ce167913f062148c63f48734a45f46a4727522d8cda027489383f3081637c2915c70d23f60aca914c6770cea17da913ceab0ade3c528fed1fd014d1b2e3eb86caa31f463c15952258cda393c730856f224e397a876c6090ce643b43e052238d761a72910c62d0d76455a357c0f523491aae124809500ce1b4436986ab0d5e1da4381820704060b5c00a917706720f8c06883f9014a02c46f1521f8126019c0df9207046e1c0490ec7d70e1947d68fa8702a437019c90352199d56370490380ed2245485e36787d50d91478604b91e0a2d710ac8b546b78846109c78a46b58ece030c35b86d88d4f1bfc38386a70d6a1af43b291e2a42b1b4c061521381861b3c36986a70d5e1af43b091e3a3c601da908c7c70ec1483e38387930ec948368f382b2a417019c0348ea6a41306e41235207837e080a902c56f240545ae04b866d22d5480e1a283a8a3e3458c14f91db8062091a709c66d0846109c701ced7224e3b520fdce03237207ec4f08e131d753b3636f81329c273bcc4f082a300da024c7668331066a0b5c06481890346067c71b91db23e204fc0a08083009e384a900ce5f224e39828ffc073000a04ca8fec6cb23f71f5c38d4ecd93c23b328f9c09d23ab10ac07051cd82f23792701c2a300da380c0e291d51c060a8c77991cd22f206240d1819f06620b5c8f951f7a3ee030a8f7d1ef018547e63e386dea3e7025c8e491d91d9a47cc02b806d010604fc8edc2871c6e395c032810501de04cc8ed91f78dbe47d63e386d2a3e7476471b91f19b66019414380ed1cae476c0a3810523df1b5488b8132a3db030c36986af0dbe04f28f5c0c30dae47a615a91e78d6a1c7a8f2c193032e391a8f1c0090745476604880931ca1474e0e2805703e1380e1518e030669474672881931c5d473e3ea86da9c07474433d86770546025c8e4827500da3bcc06481890346067c8e98093051a380c8ec820f05d6473c8f0c04d0155380e0368e771c56393474680ef085246cc09f8141028e380c6d180550105476677982a3012e47248e891d3051a024c0cf81a30312032433d867704ea19b48ec8e531c663b7421491df1b5e0134057840b1dae16bc2628a74a36701948d951df80ca00fc075814723bb01cc8c6c0c3231a1af28eccef30546025c8e491d123a6068c0c4806d04964754077828d0126476438c86a70d9e476e71b8ef100ca)) (q (ReplayFast.packedGroup 6 0x45d43ae87d50d7a4ae403180eb028e4b561148072a5a70a4c76552cfa2ea1d843e386d305ae067c0c4806325924b3c73e809305164b4607580c2a5974a7433a86770bee15f47608ed51df20a2c07692c786760ada8bac2d701b6035496392cb22ea3a0606e80cf00c601c43368e89224e0fdc742833f06a23a041d052cfa53a4b2473952cba58e4a7416b92b9033e062406e80db01aa033c336820f006a0fdc77d8ec301260a2c96552c7a53a0b5c95c815f09a2067c0c48095258e16bc75e829325924b3673992cb8452477a964c0db01aa45d2963c2d701b6035403192c725924b2c2af920322fa15f48ba8e84a2fb0b5c06d80d522f94b2e06e80db01aa085c2f581c51d214b2604a929d2572067c0c480dd01b64b2c2f58095253a018c2af92030afa3be49648ec0a5973c0c76592c98516477a963c0db01aa018c1078215038a157c90192c304523a42961c57d04523a1295cc1a11c8e4ad40cf8e3910e638b494e8e2f051603ac0c480630126030c36b87930f761b4c3e387610d9e1f5435e815f09a2037406d80d5019e19b495c91e31c9216bc72083f7006a4a3c95dc55f0421478e06e80db00c617ac2be855f1c7e0f048f152b9a57208ac71952b98342391c95a819f1c7221cc716929d1c5e0a2c075818900c6024c06186d70f261eec06d80d5045238ac0e282110abe4afc947c6970bc549de1fb803302e521ce067866d24ee21cc95c92bb1ba9220606d80cf232608049048e2e90e7067c93b8e39051e03ac44086210c2a07f417c80631c66087c19d88732585457e03191ff0f261c1c1008011000e457a93bc8810342062406d80cf00c6088c93b828f01d64a3c0a391ff0f261c1c8c9820124123b228ffc0630d8a1b8c8ff528f844649dc14788810312037406d8063251e1ee436a87050402081c006855f018617ac95ec42923094a3e44092bca3eb47d410352779102067c0c4806324ee03ac0a3928f00e54b163368bd5063a2e1a95ec6e1031249d60318147027526563dc87449187062406780630cda051c4ca81329103220411192749103067c0318e3901d60a3c95e92b3043e0cec9618881064a230a961c19f1c720cec0d08e47256a0624960c0c30d9e1f5438c82b6a57f17c472452bda5723754067866d257705cc08581811bf94ae60d08e47256a067c71c828f01d6062403180db2572030c36787d50d7a49e46fe803d029a01cc10d91a51c554ae6049808f1c5e4ade9528dd4a56b19b421084251c82449c71f5275833e018c16e927701d6051c03986bd0faa1b6c93a5263a4c6091a93ac19f028e062403192751c2a03fc09a5275819e49d2959ced105ba38ca958c289037e024c36a8705018608242af85d70bd6461479652afa5122ffa8d5c017018646ac35451b58f261c4a73bce771d6e026c8da52ada55a39aa94dc1c725354ab61858ecaa5570fdc76b47598f8e1d62954c1c704f14a9e14a8e948ecf1d243b352a5812e098412152a387f202b290bd21701854a8636880c2a53f3adc1858ed0a53b026c8d6529b813609741225299838a475a3a5ce450e954a5e0bc8de0a52b05e46ea528ba4821b3293ec105026549be18582348e6b01b439a5265833e469a931c03102e535266a483dd1a0d47260498234a353179c30e86151bff10b42c049d1863a0cf24e2c295048d13460b8807109a249e40aa49bda4c617aa4cac0fd02e525be3f587378fba1cda34ed1f90df113460b884d11bfe49bc4ca869d067a089493e896e8d3b19b44de898313a219e433186750e9a1d443ee87530e6e1fc418885fd0d3a1424285852f138937fe0a6814724f237f20b8c17109a24724729928b1bfe367c10f8e571c9e0bac72c8e27028e49ba6ffd28b235249946ff528b89a246a46ff91c91ca64a2c1158d9ea517054472b51c9a35237fc0b886210c2a4724035804f01ee020c0a8928b05e547268e48d9ea51f1af43ea86db0275472673383c923914a2e30a861f0532496619a81a30935494e726923d81e609ac15e51c980c646a46ff817105ae134430686150cea08a4111865b1cae3934727805b038a0bac18381f11c4e396409f824904d609740c68dd91ca24764075803b051601d435e87d50db61c2c0998011046d46a692d923d1ca6045c0b891a924be469472680f3012e04fc16b928b1cb24a3c14b8e2723920af403292591ca2476412486e1051606f43dc9252a51748f472981171cae05c48d4925f234a3934079813f05ae0bac14c8e4f1c4e0af403381bb24b2092413086e11ca247643dc828924a71c4411b523d8cf2045c0b88e5709a2183430f848b247a0cec72c82eb0442393a91ecb2f024631f28d2c09701e609ac8d251a9a47a393408b91a91b3e01ac028925324bd46a68d4896f0286389a93ec66313a2260c4ca831d246548f68d4923ca4df27444c1831d132946a608b86790c1a187c24591a8a47b05c42688b1d16fa2cbc72b831d1cb20bac10e8e4ea35b073414e8246a353046c09189b6a2f70a5c107514b8ce61f2c3ee87daa20b1854734c61f092d39160a4814f1b351d2e72281471b8905c60b8928925211cd614b917482e31cd41988e590cda22540b8861f0342441239ac74b0e6a2e8a6c5d1ad0e1d2c2691e8e988f131f743c447358e6a198c58491470fd61f7439b92728e6b0b1c5be863309a2198c18887350fd2) (q (ReplayFast.packedGroup 6 0x4b8c4058e2701220a3c075818901ba018c44087070f261b5c36280c307be109c9288e4091030a3c100831b063e28c22ebc2051c5a4b8c4058e270122068c71c828f01d6188430a82f90312037406d80630cda2204101855f0bae17ac7198e490ade38fc8938e410846030c36887d70e1a4b84717830b0b5e08ea2ebd2e31016389c04880eb1c720624031929125aa39242eb92c0a5c7036c06781b9037e091c717488180c608140d18e391016389c71680eb11020a3c37f87d50e324b8c15b92b2a5c70814075880b1c4e024471681a31c720a3c0c480630e0e1e4c36b80c30e061f1c3a1870f25c238bc0df830b065208ec2ec92bea5c3202c71380db254a4a52440c091051e062406e80db019e19b444087070dfe1c0c3c987d50f8e1b5c38c874301860c9c1858e2f048e090c01a824907ee0ac47208e3308464afa96fc2490485448606e80db0bd6157c8908206a5bb16bc75e52c18522018c07692c0a5ab0a0c06e80db0bd6157c1019121a2420ada967c3b3076a01da962c7070f261b8c09e5235943a48be18e8a08a3e3092411a51c18cda4b1418d831f18690ab63368b9b19160c945fb4205855a471c8e082ad040a068c758923523e2202c727814701d6062406d806324fa1b840bc87b91bc21b5495280c31d2a0a342f88eb4a3830ab4102922f028e03ac0c480631d3208ac8e0807b07923aba95cc0050269362e0828134840b471c102487380c6086c01f8072855b0ab46c58204855b362c40582ad028e03ac0c480db00c6393c74f927d10e61b7c6f081770f8e381c3a1918725723a54145928d86160c9a6c5c80b034a1424156814701d6062406d8063251a393c74f8091020a0b8416d88731bc205dc703918704924ae474a828b06164b3c8d28e6f037a362c11a52cf9016393c74f8e9506160a2c12480911b0a06240318e99161e0b4439587530fe208ac6018663232248dc34c52b98492018c95282651d3239bc1428225007e0ac403992b1a4821c72439c80b02f2393a156c2ad05ae0cc4439928d85ba2adc4058e59020a051c075818900c64a3403a91c1a3821af2946c0c9019e00e401d80411bd2230c77b527781b6033c0dc81bf25192ade55b8ef7078a3bfa55bc80b1cb20324067817702f238546f480551187104c0564873855a0b5c1988e9f06360c7c4058e4f0192033c0bb81790366381c6f08c3f00aa02b47578413088e3a8c1e28c10855b051c075880b0312018c1028e4f012249f436d86e10faa1ee435e86d510e6030c1568e6f007e4b52156c0eb0192033c03182ad00e600e401d8de1234a02ac74c826524d50ab64058e4f055a3a648d2929690e7037406d866d0c42187430a9237246a3ad475885eb03460be474f92c525120f7c75591270b0d08160a380eb1016062493188731ca60814726929b1ca20a24111915e840b051c075880b0312037406d8063043606ec8af91ff05221e4c7358707040921ce0c4926310e6051c0758063012249f436d86e10faa1ee435e86d50e0a230c6f28ab70076086c0395263828e03ac10f828322bd230e0318147031249f437087b90e0a1b6c3ea86bd01d6037406d88c30446457c0398291000e00fc8ba8205840a157c2f5525382f2378a8bacecb25363a42461c063028e062493e86e10f721c4438286d5012203ac06e80c901b606fc14480c30412157c15e85eb049208dc11a92b10bae0c2c0d18f0290e7051c0c4806310e649f436d86e10faa1ee435e87050446230a55bc18901ba036c73b81bf0512030c1048e130abe26f62f58ede9187051c075818901ba036c031915f00e60a0c1448291000e00fc73b8205254a157c2f58eca90e7051c075880b0312036c439915f05060a2472992a51ca121ce40580db043e086c9298e529017036c067866d034221cc40592631d61202e0d0819f01ba036c067867b0cda19dc94e88c3101626f42108429084a461492785eb0afa3be478a85f107e648b48b5840904f23b542248f07067609341e38ab6901719b430a861f012602544058ec2937b4a740d0819f0312018c8ba8ebd01d626f493b80c2937b4a7406e80db0c2a187c14989bd1d9549de95c814724ed45d695c814701d645d495c819f0312037406d80d5019e018c3368173006200cc07e83f702661b843dc86d50ec6030c145828d04223bec781855f0afa480c77c52c985160a047685277a2ea4ae40c480630da61f1c36f813a91874a748ba92b90342067c0c480631e023b240758093051649dc06186d30f8e1b7c461527783420374067866d25b649dc7915175a57221cc0d0819f0312037406d80d5019e018c33682d722ea3ac4780929d01d6051c764809305164b24746803f259e477c03986bd0faa1d7496d8f23224e0fdc78c8035067e0d4410b8f0f0abe0eec1d252db81ba036c20f84231e323cb496cc57d0bd54b3e8ba81a105ae21cc75892c904523a3293cc5af1e4545d643980db019e19b48ba9263a4f2498c74a527990e649e491a92b9028e067c74f80eb02be13440c4806301260a2c06186cf0da61f543e386bd0ec24b3c75585af1d6a01cc11585f11d3149e601e92791c0d4b5e0318041078e01d2967c873246a037406780630cda449c1fb8ea7067e0d441d083bb1d4548d63369234a2eb037406d80cf0cda45d42108429084a46142f5857d24ee3c528bad2cf007e) (ReplayFast.packedGroup 6 0x694779828d1c5e3b2426286911d861b841fb87b9067e0d443b183a107763afa95dc80b040a4a748ec92ab0312018c0ee8ef11e063af414680c301ba036c06a80cf0cda0fdc95d83511ded05860b08ecd03464b9a97bcecd040a2784955880b1c6f4a748ec818900c6030c36987c70dbe1a4471b4ecd83ba4aac77886c11016081494e91d90312018c75e8f03051a05dc0bc80c31c2a37a436891a5230e1f5c73e82490d521c3476645158d2e1452740c2491d014bd634b832c9d03202c102929d23b208d411c81bd1d2216bc74051f1a5563bc4102880b01ba036c06a80cf0cda4bc41fb92bb06a23972739c3f907e5382e7178dd51c56461c461c1bd23e11a460318147026907764058205253a4764955818900c63bc496980c30d224bc497a8ec325d20d1436887d70ed21aa436787d50eaa1af495586c11016081494e91d90192033c0318177234a382c7398055007e230c0568ebf07f20eec1f1837100ee058c0ee8016a5eb3bc434892f11016081494e91d92556062403192d301861b443eb870d06164bdc11a824925e94bde7788205073a036c06a81b90c3a18542c08210a5eb1b04979c0c901b60af2978c205253a202c977c4d125db440c73552eb8b5e0fa2461c0c9019e230a974c205253a202c9298e50a5a70a2c9694691a5563bc44058205253a47640c480dd01b6035406780630cda0fcc1fb840922d61a447658ebf05264aec0614691a556202c102929d23b2062406d80d500c60a2c06192bb0d223972973c39d22094aee36987c70ec20cfc01a806307764aec1d152e582f237da970c2d7041d4aae778839d1016109c35b8e6b22d64a4e0bc8dfa9de317c43604d8b9c5e051c6c549bd93c23bc2360c2051016062406e80db00c61b0472989bd1da2068c0fd8e331dba17ac96c8147020a157c76a83c1084a04d488c83a6937b0814360880b1ca6037406d89bd1c263b7c96c8ed5083e3b5c8b591cc937b081494e86c11d6e0a2c4058e53061636248ec818901ba036c031866d0cc6030c36887d70dce1c343b489bd1daa449c76b926725b23b7c2d78c51186208ec11c83e50d2613042639271838607042e290eca4cf0a2c1858013002a05a41f0823a937b202c102929d23b21b0475b828b0312018c06186d30f8e1d8406e80cf0cda0f044de83a3067e0d1495549bd81ba036c2af85631379484e11583c10d6b018c90942e18d6a0e9a16dc2e105b643b28f1d2491c5d474e8938f22a30b093c8764ecd840a4a7475e880b23b2037406780630cda00fc0de8017046e0cfc2d792928e3f04143e38ecc8d8319d433b86c10bed1c6e0a3927c8d6f1adc78e841f1e4d1b068c2880b040a4a748ec818901ba036c03185eb0afa1c6c124871f0502092c12691d30d82068c1158df723c645ac35e8f230faa4b6c900c6cf0185474e8e982048d8308ac38d871f049a092410280dd01b617ac2be91e30e361c7c1268281040a037406d85eb10164a748ec818900c61af436087d50f8e1b3c38e80c325964b1c20f8de922d63bea8e9c1471baa474c71551e38192033c031807b25ae01cc1e08f07007249c46f8471f840a037406d85eb0afa461494e80711d92068c11592c11d7a38bc96392b124cd1c6e33b820501ba036c2f5857d230a202c94e91d90312018c33d91e304f245ac38d8ec91d823b0c0d1822b083e4b048c7471b8cee081433d929d23c609e48b580dd01b617ac2be9185101647640c48063050248040d1871f0e360cec72f8e61083e47aa900c20501ba036c2f5857d10164a748ec818900c608ac78c8f23083e463a38dc2810cee081433d929d23c609e48b580dd01b617ac2be880b23b20624031866d0e3e0cec18591eb056a2fdc5ff871d0e360f7c3e387d71e2a1b04386822b078208d40038076a3c7081494e922925821c7c19d822b13b51c7e10280dd01b617ac2be80631df208ac1e08e390566051c38f807b0f261b12559c33b06162aca8c2c2051016037406d91e3085210842129201230a17ac2be8f15259f05e491651e38cea19dc2fb85091016478c0d252c1a5920a1475e51e3840a2784102822b253a0cc416b91e305023aea8f1c80b040a4a748ec818900c6030c36786d30faa1f1c35e87610dbe478c0a3927d1cad48063368421084a480295fd1271df14ade95b829105263a7a95bceb5051e3c0a95ac33b1915494612482b29c7b1af49674ded82f237ca440c1791bd11a460bc8dec85bf0b7c16c90ec8baf16bc61842058bae0814405818901b6033c0318e271c5a391c04892e3256a1a447178247038e38ac10d88811c920a442b2919b01da039495b8e32910308144058e270bae391c06780dd01b61a4471782471c5a071c715821b256a4b8c048818900c617ac2af8e3d23360a0c440519ba336080a348c2050bae391c95a8e2d25c6202c71380910312037406d806305121a4472485eb0abe088c10187070f261b5c0618e3d81da22062f88e328d23081471682890bae391c95a92e31016389c0488d810312018c33686631102390426285af1aaa30c4348830d01d6030c36887d70e1a1da411b83e707d217141a5834d02f643b2440c80b1c4e02440c480dd019e018c336912707ee38fc19f83510ade38f41dd83a30ec21f1c36992d08baf08147168223040a38b40d18e390c42185417c85d706764a248e08e33257e)))) (q (q (ReplayFast.packedGroup 6 0x18c94392d0a35310b478a91a90ac63132943c1dd098a38f4761816125763afe36b87930f763c9c14692bd0d2e10b478a8f270ac6178a71ec1dd098a3c9c95e819701224a1c75f8e3ca50f03b40728ed7254a37ca8c2ceab1dae087c8cf4e3d80c6026c8d682471d56009c01a81b9038e0a4474480c3043600fc367919b0faa157c71e92269d7f034c0ee84c51e4e4af40cb809102c2018c8d682471d5606e40e382911d12030c10d86d30f8e1c0c10082d70672461c16e8efa83bb02440b080630cda05940ee8ebf013a449c21b8ef107ee3c6476483511e1e01041dd916b1bee0394420827f05360a9476e8eb1049a06fc10f823500ee49043874841813a10dc33688409d7f07740b2809100c63c8c75f827f05360a9415382a11dba3ac47808ec901da06fc10f8195230a3c6496183df250e3142961c0630186466c367855f0faa43fc35e927b1e1d461620f856923353afe21881dd1e46059404881610be23b748be8ec903160a0411580ed0bd6157c031870b1e324b6475881bf240e466c38183df0f8e1c3c11d470b81da107c90946ff82c20cd22b3c71b230d15860b1801683bb02440cb81dd04fe0a6c15282a70ac23afc76891831d3d15860ee80df01a212fc26184c5032e0594048866d0ac2449c1f984090896112496183c1078e3c1a2b0c2a1054a0a6c13f80630cc636347618ed71d5603b40df821f0bd2460c78a90ff1e1201041e380770d7a1f5437f870b240e080411a85670ac20b648c2518381da10942b4921283bb13140b081dd08624aec3369182a58730442858c0aa5770cd477d41dd898a05940b0866d086217ac2f8855f22fa077440a9183813a21061fb8029230520560b084310be245f476b92ab0456210440a80e090833b5c33d86771081077626281970122493c10281dd084a03941429212a2fb026c123802722f9210604b8df304f2093442052ab9dae3b0c33d867701ea4a8e6f9827924fb093455951838cda02748c183f2a2fb19ec33b809b0486091c07081c722f949e600983a0a32b00a40705183889e03828bec0f504f93bc604d82a1048e00d4336843707ed3ba614281dc9d7710c430e8615013646b41508e158b0e17aa55bd2d90be23b52405d16b1bed1b068b58dfa840b3b246f184c522d63b0a0eec5f11d6d058607582051016037406d866d02c2077472f912725b24bc2289ce491e060414185816883bb3bc428981a303ba05844058205253a47640c480dd00c619b470a86c11186449c7119281020a0c2c61a8c3102d217643748ecd0f8e05e40a383d90d5a1b7c6fd927d182a46548be48c3a59e1ada360ce151de2036c06e820502c2144c0d18e1903ba1b04405929d23b2062406480630cda030c36786d10faa1f5c35e86e70e1a1da48c488c3224e3a04082816906163bec55b814725d6002403a4e819c72390471bd26725d5230e77c830b1185385677880db01ba08140b085130346386494e8dfd1d01144e102929d0a263bc406d80dd02c23864779828d13c23aea289cef1040a1b040b0918303ba202c94e91d90312018c061851313c23bcc4058205253a47640c4806301861b443eb876903ba19b470a8ee9224e38dc009810525d6390271bc80b1c6e0812774c1611dd13856102929d1d75144e36a87b90f221b443eb87690e1a1b9c8ec81890192033c3368513231249e477c912702ee05e477d8e151bd216bc02a92a307cd49e6336830b118630d4618912724e31a5c93c51899e064624185824902d2004411a45138cda3af47648ecb0d2e144c0d98c8a8db31b6406151f189da0c2c33185af098a131c9338c51047208ec1f28d8f0d2649c28c3ce47098a3902711ce490846390270ed29d1d824b646fe4e199c320a2c1468ef925b23c0a70cd29d1d7a3b0496c92d283bb07747788205253a05846fe80c102c60594360880b23b2062406e80c900c605dc0bc8e19084648b47208e1d1be646948c38e89049206f411a870f0f8e1b7c3484e1982f203040b181651d9a46246fd83df07ae09241358c1b04723a448ca870f0f8e1ab26fed24f08463b2a0eec1dd0346081494e8e231bfa382e96992f89bfb202c102929d23b2062403180c30da21b4c3eb87c70e1a1b7c0b181650d82202c102929d23b206240bb81790d2237f46ea91a51c15230e0bb81791c3237c48d2918711863a12740c80b040a4a748ec81890d8238bc97491a52599388e0b086c11016081494e91d90312037406d85eb25b238fc7608ef902f20a2c6f891a52586477c74241dd9016081494e91d90d8205848c1818900c607740d291f11de60a3406186d10fae1c3433681651d02388c78c4e8182ca202c102929d23b21b040b091830312018c0ee81a523e23bcc14680c30da61f1c36f87610da21f5c386866d098a4aac893817702f238746f991a51d02461a955c16303121a4471f51f1840a202c0d289e102c2037406d92d91dd1460e33685f1257a3c6496d91d29c47449c0bb81791e46388c6fb85af230e092411c4ecd8cda460a75fc66d1df23c0489384c51df5077692784c51d9105864058205253a47640c480631de24aac0b08e6b1ca247c414680c282c307747788205253a19b40b08ebf18624b9c0d18ebd1e064aec2d78efa9d7f4aac77881631d9a068c75f92f6a5f33af41468f029d7f081494e880b0312037406780630cda) (ReplayFast.packedGroup 6 0x3c9a360c2d9051602440ca806301861b4c3e387610da21f5c38686e702ce499c3604ea3873a059c30e86151d463c9c21e8ef185363852751c2d9051602440ca806301861b4c3e387610da21f5c38686e702ce499c360829b15c345d41d046c180c610bc1d083a9077e157c2f58f2a85b306540b380910cda0b641ea809d224e10d41f983f707f200d41a88ae11cd246b47788247048a0a5412486c11d9a3a9c76a8f07043e010491691fd25551b063369127084e3c4c36084c300824a2c0534e69a2d6494a570c66d086a02741fb8351067e00d4893831900c62b848d68ef1048e4adc14a80c30d9e1b4c3ea87c70d7a1d842618e6925763a9a734c06307420ea41dd856f1d452b863368161086a02741fb833f07aa018c9278ae10ec21f1c36980c304fe210496942d9832a059c0b0856b23aa0b6421386b7084637f4037809b235a388c91b82dd24c63b5c14a928685b3475414981950122018c06186d30f8e1b7c16c929d1b152b8603183a10ac30efc76342d9a3aa0a4c0ca89bd0ac20b640b381950526024403180c30da61f1c36f8ae11bbb018c7168105026a052c7574ae181360a4c03180c30da61f1c36f86cf0faa1c6418c8ddd01ae4aec961821f15c249441224ae18da61f1c38186cf0faa1af403180350372071c10182010abe0b745708e2b076a39a2961c06325663b6c719814b02754aee04d86d30f8e1c0c36787d50e320a4c0318ed5043e4aac12482450372080416e8e3ea5570a4c1594ddd8136058412182491bba10e48be4ddd8d9e1f5438c82931daa087c15942d9852602440ca806301861b4c3e387030ec20e7416c8eab244e3b5c10f8203002a0ea216cc09100c6030c36987c70ec20d1416c8ddd07414a9604d86cf0faa1af40318247038e39bc01f822500ee37761df8eae85b30d1403180c30da61f1c3b082d88ac3026c04880630186059c0b082952536095c12182470492009c0dc8561250e377478a528788723c0e07d80e09bbb1b443eb86a90d9e1f54364809100c63a146f8803f1e051586048806301861b443eb86a91bba00fc8f88eab068a15828f8c0630ade086c8cd4ddd8da21f5c354809100c63a246ee8345007615824dec293012206544de51d582ce15ac18c86210c2a3b2c793809b235a3ad48ea83df05f2392416e8165171d4756765809b235a3ad418c92b7032a024416f8e48a2eb0efc7954ee98da61f1c3818ecb013646b475a8319256e018c8ba821b0376080416e8e488ad706540488063087a47c494e82a525b23b048ea856b0ec21f1c3698ee9018547c60b0843d032a17c48ca880b1d2a3b1c75b8e2f0296087c8f2c2dd22bd475625f8ebb1d8112fe1ce841f097d4656142828f1d313c3e21e81950122202c4dece9505be38ba405c2a122f915ae21e80630ad60d141d483a10abe0efc2f582a11d8d15ae1ce84bf9d763b0a16fc10503bb0b748f641678cda077416f8167224e3c6425f880b0ad63c048f28f2d137a0a34213809100c606fc2b6856f232a466a2b5c80b012206542b5480b81ca202a2b5cf2d051a19b48938f19084e027403180c30d9e1f54364856b1dba45ac2158e731bed15ae33691271e1e3cb478c8427051a018c06186d30f8e1d842b58161230b0a5c2d6456b9e5a3c6421380631d6215bc1d344bf83ba0b7c796866d02ce449c78c8427013a024476491ad1d620a442b784bf0ad63c040ca9184897f0b7c764816701da12fc14a8edca30b02748d68eb11e1e19b48938f19230a1ad48cac21f1db93c3e33691271e320eec87b8f0ea30b058414a85ac82cf03ac0b34e8d8ac631226c7c56f1891095e14a92a482cf077416f8f2d1e46108c12b8f010ad63b242d78167137b26f4758416783ba0b7c796856b1d9202440af856d1dba087c54a919f02ce28b22b6c161234d15ae0b086b284af077416f8f2d0846024403181950526030c36887d70dce1c343b48257253a47c4764425783ba0b7c796842301220654031829301861b443eb870d1d62095c76485af061606fc11d425785be3ac40ee8f2d084602440ca80630526030c26084c7230a3b7410f825685b315bc1d4425781360a4c06186d30f8e1c0c6c78663231e092412281b9038e466c1008e8d0ada15ac16c825721d9461604d86d10fae1aa436787d50d920b7c0488063052a4a9412182471bee09240dc803b1e070ca41ed85609ce7093473983289cd300fc03b4e3d8ac63a9a2d6c09d0cda10ac07d919507ed159e7798f0285bf185433682df224e39a2261c0631d6a3c7476f8f13043e01041dd8076897f02740b080e301ca0814123802723a90ca601d80a685bf13140ee92bd032e024479385671c7a3b0c16f8efb05460a64075918485bf131471e8ec30ace09fc0ee8f27257a065c048806306161a5c16f82971dae03b406186d50f721d1419d832885bf07742628f271c7a3b0c2b3827f257a065c048806325a213147558697061631442d685a51b1a12fc26181970cc61b543dc874505be0cb271ec1dd257a02440cb856704fe018c26282951dae03b406891ad1d563c9c14f8efb0d2e159406186d70f261eec2f1456783ba131479392bd032e02440b080631c7a3b0c146928711363bec19c82d701d6030c36987c70dbe159a44dcec306161a5c44e889b01c203ec955528783ba13147938e3d1d860a3495e81970122)) (q (ReplayFast.packedGroup 6 0x19b478c8ec91e5a449c18585d71e451c6e38d8e3e8d3b1a740db47f9868a4baa34ac195032e3c02083c161234e041a2d8d1f5018504261449192820f059c0b0866d020e03ec2d8841d0be24a0408492be8b63041c0488063031617c495b80c30da61f1c71c86df24d50fce336809b25ba244a084c5671d3e19b430e8615073a15bc2c5890d1222353461780e1052a3af415c822f15c5041e0b381610cda188430a8195020e107408485230be214941f98515224e0be471191c10b6248dc16e8bd50bb22f422d8c07115c23cac36d8e450faa467a28ac41d11850fce336841d02c2148c0b3815f073a109c35b809d07e616b4223829507824ab46044109883a19b42f892bd1e5a109c21191d323a9041e083842f032a0244031816102ce17c495b80c30d9e1f5437b866d0a46149403886210c2a0be43a591c1036d041e0b381610cda041c2f881091d623ad434b80fb186a245c48c80e106164a9a084c1950122018c08385f1256e030c36a87b90f22059c3368109073a449c34a8515061630c49388c348a2b01bc0b085b1032a059c28a4695832a024403180c30da21f5c3b4870d0dce059c3368ee91d9a03ec18581bf24ce0f8c445823507f2029412480b11bf5042695b816702c219b430e86150b164754084856f121a30bc6a8830b0d2e16c68ba8ec882131b443eb870d0dce06540b380911dd203ec8c4410788624adc083842d0ff1041e0ca809100c6030c36a87b90f22059c30e8615073a162c74281950122018c06186d30f8e1c0c06f80d302ce19b4083856f185e354418583250d2e3b249048208820f0654048806301861b443eb87690e1a1b9c0b3866d0cc63cb46c88ee908563afc1859267186230d40b483e30b5216c434a84f90212041c87652b98ebe4aae3eb8768a4f3026c14a80e0a4a302741f951fda4f205a28eac66d1e323c7434b8c35122e0c2c7609175852a45d28e3c06301861b3c3ea86bd00ee001c8cd51758136090c790c2bb01c13a1675885151d691fe60b3866d1e323a9c78e8697186a0c2c760929b1d0a086c53c46ff9d2a095c6f041c39bd2095c75e416781d6058437f91790ff21bfc94e8ef102ce070c3368ef91da2449c60d92c125023c823fcc6ff02c2059c038917513c203ec3a5815b0cb605943fc51758556059c77886ff052e2adc0b0918503864a048ea46ff8cda057c03891fd0ba645d49288d8d12ba449c92d874b16121bfc7098e23238e498a8cfc6f7036d1bfe048806301861b3c36987d50f8e1af436f86ff053e4aac10f919f00e64ae471752ab9c6649ae0828690a4a315b48bad1fd0ba63bc40e1866d1df245d48939280a3fb070c2b391fd0ace490e15386fea3fb070c0b3866d02c217c477880911d3e3be47689127101649ac0c58efb1c723af479083df020a06fc34886e10f721c440b2823aa3ab38647905175a56e3c860e1809100c638e477f81050326052c8d84f0781861b3c36987d50f8e1af43b0807500120e82440cefb22d6220270ac61d0c2a09fc70a4ef1873a25726f9c0fb0cb50d1e213839d00c637cc19f83451d5e489c1a383a69d5f19b4751c09d07ed37ce213806307420ea41df856f1d5d059e21781669b1b0a1c1488e98838703ac0e14d8385ba35fe2d78b8e8cb701b414b80e087af187430a8ef083831b9c38687690381070e0b381c305b30274336843502c2148c22583f283870b64185819502ce02440b080630cda070c20e85230a4a15c41eb8f1500de39047908105029604d436d86e10faa1ee437b87110cb606dc0bc833b1be63b5c04b8297250d306e15292d88cb7390420e828b0632058431086151d560be40df82dd047621c45c9915f0bb2087c793865b1dad0f5e0b382d9038619b40b0841d0a460c2c1eb83df0896306a60cc2f9255d1eae19d8bfe8cb7187430a829b0bd64a1c2c345718cda058420e85230a4a0c2c0ca8063073a107c35b8347102a3c8414d82a5029e3b5c755821f067601ec92181b683870b6414581950122018c06186d10da61f5c3e386e70e1a1da436f81c303823904082813502963c820e1c1c305b20a2c048819500c6030c36987c70dbe1b3c3ea87190632059c2b88ae10f56377432d82df1c811eae15292d90bd61eac76a822b25952b860318e49020a04d40a58f2a8f570a5c1558ab68cb719b40b381610ae2148c16c828b0122065403180c30da61f1c36f86d10fae1c34185860d0c2a19d46ee81bf04760f74360844b08a2196c60c8c050b263072360c0630abe088c8cd42df832a024416f4571887210f478e41c385b20a2c048819500c6030c36987c70ec21b443eb87690e1a1b9c18581670a12198c2b881c11b1a0d1c0e183a0868f0efc79041c38e1a024400a8347047613b42d290f083830c2c14581950122198c26384c124ce16bc1f2823b112a08e462883f90b8a06f40e181c104921a4c05290ed1afe360c02b80b28ae30b6418585710d823c9c15288148d830b641458091032a018c06186d30f8e1d8436887d70e1a1b9c93386c1054a2b822b8cea305b20a2c048819500c6030c36987c70e061b443eb870d0616059c28486631e0e3aac76b81bf043e08ec11a92070b7e14dc2d985710f561f743f5869914613c1e16c828b0122065403180c30da61f1c3b086d10fae1c34373926707820e82751c2d906163a8c14b86c1102a) (q (ReplayFast.packedGroup 6 0x30c355918e868f058400980df06690916921801282030a9c19a40139186041c0b3809100c619b40c58245253a4b0406186d10fae1b9c3868769068e144c00981010ace3be48938efb07e616bc97583e7002a0fe411b8249049a37a407a80b08203362c960818b012219b4185888b02d200440808105046a0924126824b245a3a0436040138a260d1c0c5809100c6230c0838245253a4b0406186d10fae1da436787d50d92059c33680130ace1fe477d809d22d610ac7398de88027144c1a3818b0122018c4618107048a4a7496080c30da61f1c3b086d10fae1c3437381670cda0c2c6188c35111605a40098011020208d4124824d04961b042ea83a88d8338946fd8e9100b61c6a289c245253a3af40c588c3020e4b040b385130ac347041564513a53a024416b91e2868f062c04880631186041c122929d2582030c36887d70e1a1b9c15283470a2610c42f58c1b0abe484c77c4513854a01b40b3809102c219b4185888b02d2004411a824d086221042f580e1102a157c07a8c1b0e1637c21a3c2a5253a10c42f58c1b0abe484c76042458316230c0b3809100c619b42b092b701861b3c36886d30faa1f5c3e387190dce1c343b48703068e09142898ef91d3e159c893821f1df6481c975855f068616c687f8ef68a27059c1168d8b256e062c048866d061630c40b48011046a0934916851324723ad2289c18b0122059c185866d186a018c10f9207137a144a122c347031602440318561256e030c36787d50d7a230c1228ef91d3e3af410f890d0136157c3604245831602440318561256e030c36987c70dbe37741a3818b0122018c2b092b701861b3c3ea87191186059c336821f0b62026c122855f123229e44dec66d0baa30c418e82b69233230c10f809100c6030c36787d50d7a3b3478e8d8d21fe01dc78983c51e5516c62b089bd1d95130e34b92b4848b026c06186cf0faa1c642d8919b05ae06e48e0824504920ac21a3c18b0122018c2b092b701861b4c3e387030da21f5c38686e70d9e1f5435e88c3073a0d1c261830b1d3e159c10f856f240d130e30a861d0b16041c0b380910cda30c461a888b02d230bc00881010baa08d471284c30492093402e8dfb0e3703d405543478ac24adc0c588c30122018c1a38e9f1d7a159c10f809b0ade1b068cd86af83720914124918e868f15840c5809100c64adc06186d30f8e1d8446186af1d6a3a541a380df25491abe0b385610c2a18741ce858b0316024403192b701861b4c3e387030d9e1f5438c88c3043e1abc04d918f056e09248e0824505ae06e410046af873a19b4765924d0ade30bc1928d508ac3062c46181070122018c2b0871b2592030c36787d50d7a1abc77c8e9f043e06fc360890da1fe49ec77b46af8122018c06186d10fae1c3437388c302ce19b41858c35111605a400882350492093412586af00c6030c36987c70e061b3c3ea8719043e4a1238dc431020e058438d880b1d791c6e0c584311186041c14289190e360f2476345618ac2041c96488c302ce0244031866d01861b443eb86e70e1a243474f830b111605a400882350492093412586af9bc21abc737490d8da61f1c3818063043e15a49034561873a230c2188ebb1c2a3af40ca85610e35230e083816702c219b4461890d1dbe07ec74c8ae31daa380c2168e191d6e16bc1118a749c330a7c8be4ae383f63a6476f867b0cda187430a8677073a15bc2c58d4d185e29cc10d8e19045a16bc1178ed715c645ac13c4e199d6e0a7c73b490da486230e08381670122018c76881951c323b7c14980c30da21b4c3eb87c70dce1c343b486df1186380c486929d1c6e3ada486ced1032a4b0c74c48c3820e3b440ca809100c6386476f829301861b4c3e3876102ce243494e88c2921b3b7c486842f068d38660838ed1032a10c470c929d054a230c55b4e19820e3b440ca809100c6465474c80c30da61f1c36f92c291873adc46183bf1db5380e3368e029613087c5844d8d8122018c06186d10fae1da40b380390012001c01d83e31b1a37ec1fc824901653636048806301861b4c3e3870302ce087c8c8820105ae470248cc161101524361ce86150c3a162c3368ed11d323b7c76e86970ade3542461c09100c6041c96480c30da61f1c3b086d10fae1b9c1168167253e47f238dc09100c6030c36987c70e061b443eb86e70d9e1f5438c86bd02ce3a5475e821f00ee0014003816904020c6c15b45d7a56e3634199410782ce058433682ab020e01b494e82970e3610744618e1d156e175c2b380fb01c224642ec89128baf4af40b381610cda175c185851511164a1a461c297073a16b42f886b68e37062c0838297253a01b4155816702c219b477888c306720b5c38d8ab71de6243407d85ad01c2025c48985af1bd924360b080fb01c2025c929471b8122018c5708bd1051a030c36987c70dbe10b438d48c39de2041c14b929d00da0aac0b3809102c2018c6c58ab71c32030c36987c70dbe243446189171b2124362b380fb0b5a243407049178cda245a6c8c66d1d963af434b80fb123203826c5c42f08622b845e88d8b1812175a6c5c42d1df13026336830b0d2e30d25e8c431085a3c72570c42d1d81245e185888b1e0524361f98efa91870a5c94e806d02ce058433685d715c24614461830b1862222c2d792871e29230e0318d8a8baf) (ReplayFast.packedGroup 6 0x95c12381b90e361a4c16e8e3f1c5637542b780e7043a466a38dc6b31c7a1594359c66d0e3515ae30a861d0b1615ac3598ea71d2a0c2c2d78e8c8e97185430e858b0cda3ad47248f1d05ba15a438dcb8d02ca2f3a388c2f91c820b745c68beb063a2e82359c2dd0d660c2c717456b8ad60c2c6bf45d7802636ac18585d68dc3005c35487d70ebe480a050c0a101360a5412380270dc21bfe07d86e7885a0382349c1790dfd0c26184869321d91b86050809b052a091c01391050d9303ec2d8c42f01c105d690b80a6814302840ba86c91cb105d60ca81931c7102868ec80130be213442d88175014236dc07b86af802636dc03783cf010e0586027804d24bd0286310861505f2058418580a11d5639047938067037e041416e8b93171e175496282088143188430a82f902c20c2c2eb80f701421b9c18582dd0a2a4aba1f0c4c5230e0b7475840a1861619b44378871170e2e3c1ef85150b5e0f840828eb5037e0b7c09e86e10f721ac43888017046a00e40508249015637ea0bac5b10be2134430a861d0b161abc0ba8efa8d5f18542f8861d0b1616c4268862105f20c2c3578eab1c823c9c91382dd17191abe2d885f109a2188430a82f906161abc30a861d0b161acc373ceb50d8316bc95746b385ba38fc72485151b1d1abe30a861d0b162e3c5c685af1d6a15a478e45d78026369c6cd8d831b9516c62f884d10c42185417c8161002636ac75e8ec31d2a38bc765806b01ee0b74211856b05be0f3c0738de30adb0134043456b9d96361c336861d0c2a198c760858b0b622e345e78beb17ce0c2426384c10d2616ac2d190ec89a34bb40b841759d3e3be42b3856f0b5e041e0838165189105860b0828b05123a7a0b0c56b1d79004e37381750bae1b9c0ba801302c213443598e5089a315b40098e531c9e087c33686af224e0f540ba84d10c3a18543608ef30b1648948e589e722d646e2360d24302e91abe373817502c21acc0ba816102021b022ebc16105460ce417580131cad15b62b68174868f018c06180630da61f1c36f92e1026505d600981750dce39620bac66d02ea449c4ae4175868e175c1a392b702ea1b9c0098e6b0d82394c7308e4f012a108c35786c98332389a357c21f01da026c009806301861b4c3e387031c4e0b7435782008baf4a7437386c08a2b175c72443f79dae3adc2d78ede868f004c0b08431068e14540ba816123320fda2d6c2dd02790fde8ca80131ca6393c076821f1c4e399c0cc82dd0296457a1a3c161233210c40ba80131ca639841428095068e0a942f5855f031e1c2a1a3c345083e05d40098e5301da393c10f8e6700c60efc1d0875d0faa1af40a7807a85b30f745244175802613440b0866d0be20b6472c8567013205d401983470b5e3bec21583f6868f0b641a382951d790b662f8816105b24a7414b91990b590b6616c801302c219b4364871b013a449c1fb8e5f006605d238dc6c90be20b640b091990026058472f86c100de45d2364c5f1256e0b64009816100c619b436483d5013a0fdc01a8033067e458c7358e4f244a109c1d487650f261c1c4e2801300c6394411192068d9305842f892b723321b22373c16123311b261ce86b70026018c7358e4f1cc21b042b7834525360ea472687650376086c3c9870704051b0600992ee85b3004c268816101be0b6494e86c90d822f42364c0df01b217c494e85ad0cda034c0b081750062084430e8615073a1602355c09323d916b600984d102c239ac2d6910285b3004c21780df01a613440b0866d05b22f4435581750062091c360cae10b5e16b42168f148d5710b472f42d981be05842d682d90be24adc0b09199083a037c069801309a239ac7278e612206025494d8257048e39346ec81b901ca47c22ebc5af1c5d16c6765856f1d2915ae1478e948a2b306c8cc8e5e87cf46bc35e4347802605843368e591d7a02648ed817485b306640ce8e4682cf3b0c94d8e88802703ac00941079d3e159c336861d0c2a162c77c856f1a99004e0b38161020e004c20e80c105b20d1c77981fb07e6109c91b8e191bfa087c1f34347a4860b66009810702ce19b41a382d907e6175c00982d90cda4a042b39127084e145216cc347002610740b082d900da306c15288410ad63be420f8efa8ad710740b0884102ce19b418588151862222c1ec80e1089e305216cc56b068e004c05f80c100c601c416c86ab1d3e3be410f8e390e96041434886db0dc21f543dc86bd0e0a01cc90380410abe16c2355c56b068e059c33685d7861615c619d8bf685b315ac1a38013083e22040098425083e041c0b3830b0bae0b642b845d7845a19ec33686771e4645ac13c8df7049a2ad22b5c013083a041c0b0856b054a2adc420841f1dad15ae0838ed102ce144e3108615097f0be42b043478026041c0b3866d0c4218541a383f3097e109c2118dfd013646b428a912705f23bec156c33b055912fe33685671d96026c8d68eb5043e0cec51b43f39c263b7a1a3c013020e05841228ebd068e493c1ea84210ad63b221a3ce69097d091620e880a8027041c0b388c30026091477981fb0bae0d1c58483e780c601c4336861d0c2a289453c8a750baa08bc2d7921914e50d1e0838013048a07ec2eb8ef31186059c048815f02c2018c336861d0c2a0d1c70c8e95043e29e453a85d514e6162c1ce924f23a2))))) (q (q (q (ReplayFast.packedGroup 6 0x65404886210c2a059c06780db026e3aac76b8f2700ce0cec07782f91c824a4416e8b81174e0c2c2ec8ec325be47aa09bc1670192036c06780a1020e0aa41218247040a099412486210c2a0be42b084c1098e46540ca80910cc604dc19d80ef25220f7c18485ab0b460f846c28e2d05b60b7a1f0c06723d50c2675a8e9100ce08648c841378c42185417c8e991b123b7c95982df25120c245c985d5026e1aca184c1650ac10b7e2b084c1098e198c18492908553188430a82f9232a0aa42b0819501220cec077929107be145403280c30daa1ee43a283e10b5e0b7c74a43e1832a3ad476582dd25190aa61fb929f255d09163368bf717fe13142d78f2c82cf02840839195032a0244009866d02ce37047558ed71e4e019c19d80ef048a026c1548f231bda027c217852309861bec3dc86d522d2030a154cf270cda1a5c64581651805091676b833b0026370403582a91d8612fc185809701e216c42b641678142041c0b3824507e6144c1f043098b56168c5c08309174d144e04d9195032a0244009866d067603bc2898eb51b4e48dc217852309861bec3dc86d501860194716451381de0cec04d8195012219b403385130846030c36787d50dee15ac21784c30a4515ae0778423002615aa289c06701de0cec04d8195002619b46e5842f0a46130c37c87c70dbe392408285ac89871494078804d00d606dc09f80ad088e02121f0d19501de4a5c0bc8dfb08460f821f9c0a1020e0fcc261857101e201342eb8195012203bc03391950846030c36987c70ec2144c03587110846019c9028f188baf188430a8f2d098a0ab2261c0130cda372c28784c31b8d0fce28992e4848b46540098daf1d320fcc0358245009a03c4388895c848b379407382df1c65081604d867b0cee46dc12141678142041c1548245040a175c0358167012e03c42d841678142041c33d82450cee09e492986d7014246540b345d78026372c6d585af06161eaa122c6210c2a0fdc94f8c18820f0284083809b0542091c0e381b9004e007c30e8615048a032406e85eb026e1c6c0098da701de491c033833b25a904de2af81b9004e007c8ca81950026187430a8daf1d3238cc9598067020a08242c38707079e1e4c04286e3027e04da122c6770cf6026c1508243048e071c13e8027049209148ca819501221b442eb80131b4e03bc923806706764642368c0131b5e175e078926c820f028408385d71d563b0c0df80671dae0cec077822125a9175e08380dd01b617ac06480d50142188430e861505f21b442eb830b0dc2013438dc5870e230f3c04346e18026369c6d78d9b06760b745c046d18cf602843108615020e037406d85eb05f215842af9195032a024433b82790bae0c2c8e686d10daf49f46f046d180ce1b4411092068da306fc03387070e061e4c3e386d70e1e08ec1ef91a28baf465475b8e951c5e019c19d80ef05ba08848904205840a15c67588513898a144a083c0a1020e3b0c18580131b8201ac76b866d067612fc078804d0ada10f42918451010d15b63368bf7180619e433a8f230a1614bc5fc44bf9d863b5c33d86772545041e21880a1232a065404880130cda041c6d38e951d3201ac07c830b067603bc43e8bff17ee0f741ef84c517e6030c75886cf0a461f5429284470dee06dc0bb8179027e381c6f080550109041e0508431232a19b4102852302ce03d425f830b020e15b4026851300d60cec5ff83dd17e6111c043456d802619b4077833b17fe2fdc1ef856b85be366a083c0a1040a4654218866d0a46059c25f830b01ea144c2b58107035e2ffc1ee844b17e515ae310861507be3062083c0131b5e06fc1858067032a024408344bfa32a3adc19d80ef0a2605945ff83df1e1d059e33d867704f2494c8e6830b02ce0cec0778ab317fe09341ef83e185be375211ac6d50185081603380a1232a06540488235040a0c2c25f8513067603bc5ff83df01861b543dc874507c24a3225fc6210c2a3b7426284be840b027c31086151d6e0814156c2f9055908d633d867704f2494c18591cd02ce131493e8df682cf19b42b8410781861b443eb870d046a09248f040a18142033c06d8189020e39647308e4f012a019c14785f109a239ac94d82570486091c2118e4d1bb2092400f804302ce039c0ba41678026367c1fd90fd1cb9041e05080db019e004c30e8615020e059c6db85f10ad63af412380350dc115ae0b385f12502159c95b80a11d3e49dc77d80131b6e041c0c480c901aa16bc1e7856d00ce004c6db80911bd2039c06186d10fae1c34043823700a2094473e41678c4218542f8856b1d560be472082dd02ce3c9c30e861506162e4c5c785d50b062e322b5c5f1020e028406d80cf0c3a18542eb8257048e00d4370856a8baf0284310861505f217c408380c901aa175c1e7856d0c42185417c925306161b0494946e18b0643ea35bc0131b96143c6e38c091b56095c0e1416782ce087491a8a0a8d270eb4043456b8026070e0bc8d94820f024405080dd24160f5c35b856b1df63a7c2b38ef924ee0d142b78e39020a041c2d78ebd03864a6c73e80430dc1041e30a8e9f01ba0f5c2b38ef90ade18742c581068ad7185405080dd07ae18742c586210ad63aac79392270e2115ae05080dd07ae4adc30a861d0b161adc90580910312036c067862105f21d2c2b5822d2536) (ReplayFast.packedGroup 6 0x4ca1f1c09507c50b4e31982d285a318cc16842d58c660b52241c63109051206318848088ff18c423f42cf8c660b3a11dc09304750fa604a83e88d33199434c430f8cd60c3a267c669099d132e33484ca8e3719a487343158cd60c52189c66b06250c46335831088fb18c423e469b8cca1a6a34fc6650d3d1c5e31a91108e271f3c3e247118f9e1cc2386c7cf0f3919863ee86608de31f74378460d8f8e1832383c7d524011c0e3ea87b28dfb1d4c3a846fb8ea61cfa37bc7530e551bd63a987168de71d4c37a46e18f321e5a36fc7990f191b6e3cc877c8daf1e643b946d58f321bca369c7bf0f5d1b463df87708d9f1efc3cf46098fd21822360c7e90f511ade3a487bc8d671d243d346b18e921d6a357c7930f751ab63c987a48d531ee43c245d78fae175a34ac7d70ead1a4e3eb86fc8ce71f9433946638fc619ca330c7db0ce5197e3f086728cbb1f7c33946098f82182200bc6b1002d183635680168baf1aa400b45ad8616065414583268213019c0844571820a01948e2456d81e201348de456b80da45ea2b3c6332505158604d9130847f026c11f455d8c6a19822adc05b22510fbe04e83ee8167025c05940af812e02ba2abc6370aad083e036820e87e302741f843f5813a0fd210bc06d042d084e0368212842301b4108421580da0852123c09b048d090604d82408487026c121448b8c72122a26ec66d09b9137e33684de89c319b427044db8cda136a1d9c06f076502160358084811701ac04540ad812e02b2055c097015502c604b80b08aab18dc2aa45598c6e157228ac6370ab1144e31b855a892318e4248448d8c721232244c6390911123e31c848e810f01ac04345118c6a197a287c6350cb905be04c816e82db02640b64173813205ca271c66d09c5020e1ea808289a3004c91f44c78c92453a262c0512211130e03690da8983004c6e244bf802637021fbc0131b790fce0098dba87af004c6d743998026368a1a6c0131b6d0d2e0bc81771f690cce8fd870c861b148c23484e084af47fc0e1c7930e8d05c684982dd2085020e050926501420cc4310861501060bd20b0c7490ed902d6028912a8107028414c8335019e0354064808301420a6419a80c901aa033c05a8161009a021c22480ac82c3028414c833501920e6415e40b585ae02d40508299066a068c0098da70a1e0584009866d14ea48f410e8da282c3004c0e18170816b028414c83350192035406780b50107095c4e2801f02c20d3404141618026070c6cf40b581420a6419a80dd0192035418680b5069616bc19981610bd61a4c1eb434b81423a5414883f2816b028414c83350192496c18682bd016a068c06a834b0b5e0fce2f88332873319ec33b827b00a244ac1a6c15124bd0d2e04a8e511d9210841a591a102a249121a5c67b0cee09ec6f180512256039c09f91b2861b004c6d585af0be2372a05ac0a105320cd40d180c9016a0aac04a83190cda198c7168e271b024b8c723918708420af412483f31c5e0e641448c87046e3554618870f0e260c3419e87c70f261d34381876b0fba08241f487c30c860d2c1a6860887e7389c12b9294873317c428a42ad81fe0504099426580660e62122c09903421b22061c0131b65028605086150c3e46640d0849a816b01940338e2c8143028494e80b51cc213440838e5f083e0d14122929d23b239640c781071cbe01a4728828b1ca603bc06186d30f8e1d8419d82a500da09940e2915d04210996729929d1ca219ec33b8e4d04ea092c11389da848b02d4050929d0be213420e0c035073102d633a80b5014219dc2fb810712b902d6050929d00da004c306861d0c2a19dc14b80b50be207046db8efb1d7a159c2d782451df216041088563003e071487e8e7d0aae3bdc2a68d6a838317c405a80a1052e4a7403680130c1a187430a8677038237047618f270616091478a85810422158c00f81c521fa3a242ab8f090a9a31020e0c5f1016a028414b806d0c2a187c0e0849d048b10bc07b86790cee0f3c043801b009a014c943841b0a3a115a11cc3ad0939070694e8e0b052e01b4009860d0cda187433b8dcb1b56108c2d7830b186207043eb87b5047236f42ef855f042243fc0e28dbb0aaa368c2a68c428473108c2b185de816b004c30a861f016a36dc07b86af092d059e06186d50f721e4428840b581420a5c94e80b51e463b0c18582651e4e1a5c8d481a5113502d634a80a1052e4a748ec82ad25a61adc07b82bd049212fc1fb80b507e63cb476485af0616059c11c824505ae1c3c0da871f1c8d0fce14b806d0c2a187c26281a507e6245c21684a0897f10842118f2c87ef4a74969869523b20fdc7968ec90b5e0c2c449925504710fde94e92d30d2a4764262856105ae06941f98c09249239221f9c297253a01b49738d8b1b210c2692a823a855b0284132d105020f10ec60d40a1820e39840508e59232a394c72c8e4f02e2188430a826507be0ab2132c09501de063c03380c30d9e1f5438c8221258d04d602990f8820f041c0508ed11d3e0a0c03380131b6e03e4184826502690f8615085ea855301ac154413581de062c0098db71dfe38e40828149026a1b6c3ea8719056605e412491e11bd10c2630a861f05bf0f3c24e42a980a2021a132c0131b6e01ac10c808700a239f20b3c30b0d8104de26384c121d9041e08380a1232a)) (q (ReplayFast.packedGroup 6 0x3b2676482e49d9b3f240c090069d970b9432c8ec98d721f4a763c02b003604ba761c2c322253b0628584ca9d7f027404c8ebd88d2138275dc03b00ea4a2c19447978c820b1c168879705c93ade091884c9d6b247c23e4eb182f23fb2755d00903023f2a753c17702f23eba74fc1791fd13a6614e81cd04213a561e382290a9a2932748d2d7108a04ca746c2971cf93a265328a5706d2291a742c5bf045e4594918830e83a7074c0ea86289d03024c140850c9cfb071410843e9883e0d141d492b907d139de21183450ade0ea21d3c56f074d39ce27f8dca9cdf0a3c0ce92149cd7052c09d4e69833e05b2733c6430d35398602880849cbf1f9c3e44e5d8a6a1542621cc43074139667db814b1f41395e3258e5385fa143a728c06f093d36066c083a69c9f15f410b45e18b5e1782726c09b053e0382724d0f71f69391e1e28479096d391607f81051f4539062eb86be9c7f01948d84e3d80be00da71cc53f0ca218a2199c28105620ccc8e44e37884e158c1d14e1d88663872719c18d23ee04ea717c4ef0a521e543bb83b9090502be07980ae8e9f44d43a74e2d864a437c87291429c5702b413c4e2785320ce2370c6e10fdd3896280868e9c4714042444131821605b2095c131003a04aa49fc6230aa924ee2318732905f20bc49d86a1127d38761ab83b28737171c3474391872200841cd4e198d421a3a703c3510725367e89b86170aad24fe4178717127524b616086f7059d247e36d866290cb13f4231848a905f2194417892c91a716ec6cf486590ca234a189c31d062523961c4848e91a72394469893f0c7a381c48f84af0cb123e632984a091cb381c48f88e5127e18f432c84a511f238561c18e1388c21232703c4511c0d382e160831f05c9381e49f863d11a6381c32c45b78cbe1b4c2db43538c46155c2aa805f06a60e4a703c8e5095223e46f6c501121f118424548e59bda239427b88f8905f166c41748e59c0e243c2318ded09ca13e447284890e660e244698599125921963e5873710c9381e2768dec9c071ce46fed1350fb137ee32982f29bef142426e4df19bba11fa6f6c1170122023c0c386ef246221926f4c36309113796329849a9bc714f401b4de18a1613326eec6db0fa219626ecc63d0cb11f363e6847f0bf619626eac53d0a7600da6e5c46909b92196048809310c9371e15c8f209b3713a46cd4dc58246061a6e0c6d30cbd36f633985f90cb1223e8b282c324620c52432c88f10ca36ee16183149b6f071c1204d9f812a024c6cf4db3a29619626d7cda70f1536ae39c8da78f9a19626d1c42f08aa03826cfc5350b6d366e22d84ce9b2b0a7c93f4d9180ce1d9490889d9242a00341014d8f812a108c3834d8d803a07c26c5c4ff09c1362602c80ac9b0f016c0fb4d85868a0f046c1c3a31b030f9c03b475380ca1d4c88c813c9aff0a1419d83269aa318dc0fb4d4d808203b411583c700ed321e07483fb008a029a0bac3fb008a05d2624c04107760e8c621c3e700e930c602680ac985f00948b04c1b8a3e11a426d4c198ba2106a26bc4d702dd30560cc82dd0265302623484fb0a2e136a5f3d20d0dc51ea612587a88af315cc2bc862897a3150c314435986b60d64314430981260a2c1858308901b20341014b0985ba03fc084918b026505c60b890b095c70d541c94ae1885a0eca20bc461091109be1378416956f453c1834ab5940608ea559c1bb10e620341004a758e4a0b4a539d145067929260c08fce938b03dc3e7c04f0f9d26f68fc813a8be717d42f9868e92bb0a3490a491981be115a48bc5050d1d243614c81a30d91230e0d1886e91371184399489386820e82445c05f072522061aa839690fb0a0c2b285de90df0a9c887484185860c3a40ac5050915202e16787f98e461d3419e47e9839607da3f2c42d08ad1f8e07a841501591f861a783928fbf0b5c19b47dd806a0e523edc2830aca1f5e89182028fab1c243b383a48f9f05448de47c7a3ce0ada3e2c1cb03f11f0e1a783b28f83064c3cc47bf8c121c8220bc417015d1ef60c9810524751eee153827788760382139c2770d1609ca3dcc3cf05511ed688b923a8f6744542a847af8212462c2b847ab869e0e5a3d4c281037a48ac11b435586aa0d4c31447a780e61e9642285708f3f0a9c19b479d80e61e6635e91cf24751e5e39687208f27013c8de47918e0a445c09e478d828e15c23c2c65305f10bde8fc813c85df0bbc30d82f68efb483c1d14773820a04f21a3c06d068d1dc6214928e832f065c8d94175811e05d23b6c06723351da633292228e17025438547618506460a353c0690d4d1d7e0c691de8933126424d475d812649ba3adc285258d1d5e04a87f88ea7108490147518cca48823a5c63522391d2602d9124855b063415646ff80de1bfa348c18d0d211d1e0c692628653023c19447458512487a39fc66b24651cc633592728e57016c0f8471f8cca451a03bc06300ed01ce031807280f3018c03c407580c601d203dc06300f516de33385b68b6b199c2da45b38cce16ca266c6690999132633484c88aa318bc2a8420180ce0802053c08f014d08de049823682d302440b443a580d20e921d1c06907450f9604a83e4874301a41d043a980d20ea21d3c069074d082603382088407019c101420780ce081a09ec065027904e603281388277019409d413380ca) (q (ReplayFast.packedGroup 6 0x2004009806f00da3cb40c08fdc9e5b20040a2801304460534075803d00de01cc35e91cf03023efc07f86909003036406383b511e2115c0a280130826102c4004901878e433a478c14500260354037802511e205b47e648f182ee03540638025003202b4209840b11e230248b048f180de419c1e2906a9003031c00c80ab02ee0534075803d01aa01bc0368061004a099c138816d20d241248299067209e40ec1a1887301fe200435f4145828a004a400c093037e175a0a2c06f00d63e5c47884a300d601bc7a98145022e0354012815502ee20047ae8f2d093d23c6035806f022e035401288f102ee45847ae48f180de219424f8517233623c42578900a13f023c14180e90db14206037806d0c9e161a823c2dd0e8d3fd632784a09e93095405345898dee0b52009c013097f1424728440fa2aa0b420fcc1bf0ed9004e25f83c10b1207e425f840f0d4a004c1da80d500de01b42958f49208e427c78b80eb028e06341e382232196472c3478ff5215a0a0c3a391e505ae431c3cf85f69feb01bc0138ff5210200fc037806d213e088c03986bd237e17c486c856522894336144921a9feb09a43954f49879212fa559c21b1565103e35283b500de435c1e290cd081e14ba25fc58900de01ac25f8ff5077a3d2479b80d500de01ac09881791eb9402e1dc8f929feb01ac7a48f3900d6035409881791ebd3d26063801901593d0e10c914a9e8311847114f2d8a2e458225fc44b03f1103e0148019081e121c1c94083810612fa784c4e91e1138be79687d883f338bc0fc919b124620442c9891c9c5f47542c44c2f8a0a105a49cc7cb12571c8c78e48f7a01605e47d9458991ee01ac03785891e8523de1e0919b00d63d240fc892b11ed246e8e8891a925701ac0aa48f780d623dc1db8f411256200425a8922925701ac1da80290032145c6f68393082630bc8d648f780d63d1a41cc7632422445c90a800b247507e641c852503f201bc03588f71f2d20e6292919b03f201bc036806b095e128c7fa890112724654329887911ee3dc40ff883891ef0ef40fc83b523360364063806d00d63e747ba8457077215a41fc8f9308123e6c8ed89391c5e24ac1c488f6a3e314e42ab492b8b26166449551eb8c46185c24e51e39b1e1af2819c28f23c93fd625784a312022046327919483f340cc1e080eb078e0f241da80d9018e01bc0369047213e432c0a3822308ae0fe42098ff5007601cc35f86cb0652009400c812f049201bc00c8027071207e44089080a3c306cc45d5033878240ca8efc72305a9476e1a2841f01b203542af8523097a47141d4503380de16261e490328b0b162430b8584a3b3141448751d5804a00640974fcd830205dc7e6439b8c6e0e6a8e9c46111cb141447251d18c9e45aa8e6c63d0d31472e01480190b92171c1ca51c5a5720f8a8e0c31d22ad46de0128019025146ce1a283e2985f035461751b18f961c8c16751ad9e5e05e479d4f33830205dc7994d838b920fc2003c015000e360a8d4c5c70aa90dc61b886950d7d46260359188a347139c3b451a18d7a46bc1d0480b8582202a624c34118911efe3df82cea33f4ac4159519181b2035403791910a45466e325914ea333192c8cac06f2327118424e519188d212727a6cf8902923d328c4cfff1e7e01ac8c3c1411e993ffe0a3814d1ffd1e463c88208a30b036406385c908ad460e18f871f1e7b0cf437e87f0904f15a479e47f7904e1fda8beceff0fb145ee10f821b20f145ae037806d22d314e42c34edf8d0e3b7a6bfc18f1afd458e87d915d8ca60d628a5c2830ed91a9e3538202a28f0d041db83a0a28b06ec898c2910405021602680f101091dae8ac820e87cb0f942ef86af0ed544ae0ce829325e91dce0c98772a253007c094512589b2441a891c2890411306e0cc813c87d713fc1f58c1a936703c4043496b8cbe1b4c2d9486190c2046c09189b290c325ac08e8b5290af112c1ca47f78ffe048c3fb4827823a046c42b48119022209c0ef88609023079c0f08810a24301b4108802d01c1447623091118ca618a2887c04f01113c0e2fd85fd1e05442629c85549c0f155c2aa805f1c0d44162e280a5080f197c3688406a2070ddc1c3803684cb007413250fd8b860784157825aa1f3016405950e78c663c4a86dc539075a161a2ffc6610bfe11fa821c38307a520364068076a013199444e50058c5a12bc2798db29ffb191c29b90ec9f9f13bc31882c7064a3a127e5c02d041d23a62e288e89f8b401c0bc8fac9f7b0b44796c6f70fa61962424c5bd10913cae27c84ed11c13c9e04b801b013600b40fb827a9def3b74753830b1ded3c8e04b809b04f209cc2e78ed49e431b3c3934f1d85820b4278cc64f04713c563e78edc9def025c04c8ef71d4d3c4e39285669dbb3b740bc8edd012e026c0bb8fa89e1f0344067809d067202823e6c4ef0c5a1294331865d0db61f32474c5bf11d13c2622d847e9df7027404c84fd1df53c0e23f8f0185a23bfe37b877e9df7118c2704ef79dd20b747fe81811f793bce01d80729de314242654ee9812e026480181811f893b7e6a8827a8e771b4c39d4edd812e026c04c8fc7030240126c2c41f1b093b6e29c86289daf09ec76ac01b005a07da6e0cdc10b693aae33586609d0b19ac7424e9f9d3e416a753c09701323a9c7554ecb8c823b2a768c7370e5d) (ReplayFast.packedGroup 6 0x4b6e35787648f9b048c3e652d989460dac23e52d58fd64b3267ec4e909ea33f2969c05f072d4b462ca8a6ea59f16fc33152cd8baa190c34c52a788b63ad208fc11f08fd325e9538c96a59704744b952c988564942780cf0109054b1e356876493db07944f652c5803e15aa961c5850a8215aa960c5bb0b7e2a9295fc4a516d54af62df90049bc715642ab838d1bc54aee2798d22a56f16fc31e9004a56b13cc63b4f219e420b52959cd29036632028a9d1530bed4abe0d98b709db7194c76d4eb58c623ad2956c0ff0fe546c68d890de88f719643e5879b0e46397423d82d4a54f06cc6ad52a585aa0b44303854d0901125e32783ad092d4a8e0d98d28a53f1294937529785820b3a2c4c5890ce51b4e32f86d30a6d4a4e2dd9292a52b2cc42d9c1b316dd0e7e01a8021073d14de29b85d50b65342607d82bc88071b5c201492d925a19ca569cd090b8617045694d0995da171468452938b7e16f456752918d4a14ba947c0a50cc61b5c202439f86be0d441cf528d894a49c2676c4f709e613e4676528980ae02b2679c4f919e54a1e15585f6a50b3c8416947a383ca29023d0c7a10f461bdc36d928105a54a0e252847ea503181c240527f8b7a16ec68551df83b2027c13d4f0382463c0c8ef5011a02205e47dd527d98e206cc681527b82be372a93bc42b244e0fc2939c42b07e1483e33986630dee1b6c9075271824611fa937c6331b65247e48f848288ff3c0c23f526b86ae10cc1f851b1858246c24b5c6670a6a16ec4b552678a72498e3278628a4bf167c2c98a84971f0b045c752538a0a1184929525b8366333a8efd1df0cb1492628292488883110475152558bf6450a929c4090911369e39c863d1b4d493e316862f16e9493666781b318b9357664c81b31ab949261c48488a48f004c46c489f8026227a922c0f9010d490e08b87d8a47f11ac01b52398b362a5291bc3071cf148d6322831f0d3548ce89f8840a45b19ac761c6331d8548ae751922786be0d442aa41d583aa071c2ab522588da00da911c4a50952334a910c6230c2e125a90fd1410d35486e1c09108a4330d8c2aa447f8cb21f2c391877708fd485e29c86490b01477e8ef87caa42711b4314520fa41e181c8e8520f82461202906c46d11f1482e2368114a413017c0fb4daf8c7a36ba70cc6351c31481e01081f6a40b2cb4901c1b316d12db60d98b6ca40312942414e5f9cbe19628fec31d188937c631e8df0927324e486f440f8582048c20790dea3f70e348fbc1ef0a2547d689a82d0a3b718b43188b58a3ab44d478e51d182460b42719c0651c65472e18e873ea35b128c2528cdca30b120c77f82d48b6f18bc2db5181821604ba2dbc6670b7616da23fc47f0c0e0b42447c66b111d16de29a85b6a2ab199431e8db2a2972cbc2dd8b2ca2630bfc77551058946129459f43e588460f92716c4f922090c263228e2c832b06541844edf8d063b7a805c4691bc939be0338e6e8ea7066c3a94b0983322c223edc2210fb53d262dd900a90df025c437404380863d2284fc067213d447631c911c874f109c1d34de189ce37823aec28b0eb91d6e077875a8eaf107c3ab4f5383423d4a3fec1a10ff901866f680609cbb16ec72e4e4f854a393a891c31f0e3d1e7e0d1879ea1db03d4056426f81ea09ba156c06505590ca607283289093171442450098cd640224d9c04d1365135e0d084d68fc701543f150d9a4a20fc42318351091d435e2b78006a19f02440498dbaa19710f415080e0a193071410750c7852e0852783c031003a07da621cf070006003c62150ad838a084a84dc6250b0d41ae0a39032a0d303b400350678c4e0bd2353c341074902c607a80b0800f001c3535053887a413e0d18522a09306fc891503b80b604ba805c36d1cb93fde280848a9fe72ce40918cba9fe3194c17a4fe586da0dac522486f80d603c44374c3181e230c27eec1c703e93efe23184dc9f2f06840984f858a8200da2b0c1cd0ac13dd60e982469ea710d426c85229ea3172c15e4f31804204a20a2c64f0b01031e16090ec805315bc89840138026051401483c100d63d5c1db8f51018e06047984f4389d2116c23e4f2d8d32439432c4f0583763d0a6f7c1171bd91ff626c91608fe706343f9439f83e2144a06cc18102ee3f42014c145078200a2030c06f093e036406a88650a4500a601483bd028900a60098145022e0ed40358def02aa01841cf841f100a3e6c40880290ffe3e4c1b387fd0302102c79c40619bde01ac009811702aa01b47ba814500c20b5c16e91811f1d1fce0778e3e80c31fcc0c6806b01fe018478291ef01ce3ce4063900a9e0b01b40358f7505060a447c285f11f3d37be0a080129203063407f923a91e3066c91d40298052006420490f710ca0e4a400c4571bda0e4a063c0c700320fde20980ac828b03540378025028a06340c5816d207505160a28013076a036406a80c700de00944788457230a200479689011bde0fdc27f91611f990fde0a680eb007a01bc03583f700c21a3c2f985ed078e088c03986bd03023f947fb8ff1050610246c78ff29bdf01bc0c08dee9203036406383b5230a115c03784130816105448083c71e0924060a680eb007a01bc03583f700c21a3c2f6890105220f1c11190c923c601ca796c0d9018e0ed422b814500de004c03681811fba104c1e3909a9003)))) (q (q (ReplayFast.packedGroup 6 0x36360188d8ca7c30d4401b53dfa77a302c2548c22a77b12949de477b9a7a1dec6b453dd80161c1a3bdcd7d19d6345c3bd8d56a7b70a7c12353d99d5e02829ebc35d07dd4f0e2de9112a68b4d1425793c2a3b718cc8ed4e51a32239429eacff11bf64f4e1518210a7a30a9c2f553cf867641629e6c4390765382e3228e0aa797314c18d8beea7934d243a78566a78f430434b90c2a78b04143f952ad812a108c95653c397562eb42528bb4a7734ee42fb4ec98c7a3b246ec53c1845e48ca9dfc651276218a2258d39b09614ece5a091b1176d48be18e8b8287cb16bc1f24ce599ca165452a517ba76648bc5054f7f9efe3d8c8bd9072a77b12bc60353bb98fe0c7461453b78ca6484a6d9c62d267e36ca9d8c2c9276d4e3e03680d7271d3dfe9d88f7ea77310c422b53b7859600da9dac42f08ad4ece18f8325143d26761528210933726744cd84b31971267625684a513394dbe31e936e9e5b18f4796534389de1c962b385bd0e492a562ca8a94896330041928ba4894f129c9a184b11a4d1dee2de877aa763089410c8f6ca75f440c9d4c65308da0b2c31453a78b2627d29a8d3a9274e4d429d6cde5093e11ac1d95053a0a61e12447c633111d4d3e9a78bc8a75712945c25347a68e318c63f84a319214d1e9a384a9094a316a9d4cceb1a7a128c6b453a78952129466b5399a46a4e6434d53a5a1660cec85553a3863a0c3a9d0c31b130d3dfe844917b1efd4e7e1668354988701a4621539d97ea0c945cc539b863e4e6618e8b90a72f32242858c90a72b04340878628a5c74b8c84482231efd17fe31885fe86c311ac1b052338ace0c74919539385860b045c4491d904a165448e5379a6f248d29c8ca8103fe35829c7c0d5066a0bba250c51d0941202e18d880aa5c708841158f6c99fb33f497149b7936e12a425689a2936f32fc25a89b68d9f1904367538d88b613a4226538b8c9e160a9c4c30705e94d9e2849122889b4d9c8b2443f889a10fc07052d58cc24b52942c2c1271139760f392851cb94e269c1848aa67b199c275933ca707045c889537d8c9e18a47c2c53f1f091c362dd86670c5e079c32e91350e1a4e0a72fc4ad12a937a630384ca8f7f170c9be47278c7a397a367c1e70b8618bc3df845903ce0b0416787270d9e37a42a8537d8c5e079c32e870d226a0b5416781170c0a4df4247538780be1f129c2c5c30b762bda790c4a509de18bc300854d254d11ee2cd8a1088ef16342cd8a7c88eb11ec23a84771e414e0e72e847905a94e069b387208f7f0b043df4a6f94b213ac53749ed83ce27b4554537f8bf61c6a9bec3630aa14dee8919379a2824a5a70cc5c91c314dde17d850e84ef01bc13b5293a52e077c543440187ba100288ac59d157d2b4e9498ad29e93199c31891151e914dd624d849d0872148a9b9c05502594dc62aa805f03e14b3e33392cea6df1964872869a896312c4660536d81ba115a8aac62d22a94dae21a9250a6d311ac31453678f0e132a9b2d1030aa9144617d8510a6c719943338d7c8bff13bc29487950eee17fa9b0c6610fd61a7a9afc43507e14d5629c9354a6bb0a94107535b8582444a9acc4ad023d4d5e29c8514a6ab0eb40a250e98b8e47c2678c1d915bb171c2ab477b88b60f74251836708fa1004368877a95972b2c2e285bd15b92b2e67885bf15953b6e22d871a9d83116c8744d558c6e3b6a680c6671aa918066de86f7059e18042fe8db295cf116c7604acd95ce16f42df8acc95cf34042e28ae6895712ac2c98595148d129e2539342a6a7129425484ad133912ae65e859f14cd129e25384ab19a94d4669484af19854d3e5ee84a317694d36160864105c54d2e27784e91a894d1e9a38c76a6930abc19e5105a20a2cfc5b784a316b144169a49105095e2cd29a4cb3709522d429a3c4af18ad4d165e084a917594d0e4e389a5094626e23fdc0130ff548062779200a683139c68e533f8c7a190431f8beaa22718cc8894dbd8fa636f2220c44108354cf68b2878721d14cee1c4933986a20fc268ad14105a12be631e8fbc95af2be42de85bf15ad2be657c85c51a294cde99b85bd0b7e2b5299bcaf70b8a344a79ecf3d0d354cd60ef82cea437173490d5333839607c26aac6650cd23552998c1df252d4cbe320926ea54f19a4953532d86a20fd28fac63d0c822fb22fcd1f50bf218047de532b822e243a994c5c70ab14c8e2e19322a64f079c0f289e2a64b0a5c2fb44f189e213ac2738d0289e335142788cfaa647079c49653218ca21504314531f8a0a122298ec1e703ca27aa98dcd690366329298cc4f309da351298bc4f309da2d728fac62d23e94c561608fbca62718b46d953118b3228ca987c1b319294bf689a870d05a64bf42a8530d89fa118c244886526170d44984c05d072947d6937865d0bfa47d2983c46309fa1222982c5c722114c0e0ec8556a60314f40f68556a5ff077c53d4f219e42397297ec363022e123a97dc4f316dd4be627c84f31a054bde0778f04a5e313cc97852f5822e2192978c4f919fd4bbe27984f91a094bb627984f916894bae27c8b46a5d3017c02d848ea5cf4abc599439f8b8e0e7a496c63312594b9618f90f4a5c7347c2758cf499df16f42dd8ceea5c313b42798d18a33b16f48ce52df863e202a8cec537233a4b3296ec5c30cc1276e0f381e513b52d0e27484f51685) (q (ReplayFast.packedGroup 6 0x182c3088238a97318d40918b3ea96f17a42fb4ff3a96218dc31a8ff3095252ca7f9d4b10c6e18d47f994b382462dd27f9c595296a3fcc1d694b29fe718dc31c8ff2a96b1844305849ca96718dc31a863908a2516aa58c6370c1618d431c8611296652d469785950b3e52c424e54b58c1618d431c86110b22166c2ce8d3504723302a59c6370c1618d431c861114ca29ac2cc858d148e08e453354b18c6e18e465d83ad1a5552be1d8849ea95b1914332832522cd52ae08587fc9d4713dc88944d58cd643d21aec35d09aa3a8aa54d395006d529e6c594a59f2e136a3eec01f0fb902ce02a80b2a92b525448754a3875a1602a50c5cf0aad5056a0a8036858b0b141684d87838a361a158d475044a0ac2a4fc461293b194c24e49838a1647320dac6890d1a09e20cac30b084616bc0ca8bff036a260aa4dd3d906a20282a4cc4611bc9525e6f68501292b01742445493864a0b1c18754918b9a1562a47c10b021e13727e4c1811f91523685785692119327e14782069743327c5fe83251741435e21390d686e301041a183fb06e25232128c25107f62b42a46c0e500ed4dfe15082468c8f191c0ff891ca0f341e4113821d211141e683c822120e5435628590e30f0e4dfc34c50a18c6213dc330509da1aa42742b190a0a1ab15a42b290d49baf05dc0c08dd6a007400c7d34eb79d6e2222a45c021010d52267db8179201d400e0bc900283773ec47d38fb3084e06ec1a083b70ef93f260bb8fc8a90f2a2450281e713d552160ef81e116e9520ea418b0703be2abaa41c1e503c22a62999c05126653f2e7e580e0a8eb00fca3a5481845601eaa3fc03f00e93d367a6814f028e4112a3ec21504220bb48ac547b806204a2958c02f07290ac695882b09e973d2c7af8147207951e629c90fea073063c81c547785ba04eaa3ac22500e551c6a3886c2a8e74c3427054718d5212daa37c03b00e93d2e0a781491e954ce62159338a8cf0074a33546d858e0c42a35c1a102d951a68f3875a9f8f024c0488fc6866706f41258332a8cf00cc1ca539f806a00cc9cf469d831a1a74099546585020adaa31c05103ee07c4a30c5cf0aa9517e0e6829d041d5176027812ca8b7356469584a51ad9516607d9457879e021aa2acd910746514e00780150ed927264e48c93035a26624e4c1b30356272296dd2db0bbd0b9e032806705cd51461528214a89f048c27b847ea33f03b48cf807695a327748cd8ad50b2a166c2cf8ad1159e2af4930c3ad0c9e14e498290e9070e49842c346a38d461c5aa26c53f075e161a1afc62309ba13841af935ea897189c30d849aa89311b424e52a1a4620c4293fc05f27c144ee89d84caa0d30a0c83443e3a4fe35c42e08d1282c30d1420f8069012a064c36c92a102c248741f181652391511e1a1804b002d511604d809704e6203aa21c425228d510604d829d01c150fe20f8345074150f60cd813ca87703d4215840b015a00841f75437a86e1d327dfc4fd1f7d50e60768076a3c31b0c03a4af99c060c424a4c4ef250524ae8ab892b0fd522dea1c82f8897f0b0c57c40618c96209425f88b70966129401280190ca6252409480610ffd252603582ff02b522de8f0882490f345043ec44bf897e22dc8cd80d701aa194c43c8949066e0c7c460c2ff216522de32588ba91670c6ca1944bf897e18ec32c87c921c6193ca1d88b311824b3445b543b83662092a1cc3190e4d50de39b9432a86b048c78e48038b1a200aa0ec2c1283950ce1618310a83b12cca0e543182be1cc2a17c3832351390627b84829247189430b82f49237390403b4825904a246c8cd8922923b0b1c18d82e2923724742cd891aa85b171ca15c383221150a62be899c9203050448052e189ee4b828fdc5d123f521be0d1886e808703a4021518789f6461a980c5cf260131463328c50a49f18cc92754278c9a1a8c9bb5425a24e0282063c633018d3ff63338ffc826f19a409b477185261dc28f7c06523dd065e04881969073019441c477d8ade1df4014542388960fc296ec62f25b91b8629486e12285247e318891ea843048c3ec541f80ba0e4aa0ec11b1f79506e28b9223a44632fc2578d24a833142c38f503380a6022210dcf5f20964194828903d043640ca20dc097013a106aa0bc099013a1382a0ad3b1276d504e6f294118c4e37eaa07c3b10bce0512a06c6190c360452a05c3890aa9502629d837d0aa92c6e2c98b1aa54f13a49535407a22621aaa02c6250c2e0bcaa01c45b09015006284852e92eb0c744ba534f83460cd29a2c34f276142163288586a1074d149a7507fa0fe420c84253ff87ea02820eac1d5048d4f2e9e58ca4a7fb091c48cc0cb12314fee92880a0a7f34db429153698ca64da29fbc27b04fa0ae4123521f863a487c2b352298b2a317a8c3c5171b953ffe7ff91871e7d0f5e91483d6a7eb0b0c9f84def9bde1f629e4c1df2791484e28b852e98a319ac3338c50a1a317f48a1507b845a210283bc64f24253f5e7eb907b049a41da862d0d121894f8604e93e0a7e71a042fb53eb8cda4faa9f8c31d0621420e34b9082a7df0f5c91480a0a1a7031406882bca1a3434434b90d2a7db167c2c98a90a7d74ec4888c4692221137e18684de873f0e7c1f84305860a42ca9b6c0c926d94fa602f8554a7cf12ac25284a927cb33449f1c59514954dc631281c926e1) (ReplayFast.packedGroup 6 0x26444c816520de142c4a5432f8706105a0bec16100463bec06980cf0a46008c0b0919b124e3bec48a84e71296142c2309499249221ec4a28933249e19142dd8769063e22fa011d19b02c2027404c817d004614247cc4023a3362514011816102fa100c27f832e880719b406980cf013a026426f432f924e252c332890309de18c447585bd065e0eb496a893c865f03143f2417d928a249c4a580d3019e245429189030a161994318809d013205f444c816520de16a49c6417d812e00ac00d809b0132415c7f1817d025e407a0b0c6a3089623ac0b084f509d63d520b0c1611096112c47589450132461c48a83dd0b7a21ac31980a508064b3a0b0c44b11d6251404c9187129622fc2de891509d6226418e816082ff18bc4b54171841e160a0b0c86b0cd618cc04b809b09aa3c4c15581d904e504de0a190248047466c01140a38d021c5a046c67f226d008e44c883b004608a411588bf10d6159c391874d011a028c8e5894a81470c2c19e408da466252a011c0d1005a008c0b88137042240248a8893d107622642cb88db08a20234197907903b22514435863308924be439288ea811b008c0b8813722a224f441d802d01a208440518227011904de0b88023026e19347ac86a10a1e0bec0b088b50356201a0b0c01b005604a401680d10422058209bc899026e20ec1558171117e0344435817f127a00b410880990bde424482f821d06161fe42b345ef81a603442b185690bd6426209bc83b02e204dc068893d0b2e236c01682110056006c19785ef208604ba324c1d91e2517be0b8893d02c3025c04c8f33104e0582197c0c5012e02643e781610ad23ba40bb900282ff05c449e802d01a20844062809b0f363c548438569214d05c609b817121d20764263808d81a2033c19a80971132252c43588bf063a472c0bc8f34804704dc046817f065e3c3c31b80d301a2033c01180c50036021c7e5921b22d21614324887b128a22649b188eb1dee171c87485ef058e16f408b82bd04d21a3c2729406865f034c06880cf004603141978fcb22d2192443d82ff117e53a44a5479b9ef615a47b4417f826e02340bf80d301a221d42f588771f2905fe86985cf005a05fc350914f1b3e185c118d16d28c505fe17f80d1019e0cbc016821710f622fc44c893d063652320b0cfcd11ed028e7c185691ed5023604680d1019e0cda046c137013a025c046809b013205fc3cd87f510f6251445f88991e6e0c6c7ad8f791e6a3e347c08f4f046208bc11980e9083e0d140c9810502c2028c8d5479b826e034c068879b0bd61a842e385f690ef034406985eb005a085c43b8f708f3703442e3879a9e6f026c04c8f7b1f163d7243bc56910ed1e6e29c86490b0e43248f8417fa33622fc43d88990636008c06780d3018a03447e58171127a0bfca464171a2da4c1209bcf3702fe466c49993bd127a18bc43d80d301a2033c01180c5013a025c04c8fcb107616142e9894b128a19142dd8535066e22fc44c8ef7273648d416387cf0fd605c4857908d20b63fa43cd821d026e47142a84f658c36426a77bc87b01a2033c19c8ef711313d867d2854d1f6105fe79b817f1eb31934062801b0a2246f27aad217120505fea7589451076252c49980970136226445f831d1daa05fc139884b055e0784117907482ff22fc41d82ab113225142dd862f012e21ac0f28fd502fe1cfa79bcf6101a2033c79b894111220cd445a831d01a2006c0168211106207dc7b7821d1ec93cde7b08f370ad23d542c880d1019e00b419a8211107e205c7ac8f6e9eab0344067802d126a223419a88b1063a08447b7487781a2034c2f580d1005a085c04e8f73013653b47bb8563126d21d6068802d042e033c19b887510ee24dc4a388950ad20c947b7487581a200b410b80d3013617ac7aa8f9129da15a443a8941064a2242a76cf690b5e3dda7c8cf790b5e3e427aac0d1005a085c04e8f8d1eaa3dcc84e82dd10e93d867b094eb81a2033c19a51c5868a107c1dc83fb238a0e8a7b0c4c71ec13d6600d802d03ee026c04c831d1162214440c81e51eb105fe0bf84d49ec321ac499801b013600b404c8899107607dc0f28f651eb33d641858f60a9d30c7c7c34f8b86163e2a79bc0991eba025c0bc8f36a77b164441d52179df624527ccc46909c53dc67cc85651ee13e5604d8f7b013a3e547cc85af128a485c49b4de38b9a378a2ffc5ff277a128c89b8c0ea9cf199c2de84f90cc1539627984f7184551ae019846f1b1651ac26d4c2189da13dc61054e389da13cc61654e189e613b464151f78b9e0e3c8fb54df84f603ce07980aca5174a2c19454dba9b62d62a6ec1c52851536e1b68b4aa64f27f45b481e115454bfe99392ff15c9536630282cea8e351c403a54d7879a1272a6ac1811bcd534e31b805103ee071c0f986870d0626cc26282788f0346bc3c054d18c6e18e46908a6303ca2d42a67c9b9024625c21f3c3e7287d53360918cb8a99703d42098d88a96718dc31a94b2a9931a1433e94c78a3a14baa62c1231a4d530e31b86350c7246b666791ad1975530602987aaa97f18dc31c87aaa977348c25989b4a973129425689c29fe752c47f994b9095252c431b94bf024627fca5d858d140152fe09189f4a97b0f3c4d954b99fe652c431a812314093fce7f994b10b22166c2ce94b90c6a52ec0918b78a977))) (q (ReplayFast.packedGroup 6 0x396c3d38e3a826702f431c8133027e04aa099c017017a18dc7838e79021639540758e3501fa1f0409940bd8c6a02f418388751dd504ce0b8947e817b04fc43a801700e218dc78380fd1d1600fc43b82d702b2390c05e8133222e1b0c0b8822900f102f616b80bd016e06645598efd05d63ab243bc635226121d600b80711fe60554418c635060e383a00bc2bb1062005a423cff31c0920c600e808705bf182c30882de86cb0d942b285691e350d9675985631d49005e15d801d108e04fc31b8f0701fa00c415c8da110ce0b5c6cc85f11b92063409986e313b2005c1b282111b4a159410e914486cb183c30594a2802f03f415d801d108e219c6cc813f05ae05c40c68133222e019431b8f071b4200cc31c83971b72012c2a68b391976293446681db002e511c1b28dbf195a102c4188d9290cf18d417f8db0908f46f442c483f8c6a01d403b813f045248da0b8c171296920de31b86870c7209ec42692d290573a64746827a82e320dc1da860f0c1618d415c85f110560bfc77294bf21fe007c0b8482b905620dc1da883f1b722164a5f805d02a920fe15c80230dfe0f240c482d7106e211c721883f0275218e1838dfa906f0f1c41b485588521d7a41bc635106e0bfc4158db0906f0f0c1dc8f1705ae008c15c882b0be21bfc42a883710b318d41838db090ab372431b863504c209ac6d48da10a9a214c6df85af150e167c6b84853881649aa426c03500423b7a423c635027e0c1c775483f876a09241e4883f1bea208c785483f8792445c36186dd0d9618dc31a863901ca00ec194807309f216742cf822916ea34bca599184906f04fc0c4882b107e04ec41b83c71b2520fe1e38d98906f01141da86370c6a18e412486dd0d9620c4053836706d234bc2cf8e8890631b74365824907f2029e07380a690570ed415d8087009e014c4158e171fe63c2a415c3b505760f0c043804f1366209e6fa81811c3d208e02c94be904304fc0958307029a383a2f0c28d0bc1207e40f8223043a3d8a40fd07304523db2269c1a109a6465a40ec97512ed205e09192ca882b03d420a93b49027205c4094819863a0c7c5c446e1864a1b8240bc1ad035628e2409c95503662532201c52308060382407c11102d9201e2a68cba8f9f0c7c9174725979630ac18d8c808d8327cc4ed8a3a8c9318cc7164631966e1f64605450f8c9a4dda271c0f70837014c043434b9c0e0e420bec1232502444a011c17d08360d2c0118831103243a40ec883f1026192440b4023804605f420d834b0b3e143c44a84e30cd218b444288910f9e4c144438363070616f433186db0c61143e011859f083605f41a5850f0d8216f4392880f100e21542248852901f235422488e6900f0b0c87481d90ace1c84918816527e2237422488ec8d8322e449b90e910ce07644a3864982ca472a287c17d0696008c271841b0cd218b4287893721d21924433450f8696008c271841b02fa19a431680d1019e0cd4287894121d20764789886c8a1f0d2c011859f09c619a4316916524621e1c33087eb083605f431e81650a1e1b0445a88a1285a22aa360c09d01320c74189869b0b5e418a287cec11b361c9418e83130b5e1a6a26fc5bd2679106e0118595106e0d2c2c9881d0892207c1ee85bd09c619a431691650d8214dc41f41f588c2498a0bec0230836166c40980230836166c04d8837018a03440be82bd005a006c0fa880f0b32137c1a5809d012e079c7eb83dd0892143a271c4bd0bdd05f6271817c8feb18b487a44e38046092420d859b069612f4316801b005a07dca2282ab0bde20dc40b85bb09c5106e458888d10c620ac00d802d03ee0d2c04b809b08364f24423827305560594a1b833c8f9f221490d88908e4b228c45a921b114118c64448eb72805138e26a841b80460c7441f859b12690d2e015801b069604bc0118efb0e4a3bec1a5811710b2106c47085ef004618b448986670b7a138c0ec858889c7171c77d802321d21564488838309c5106e011841b0892242c2cc88c886970d2c01186310e4b242c2cd88228c630d2c42c80230c621c946f68e15121212bc4644725812e02643cd4631804618b448985ef0c6223ba271c59311910d2e0118efb0e4a138c3e788671dba0d2c2d485af10da199c428862d0d761fd2318c1230c611f3e3e7802301323bec392862d100e048c9468631230e2482403c0231042165447d47cf80463bec31690e903b21f3c33387251dba0d2c31885a902463c4c44447cf80463bec39288ff251a3c0c49084a908a2235a271cefb0046138c3e78123100d1f3e3e780228feb18f434d831d10991f3e3e7886289c71fd41a58edd1df61c9401185a90b5e138c403c8f50b362082271c6670c5a027404c90a10cc61fac36d8ebf08d2461c27f84e30a124734476893512520db490047f982463a8a20dc5cd08351fd6011892f0b3620da0bec17d00451f3e2cd88128f370364a44472589ee13e427988df089623ca2f7c4f309da3cac22589088697027404b8099069629242f746318bde3b7406980d1012e026433385af0b52404432e913505aa076487485ea8bdf027404b80990696403220dc5050712106a287c02311c6166c40f44df8046233c2cd881c82fb22c42cd881882c30c1c179402381a605840118efb019e148c8cd8945004605840be8efb122a23ac1ee8927013a) (q (ReplayFast.packedGroup 6 0x92c11389e4910f03340434885a28e45b47d848778ac63ec47b083b91c6e4b1c2d047b7a58a021a3b6d45f074f0bac7d641f9812607e2014cd951f45005607c8015076a0aa200ac0ef0522109c2b78221002a1edc2f1871d01f201aca2a82b703120c847d7876d1f7210bc72683a6802b15bc213921124960e8c00a802890cf102499c43a79f520a240df856f04060e9c384424381de090a1d3c767074e0ef47db485980d603e4406c02311851f6e0c68fa08edb10a4121c1910aca088411f8093001a3ea43ed829f0492090a11fc28300ce1db48c781b9037e092411f8fa884cb159440682648f7310cc0378565044239347d481bf219a1f6c8df824b0d7a3e9493584091f6235343dc8f2e901b000c006880c90a73e8472c91e4909b15bc1a08427075107a60de824b03d24724423ce03286520fe9a4874f2669129e253899b26a612d425789b0906f3f247e24831a3fa3262415cc79063a3092413cba1189a0c6c5f5482197ca326c18d8c46903b205c5cf832517f5205e18f831d17151f065d0831f063a2e323d7c493092a45623d2c6cd27422662366c81d12f118ae25893ca8bff12c42ff831d10320c7c9d545ffa73a12945ce832517f115c66408c93094a32921fbc17303490fd6234849a855b005c9794261894a048c595417198fe048c5984047902e26ea013d3b11bf5005e01380170c72011c16b8867048a05c20f5c3411c6d05c631a804705ae0bfc7078ff310ed011e00b804702e2098431c945d03d509860238171002e18e40ab8245809e04ba0b8c02702b62162023c245004e005c31b86350c720c1c17f82eb008e05546da8ec71b0e05c431c80bc82e3009c0b885f11b42055408b8dc30c1e182c34382b90b9620ac2c086ff0c1619f431a86390c22532424d94b1075a4d1ca6193510a12152c18e85ff1815011e31a82ff048a183c30586870572172c4e280471c3e17c48b681711c2e008c130882b0b02082c1e786ff28c65324700854d298509863058611009a516424e4047938a18d412282ff05d609247f98e43104e3bf403280ff055a098413589b30dba3b14745921d012606f41458237008e175c19f85f1089249cc79485af1e3d091601382451b4a3ab474d89c5108d07ae31a830703d50916a5a8245004e182c30986350c720fd417f82f907ee364c0c08d971d8e01bc308890d1bc90fde305860f057617c421683cf0b06021c01083b287eb009c305861305760bd44338de70302383c1f2c04f28ad0916013860b0c2652d412282f5297a219a122c61304d6098404b80270c1618d415c830705fe04fc17c82450dfe067ca5e8d991b52367410e87ae848b36844e28e8b1fe63802013c635004e0c1c1228071002e18e405e8154804f091400b8639004e4dcc0f5c8311fe63baa013c027045204fc0758027048a098475c81bd007e0aec12480730d7e1a4c0f583e50a9a104c77243e59b1215347724365831a04ea0e0c3510381091631a8639104218d431c8245060e53540958830848b05c401380170c720ae41248365022e04bc00c805d07ca039475d946f09f21af41228e6902f20fd472d424589f2039403185f1048a0fd631b86350c7208a42a68e95151229944ff845125060fd2122c08f1dea3c440c7829302f21c1c72d8429048a3c321fac6370c56534454189fd14f619942a6854b241d0f9631b86350c7237ac114854d1d2a299454489ff08a213dc9468a7a86cb01c40aa425d81ca3aea0e0c3f126be0fd406e816d09b9009e07580268267017409740bd80aa04ba013c0bd02e217c4307860b0572172c01385830b0201b42168133038239fc91e81c51aa237ac02d81811c2d07060c4806300820704130826b1ce23a3c745828d10a6053c74391e300e9070602080710c6a07040e28d5100b6055418394d5106107060c486871d1609ec0a7945f00ea0b5c35e91cf027638a2013c1710be2018c31b86350572009c0368e8d04223a647478035037239c40e08ae11d06158c1fb41c18be23a3c146809304921124221927302663a1c0c485af0846495a013c0bd02e217c415c81c1247a0974426836507ca009c00c8d5086cb2b8431b863506ca0fde6718a4f0b3633621f2c5f102e202f40e0825d057248f442684510892110c1f88133031218d41f28f111d6637e4792822306e20fec1fb858d14c10f962b883f704463a846ef8e931d520a341a183fb07c915c603185651d5a377c7498ea9029e51bc14691e287ef18e43158a6714022a3453e8a5d1456199c9a141c18c6e18e47478e6d1cfe15941118a85149e299c224836d14b902f60b885f10c6e183c3058639057202f41c883cb0b02070410892091d1e3a0c73682910446435a0e0c6370c72007c0e042658522088c8e341338c6e1a1c15d85cb1b8e49e404b8ed6817b05c42e5824907f21124209883704ba376c01d83290d9a490441f40178c6e18d415d801d01fa3c1c00b80bd021604cc18382ff027e0b5c1328e291c96064c2b880eb222e1b0c0b8946f1d22376c1fb8e7e84cb18e431b87a504ca00740198449072d1e9600b803f0c6a04cc17f82d7017a0c1c09f810b01d61e9411487c08f4b18d400b86370c721e944428451045215345328a89094a29ea442c6371d291e9631a813305fe0b5c183813f017a042c00b8e6502e2390c3d2947e90eb291c2528a4a8f83) (ReplayFast.packedGroup 6 0x3eb47dd828705ae08c40c48dd31b9e0bac1748faf0c520cec3ad87190e820cac34b84931f7107460e782d700123eec7d081d111aa3eac0778347074b0e9c7d741d18192007c0e842539f4208c40c48f2f1cb203ac7db8e6b222e1b0c1e4807a801308c4129800906933e8416dc1491f6d094e064801f04a607460e891bc84a73cbc7d081470ae9092e722923a83a304fc7d081cf05ae08c40c4815705d63ebc0e8888d00123eec46a82931f5603bc19d82b7137a1c720e8c157027e3e840e782d706ca1b8c0e1849f039e0bac16b823101b607440e6824683a306847d18faf1f520c2c2d681b30a3a289a0e7c2310312032406d8dd31b9a37446e78215041e517c864855f003e06e40e881cf111a3ea47d291bd010e3ecc09f83b51f42092c0d181a11f5e3e8c722830b2476282436e86e502f607d4290921d0ece288c512875d074a116c129834905b5092e06d820f111a127a118cfa10a2a08c47978e590495145606480db041e007c0e2857b027e46f428a8f2e8af7036c107801f0192092c04383cf01b6083c0e28fa50af6089c3d3457b81b6083c0e88145042908c62bd820b11aa3eac1138fa500a207dc29c82308af7032406d8e7d042208547d2801f05ae46f409f82271f560af47db88911f660d943728767110a17c42138fba84973cbc06d82291f4a3eb486482eb0495002606d821128523ecc10782d70abe06247db83bd1f4204ec37291170ece1b0c1d286a700123ec403c916d1e5d15d67978189038a3e9401f85150aea3ebc0cf8fa11c8a03ac3ce45758632092e1258fa08a2b08a47d2435d8ba60b5c06480db041e517c10a81c51f523e94049828d06ba215428a8f2e86bb0b5c06d820f03a208542e9824b111a05121a3c1890526109c41c8e330126095e0078fa90752157c74c424b9e5e03ac7d7818901b603540678dd31b9e095c7dd824b068e08a47d28fad038a432474688df05da0ba416b855f0aea3ecc31483c111b63ee40d08fa31c8a1e3474886e5222e3ec43b386c3112a01d423880090746107c72443478496095c7dd8f2f01d63ebc0c480dd01b6018c6e98dcf068e0b5c39a8fa5007e5144107945f00e6157c2bd857d1f5249048ac8fb3116a36142128fb506ba3ee21a3cf2f01d606241a38fa5007e1c04039434784ae3eec79780eb1f5e237c7d983c111b601ec7dc86bd0342473c3c68fa284973cbc0758faf0312036c7d58285067608ac12082d70f8e47fa120cf2f1f5e0cec14280eb21923e94158824904963ea40e6824084af3cbc0758faf0312036c43e83471f4606847dc86970ebe3eac11582570eb60b5c38e90c9248251d47d2475f9e5e03ac1a38fa303423ee4214887d1f5e062406d80d5019e018c6e98dcf0ebe08a47d28fad038a432446d8e8d05ae0bb41748fb30aee18a408988951f624b5c74893dd0d791d7e7dc84290ee20b5c39a8fa50ebe517c0498fa88ee33ebc7dc8697085203ac0c491ff0d5e1dc42af8e8d107a1d7c7d2425781d60cec11582570655237e06d857d1cf9236e0758189078210946218293050a3eec3d3c5f11f550d1e43e81891e5e02443d38fb30ac6109c1e086b5068e08a40e28fa48f4f057c0d28dd31b9e1ebc082887d01b63cbc1a384231f6a1e9c1ab818901b603540118f2f1ba6373c86482d71d223ec402f90ff27c24ec42bb93b6868f0414048818901b60d1a43ec0db1e5e02e41468293050e3ea47d78fab039a067c7d08fa3028e4a6c3d3cfa5007e08a43d387b985ae083a104c06f00460384726827f05460a647d48fa71f5606fc104820301da1c2435b887d0b5e1ee47da4855834621547dc4515839a07141518541003e021c46d8fb3079a14547b08891057a222246dc541073a051246bc4430cb51db601188d71f5e236c3b68fa891af0a1414988d691b70a0414688d79f563eec07d84310cb523567d082970422235407b8087076a46f409f82d722da51642f88fb11f663eec1a08365223238da46acfa11f5a0bac0298fb10abe03dc16b8fb70786052446a808b079e3ecc1b291190d4d23560298fb11f6e0f0c7d7805126ae3d8403f8c5d19be0c7460648779f620d0443b47bb879e522c87d4791876a0f1c1d9834f1f61082601185690aca3ecc3dd8fba801b066403282dd001648548f6924b00220822005c00b001a1e42170c55f076a0eb47d9806905c120067dd84270852108c7d98fb91f6a3edc1d6926b224e476428b84c726a21764a0d87b599ce35942518d388efb1df407c8f2e8efb15f47d980e3007e0f0411480770d8a03ec8f38fab05670a0412582b28e03211493a46939f5a4a647d241e9852203e43be87b51f6610b40f48565100107a603587010e0a48743499117027648ec16e8005020a39147d780990552067c7268fa501c23ea414c81e91f5520068a282a91f491ed63be80f9052215bc21387b51cee21341d48fb51f620cfc215840900a620023dac7630eca445c4ec923b0022080a3bec3b5079e0f447d98fb10682109c426877d0ec600443da48cd80d63e840c6802322da3ec446783cf1f66127c110884d1f561d8c48688cc919f03e4154821d1f49233688b94771f5d232603580f701c122e60c782850e0d22d6049828b2429228e14182891f5645d47d4489586aa38f2448c1cd038a09cc00f9458911b03e400f945691133ea47d28fab04e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194018856b28be083c7d58fa9054603bc1158faf033205a4740831b23ce5192060c003075a0d24019801d0182021c066911b046b11b424d40bb846a02ec7d74235800604e47d082dd1f4e15f440040bb81763cbc20e8003004a00ac00480f901c20a9c40040bb846a396405d4235883a04e416b802b0062002411a80cb0456088c7d5865b1f4d08d6107823481770c9c05d86e700f50c9e05f8fa101fa1e6217bcfa1004a00ac004834680073e8407e8033085a0ecc1e78f2f1cb2000c05f80bb247621141934003806610b41d983cf1e5e0f2c7d880411cb20ed47d080fd004a00ac00482f71f72066c91d8003222e038c07686c301c23eac03c829704690bde21681391f420094015800905ee3eac1a3c90d01f63ebc32d82dd1f4d0bde019842d07660f3c7978fa101de0634001423584463e9a001c033085a0ecc1da8fa106ca03f472c923b1c7e445c00191e0827310b400e82f7027249147974139846a3eac0778fb71cb204e488b86c307925202196c14901810bde1da82f7222e1b0c1e78f2f046a3eac72c80ef29010c9e1e58e5925ae3ec217bcfa1031a0bda09ccfa101fa396409c42f79f4203f409e42359f4203f4019823505360a5c14c82951f763e9c7d78fa905ee159482489d9079e1b8c7978e5918290bde1d9855f183608ee8c59048846b00ac00486fe82d3024c7d0836501fa00ac0188009033205a47d5823b1f4e0a5c11a88c91e5e051c17b91ef068e3eec2be821085ef0a5c01887b8846b05a47d5823b1f4e0a5c7d08199012601941b28031083a10e4219843b046a14347dc8fb51f76265435785af22561a5c16b85e50abe085a11dcfa10332024c032836505ba08ec20e8439087608d47dc8fbb132a44aa11dcfa105ba06fc0b48fab0332024c032836501fa00ac17b870f0e86485411d832d0bb23eec14d82b71e5e051c353915e82d305a47d18113022200c46e98dcf064e3e9c28a86ed1f4203f460d86e3038635fa193cfa103320d9407e81bf05ba0bdc387874323920c9c15781090e0a445c60d41699f42066407e83a502d212f42ba80fd1f4206641d2816906ca024c25e85df1f4e0b740df91ed0ee60f7c55a45df81260d947d0819900ca057c3748235222e3a0435780310dd63eec3af855f224e3ed42d785de8ebf3e840cc874186ca03f401891ed0ddb0b5c10946eb854a15f43a046e980621ba472782cb24151ba67dd84230ae90e967d08199012601941b280330dd21bac92091f9046a1bb47d383a50ebe43fc87d8fb11a9a3cba3afc2a510010e967d080fd00120e943488f2e8e83085c16b87728ddb1bb40e191b50dd2492c0df82dd0eba080415785ac8e0303ac79746e787923eda353c0090442088c7d588c91e5d1a4e012802b0012038c936457b848e3ea22bad1271f6914562bb857f0c510e96012802b01f21b9a1b2c36504fe00c410783650a2a3eec14983a48a2b10c41b2827f004a00ac018800901c2091c7d4828b1f5e08443be869286cb3e9c01282911f76002421888a2868f109c2118fb31f6a027437f4337843e50e215bc43b00120a6c01188c884cb0a9c004833684a70a6c936424b81d6053c03a42319f6e03e421780c11f6601ac0048023077a03841188fab01de092c42c82a505423ebc7d38fa90676233c2b490cd24961c74a32424b9f5603e47d98fbb22da0aa47d2822710ed08c6035842f01f2002401180e11f66196c14d8fa70ad216144678a4e8183030407c948a818310e49e680c104623e9a0f4c00904fe0a1c0f44231804601ac00480f922da0aa4a20865b26ae3d8444441e991923eaa060c4391f4206349e6855f00d6002407c80c11f7621647d7802305ba038409d82a10dc63ea40c4c9d9209103067d0818d119a07a2004c0091f4e03241258f2f018208747d282a91f6e06247d08763222e08c2060cfb701821b947d08231829200247d3836504620ada060c7670312092c79780091f4e03248b680870182008413240c184963cbc0608fab0ece062426286b31f623d841e185a08313092c79780091f4e0ed41e783d11f663ec42b486a68183092c79780091f4e0624110828301de094c1da83cf07a23ecc7d88569068251543ea80c084cb157c2b490fb1f65094e0048fa70442092c79780c922da0aa47d88f61265229341e18fb6849703ac12580091f4e088c0c482531f6615a41e09455051e3ebc72c8231108a01ea129ce5904ca3ed404a824b1f6e00247d3822304a63ee41e4807b0d7a49048e78e6f04623eba132c0091f4e088c12581890a2a0ed41e58fb1008209947dd834705061e9a1a3ce5900123e9c033818923ba02447d1819f068d0996111829104c914561ab80091f4e088c06e80db1ba6373c70e911b0abe14547d88041078e01dc35e91bf219a3ea489384691ee91456204926a849700247d3822301ba02ec1298fb9084a10847d98fb506ae092c1da83c71f621024a11936c849702ec12586bd06bb396403d425380123e9c0c481a304a50d1e4298fae818303040048fa70ad210941038fb903463e8415bc2dd1f5d092e8e780bb00123e9c0c4824b04a73ebc8358fa08497067c7d08e450d2108c60c4819f04963e820e8c287056d073e0769474801308c47d080091f76073c79782531cb20d720e7c1cf1f660d240e841cf839e002406d888d0422235432885771f56) (ReplayFast.packedGroup 6 0x3cbc1e0803f083a36020e1c00d1f7600547978009052206ec93c8fa90e0243348df86bd03863ecc2138006838700547978791002a0d7479741bb8522008c00a8f2f0012037c20e8069000e051637f8fb2800f0f040034069802a1c02006c02300120032033c0151e5e088c1148fa71d1a3e9200ac0f9028a00547dd802300d60024033800d1f55019e7d380151f76008c035800924da08840348fb30ad200547dd82a1054e3ea47d780672199051600a8fbb004601ac00482a501f249b2034c0f9002a3eec15b8fab0876008c035800901c209fc15282a1054e3e9c7d48faf044206fc014855f0406019e925871d0eb5005600a855f0ac63ecc014c0f90f750056014916d1f6e01a47d380151f4a08740dd401580523ecc213916d1f620ee41a083a30eca276403380691f4e0a440a280f9004601ac00480151f563e8416e8faf0532110c070414581f201ac0048207209208847d48fab088649e2034c145105e019c0148fb3084e45b47d883b906820e8c3b380f900d2008c0048e991f520a343ed86d901de235c7d541458052174c011806b000616140e18051038a00dc29f81448387174c014858500ce45b407c806b00124d5c0e184432881070e8b68f6100ce03e4011800911ae2222033c02901f2022c09f8231093d00a6216802300d6000c01480671f5608841138fa71f4a01440e28037069e0d6ca3140678052008c00480f70cb63e9c1e788ce8053008c00480671f4e00a47d580f70cb500a60338fa7111a00a40e18fb88053008c0f481d100523eba0e8c4290d2e1d6c2f187030e31019e01181e903863ee40c881d11f5e07747d580ef00ce1d6a0eec1c31f7207447d786970852008c0f4806b001203dc93c8fa9219a1c2435b85e283a310a4011800904863eac14c88c883873e847db83cf0659019e033802300d6000c38e87192496363c10191451f6a06e47d2835700a200da0c4c19b1f4105a60048df2827b3e840cc885281830a5c89040bb80e21c0205bd1af287d003e004806d28823ea436291e70d7a1c0c031802301c2196c15282a31f563eec7d780ef0456108c6c781d106421782006c0fb04a5002e797800b001a1e9a005c0230012002c14d86c8801b01b40068fa680173cbc7d5800b001200347d3800f1f5e02ec6d182d706763cbc00580bf083a00246e98dcf0a4602dc32984691f4649d48ac86e3038616b42bd40bb9e5e002c0a38240816f374c6e780b6801f3cbc006800f1f4d02de7a98fb5083e3ecc2be87af0421003e004800b074e0ce2006c747208e0b5c3cf8fae80170a941538fa7208e3eba001c009005600940198fa100063ecc0608fa3001610742138425083e3eec7dc8fb509b20fbc7a9843f088e3edc152829b054e05247d38fab1f5e08c48238f2e8017003c05d8fa700063ecc7d0836502d2002c0ee8fbb0ade00347d78299053e3eac7d48221219a1c243b38e77109a3ed487b8fb08017037c05d8fa700163ee40018fb31f4203f405b80ef1f560bdc14d8295027a3eec7d486e30ade06220eec0bb1f4e3e841b280fd054e0a847d78fa903320b74355416981763e9c0058fb901823e8c7d0836501fa13647da809502d2085c7dd82a71f5e06640ee421782d203047d1800b1f7213647da84bd01763e9c0018fb31f420d942b7800d07d23ebc2d7829f1f5105a606f800b1f723e8407e80b701de3eac17b829b052a04f47dd8fa90dba4aac0b440bb801e02ec14e8fa901260d9414b8fab01de3e8403282a31f5e066490a91f901fa007471f8691027e3cbc170808882d303047d180031f6612f426c87571f6902ee00782971f5603bc7d082a31f5e066414e8fa901261d02007c00b1f72003c7d080250056002421780e1031a03e4797814700163ee40608fa300063ecc7d0836501fa38fc621809507763ed47d884d921ed003e012802b0012038c2d8400b8062002c7d3800f05461ee40058fa7001e0a8c7d0819b06ca03f405d91ed01264a747d440bb806202ea007c00b1f4e00c40b4800f01de3eac14b80bb8176157c108400f9f5e08ec0018fb301fa3e840b4943d0dca1d9c8fc800b1f4e066c0608fa3022201941b2803123da22d40078fa907520a742af8dfb042d08ee0018fb301fa3e840b4943d0dca1d9c8fc800b1f4e066c0328365047647b445a8256847703047d181131ba6373c0778fab052e51f42af80ba82d3002c7d382d7000614240608fa3022600c47fa821280173e8400582dd04ca3eba005c1691f56000c7d9823f1f7615bc11d8fa103360d9407e80bb001647b2132c1691f56000c7d9823f1f7615bc11d80090fbd08ee7d080fd052a0a647d48faf05ba08eca1e423f82d23eac14d823f0062024c2bd423f82d23eac14d86931f42066c1b280fd23da0b5c16e82651f5d05a67d0819b06ca03f407781691f7608fc16d8e3e847f00c4049937f1f5105a60778fa10336000c7d98365027315bc1108d9128a60ea2060c15f281a000ca2440bb80063ecc7d080fd004a00ac00480e301c210bc2158fb90ea63ed2014c2a3074e083a001cfa1031a05a47d3802b1f4204e416e8faf06ca000c2af80bb01823cbc193800900521bfc7d5402986ca03bc05d80030abe0304797821f03f23ea47d0813905ba3ebc16b823f012200a2193c299053e3eac7d480ef043e07e20b4c0c11e5e02ec09c82d71f42)) (q (ReplayFast.packedGroup 6 0x1ef48c590cc864f0c9c2704111822205ca38cc125024e00da38ac5010a5d002614780088e1713bc96c41f58c7207d21f6c3ed28d51c2627b8dc48e0b107c8d942098c9e082207bc0f70f6d105629584148e070394a3747018c9e513237fc06d28811bb60478fc68dd71184a4b46158c3a1854a5146e99df219b4a1246e7838e4ff236cc5cb27ed1b363508e528c0318cc30046c98b823d2235bc62d1b791ad627b8f028d5f19b488844a18ca61282355c4e915cd1a9e16493208d2f13dc94646938b32497a0dac1f303ee071c0da461987961f922f2c05b2299178e094812b00ba4c1a2f0c19f1c990a861508db683d70ee40f545df8c32419a2ecc34f237516d6534859b1a59140e597850316d916c61088e8d0a7a155a2bac127070a12320ebc20b03ad113627681650899140e28186a316f5140e28185748b5b49ac24f450388a22cf4280850309f62d5c5a48b6309520d9c7a186db0fa237645be457b82be461a118c639046115d6948844b16921a8c5bd85090a2e2d8c5be84eb163a0594199831d165d15be1c493048a7f048c7204511a2da055221bc1651aad10c6327849c883b048c640425b814a13e438a825a87d34dfc13943bb870246a21d4c09324ad0e9e4338c08874b363481d43a385860b4a151c64d0a21077617982f5054607721d0c7eb0e461cdc3ec817727e10d9644d8bf286bb13bc94f435b801e160a1a4c1f303ee172c95443478e2e0bfa1a0c14702923ce219cc62505960b2488191a8866f08042a1913322510cce8ab87eb0e6e1e246f48310865b40bc81190011e8e411c80c432782da05cc0d084da86170c2c52d8e8906160d9c526432180ba2202185cfe51d110bde17b811d024625b217bc9b502362d52178c4250a4e0e843c084b685db0c6c1928c6485c303bc19d830b06650b6e087923e856f146c216849e856716d439d830e853b155429d8440852b529475e429180aa43b213bc0550159099652a82578b36337a129d3d90c51090e2588bee84830144044423f8cd64c4a11dc5c90d4a43aa118c6a51c49087631990f4842f1a0434694c6841314fc1d78580840f18f46a3863d14f211442cf8ccc84070ba4105929929364edc44a420180663cc20fcc11d02362d3a0f4d4b9297507467ce8f9f0d2e3e3a003c06d000d070e14481f883771184924418989ee048c8be848282d3171494741458b9e144a09ec1171c5d04e68a0871e817f08bca4940bb9bee1c9a034c4f709e6349a00ad34b2682349a007c6250c2e0bc2006c0611ca1002e0859160800b1b343d2831f064a25ea001c003000a00547978fb71cb205541e48453129d001600a8f2f000a08ac7d5400985ba0802003c1c51129001607d8003800e00147d9806f001a000c7d38283002a3cbc10f80ef00c60024216800b004603841508fa90126003c90a81f92482157c6a690ff1f61003e00580051f6601bc2168009004603841538faf03323e82005cfbb001a000c7d38283002a3cbc10f80ef001604f47d7400b800a3ecc2168007002a3cbc00680031f4e087c0048208800f00147d9806f001a000c7d38283002a3cbc10f80ef0012107409e8e591f5e39347d4800700163eec87f8fb1008201cc35e91bf0aca4332005c801000f001c7dc800d00063e9c14180ef002a3cbc10f813d1f5e00147d9806f1019001e00680031f4e0a0c07780151e5e087c09e8faf000a3ecc0378009085210847dd8fb5054e47ca002c007017e0012003c0151e5e003407780031f4e0a0c10f8569000d00161ce800d00063e9c14180151e5e087c0778fa10016157c0078fbb00460f0400384251f7200147d788c323d64202002c21f05ba327c38291bf222e1af460d8005066d003e00680031f4e0a0c077800e801700340018fa7050603bc0058fbb001f109c09c400b9f4200340018fa7002a3cbc10f8569078220bc834876100163ee2001c069001a0054797800304560a747d482a31f5e003c05d87190eb502ee04980ef002a3cbc03188b8801f0a947dd82a31f5e005479784271f660f2c05d400380d20a747d482a51f76003407780151e5e08ac0018fa50f520acc2d7871d1f6a49044338d4d1f61000e0068069002a3cbc11582a31f5e01b400181c5001e49fc05dcfb11a9a02dea3486c4801f071400680151e5e08ac034829d1f520a947dd827f01be034403680031f6a16bc0078d4d1f62017c01b834f1f660f04528406980da00248f98fb5016e01a47d940b780da002421680b680d301b400480691f7210bc05bc02301c101a6036800d002a3cbc004802301c210c47dd8563050e0624385400d801a3eaa033d45f0e6a09ea01fc06f01c200bc1d9400d802a3cbc011800d0abe019c05d8fa702d23a340348fa5007e10b47d9856307823eec03b84370d7a02dc7da40bb801a008c00485650ad23eec7d9829b04ed003600a8f2f001a01b47d38223105a0034037806d0be21612006c023002a3cbc00180091ba6373c006822304523e9c7d28fad0cb61cd40e282ed083a0ba405d88951f6210b47d98e59189100360068fbb002a3cbc00481451f4e06ec93c8fa90e0243348df86bd06ba00543738f2e828b051401180090cb610741d88fb3085610bc3b68fb51f72005479780950782062407586b4828b008c00481c31f4e05a414b8e8d1f4a01a40e8814483bb456410841d1802a) (q (ReplayFast.packedGroup 6 0xfac357840306bd0fae31282cb26c908e633d868b221235548b582cb220507061ab80bb0ca611a411c883506ae02ec32984690d1a070424e83ab21f60554935829483830fac095883506ae02ec32981c108d212741d590fb0f5d203e2d282368807194c7cb880f08060c1c0aa9163093920d622483568807203c0ee435781761f6c28b85210ca611a424e868d106a3af470e83570d021d7c28f94170d160fc46e385f7089e17a42014839a2fe0cd241ac5210ca611a4343867b0d021a2c4078359279a1f1c2bc92650bed20be329926b093920b68cd83069043267c2dd89a2903b34842dd8d24901b371c2fb480196e2513c69447df9a0a1a5c67a47dba01602ea3e8cda727e91f1e343867b0a2a0be23ddc41d1bb205c23daca290b7628b23cfc645064a1a3439386590a121f2c6e58737286116b6615869718a50fb6091811b12fd02ee1f581c10d1a1a043cf80bb0b5a0fb40d99213182d0fb634683ed233611243b282c10f52474437b87b50fa6314c9a890de8f5306cc611476583662c5a2d6c68d0ce22fcc5fa8b0f07da048c8cd844918024d1c23f40bb8f3e1d94346833107d6070434580bb0f520c942d683ed233611243dd45ad864a319c59285ad0246142409cc1390fb11eee17f934721651ea6346867118e60fb4599841d1902466c2248ca526a211fa05dc79f0eca1a3419883eb03821a2c18d80bb0b5a142428b83a10f7611248cd935111810e8616383a1224516b66e5815f0e7e443498140bb8f3e0c6c0e081b301762d1428b85ac8177070434687a923361e7c1f5846907da112426d8b6f220a02ea3d4cb7108962d323cfc3eb03821e7c3d487b983662bfa3d4c1c107d61e7c3d485250ce21ee45cc8123233611245d2908308fd1ee60e083eb03661e7a3d4c1b3172d1e7e34686810f8e1a341f68b0523362f04091867117ba11fc224908287db0fb46048517088e1df23b2c7a90eca1ee4225879f0b762f6c0d987648f731d943e887a904921ee42dd87db0a12145c89187eb0fda1c8c38885e324051f6e34683eb1b96112c26d919b0e811ee61f584690d1a092428182c10f6a0b443ed84db0f7213723edc123184d1d968a587d10d1a0fac23487db09ba14243ef82c10eca16ec63e8bff02460c94400476585821d843b288019a2a1c7a3edc7d10f521f6c3efcb9f0b762e8a3edc4db0fab2fec2dd8bfe89b7057c34683ed08d20c9439886fb0fe21c7c28484db08921df23e8c7d1193616ec65147d187d61f442dd8d31188e2ddc5f281231e3a1c8491888b302be06cc8c38d5e8fa31ea41f5844b0a06359c69d919b0d2e35f23d4c1c107d61ea463987bb99ea2d3460f8bbf02460b041688721246222cc0af81b3230e34123d4c1c107d61a343d48b9718ce2c945f982c102460c94168872121c648c438f87310a1249ea3d4c68103821a343d487bb03661f1e9098bb88f7716ec28182490f6a16b43dcc50922461fb438885e28f6b0c7c32286810d161c8439190e30e9a1a6c41a833c8f5306cc9098cfe8f3f06cc5eb45e385824a5c7059183225e0b4448080ef043210361418be687d711a434687a911360fac48787a7052a131c70e43eb8f5247641f5879f0d0219ec343868d0f52226c1f6840d0f02194c23487b50bc604343dbc51505e91ed63d2840c87d7103434687a911360fb41f587b48f23371c3c8479f8d0219ec343868d0f52226c1f6840d060e1e06234890f0f02527c14a86a71c39103617f87a90d1a1e7c34087b706620fb444d8469121e1224909877d022e10347cb8e9f0ec216ec28187b90f761f1c8fa84af1f7a38bc5c747c7896235f23ddca7f0b3635923dccc610f9e33a23dbc469294e47623dac3b30f491ea6234868d0f52219414a86812426105c1ba87170f3e070493e81c10f6a31b40d98cfe8f6b070423485bb0b1a4d7c24b8d0e8f531e7c346930d0f511ebe1838fff135626b42cd89508f5311a414a832728ce123a3d3c64b09391e96234949c8f3f1a34340930706fa1e7c9808780851f0a3c14590868f3f1a34983838906fa11a443285e3052a4d7ca47479d860e07723c0c469282e243c90987190eaf01848ca41c18eae07041fc868b28121a34197846910ca0a549af877d88d212620e0d19b03821d5c2de83f90f0216b43be85170f691e062d6941b0efb16b428f84690d1a505c28b875f0a42371c34586810bee114c07085e9054a230c3c086250c2e0d7c8f582f91f2e00a43be47818d0211a434694170d0e2b748d481ef06ee0f4443393eb052a1df61a381571ffe4b8c4ac46b590f247020e0c77d0eae16f40e087810f3e19c493841c18d6a0fe4234868d225a070419346b58efa1d5c2de87810d6a1e7c1bb838708d21a34a0b86870f3a23f40ec855327d646c45e3479fa60a34cc2ca8a688d6b1d5c3cf86b526511e7e3ab879d0d6b076435a479d8d16155c8748799a1fe47aa3c8c3e90bed1e3677f82d28f031df43ab85bd07f21a346278d390586048c0c482d106c60ffc39491a90daa0d7c0af87088efb16f428147738ebe100a3b8c31d0e4d1db658b8b2b23822dc23b2c12318f11d8640e88208ebf01848c847578eae145c2e085bd192d1d5e1fc85ad88d21a342d684da8ea71a34340948f0bc6402c24f83cd068e056a3a0cb19184a30dc34b8c448e77186c30986210c4e3dd238ed46d061e) (ReplayFast.packedGroup 6 0xa6416b827f054e1e6ca1d84db201e40048119037206a02440c5810501de108c8f6419582da147428d819484330e841f68960832b02ec8cb812b0f36025ca1d826704e209b407a832d01c209fc10c82a509b6403c8179001206e405481a901d00ca06f40ca44db82ee0b8681e906d20b241c40a092ac84330b840bb903d20ca4154825905920a2050410c8b0885c3403c8179015203a408c80c821905c10cb6095806b00da1fdc19643a18236047458940478d1a1a0429783a10176092428e919709b60b0c26e89c102ca16b47a0812b008e403a2d6c9c109da340487b8135299641b47af80d90f363f4402e812901fa40f434886dd0d960ca41fe911289bb06ac08d8c8b02ca403c09584611c4604d47a544db980606ac4c343a187422cca25fc4612202388a1d0c1ab12e5090e8be8f0882db1a34340852e827b533c08e811b16b102ee05d8517181211a424d849f0c9e114470e40bb897e06cc25f83a10cca02ec8cd813d0ca605b4121862d0c7611a434684db161e2bfc2799005064a1da45918865091214243a944db8cca11a434684dd170213cc94244bf874202ec8cd813d0ca605b4121864f0d1a1a1c33d86810ebe16b45fc8b9d097e1e7c27c876d09b631aa3afc0bb233604f4329816d0486193c2ffcb6b0b2a27f22d6c68d2726206433284690b5a30e45c4928509f2305c924858d186d16b625f81830fb21c840bd92a0874302ec8cd813d0ca605b4121864f07422dc461f8d63097e4bbc44d859319ad0e8609e86530d1a11a405d816d0ebe06cc6018ba709e619ac9424243a6361a34258824316de30f46488bdd27260e842848dcb121e057c08b8af88487199434682430366300427982c32656444a121c1b3166105b609e86530c9e18ec8cd80bb0b5a05b48ed87810cca1a342799165246206cc2ff87690a12372c0af8243286636cc2528bf48bff199425885ff1b651e060d98b31109a129459345ad8176466c09e863b0c9e194c0b6866523b609242d68b6f16562d445b58b1710b62174582881909ee16543b494ad21ea10a41438191035e463a2d6c13d0ca64e4c8cd80bb02da19943fc813d2336193c69385299a461654531416d82da2dc461f8d29272619ac3fc416d90f205b433585ad164105b60d98b330f9a320209ed19b017604f40b688790a524b9a3afc1b3166514a62948c3f10ee34a2294c5ad0cd61f3495940478236011a0b6c13d139202ec346816d1d7a04f448781170ebe14a46498b33180613cc9164529a55e06cc61f939317be19ac3ec831b22261c84918817b28d9137627984bf858619ac9c18864827b1a34234816d09ba3af48cd80bb027a12fc29481b30a122dbc61e83a117ba1d7c0d589c68ebf11a4346848906a21a1c33d86810f02226c41745299922300459886330cca13cc32e91352486219225fc665233602ec8ed80690cba44d425f887d180112fe05d919b0366476c33280690cba44d46938b6f284230f2241d13510f904f6346846902da137428480bb0c5a1994294813d047219843f591cd0ba6148428f94170ebe203209ec13d0a521a34234816d09ba148428f85090176505c241862d0cca13cc33087eb239a174c43f880c89074bd409e85290d1a11a40b68ebd090612bc2448351097e0b0c27986650176444a25fc46909ba147c75e8b2311360fc2241c13d0a5218b4332868d08d205b426e85210a3e142405d9417097e213c27988a2827b14a431e868d01761a2c5fc8b2b0f4a120c09e890e890718b4332823918ee197409191350ef2120c1d183630a9a07642ac8c8c8f4b14a45958bf905861994346816d01761a1c33d86810eda1fe463b476d97f211a426e85091d7a2194244811706a21db43d283cb18b61e0425a898e8edb2cac1618b9d05a20c943f387208a5318b4332868d08d205b426e85091d7a02ec29481b30eda1fac33090a125da494c5a84881a2b21e12294c52909e61a34234816d09ba142444091c105861e543f5872302ee0b42440c52908d2539427c8c171136302c2cc9249186d14a631686650d1a11a40b684dd0a42147c28480bb282e19843f591cd0ebe22420b6c0bb08d21a34a0b815f07ea142428f85211f2e05b401288810c5a14a4332888d114719843f591cd1123174c406488d89e613dc448888d10ca31da448c86516a122363ca886529c91e568e0896f27e914a61fa8f970a5213cc27b88651a5114a61fa8f97233614a45908c3f10ca16b2294c88107ea3e5c284919b017619ac4468c930c5a19843ca88650ae214a2446d2af0cd602ec16183f51f2e21943fc92a29103466c98d83f51f2e14240af919b01762202444c31d0cca45943b48885a46217f49f8488190ca19948ed80690cc219748b287eb226a48c442a887d063a43449f8487d82e21f64598485590aa30f243ccb7f18a634f443bc66b06bd21662798c3c8f6f1a1c33d87b6848721645c882432865216642a87311166329242ac1b31801214e18d946c909b13cc8aa484589e634a2406c6810d16203241ed2a302ee4fd241ac1b312c51f6e08d898b036626c23d7c239063a53923c8c6072225100e340868b0f210fae31281dc86bf13dc0918ec286af28f452192cd147d08e627b92b48177466c05d41c19826129460b40bb906a0d5c3ed85210a2e02ec32984690d1a505c343867b0d16070498082390ebe)))) (q (q (ReplayFast.packedGroup 6 0x11843758ded1e824654092827f1f0a0faa10dc2bf05820b0c1624139846e086c09c867b06ae097c15f82c1058b44745c0425f817604e43518357180237b408b821b04be340416891130e42438c1628bfb0b3217041b28bf086af008c05d81391bda045c33d86a3043608dc7a086eb0fb21c8491883571912329445d8165286609fc2584357827237b408b821b0fb21c8487182c508a20cb6196832886833174199c5bb18c10cb62cd859f18b90ca69888a3a858b008c11b86810cf61a1c34681390d463d046f686eb0d160cbc980855706fa227c01b871904d2156c12093a9060e07d429782130a124b8c1ab425f84be13b427c8c69113606ec62c85991909097e2768c88846f08dc12f813885634f348f542378272008c30b919508c208da10dc0bb16522c3c0b284ed0d0219ec09c86a316623d0410d825f10a2213c59986eb0e2a1424199832515fe09fea4f93452239097e3cc8f4084371a0433d8687017604e43518b31161e21444278b291e821184327821b046f126c8f5851d0a3615cc406421b82ca13b4428884f16661bac23087150a120ccc1928aff277e0d3ca4f41e38d0e19ec874853906fa4e542f24139827205b20edcdd503de156209cc0470176142409c81db131a31d425686a31911076e68081db17ea2c9c4c58165058613b408d86a318fe12d4168911318ae1c8439484470f0e1b5463384cd07fa061a0edc1db12f612b43518c0083b7116c274816509961e2c89a86a310fa12b4a1089628273011c34081390a1e076c6408ca50952114463241db808e04e4340850f0176076c6448c750952114462c41db89da076c34081390a1e476c05d8d010a12078c303845b18fe2c9c0b2821b099a08dc330888f0fd647342d78c7c846f1a0409c850f18fe076c284821f062a1bec3f891cd0b4631f210fc5a918f9086e59386810272143c63f81db23b602ec68085090f1e1b7c37d87ef0cc636ec8e685a518f9078e0ed86810272143c8ed80bb1a0214240f18c7f164e18f41618165089a132c3c5878f0e261bec6dd85a718f9078e0ed86810272143c8ed80470176340428484510896059422684cb0f161e3c3bc86f303c612a40b88c7106ce12020f1cb2318aa048c38483ff0901076e34081390a1e09fc0234139827e02ec6808509008e08dc12f82ff02722e045878bf718422fd410d86450c660b0422d872121c61e1c30484c90d3216ac5ff41398a4a04e457f8b9b1732048c276816508b64e043ec41398caa0c9409c8c7511522c9c4528a35097213b40b28783043e1cfc22f845d03c6076c2eb4139864a0a14594812302710a1627b816508b6087a12fc5090d0208dc28e8331232e442c12f827f98022fd4254845117e1097e12f8c8918ea2e6c5948325024624aa12fc4ed02ca416c9ce832508b62bfc26581231bfa1e2a11bcba718062ccc6458c81083a116c2748165099647543c5421fa27651b210dcb81286a2c3a0e7c65505fd06de0b284ed06650666329806d00de035c24e83350c4e1e12072c0d1276203920cacb1f024630a209dcafd02462e12084cb21024630aa038cb0d02462f2a023c0bb042e465c03890610212097c05d8047042e465c13686ed00e2415407d82690492065416b903d1fa2412c0de813f056e469c0c680e720ca04ec3cd828b0dba0544719921d0d963d7c10d82370652196c1ec809d20d9065605d8047042e465c038810904da3f4413480fb027e1a34340833120ca14bc28d818f01ce1e6c0a8821b00da0a5c7e54185825e0562084c0bb008e085c8cb8071021240f416b9059027e14941249061032a06140db8f5f01da0ac40e78199027647a437141cfa0c241941759051043e287c39f89f2836f04fc0a8900f01de03fc34e4195850a0a0c83282eb20a1061605d8047042e465c038868d0d0206147af81510a5e4f3c807818120ca3f44a1d886f05c1061605d8217232e01c4084903d05ae41640c2906505d61d1c82841858176085c8cb8071279d042605d8217232e01c48308681068d01c634686810a5e05e40388fed008e01c40ca815a80e31494023851d02f2061409f8249031603ac0388fc10f7a1b7437191f9222e48744ec86f90d8606dc0848fe704be09a47f08fd9037a21cc3ae8fdf1fde0a5c19a4109839e0cec7ec8fef04c64a641988fe11fbe0b5c10f810880e3011c0c2807102aa112c1484185808e05e40bb8184832b30c422389b2830b04fc05d81850f7a445c0ca827f02a23ce413382711efa06f47b3427f8006099c138901d037a40520cac185020a0194048827f02a2065213fcf39287609c4a658f9b1ece511c7c941958122057c3cd943b04e2532c81a9015288e40c20c2d00102a23d5a0a3d12d0265039632991c3004d029e0728ef2808f149405d8249008e19940ca86eb1bda3d04094811701fa042c13f8e63207a019425f90f7026a532c284906d1ebe3f4404a814701d600ec3488185031a1b748fc86cb0df2029c0db83fd111219cc4b089810dee0f6c16285d684ff02ec0ca8ded236e37b43758129021a03f40158f4108c21a34343867b0d0214bc28e90f7026a532c196849521fe4e542bc85390bb210fc13f809102f2062c7e08ff91ff63ce41a0842301d638fa196cf41299611843d391930ca60c0475841f983f226bc0918966832b02ec0b6851d232e04ac0ca8331066a) (q (ReplayFast.packedGroup 6 0x10dc32293992246382c4e88429051a05249e2416d96fe2d940b287310df61fc4a009122800b114400241458d1a1a043f58194800b008c12480470272012c03880d7063600fc19886a3000a1a1c33d8109028a166c2cf82ff16722cec8129301260a193c29c805d273e52a20a2c249008e04e4025807101ae0424320831b0d021a340a284b502da281c0cad401238105b616387eb0fda1cdc38882e30e3a0b920a2c249008e04e4025807101ae27d2084c595274d0406a6583e881af0c6c163879705a21c84391872d24621d349a6946d1c420cf4141818b020a05240778be7247501c602580bb0d021a3468086a3000a04e4345824900e2051406b852f0a3a146c0848c351642227416084ed222605b46088593020231320b6c32f1136311c2e08c1e821314bc18f850922ae1fb438887eb0e46460c15580230a3a178c22885f71b462c442f48b1a81af1a0434694010d1602ec09c86810d1a012c3518071028a476c08480d70a3614ba084cc210c82340461a8b2118560b0478e845b0ff21c8439486090a8e1b6c2988c472432120206bc6810d1a011c09c86a3009601c40a28217000a092408480d6828b314c58f8f1d0e4214bc87193668213174c011880c81af48d43f587ed0e461c442f18451044901c609c86810d1a011c351804b0492045c6f68109063e19140ca80710d361fac3f687230e2214bc22885090bc60892038c6810d16174c0b68509250e460a025c6a3007e04e405d804b00e2045c6f6813a80e31a04346852f027200fc05d80050d46012c57e8b91170e13b43468b931a021a2c284851d0a3601c406b91cd0ba621c440640d78c661fac39187770cc20b4416a860703b2152c40b855923e20d8c5c684810b262e141978b8280e32bf4438868b0ea2455c3f5872305aa07642a58b8b0ab24c04a65840280971a043468071063a05b4284814501ae1ad45e984ed02ca012c9fa40d7863a051408b8ded01ad051658181b71615035e0918bc902ee1e52038c66b17aa2c3403884ed02ca0b0c3ec91130e421e1c9188dbb0a5e142426685a917d901c608b8ded00e1035616387230e6e0b44a36811702ca37b40fc404b8e7a1bec36f87f124aa132a002c03f0d0200140128019233204bc03581551cad001602580d5009600fc198806b1bda05643fb800481ab01ac0ad91b6809700fc17f4005860246240029024807f00fc06a8198807f00fc122804b0272051418e8455088a09c415281db01ae0382152c51d1bc909c6122804b0272051418e803f08aa1114329868d0d02076ca6386230a5e0384249820d0bd2162a0edc0cf03b509b610685e92715091601f844b0ca611843758ded1e8246548c985d90046078a0a2c03f0896012c33586530176051423086eb1bda3d048ca82450bb2527a122c1170cf635540f182bf0bde21b44a393c311d9051634686810a5e011c01f84c708a2091428e81990289091646e89050952252a0a2c4450203368c06bc5e9101903065368a970952295201fc653007e3d0487f9192807f194c34686810a5e0adc28e845501ae00fc19a849d0c4e0be437f80c10589035e05d82b70ca61a3434084550a5e1474080826d0096034406b8271028a127431382f9118620320a2c44b08a22b8401090ed02560514122427181ae034415b868d0d0214bc28e82708203085c080844508aa114437f80c1275a0b140688101088a11449d6821708aa1bfc060806d04e20b12080c2170ca611441ab849d0c4e0a9408082f886af2b84014825f02a90a9610b86810ca61a2c313883905f109b6329826d093e127428e851b0c4e0a9417c833501a2035c153880c854b09b424f851d0a36115406086ff00da0a94162c06d1b4639f404b827284db02ec329826d0a3a465c225845115c2008487690ff1e821144570825f0052055476686a3060d0a960688271854a203201fc45508a200fa136c49b08a211ac570421982ca0862133c3352825086668e812316c907e668f812316cd076e00d802b01a204bc19a8ea6837b076c2aa414582ca07e2025c6a3004602ec0b685091a0205146198b1f09da012c08b8c4f0c66112c60e85bd0f2243ca025c145163e18cc05d8c33009605b434685090d1637b40aa8511185203e422d8c4f21e6307422389b3010e0084220414580961a1c33d81bd02aa144410c81450c4a47ac29c9162828b086411b8144843308642cd84510b32288211bc0f908a20aa20dec04b042e05b40cc851b0a1206f2112cb1309522c420dec1170ca602ec343867b037a089411b845104be09b41d985392752099a136c49d23d611b4133d03b0289097e0198021025d08de329813308da4ea4a3c849c844b1bac7a081251baa09fa0decd01043206f42cd89f0843328a42cf8451181906f6316859b144a28b43da84ed2226181c2cc8451089643cc52241639462166c623404b860e1a3434094c7046e194c343867b271e012c23086eb1bda3d04100827f276247ac3db81dc809708dc02380bb232e04e40958219200e097c79f80630122086409581af035605e44bf89851302000c25481632876099c138826d299640ac80d90132042409c1a181bd0096089448d425f825602ec8cb8219200e4974026824582f2000a11bc6870cf6085c11b825f059609120c2c019004a01ac0c2424582ae09140ad425f9bf645e47f842378ca6) (ReplayFast.packedGroup 6 0xcbc0be83fd1b3634a20bec0d5007e04443ec872124624fd400280bb0d1a0cbc3ef868d0d160e0414e413981aa044401f8005017604e46468d3f02ca1f64390923127ea357a09cc0050272166c51c413981aa00fc08887d90e4248c409c85bb000a02ec0a481651a8505269fa8d668273035408882c30cd600fc00280bb0b36444c970813909da331209cc89b14dd044606a803f0c5a001405d868d0cf61a2ca718111185a19a40a4846102724a14889865d17120afc89a911d05aa07640be8c0b065e30dc2c68c39075a47aa0bec5930b3230e48f88c36827300140888139186e16ec61d4139829211840028111249204e460b4149800a00fc06a81110176538c611847f27be30b4334868b0292112409c81c0829318b432e91350ef20b540be92a503b20d8c2ac8c36827316f461d41118366044405d800529c6035401f928317e904761a793cc822302ec00294e301aa00fc34686870cf606cc5fb86690222047449c8b80823b02ec00294e3007e035433d86870d1a06cc5fb8669022217e4441887f023a2ff431f8fbd043606b44bd890f024a049c6ea87d4823b19ec34681b310fe220c230890f0912017413f91eb0a720eb45fd859917e10466230890f293e1c641a784888223220c43f8461096612bc487848912f62fc444d832f06ea2fcc5fd87190b8216349428bfd0d4e2e0206cc7cf1821035600280d5162e06cc58740d5800a02ec98b8655007e18b433580d916ba05940888b5108b60354377877522ca061c7848481220a0ffc2248b4481ab092434680bb000a00fc06a80d9022204645ae8b5108b6059498b862d0f0e366c26583d50a1204743e586f11d56061c04f83fd18322d1208ec139023a127a09cc655220a37645b8411d875a17fa08ccb5d16a2116c0b2866b027e4c5c32a862d06c612043ba877f0db61e1c37986631b36132c0c383fd0a12047408c8173201e4414254825d07a23cea08ec133023311b48804111800a02ec06c8b5d02ca217c595882501aa4c5c34686870cf6118448781250912049c08881190e5e1d3408e827f160a0b1c71089fc823b217c4128dd51f0a2da42c68b6a82331cdc3c4946d06222c143038ef11bc9044642f882506320c6c0898b0481b302ec0ca803f02ca06cc06c8111164e129478491391db5044606a80d903662144427868d0d0e19ec230890f0912044418c811315fe0c945994113824e1184329949f04fe0d3c31288810e3104460db8b3281b306cc2858b3281ab001406a883512d103560028047835a06ac595403f8272001408c803f01aa06b441a403f8176011c01f8111000a195409c8119220a045c0aa89b301b104460b9811300660442084c1091676167c50040d596a204744b4403f8272001405d811901aa052401f8b5d094a2d3a01fc199094a2c9c5ad831d007e06da0cccb2b13fa2dc418e81b70a12127c1d6859516d505260238139000a046406a80bb02922d445958b5d02ca200418e87711bb24dbc28487cb0fa6174c6f287370f121bf423683131b3627440b9828d07aa0aac1704149823202ec0a4819583662ca20a4c0bb01aa046409c814903662ccc0b28daf0d5505265a78b2702922d6a023c0050232011c3dc8b048223194c088919701ba068447c819f0f8e0eca0a2c01b2561046608b868d121e06540028145008e195409188a711562e6408c934702da28d42ca8c7a82430c5410f8199099904660a2812318fa03540a28005017653840918c7718ea048408c81db036211742fd8047049236ac0b281190242229445482c30cd618b4a198315051608cc0cc860d099a1c3c3a186df21de203c3f791cd03520caa0d8c45d0bf6059445288a9058631f41ef8dab28660c54119860d035206c445a41db828a048c06a80bb18ea05940028c7729c2076c3e586550f75076e3c484cb0333142c6404195824604e40a28c790b3628d20a2c005022e1a344878123028a06cc690859b14c50516002868d022e243c06a814503b2159c3909231024620f20a2c68b028a048c3468117121e00143ed85570ab247ac1e6815482db1a1c33d868b2602442429c93ae8293142c3b8414583661a3408b890f01aa001405d81450246059468c414582460354002868d022e243c0a287d11a5105163468117121e00140d994cd0952167c53140d5822e1a34487868d01aa00143b281230d1a035400287a8808f0514346804701aa00140918764828b1a3402380d5022e001448787a881ab045c5878123121e2fd2023c0050176035416b81170caa1a34023890f04c231dc63a8571273a0522023c0bb01aa011c0918b2902ca05120a4c50b036d051632086590f961cdc3988b32808f1a3402341398d1a4caa023c11705ae011c192890f0e490356124831b0292012a038c2ff02ad012e18d82c70c821cbc3a68e2105c60b9419e890101de1032023d0df02921f2a01fcb510a162d3a002c0bb02721a8c02580710636001401f8145007e045c6f6804706360b1c06a81230e5e1d347108a6c808f0c6c346868102da2d9c0238b5a82db0c6c0a2c14502931cdc0bb946c807f045c6f6831b0d021a3401f8b6516b2011ea008284807f00fc0918d3c807f0c6c297850922461fac39b821928d90016025813900e20c6c16386810d1a011c01f86a3017600140b682d10e421c8c871872d24621d3486e946d219e))) (q (ReplayFast.packedGroup 6 0x4c030802523362362030c01905fe453c2288060804b073c00cc2d70e960b8400c802510121ffc035850110220cbc401880480d70b8400c80250eae1ffa012c06b02b500660358019022e056423987f680330b8403791eb08e60614037806d004a00640969029202e42042b4880485c301ac7a642d780d6056c7a687fa858b0b1416b8d6d0b3a338a16bc5970b223372162ca531512163c54742b78c724e5424285e4856314f40e2855680fb03e403e828b809e021a128c5f70d12172429787e480fb01f40ab40f7a5fe4c9a03ec07d098e0bfa03ec0f7248a007c8eb807d003a006c035820d085a11a424983f701c107ee26f8cac833b277c88a8ada81ef03dc922801f003607ec21991271d5e126428a8521033907ee07b9245003e475c00e80a10a2a0ba416640f7a48a01f400e801b1366054413480f70d061a1c3428251051609ec89381730882375c0fd428b93661584343868304d2005c13e42518d0a19f4341857d064e10cc3be85210cb617da0fdce091c36000c70b82511c0103de1348053079a0d3c07b8087011203340a882b1076503de1e6834f15c20adc1e6828b01ee014c134806b110e0d3c14e857f0afa52fc23082b1024a07ec8ac8023006d07ee0fd949a856f0f3481942b1853a243c8ec868923e20e5214ec397072617348f8428b80a60f34043834f0ca6014c03580c5276245c417942858a7e048c3c6426980a209a4922427f8ca612748f5861f0c4e09c69b4941484d345b40e283cf23d6518a130c7190919091623c804906e508ce94e8278843f19b43148471043d089678c846b2449087e2378036821f043c81d421b8832362210cc05703ed062e0c6818b207104de09b8f86840f18cc27b81230b1107e6886938a83b7026c8654001850603b4000919e838318e448b41bda1be439491a41b1856244320d4c4a9094a2b020cfc66512590676035801d00fa038410682cc83335214517419593da281c0f081e5155105f627c8cac829313dc67941399426286c2528a1082271c1495c943e8223173c0de93012205035e26b8f9709a6122a06ac61b0c4a160a05dc0bb1a16171457740bb8b86170456a40a3a70a2bbc2df8d70813f080486c4005800a00fc05d919b0146052406a8139187a1a340888d2701ae045c04f40d79a8a059408980d717b904466a2816528421c849188110827306cc05140d788c2047406b8488814700fc002868101461c5c64840a3814602ec340803f0e2e3222051c03f014604e463f868d02fa0cbc0ca838906fa0e3c06a8c0102ca327445d88bf017629040d68997023a243c5d282ff0e3204940ff81ed02e6413426190c721da09ca0cac03f014604e463f868d082d05f601f80a3193205f42dd8ca082fb00fc051813918fe19a406a803f193a14cc230814918020b0c00280bb29c218cc346865d0f464bf209cc6810e2e11cc01f8005017630040b281391db6120c3c54175863629cc323416d90a63b443234149a33600fc0a440d5807e028c06a8149966200142d941218e6e1e2418886070e350356002803f0176028c98c868b0c6603546008c89192219ac0b2812102e231fc22d81391db61e2c36f91350ef20e8c24081d923e2198c2a78c9882734e5c6524121807e028c06a8c01017632240b2800519224c643458ca5027204846504139980219ac319888f0cc6459436f90d51bc216bc65041218b7616f464c8c710a72502a089cf1d227e214a06ac0d5000a00fc05d80a3022606cc61e41138fb21c84918811102ca06cc6a24111a7ea06cc6b440d5800a00fc051868d022e048c0d9809f921e349a01fc0bb0226027c06a8111007e04e4090411d88c2047209cc3b50586164c2cf8a3d146e0594340868b065247c40ec826914860b4c2fb87210ba64352090c113013e00142cf8a38823b1224a4f811d2931044e05d803f01aa044404f81b30fb21c8491890cf0e461d348718249000a167c089865715061ad49fa831d13a21a6c0c881af02ca21041408429120e463a089c0bb007e035408881b30fb21c849188787058619ac0028e2f0bf6081c2768165222636ec26785a90291035e1e5949e813f035c0d9809e81af027c06a8111058619ac01f80050176538406b911325060d040898c790b7631f2089c0d5007e04443ec87212462001405d94e1058619ac889868d0d0e19ec20b890f11361d5c0b681210272321445881ad02ca26441888319022505b63ec87290daa1c843c382c30cd6444c3208fbd027232146368165030e149c1fe84cc827317042dd8c6e82432e7c2e08b9681af001405d94e1013e035408882c3007e1a3433d87d90e4248c406b8461065e227c4508c5902ca06b41888989121e04940938dd5091209fc1768b9481af4a0c3ec872124621e1c161866b222631d40b28120813f035408882c3007e001405d868d049204e404f94e118b6320c456832f02ca31dc22d80d7173a1f6439087290f0e48c436a86db1b36132c1888187090210840ce832301ce05d206bc005115e20940b68c8f0b2a28e204fc139000a209406a8111058600fc05d8249013e05946628909040e3ef406b817c813f027c06a803f02221f64390923110a604e4002882501763314484817d979a05b49688d40813f035401f81110fb21c8491882c327ea1ca436a8787027219ac002868d09da444c0c3809f19ae) (q (ReplayFast.packedGroup 6 0x9ec0af822d049d0b5e2cf859909522992127c24f19b6166c528424f8c5a07ec2cd82d70b6d07ee0fd8cc6801f19541838023001e083412784678a3a0c4a127c655060e003c10686a50ca2008c2258455088a022c07082a500c2127ca088d01063226dc1288f4d0556119c238821d19de12a4410400f8412008c9c58585136e188c00783b1054a508c225839108aa022c0708323049e4b8c18590a5216e16bc85d4471839e26bc27589a8839f12a40e7446f8d1219fc2fb4467932216644c4445f89ea4d62223c82b0b32301a220c6eb072a3d0221fc509116d0ea61f6848e87471474290905286b72c442cc8b1886672cdc2cc8b6886132cd42cc8b52860b2d042cc8b7685cf357c2cc8cd685cb330c2cc8d3085c727342cc89a6851313e4937425b8b8a096a127c65105320a6c1ad423f8ace1d3c4e841fd8416421208fc4ef023d06fe776926e836f19948b341af8cca199c6b941a7875a527a0cbcd2b0d2e2dca0c9c46b0745061e0ec937882430c94a0c850b02ca04843f541058096318c082818383663352082c04b181e2ed41638cdd0c5e33ac3528b3f030604142dd8ce6830701b466087f90b82112c65941058a022ed4192864500da111c06b81831995035ea00876881230d8c7a0406b89ee13cc65c40618a2e0fd2025c0d900960184132806b060a0b1c0488c5d18b613cc19981a68123190492d81b3012214240db9143198a1fac4328723022e18c2048c1b301221cc439b81fc8123057c0b28fbf198901ae030864101b218b43528501012201ac25f8509036e484c62c406b858e1404352864100da01ac2978509228616342cd87eb0fda1cdc388949328da0b8c0bd819325ba16ec3a2406b8a021a94297844b0a12035c0db806b198d024628086a500da3034297844b0a1230148a185c109f21aea030c0d9176e2ebc5ca806103662eb2030c63d0c5a1a94280844b0a5e2ea428485c109f21da2025c0d900c20244082804b27be4d1c8d681b3197213dc0c385bb19a5061e3168eab0ea214240fe404b81b2065c163804b030e315c27b81a70b82112c62a41a78c5a01b42c6844118bd061e036844b030e329c2e084f90325061e22581af034e0b1c320806d09ee064c2e085c3118e23140c387310e721bec39b87110fe21d34710891d246a470419e82830852463a0c3c15f02ca461c654404b858e19040368cbb18ba13dc0d3844b032632b42e281bf0e621ce439e86fb0e6e1c4436a87f10e9a012c710891d246a470419e81870aca168421486b3213d06fe0af91870831065e0368c0d180e2fc427b82e503271a94316866121ea1d443f582ab0a1248d429785d30d1217da082c09100c218b40368c1119be330c632935109ee041442986fb0ce616ec674410582be05948c38ccc81232ebc2cd8a0c80c303641848641012219643e587c90e6e1cb4082813f00c24dbc18282c70e62524c76482e705c6064c0df8289049e065c32086590f9601b411c823f25ba203c50187bc860b2fc40d98c0a80c30184632410581b20cc4182409186120364048813f020a37643e58737087e1cc40cb846e849f37643e986fd0e4e4dbc21487cb00da32ec62e90a1067a169412781af075110fe0368c0d180e4284172c5c108bd04163208c1119be330c27b823f0b82112c65a40918c82036421f8dd90e4e4dbc3e587c90fa610a439b872d0dfa119c163873129260b941718091020a0a2423789d103561fca237c15f02ca461c62c446797e206ac4be443f98ca06ac4d34309976e2ebc5c18b95175618f427b823f036617045d6844b175107f6320872f0fd624742c6869b03fa10fc6684197858e437c18481bd1d961f2c3e984290e6e1bf4a4993f113a20a040cb445f889630120c1cbb5089a1c84163818305a22cfa226c32521c648c438f8509089a51b222ec50b234511360af8fbe832f03bc0cb444782ca13b422341c3864a0b1c31e81bd21be1f2c3e487d30612064439b872d0dfa10a4a4982e313a203bc0e14447a2ca48c439844418c8a19843b4872f0fd61424171869b03fa10fe2e981f885db13dc2768cb681b303645ca80d905da2fc206cc0d906361f3c5db409f813e4d7a21bc4fd250910ce0368b3b26462b1220ec363022e384a20cc165198d10362ca8cd8880714d436743ff88c20e8a1fec4ed09f232a21fbc4f909e632aa16bc2d714890ade0e59208801b003415b41db801a076a13fc00d04fd087e006821e84e300341384261801a0982112c00d04490466006811887db00342f243eb801a20321efc00d0e31078e00681e28223003408840e5801a03921edc00d0bc10ce600683388407003410142db801a0b6a1ecc00d1f090e8e006937c874300348f94373801a2252013c00d004d0d9e00693be86cb00346ea4357801a4f821a0c00d27d50cd6006843e865700349d84329801a378a193c00d22050c8e0068e4c862b00346e34313801a368a180c00d11850bce006890c81c300340704037801a00da170c00d08cd0b6600690e085af0b6452841cf89d213d465441858b8216ec65841598b8616ec563412d8a0649c4673406f8b361634527406d8cca199c674406b88c651ca030c1b319ad009633490f080330baca2f401386f24c7a006c019105a004c228800c8027006401282fb248e004c40d80610b2a2342030c0130ca245ac2cd88ca804b) (ReplayFast.packedGroup 6 0x3c0dd84a705ef0c1c158c12b205a0bdc2ca88128413008ca04838923a615540cdc53d07bd043e00781bb001e020c2e381b123520dec1c680230656003c0d885570ca618dc9f3819b021e14249e6872704fe0c6415882f8821f4eb46f280cd021e0aa40aa41b18a7606c2101d3d505623fc20fdc59f0b2629f20cdd3ed19c9020e32a800f260a43a402f85390ca2171c31b8023041a020c0fd940908c20d9ca4d917108ad020e3288539041a4c14874805f00460e241bd832b0106129c003949b098245c473040078a72194431b80232752001c9c44083804618dc98290e90a721944106805f06f60cac1018389081245b40418d55021e0552041c3d70336020a101c6511bf6080c17c41fb87260d4c38081fb04110cce2de83dd0da50c8613483d2862735246b5430b89f61a3a007c30b001e114403742e78b7a4c4a129c62d04a60b9c1898595192a135462043139452135451d430b801e0c261738219061216549874309836628ea173c2e708ed0996252826528b50c162c6859b08ee129453342eb992a165451d42e78b1a166c0d98a3c85cb16342cd85c114b909962ca8a6484a309441324219843229ea171ccdf0b2635ba14acfbf086a085a132ca8b0b2a35ba12bcd070b2a296a129d2f10b1a166c27c8a5c84a316342cd8a90843316546ac406f8d2601bc349840d149900e601c8a20842f118c27e8294841b179c6ff420b8b7627a20fcc4690a4223e20b0c6390c5219e4245400f82c2067400741d181060f5a0e7c16509bd06762308f1880c30aac0304161801e05840c2c023075a3c648f5846d210a082c112807f02aa04cc1e94161801e110c00783ad02c2189c2184161801e0614106819d0ca21954011845301c2068c0b04185833a003c01183ad0b0a3d942f483a3030906fe34593f2833b067400741a5800a09ea0cec3ad093d061622980e0823f290c2cd8c9a81ab27cc2cd8b2c8183085c0c28cda80c309d410c827880731664514400f807201842e9800f01163cb4284949880c300e432a820900c20674a4c40618dd6215c7a040398072142400780610ba63cb404540618116030401c850900c2003c19686550c7a376439387710f961c8c06a82bf05d20d6c3d78741034a06fa06ac00f0072142439383190ca2047c06a80c0823f188c249858081ab082421883b10aee047c12940c18072003c32880d5087e022a01cc08b0cca018400780390182174c15f81ce8117022c13241cf865a18f46ec936f0f960c74223872306b60b3c0e7835d144e166c61b41cf8f6a152c0e740c18072174c030800f018215f447c845908d207446ec87c921c61f2c3bb8d010c5a4b8433081f908fa49c42a4833313062d7a0fcc5b5103a16ec4c18d1a83a30b9c18282e5011633346748cdf0b763c82045c59f0115073e2cf8c0c818300e42e98061001e194417c831926de03020d2c54b059d066e4f080c2823f008c341867d0bee0ab46f9408b8b322a2a03ed2c10a0500e6a2581f9041200e424f807d01160bac0ad408b8072379430881f90c3e082424f807d00c2003c328808b02a9030617383050d2e0b92045c321022e361c0d282e7060a2524172403983f2082c030800f065a195401183070182430c7778eeb218210a408f8dd9278e1f4c37e910d208a09c40cd8039039e0744045840b011e3fb20e8c039217e0254045d04500ca17d422790ab01160a1c7c4822b01da3d348ee41cf8b92454a08fc2e7060a0b8c08f82e480c301842f4800f03a2127c2be81ce83a3008c23341cf8ba61a94a2587850a5e0c64272936f04a20c120d2d0c503a23a5483f40618896003c32880c100c2069418483051686095c28e81cf041a035421f42578412379424f81f908b201f40aa81171be1069632880610896069428e81cf041a035421f8cfd04a349c417241a588960824352849f03f201f4297815509ca045c23f85f919de16d2060c3910caa0c1c85c830b0b36167c4cf8cad1976117c59c400f801e069419984af01810696328844b034a11041d79192834b003c0d24217830a16f465641a585ae03064fa859b1671003e32a8023001e02f423080c1033a17a40fd8701034a527c2b9821720a60b24195826107be093e0298154842f18e443281270681069623081fb060e06920fdc57d086106969a782ee833b008c104819d293e0694105807d07be05520d2c4610ca2008c0d2938b0346150408c84fd26e90676104846100460c1c0ce8431076215dc0fd850509fa4fe20fdc6390916525488780c306cd067606a8ff08183003c05e84610ca2126a05ec65505ae46b42cd8874801f008c225800f0a0237b43758f41072a1f7408c8200801f0cb4011800f0a3a02f42f48312817b1474284865100c20b5c03680c1039e08340d28319033a455a007c44b0ca2003c03082d700da030435286570c5a379405e849f289611642e9857d0a5e1e1427283190d361fac330818519b6303420c81fa801f19540118307001e17a423385e90bce008c22a80e1054a127c2be85de839f008c18941a581aa1e12060c2d70caa095c060419d86320b5c22586a50c5a1fc487186fd067a0aac2fb85b90b9645940e78c07148e4f240ce40bd85ae112c328806104121a940118de503f2127ca57845908da083403e845501c2085c297815b02aa094434484e505d6361c05e82bd034a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec04584af0965035e98285c7281243a401185390c9e37b4106800d0662526a05ec0bd0106001c98285c70a7243a4327820d26760cc4050937103e902f604180bd021e16640d786a50c5a112c56981210786035c5528e2d168d035e2cc862d01ae2bc47168d0c81af0b0432085990c5a035c27c84070302444a06bc50118da0c7c38a851701ae13b467b412195a619040d78501262604b4975410f8b32001c5f2844b000e16645578be10b7e18b45dd84f922aa0f0c08740bd8b32001c0d781210c82452409d8ad325e24c4c1e184af017a33fa09dc0830a0a001c2cc8121035e04ec2578b691ab6357c230890f058216fc942811709da0b4469f8721089a30da09dc0070b32048404192050c8204b69959314824306bc5578be117ae4adc5f2409f8a02118c7df84e10a32027a087caaf17c22eec3338e2c817b18b47164083817a001c87481d90106043c090813b18ae330c5d58b35148e12b4160812d25bd04ee003859f095e06a45314121800e04ec0908dd90b3e1f2c39184ac821f02f404190e903b2001c08784a9094a06a4003865521064d1c9a8910514960b0496f9297025b0884390872d225d043e00380bd010643a40ec930506c606a4003810f0b3e01ac9d9863d1bb206143e586070e460b3c59181b3166d043e003810f025906a698090e9260a017c2e386a508960f5c25c412d943a46c4503410f89ee18f46ec81850f96181c39182cf13e606cc4fe4083810602f487481d9000e193c087806d18ae330c5d58cbf157e2cd49bd85bf125a14241fa82ec821f04b405e90e9010614e42cf84af22de298c225810e82772d6c8d88bca825b02f48748083260a017c29c81d9000e07c40e2938b0ba604842cf8c57198606f45d5412193f246c4508408382421a9400380bd066243a40ec930506c6195417f808301b206a48594083800e167c254845f0106286450589d714124f044f74121817a001c25f80d90caa0c5c1988c5121d20764982805f06c614e431b862d22de07c417f810f038a3b8c11d938b073601ac0d485d309fe04b4090813a897f02f4003859f095243a4982805f06c614e40f881c501064e2c2e9917b26dd12b65d59297166906a60368655220a06a4911806b095a4f7a25cc701072512b62df90e687af1cd4a5b820e82430f5c2df91b115522a8c550812115350f5e31683d7095a4cbc9538aa087af4cbc9538b14850b0f5ca4d413b850a16fc09d4285850a2aaa09dc13b095a0a1654c82c3050912b61178eb50c06370209dc13b123d117e8d8850313aa281c4f88fcf13f90b5e22f82748183001c50640bd811612b425c8665000e12fc16b80bd1976030459c44bf975e12a45e144b98cca001c2cc859b017a27d45068a470183030416087f8895b157c256832d1bb21f2c3e987230dfa12c418f84b30b3e2ce44199296896737643e490e3224606f4214831f0fa61bf439687cb0e4627fc41492971c164d3419e818d25ed12c60038a150b3e2eba256c665000e16642cd89f5141a291c52882c10b761fe205ec44b017912861ec8582801f3a640074321864245a224cc94d0b2a264a245c4f709e62d42241c03706ca4da223ec8130b2a120a238c46d08cd103633286671af109b627c8a568313154c138400f84220a5c13a4007800e11440074083940e29b40c48a30801f003c00380830b8e09b423843db87be3fda152c01d071e0a9420643a989da13e467c43a5948a1654657435399c216fc56242a5a81218dc01185550c46187430b83a884db111422a80230a7209b4070846105490d06333866129ce16fc5684101a60204042ac42038c5a167c2c989e71c5a2972041c00f000e020c329844b0915020e29c826d0ca608342e38023089611541a9810f01c20ebc25040819ac616545414007800e020c00786550102080ca1786230c3a185c01183390c6e1e7217bc211133a4c92101c007010207a432a82f683d307a42ca82030a5212cc4a94203894a397a040c083001e171c040811587061062040c0830886001c00780830892008c19c85c70c6e194c1f58081070e0ddc2a983410932044498083db08da37943c281a326e9020600780830892001c1f585c700460ce410186530c6e1554311861d0a7614f488683f1074a044401f81ef022a02043c2810b27a2068c186831508dd0e9632983a5266605521f5c5c708fa15621edce7d1d32267474680cb037e117a08ad47d022a032c0564115804651f474c899d1d1a036c1f5827881033794011811502aa06840408c3104d20be418a83db04f1126624c83a507a2055224cc5c708fb1e642ab43cd9a6e165453641859bba11f2003c185001e020c2e391090ca243a41e680230672195418380c3000d0616041800f285a06121e6c3cd04d245a2247cacd094a2b2a245c5c706a606c424e91a9069e043a241c1ab0366270a23fccd1197a4a3459d410f8b8e46a444585568107020c00785c7021e11c6a04846108cf37949e6949c889f12bc0fd410f81064f9c0878ced08ce113c238859503663342238c9f5289e291a233c59f0b2607ec500928d14cd117e9448278889f48a451944478656447221fc65308c2058220cd40900461554311853d04c1103601185590aae0e3c1b243a3874616542cf89a08747253c2c9895686b70e2449f9248821f043c041835a86bb0dec8d4435b8caa) (ReplayFast.packedGroup 6 0x12c99f800d01aa171ca1783830a7a4ca422480d709ca00e206bc2a503e10356003804b267e00342248109007102fe18f92350baa15949a6850281030204025800d02c6112467683eb03b2123c0b586650caa001c05f85950272035c31680d5094a27f205fc16b0cca076400381848103012c00680bf010213cc224813a817f001c025933f017e05f20c2c18501ae4afc5aa418597b212945e2413b95ae001c99f8db302762a54206417d99da00e68aa80390b2a04ec52f85c513d105ae04084a5079904de2908137221a46a20b1c3050caa099408f4039807204ec687413788d21484880411f88ee086208dc5f125861602087c4f709e62f02084d2f10b3613e42798a5881ef001c3b080f70b36047c0b1831b143903de003917b0b361d8206bd2970dee18b48d8848f0ce503565ad8b27017a2d42025c00d24c2012a03ec64f21b5012e025807d01aa166c27984f915ca112c56740d589e613e44f1844b13b901f6006807d0b36035422892f081ab226c22580c189e613dc690407d801a01f406084f709da13e45328a711276296a060c00d0182035406b84f913ed035e32084e50cde079c201847504d9035627c8a5e8183112c44d808389ee13cc531407d801a001c27b84f90106226c507404b809601f456980c101aa166c006844b11362b949468ada81ab082c4f240c1801a16fc2e1844b1136356c9468d2c8097012c045862d017e2b44060859b154a2bb455c94e705821cbc3a68e21063e2bc2060c08b001a27544f482c10cce1fe40ce89de817f1124006408b800e2abc2cd89d68097195400382ff03e618b402580b1013e022c2cd80bf0a06035433382af0fea0c7c5bb40bfa662077c37b8e7b0ce5022e003865505fe012c00680b1013e022c4ff8a870582199c3fc819d14c9022e003865505fe012c006808b0162027c0f9862d017e140c4fb92cf014a1b5c7e9854d080a0f541ee89fb018206744fc40c1894a302407b40bfa646079c73d409f83e6001c05f859b2906027c5dd40bf93de285450781e7013f02947e9408b83e61adc37b809f0c824c4c3338e7b0a06079c949404b801a18b4045865d226a02fc225889b009603042cd93312409030606093230582444c0918a64818318b406a8a07017a27f2025c04b0182020a05fc00722aa4c4c32080bf1439030633380070182166ca418207160d03064f7870d1429027e0f980070162027c05fc0070b36520c3008b06813f27bc50a8a0f03ce02947ec408b8cca199c91c81ae8107001c23d8bc28097001c5f0859b143100e62e285bd15e500360068109013e012c0068083017e022c1d280c10b7a13e401c40c1801a29442ca8ce0807300e4036862d0cba44d494b81d903625282045c5cb0412112c1d1803927ca1904a0e408381ae020c27c809f001a0e92041c0d70116012c06085010106027c087806d0c5a197494291350c4633c494b40c1813e035c1fb8083021e022c036800d0c5a197489a929703b206c456e4083813e020c2ca80c081af04dc045c0830b1a027c036804b001a001c316808b19b62ebc17182c101ae05f46568ffd0666116421b8cc681af112c9264083813e01b4025800d000e18b45d88ce1158a0d4c16080830b8e035c65784f92226045c08d88651342332420c83dd06c605a206bc007001a012c04f8ce1026e020e5628bb100da336404184e50805027e00681090b26167c025800d000e008c04f85cb01ae140405f93012812112c15282e1151a285c52e83db0cce19042de84f9074612d498940d7801a01bc06b844f0b26167c00381fb151a285c52e84f30cce190417340d78b960d6a04fc00d01ae112c04f83c30b26167c54686670405027e00680d7013e112c32085930b3e003454689e714ba199c2df828881af003404f864101ad04ee316865906821f2a09bc1bb0095035e2c9859f03f62a344f386672579027e2c9859f000e285a025c00d013e012c255409f801a0422025c09f00da003402580d70b2a00e452882c108961fe42de8a4481af027c025806d001a001c5d88ce10582112c3fc85bd195d012e04f800d009502fe006806e813f0034084800d09560034003859f0b2612a42078a1681072ec42198cd880970424255806b251a4f8c23f4039800e28342ca8bb0801b02fc01c80830046012c29c856f0b9e4c048fb940905c200dc00683f707fa0f6c04f816b02623fda006c039000e02fc025853929420764041856f01ae02fc0258655000e0bfc01c80d906623b8c041853923ee4c0401185cf281252840ec82e10aaa15bc31c864f007e00340ab90410276090409b85d31312269c9bc896481af01b45d98b0117522e0c2de90e6817f00e4041804b0ade43a40ec930506c6001c0c280d7021e0fdc05f4185800e01b43168aad1c5a2ea20acc21710c9043e0878abd0b7a2b1a087c5bf0b8a32c205fc06d0c5a459433992310dee4a5c2818a9f168202fc588404b800e00e432a804a817b459487185272245022e0ac8ac30b7e336a01cc083000e043c06b8083017a043c2af8599000e1d8419885cb0b3e12c40458039065a070c1de86e9007e08c2087c0bd021e195400382ff0106172c2cf8331281243a498285390046193c106949b001a055c409413b8c9e4e2c39a876b0466032c944412d8c720ffa087c55f021d04861ef890e821f16642cf84b1065a)) (q (ReplayFast.packedGroup 6 0x2f221dcc01f28f5024e049895c86af0c34553434da90e0364a42931d154d0366544948515dd00d6010924501b204ec0108033006a0f541ab84d107720fca06cc021248a0cc406c834c864b18dc24142b3864a0aca0c5c6f70df6062a1f5c1ef03da00da17ec2fd0c9a0c1a1f4cf87044642321f0c3e10456088c84543e19f0208847b7411b82361b0459681df15710b9627582e487bb078450d43db8c6616221ecc4950926072a1ebc15b1e9a253a0eac01d03a90e8e8488425212d082e1058944870f0abc12d4377870e0ddc1d18326879b173c9fb43a58c6e188c30e853b07490e9e980803703de04421d2c653065607721d1c34101ca08421cbc5cf0a7a07b4289438da93e0eac1ef43418ca60d021bdc3831c450d9e28081188337171ca178e152812066a1b2c05f006d09c62aa855700be09c21aec37b071a0caa1adc4f315010d660918a6a861b048c56f4267a84e034c06880cf013a026428786750cfe0c34133435589e613dc56c435388c21a9c08c434982ca2d921a0c2cb05e906b657481ad12bd0cce0e982328237151408d432d8136025c13c432982b60a2c0ab431b9136141408e431381b603742f5430b8c4e09c2184c3ed060b00d490342598c5e170c0f382588607001418b4295852a4fda176c0a521f90bae019847083af15040eb401388ca004a173c66d224e028414c934e85cb199c19941e383c64c12080c5cf02010b8e16082c314110b8607c93b885b743a41f5429580aa0a52130c46104c10b661b1932885a3037c8ad4159871e0df40d440b182b22194983835101610b3e08a8adc83af0b240eb42c588c2194c9ba420188c2243c100846685634a2c05342a589f2101214ac23304ee032c12342898d4a07ea10fc365043d0a0e60e83dd18650a06016802f0a8502d62b680b504f109ee4df83dd135905be0b7849a84e7342c6a583dd1ae109b66388ca107ba322202bc1cb17a100fe02b803e84d713e42768cfa82db05940b642658c5e1eca131c2db0935095e27b884484a7170433942519a7234d42ea8d3c8467537c13a421989ee13b468e420d91d22124421420b909608bc44c4209835a06ac6484203938e06cc4cb41fb8cda0c2a0fac359093906e60dc8a9283d30d3c88d4193a0ee064c01b41d580660e5a0e6c4890d12144a0e1c05f072906f602e8396837329841ee8a76836342f42b49098835f4f4c17a41a986ca111a0cbce3907b20d9a0c5d3f502ee1f620c2c9b304f905f6301848082d7026c04b827a82d30e9c7a041638b963c9a09dc331014104de02d8fdc826314e40fa411f8b96032c15d873b04e9046e4ed86c103c22a7208ac539036101be03782c482230ca4084c53b06b903de33d867727ed005600a877a81d3018c8ee40d7852e16c206ac66b21cd02fe27a86c8817b172c11840b1842e0fc406e8131052902be3148355090a507a04fc07d26ba4d52045c1a31c4d00fe13580ae8073048c70887f8805313dc95d400d89fa0cba000c655000e0bfc006844908a2000401480390b9600fc04582ab0162045405a8f4d013d022e00680070caa0bfc01f8001215a114401480390b96022c1848115102500fe006844908a20004014803f05560204058c0b101ee094a040c383265100fe01c803f000200342218453089200a401c85cb05ae09f41f094cb04ee11bc2484001801a001c040800700720cc401485cb001a50ac07b865505fe1124229855f04920ed485480bd25123fa407480010d1a098c8518281017e07dc0dc81c5211a08843eb40bf870a016c2484001a51242a42e5824905ae0d24a2f805125c6000205ec00700720cc401485cb001a50ac07b865505fe42a422484530abe09241da907d044e02f434681bf017e43b41f482731fd206e40e680e9211a0a0c3eb40bf803e0e141f48291092102f6854824905ae09f4a2f8c310003000484640b185ca095c2de8a870b2a35aa045c00706621654058908d044242a2040c64f075a046a000c0011f0d00a600684530052110c00640298072003404084510052001c32a83030b9600fc0118111003a022c0f482b0813f11f424c4029800e003401c85cb007e02040118111003a022c32a82ff027e4c0410980fd0a8a0ed4198809f062a01c40ad9181031602f4820908d215248ec11086e30052523435685a0817b001c19880b10b2a45ec521816b2749027e003800d007200fc04085cb0046044400e833101b6075401993d9089202b404f827881631f04413409f8c6e04dc28385f281174c0403e921b28be15ac7154081801a020422880070caa0c0c09580f706624094409859b10c1020600680070caa0bfc040933f04a2114404f800702c619643e490e30e5a022c2ca858d017e2852045c11f02c6065c2cd8a01289e299a040c3ad1e3211b416c801f025e055a025d26b10ce0f4a01cc03908a2003201cc081001a035c01c804b04a100e6040804b001a00e444d80d70115027e175858d0b3628f2045cad30212047c0588665000e195431682ff011604ec05e836305d6163406a408b813e022a06bd42f0706385429e872b265103563168ad30cca197489a80d725ea035209dc62d15a6199432e9135260e384c08b80d50b2a16345438a5b066629c206ac0d50b363c745b940d78cca18b406a859b04ae2bac189816881ab19945008a852646279a01cc081000e) (q (ReplayFast.packedGroup 6 0x1ca03ac4d9287501ce849800b202e3db401e804b008610ac03980c908ae0ed403a86bd235e219c84a800b202e012c847847928864244883886502ba149c4d840c98016405c20580c183023f6a039c44b0a4a425400590171eda00f402580c100e61b0c35488671c8e423a060c42b1eda002c06490f710ca0302064c525212a002c80b803d0096423c1e2847928e103061a884511b060d2c1c88553103d023e480903e80b7002c06040458016405c01dc1a1002705dc826400b8026423c84a804300160ed41e280448017425401d90910026423c00585250096010c1f28f6d02b6013c36186a9096e11cc095404f8082092a01dc03b0896002a01dd03f0076424c20f804304ee3f6c009908f07f642541db804b1126044c3b184bd222e1ef4826810b02e500ee02182771fb60e7401d83a302f252ac826403ba12a004c84783b70016149402588930ec61aa400084ba802700ec2438013026500ee01d9091212a45b47b683bf22da3db4a658fdb00ba012c38186bd0d86473c354804f08e604bc08580fb207d013e84a800b0a4a012c25b403b8016112c0098133090a43fc327805d00163a742ec86a50736008c0f140138026532c7ed4013821603f2005c0c90026002c224825f24e5002e849808f211e03241da909500160154027805b1fb63db4839881f0a9a0dc2005d03f212600ec02580c9076a0f3c848943f0ec6445c3de904d011e423c00580e387f20fec6188fda801703241da943f0ec61aa40258113097a000400584bb0342038a01dd03f011e423c06483b50026012c7b6804101ea1af48e787bd007503d67b6804b00f21c0c07a408f81920ed402583d107963db484888672126532c0478fda81eb3f6c97191a5103d0326009874b212a129c0218328808b0a2c7b6403ba3024132009c043002600ec84780c921260d0c02287e5276a425c8488473009642541db82f0808b00ec0649093076a423c1a184730096105c3f18fdb008a0fec1b787550d6246bc363943f0e0642441e78f6c8193425400980430856115c01d8473260e0fbc9eb910700660cfc24487e31fb642441da804b05e204dc84b403b90ce00ec1e88f6d0026010c30c9091212a0174849804b01ea43b47ed403b8026010c30c9091212a0174025936d12320e8484990ed1fb603d40438f6c8027010c74d8e9d007642540098101212210b4617837f00ba1214208838921fe446c0e084c7000a1f140438f6d103e0322080cc2f0812424c84a83f908e640fc1de834500960bc4a1f8113212e1d8c25e842f0a46445c0d080fb8f7a413201dcc2f002600ec092812706fe12141c480fb085a43fc88d85ed0046128207dd09521220ef4a4e849d0c96041207ac3bf011f0d1420f91a10e0500ee34085051d363a7484a8c2f026a104c1bf84091eda3f6c849803b011e424487f84c70be64b8c064c3c9014f0004529408f877e0d1420f91a10495020e76a8308809704fc021808f1eda40fc0a08793202d010e07d80f501f242247ed8f6d0192010c11580a6808703e47b6804307924252021c0f51fb6030435f86cb0192020c84c80f91eda03d47ed80fb2112043c02183f90096040209bc1790ffa4132021c25d0086092412690730542421a087c6bf0d9603e47b680f51fb603ec844909307ce424408083cb25c6423c1fd8c8706e2010c124824d0a8a41cc09b9086820303e47b680fb211208ac07c83d681c7149c84b40c981f23db4047c14f2129020e84a8083211e03ec844828701f23db403180f51fb600ec04780e3078a092c35e80c9212e10a40c88706819303e407a8fdb0106423c7b6803b078a092c06480fd82f24132064c6bd01f6422414380f91eda018c07a8fdb011e038c07e80c90196031421384232122424c89284d9066a447a041c0fb21120a1c07c8f6d00c603d47ed803b011e038c0419091084e42541df824b0d7a03f638380e9831a40fa060c181202d020e1e580cd069e446c07d9089050e03e47b680f51fb600ec0478e9b1d3a42540a78083207e03042118867212503060c6834f01c6031407487f31efe03f41ec8364810703e47b6909501f64224143806301ea3f6c04780e30192425c29384290322059c0bc84bd02de4132035d29d07c101a60f681ef043d00a60418029018233b4224859d00d500a6014800100d100a612b825b021e08e418f848b058205d4041883f06aa539401482ab037e174c0c3810082eb33b427292e10cda3862014cced0b9a096c087880b02ea07648f8802884b74b843368ced09ca096c70c800700d1096e12d800506a9096e12483168287050c15842058c3a47ec2e794a10aaa0e04209867b04b6021c27180cb040a09e212dc40903a302840e89299018507ee64e81fb036635820fdc1fb15ea096c69a8b79063635dc2df83f5040d0c6e3328d7a84b72a3c6bd8c9d15ea0abc5bc81df0c66199496f825b17d20c6c68843f78bf611720fdc1fb193a312c18e8d7a83f707ec1fb8d3516f2312c2e983fd0e4237ba1fed0e3246250cc0af81651a9e3efc284869f1af50fde5bc8c4b28421c84918943302be05948c38d4e83f7172c35285f71896005c64e8d7b055627443a681fb1a9e1cdc0b293f516f107ee35285cb000a07ea169d3fb0d1d05f616987a10e52154436d817c87eb077c54743f38cca4b921f8c6370a2619dc31443ed8246) (ReplayFast.packedGroup 6 0x236329808c818b150c02b80af803e0cca041c653015d0166312805928c2020a056cc7119423294136919c8107016416582c90c42194c00284610c7230bc709848901061a2414a405f98a207ec278911300b5016602c82c90596017c04b80370c4205641828379000a047c056405f80b20b2c1648621000a017c6f6812906ce03140688f231ea208c202fc2cb0c42017c0ac80cf1df60b1202fc2c9000a1b640fb80598592001402f805881870dd470940af811a105a044c001006500c616580310ca603a4431401d803a05bc329803108da3c641658089229e03a2044c65305962adc6fd40338412080a00ec16f006602bc0de94670ca618e4a2485050402007404480c3098e0c1a061c46d05960d040618514815f18dc0b7801d01120b2c01580310ca604ac1c4944904c6045493580af05ce4fba0b7c033005600c41ef8175225a07540b9801d005600c40b782051b1905d632983cb289105ce019801d053a0baa0b7c63706ba0622089c53b06c1042e29c81ef060e0e9203ec6530c6e0eb4085807d0a724d5401e8113008a0c9c17480cf0d5e49a424f416d8772017413141678b820db40be415d89ca1224014414f8ce6099437b94d8829b00044c240b188c61ccc05841478c66087406a86730556076437d907b04e904de273850b26c100f600e803c826b0bec1334133821a40ea089c54103f9043e23581f482170c849ab40358cda00d49ff40a7a336029a080cc0d1672040462e81ab133e0a8c5d78cdf18ba062c3f881012246142452686a10366333c29784c709f633640b68cc682033374003810481ff175490f40fda7222f7207dd19b00022dba07ac109074d016602c86d881d7466c0008c3c81d30c1c0d7406580ca2ac2071d19b01c5039e8a782fd0ab9038e0008970817316bc2814087889618dc2e38087051230240028445073d026e9ed82d6810f1a8c05c80010896021c07181ab04d9021e2e3844b24ee000405c809b010e1a940738715025604f47a240e78d4a112c0438451017200042e3927701ce05340a78715025640d2073c26b134a273c4d689bf12e20f1c1e485bd08021dbc3bc853f0e2a26e2071c27b139d03869f485568173112c22885c70d4a021c2978501013602e42aa814702a902e622880870a7614e4570922081371144043844b0b8e18dc35282370aae4ca430e86250c2e014c38a8ae2810f171c31b80870c3a0c0c296408788aa112c043809b08a24dac2e386370aae0aa40e883170a59026e22a851b0a3a0c5422585c70c6e1a9429580b8810f112c9b585c70c6e026c00d8097018a114404380e1000a06940e8852c81c3006c01681f105b503262de80d48183140c2ea8b7e81730014169832305ad02ae1f68b0a813f0a0c627405b96962dfc02d8b64812b012c52040938c6e499a047c001174a06cc5ee403b8076002a03ad48313de275c0f38a1480e706545458af103be2dda032c3dd17c5018e7f98e8a80b70b94281404f83fe002a026c04d0d421c5c026c0011a4d012e0d98a80809316fc11782c70565011602280230ca60ce417a4045804618dc022853905b6071404f801301864ea41939304808b0b6c8568e7d01a207141bb91a905b642b48b994048087000401fc1fb0c56523201ec02b006209fa01dc5650361004e1e891a9079e47aa005c03d0026424c064908f007610840c88095212a013c7b680430026424c04a80c9211e00ec2108191007a013c7b6800b202e11e41a1804b076a0f3c1789090807b40fc064908f0016405c01d8901007a3db402d8fdb1366002c80b80ff0026424c210804b076a0f3c0399090807b445c36180b90192423c02592d68077002c80b9095007e00ec7b6803d04961af48e7808e8077004c849803b083e42441e780438016405c0ab8085018100fe01f90948077425401d803f87923db40248074807700fc84c8093211a063c84a90970026424c04a800b202e010c01d8f6d007a03ac031828f008a076a01dc03f2132024c84690970016405c02180ab00ca0134147803b03b502ae07780e2809b425c01f9099087a024c846818f0026424c04a800b202e010c28691e700b63f6c04b804d02ee02ac82682490342038414d908906760ad2071c5f12111018e03180e2807f00fc03a40e3a31a092a01fc03f2996423a01fc03f00cb019481f403f8026424c04a9095012642340c78293009e3db40059017007e0304024c3b5136500fe0099093012a4254049908d031e0a4c0278f6d0016405c23c8363212e038c07380ef1fb64224026826f007e1d548d781eb21220f3c262841520e615642488806807f004c84983430016405c23c8049048a0dbc2a683f9007e41ca071c013212602540c78293009e3db41a1800b202e11e402492150eb2038c1b7404f80c60f14075918d009d024e84a90970026424c00590170086068c2178323210e0324847804908f20d0c07a8f6d00c60f14075804f0d7e490434a836f07f63f6c04b8301213203a404940f58016405c84b80f5213221bc06040f58016032484b81a3008610bc19180f505e6026404b883681eb421c1468013212616bc2e9800b202e42548478479078603d484883cf08de124465f40f583d6158c96d40c98016405ca6580c080eb016c7ed407391e21b943b388928027002c80b801300b63f6c1ea840b00ea425c6188f6d01d6)))) (q (q (ReplayFast.packedGroup 6 0x21c0158539281e148c33680bc80570b6c0ec919b0056000407b402b802a4c048cd802f00564a749ed8784805f07bc00280152602173c015802f05ee084406b867501960c9416b844905d500be043802b0ca6001400a85cf0c6e1e141689171234e413c16b806902121124570803c8057021c0154015800a0052015c00101dd00562e7862501c251842ab86272602021c00a8099005600bc04e80cf01a60b34291800d1b160e4c099919b008a004c0aa8306802b173c312855703b20384a308509010e466c07a82ff06720034195835d05d2476c3f092270dce029408582d705560ae402d83150bd607e400a405ba3b6142428f843d002b001c0fd80ad002a427402d823f013d03d608c85cf0c4a0384a3085570c424c0408f82cd01ea0564097812105de068c8d3809a824309a40a9411f821a055a08cd19b0227021c044410f943628145209379152d042e15d94cb04f103260758d650192340a07fcc710b7a3282077d0ad05fe03bc00540fd9a2e16f46be40f783f622644a5894510d603dc45f409ba2e2026a07bc64301fd03be077809481e729842de8a9281df07ec07e81ff03662e92033d235224610a418f82c10dfa1bdc35c833d252e44bc077819100cd038e8cd800118fd03462e38557010e131417040c58c72072c9c3913d0919019e0338f048187019c3f940bd88d2024a058c2c11cb902be000919b1aad0296327916880730d645024033932e274c0a6895b01c60c74161883f12be0c1c05280e3137200cc0958039010e273c2dd89ca814b016401940978cca0e1a046cb4b014a2a9a045c1b301f5019e0008066810718bc129406780ce1a8438b8067917a019c0d9892480cf021c498894311a61ec437d806680df068c3b94067912e433c4344059810e112c02ac00d05fe016401680552616019c0068005027602f2033c02d00b211840378067000235742c781fa80cf019c218405580b201540168f4101120494983806f0002357493e936d22c20da47f5817920b901be000805680cf0d3c9844059801a0bfc709802d08c2015402c8067005a384ca33886522c220da033c0dd00bf127c0f4849a80b321946f6911f005a4ed202bc18318c5015614894cb1c25010e1a48b1e806f4aa413e402d800a00b405e8043000200dc0194043806e003432586cc806f226c00284610aea00dc20b8e13260e1a249648043065a015c130839700aa1f8c0da40578d1200141d58113060a01563f1827c809f20ec027887a8087010c1d680371c26045c20b867f260e3d0444d800d079e1c5c15c800105fe085401181fb0336493c1f1805f0c560cc402d83e905c5010e2308575113603cc01b84170d12003400280670cfe3c6424f849d0c96022c1a38042806f02c444d932d00b2015c01b838308c215d4016800d000a18e402a81d30b9608ca02ac0010c96193c02a405986ea0e0c002805902c6048202cc05708c215d444d80050d1208cc34493f7048e032c10d4057805a0e0c23085750c721fa4327864b113602c4996800d006e0e0c000805583f618ac17f90b1037216441394037801a0cc2016c00d113619b433c8417265a04ea006c4610ca60164006802d006e015430e874902c10156016863900b2003401b805500ae194c23082b680af105c7098679223a067419b4055801a0154041806e80ab118402c863900aa38e4016800d00ae14140e1800d005a00dc3a48e1280af015431c8653005a11840e5800d25d207da02ad49f0cf211841d783b10912008c9ec866d00aa413c230861d006e0164329816d02c10156230802d0cf24ba401b80d11bd900de016800d00b21184a4f9499087200dc02a83af00ae19b433c82e727b2413c24491b90826110202bd49f075e194c230863903963b54783837304c10156a4c949f087218e408e83b30cf2457201bd499293e10e4016800d00b2194c230863911363c641d580570c3a0b9c9ec808d02c100b600680590ca60014230863900aa025c05780371e32030c2ba802d071a172c11980c503a502be04b805500b2194c00284610c72384c24481270d1219e40b58233021e074c1ef4037812e0154a4f800d0fba519c0a2834f07be093c01b409788c2226c2e88c2f102a0e2c085402d805a025c14080f70c51015602a80c308c202bc244949501a1031632980050cee19b414a8233265a08f492c80a0815f0154061889b0ca6001423086390d1219e405740c39136003402c8653000a118431c890f0186384c21f86890cf20e140ba816b025a031202ac0551bda020c04440558b96001408c801f00aa4fda08cc00d00b2194c23086390232447408f813522b2150c28a849c826b016408c911d01060c1c491411f80b204643298639021d046608584610cf21222085c00502d6003402c865308c212746f2834f08724f341ca810b0cda0b9c9ec8275053e413c0d183348217118431c801d032d03a602e80d0815f02bc14a400d80b203a488e811500b203a488e853d08c2020c3298e150706388c006811926ea033c1c6810a8233385408c805901d2447429e85cf010600140b5838d060d046602c80e908c2024c329863903b903a633c861d040a19b402c8461087e122499680a1293a3794173808d852246e2041c0590ca6118431c808d0106143c09a82fb05ea19d48ac8118810702344878461292a020c068c01d0251) (q (ReplayFast.packedGroup 6 0x862085c00104a1028e00080a2820f00040a440bb800202ea082c0010279040e0008170820300049dd40ff80024d8a07ec001266d03e6000931881ef000497c40f5800221aa079c001124d03c6000890281df000460040ed80022ef2073c00115a903860008b4a81bb000468940db80022cc206cc001163d035e0008b0a819300045ac40c780023282061c0011a7102f60008d64817300045e440b780022a5a05ac00115bd02be0008ae8815b000455d40a980022bda053c00115f50296000884a813f000468b409b800235a204bc00117dd02460008d3c810b0004627407b8002307203cc001172101de0008c2880eb00045bf4073800228ba038c00114c101be0008aa680db00044f5406b800235f2034c0011409019e0008a4080c7000450d405d800229aa02dc0011525015e18c8026809b038c0d9804c80a732646ae805300b635d2029cd5d00ae00240298d7480af35d402b8d5c80a712f40298c4480b72a249278aef01b2025c2258d0a80af2a245ba8c4510624f2457785cb06060112029c00919320c740b280591a5e2dd4028c123108d013e00f80a90799000e00183d88097000c1a9404580060a22020c003047500fe00186a6807b000c314403787b64d6c03a40198006188c185401786fa0e3c19540118cca18cc00840098012021c00080172336352a00bc001002e2d944fd84c70b222d8200bc001002e466c53b40178002005c0f28019001202bc22586651aa609ac10385351a3a024413240178c5e00dc00c80170012509c26380af0cca16445e7803f08960ea201bc0012336322200cc001233600646a585bb1aa5005e000801700121a8c01940178356005c00c8c850b3628da00bc009002e04fc0734019810e002200bc1ab1911004601e803e8013466c0048001191100260d980011a89000e00886110c16126c00480410d061a1c001863703e601446a881c7016a054400b803701e23b54134860b0c260c0417c80568007000402080170c6e1a1c31a86830006011476c8e8b0096089c1a682750032016c52040459fe60112001c003079e0022025cead0c1e182c31a8f170b0e013a022c639008a04ac34180170d0e014c13e80010c6e18d40254053808a15b40044045800600040208009002e18dc30586350c2205447008e0d044e2a242a694d71c2d000e00480170d0e1a0c022818500050116a698008800700244d98009008201140a8800100a6000c03180010c6e18d41a64003802e380470682550005014e01580090c6e182c31a86390c222bbc56f835706d6385c02987ab0939011600080410012005c31b86870c6a18e43418241010a09f409e80450095016e00b8efd06763b6202bc63500e10116004863902a204aa020c04105be0022020c02b00823b9c1de8eea808300ac0208ee507863baa020c0090c6e18e4a604011802e19f434185f6801352d400b800900ba10e402286850c16184c33e86350c721a0c2fb845108a601ac6e18d991b6a01a46d282f900ae0b7409c400980ba10e402283b5002e1a1433e868308a611441e585f700b601ac0048ef51da638ec076822b029602dc03d4009802e1a0c33e85f700ce002411482231cea537474b4009808a0f2c02d801700ce38c40a5868500ba10e422984510d0619f42fb806b1d9e01041da80790d7a473c8df80691d2e3054008800880cf0104342805d087201142298451002e1a0c33e85f700d60ed4076822b00ce01da035c2a700dd019e362806700d3005c341867d020e17da033d1e70c26182c17c875b0c6a0bfc770405b802e1a0c33e85f7008a114c02e8f0b1db23534011822b0d8a0c04034404580ce00ac1e4802b008a016c6dc404580ce18dc30586390c223fcc24e80451b2d019e6e180170c6e18e4035806d1db23c2c1c88823069e0fe46fa81bd25a6390c70f822b00ce3a2a036c3c7005501ae78b83c1005501a6a348efc80cf09540a1405d8c16184424d405b87860f1c6e14057802e088c1108dac809f15a40fd4017809e005c156863505fe18dc0f98e79023601d47138073063e3b82027c613009e0a6414b8784809f005c684404b869a3802022c05d0f55009618e850b0ce6009422e81370df617f405c830e807f198433987eb00cd00f631786730dee19843f5872f0c8614cc06392351e3a382c1f981030bba176c0a080c28057466c0008b3f18c600ac56480a703be33ac157823f181d00ae0158105167e339c08085bb001a330460782c300da1fe2015c08700ad004e043804a800f004c003800a8027002c043802b252a0034009402b810e002c0069295007a2152009c087005203cc07f802b007e004c87481d90366032201fcc4f0b7a3072009c1fb0c860c7400982ab13a23cf43a682510e465082009c0052602173c04d80052602021c2e7803f0196246416b801300d500fe123821105ae03e41f0403da6c6021c01485cf005648b40b8802f863a00140a3402b98a2314c07e835f1a79002e98085cf00560cc417f8213001600040fd804f000a18ac01f803d0aca42d49bf843b062a09d485481d90442043a015c0150c6e14e498290e90c9e503c198949b273e008c11a83ea802b4c042e78637002a00ac06780db01ba068c290922b0142466c01780010c560bfc107800b007a14e40708192807b0c4c0fd8565216900be31b82710f0a14e4108402b802a) (ReplayFast.packedGroup 6 0xa404380ff002e01442df801b815202ba00bc6330006198c88983db0db6181c0ec805d05b21202009c029026a03fc05183da80030024014800302560414081803903be0abc00686650002014c0f985910b86096409b8061004602f411681d7044a0eb41b1807e800300240018087000206cc081400d816a0242004c05901b5000e006919b0006014c00b80bd01fe0024038808500b500268cd80170012000c0288053017a018c006806d08c2476498f811706c602c4034400da336000c0298017017a015422580948007000c7098003121e19fc00b91d31bda466c04482cf0aa603440aa4003a336044c00f801b082e0df409280172336002417f800301a6037c06683eb21920af420d92e30025000e004919b05fe021c00f801b082e0df40dd801708c2017c006802107be032c8bb81c9038a00d400e8003026e17ac01d40218836056a00fc017059d007600484610862022c098401b802e045424386890aa9005e8cd800908c2226c016801b06f60e0c70a942f010250b40ae81170a62076409b80fd01fe019c00b401b88c23c648cd81370012226c01680bb00a604d4014801b016e1994030841d006d006e029859100d1005e02880d700de01d406c80c10091003604c809d001900268cd8008801b033c01f4009804e002400f801b00420e3c37582610111002600480270ca600342308033021a007400b85391b1a0fc200bc033002e00c2019c129002f00240928032801300240138115001a384c21f801702663b72019c4610012009ca4f9499087206ec019867900860b9c026848901420a148b8841a8067009c07f81170012045401481bb001a194c230803d057e0b24023803306cd011e0048027022a1184329803d057e03fc08b8029037600340198159039a076407e83db027d00ce106911301e90026013846106f638541978679001200cca4c949f024a10e41d5804f019e06a2019c461004e0dec03e8e15006204a2013c0270cfe1c5c013800d0cf2194c23080c5004e00cc26994988067009c282800d006643e40598e128067003409a80270a0a003405d8053001219a4272803300de0f6c20e80608067493c019866900f601cc1c380ee806702ec0b28fc301aa0232013c90f004e105c15180e8804f00a4029890f001a118407f80790066105ca4c949f024e0d8c284834f008e039402b934f0f7e02940134047921e00340f98151026a0e64011804a8067243c0748f41006603fc014800d00a6118409787bf008d015e07f924f01ea01d402b808280f303fc0298417034e04dc2998363001a226c05d802900f1020e061806f0ed217f4041805080ef048c03b40b78b2202da063c6231bc901fe03f83d280cf18cc0338a74817f00a491640b5824601d2026c4350099017606480b503be0172045d26b0275020e02985350b76493c1328e8502810186317814e80b701c4036864900d1004e8cd801280b3009402c80e1011601bc014808700ea014c33280830dea0bb403440598896022a015c4a30055013e25e8522809b12f4928400989fa0022022c4690011010e3368008808307bc02740198c3e0062005d19b001500fe75e8522804b036402185cb00a2030409b8029004a00240228025001219b405f924f00ea199406191652462197c36886610fd6014c29a80db063a172c07d800508d2010402685fd0c8a4e8c06b822d007e018426a404d81b601d418e80c30cca02fc92786610fd619743bc805322861c4c16380d7001a0324293870b018e00aa020c0db00ea0c7400280430b9602fc02980c30bf6181c8a18311274614240af822d0b5e39cc7df80e1023e01348ef82a4804b030c03a8665017e493c06d831d008203ec1fb80248083001402185d3017e493c02980590192116c02d8041039e038202dc61500561674034404381b602fc927807500b6036418e8665018600a48b281b70086221202dc05101b602fc927805300ea199406180d9063a00a4330916502fe06dc3f5923107aa1a7c2fe850900b60c42063c3ad293a125c06b85090c8a1b82061c0510b76014c05fc087027d012e025811c800f001c08d409b810e04f2014c09b005205a427680088137026c0148145017e078406184f70169030e083810f00521744022c005008902fe05f84f700ee0404064817b0e7d02fe27b8090813713dc02e4029817e03e407b802900a2118c4728117013619c42b78119042e04dc1ea85370f5a44d43ec8120817f014c07b8029025a226c05ec59d0055026e279809a815306cc056408586d200aa03cc13504c9019e16182c100f1004e009806680d703840f380e680b7057c7cc404d80a604f405f804c80a3016c02880590179016e063805b0896051a02dc0c7015203740a384f9018e03fc043805301061bd4176805a80a3031c0a380850a0601ac063831d02860024061857b00a102f605e81b3018d051e0d980bc828b021c0294143810a030c03580c7063a0594028850280030004a6240538002014a0a0c0010331004e0008012827f000494a408d80020232055c001015500e600080388067000401940958002025209ec00124f9010e000804280cb000403240c18002030209cc001263504de00081fa826b00041a641338002082a097c001035904b6000835a82570004186412180024bea08fc00129b5046e00083e28233000442c410f8002))) (q (ReplayFast.packedGroup 3 0x46000800b010e4c04084800500820814009801101d606cc077401381e20244080832b0032024c09b810b1ccd004600080c3010e00540059301000a010409180110056379407980188023030c1618001002a002c084867104863c04022836311f24c1457040098ace01dc16a40018026112c009808700a600040048029000602ec00b8011015602e404b806506da19940b3860504c9004601482c1003e00440538091001a007200fc029015a040c071801d83ce059a00bc0ed013e01ac0cf40138002023c00480030582004c0958103001a0c7c41f80388027002409c801b005219949ad85bf00a1000600480010026) (q (ReplayFast.packedGroup 2 0x3fc014800500ee03ac32e8087226a014c16a81e500e5001600380090b8a001405d8087003500260028007013602ea003c007000b001402985bb00a1001600080050776002c00a80c6800b00049808109000a030c02085b90016005400887eb0e4600240ec816b21d20444a48800f065648343e182d10f09) (ReplayFast.packedGroup 1 0x119b0006000406d800501de040c05f4001800206cc07f91db004a172c0148005000e02fc017800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37766 : (runProg 6 (evenMask 217) (s37766,get4 s37766 0) p37766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h52 h64 h75 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R (R Z7049 u75 75) u108 108),(R u1 Z3 1)⟩,⟨Z938,(R (R Z5083 u84 84) u90 90),Z938,Z938⟩,⟨(R Z1945 u40 40),(R (R Z5519 u93 93) u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2944 57),Z6114,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z185,(R (R Z4371 u93 93) u96 96),(R Z7548 u108 108),Z185⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R (R Z5616 u96 96) u127 127),Z2161,Z2161⟩,⟨(R u126 Z3203 126),Z6372,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5315 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2386 126),(R Z5734 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6592,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4818 u93 93),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,(R (R Z5418 u93 93) u96 96),Z1750,Z1750⟩,⟨(R Z2660 u116 116),(R Z5886 u75 75),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3725,Z6830,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4152 u84 84),(R Z7118 u28 28),(R u65 Z23 65)⟩,⟨(R u52 Z977 52),(R (R Z5103 u84 84) u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1992 7),(R Z5543 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6156 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z259,(R Z4424 u96 96),Z7622,Z259⟩,⟨(R u71 Z1171 71),(R Z5200 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5648 u96 96) u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6418,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4660 u117 117),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1563,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1563,Z1563⟩,⟨(R u107 Z2440 107),Z5768,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,(R Z6660 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),Z4844,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z5438 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u52 Z2689 52) u56 56),Z5974,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,⟨Z3782,(R Z6884 u75 75),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),(R (R Z7248 u28 28) u75 75),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5125 u84 84) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5572 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6212 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4466 u96 96) u127 127),(R (R Z7763 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5251,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z5670,Z2304,Z2304⟩,⟨Z3353,Z6468,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z547 16),(R Z4708 u127 127),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1663 1),(R (R Z5362 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z5818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z6740,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z828 1),(R Z4882 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1828 52),Z5466,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2789 62),Z6008,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3833,(R (R Z6913 u75 75) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R Z4290 u90 90),(R (R Z7358 u28 28) u108 108),Z88⟩,⟨Z1105,(R Z5146 u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5594 u96 96) u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6272,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4524,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1360,Z5286,Z1360,Z1360⟩,⟨Z2346,(R Z5698 u117 117),Z2346,Z2346⟩,⟨Z3427,(R Z6534 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4785 u90 90) u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1706,(R Z5392 u90 90),Z1706,Z1706⟩,⟨(R u52 Z2617 52),Z5845,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3645,Z6794,Z3645,Z3645⟩⟩,⟨⟨Z877,(R Z5065 u84 84),Z877,Z877⟩,⟨Z1888,(R Z5495 u117 117),Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6052,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3877,(R Z6978 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4042,Z7059,(R u1 Z7 1)⟩,⟨Z943,(R (R Z5088 u84 84) u93 93),Z943,Z943⟩,⟨(R u104 Z1951 104),(R Z5524 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2948 57),Z6122,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4384 u93 93),(R Z7578 u28 28),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5181 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u108 108),(R Z5630 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3207 126),Z6380,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4624,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1459,(R (R Z5323 u90 90) u117 117),Z1459,Z1459⟩,⟨Z2401,(R Z5739 u117 117),Z2401,Z2401⟩,⟨Z3506,Z6608,Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4826 u96 96),Z705,Z705⟩,⟨Z1755,(R Z5424 u93 93),Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z5910,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,(R (R Z6844 u28 28) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4167 u84 84),(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨(R u52 Z986 52),(R (R Z5109 u84 84) u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1997 7),(R Z5549 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6178 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R Z4431 u96 96),(R Z7688 u28 28),Z292⟩,⟨Z1177,(R (R Z5207 u90 90) u127 127),Z1177,Z1177⟩,⟨Z2256,Z5655,Z2256,Z2256⟩,⟨Z3319,Z6426,Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4672 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1577,(R (R Z5344 u90 90) u96 96),Z1577,Z1577⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5773 u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3569,(R Z6698 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4849,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R Z1791 u43 43),Z5443,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2729,Z5982,Z2729,Z2729⟩,⟨Z3801,Z6889,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),Z7313,(R u1 Z44 1)⟩,⟨Z1076,(R Z5130 u84 84),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5577 u93 93) u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z3046 121),(R Z6232 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4484,Z7797,(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,Z5682,Z2316,Z2316⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z553 16),(R Z4730 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1675 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2572 52),Z5823,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3613,Z6745,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z4888 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1838 52),Z5471,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6026,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3858,(R Z6922 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u90 90),Z7377,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R Z5153 u84 84) u117 117),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5600 u96 96),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6284,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4540 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u62 Z2354 62),(R (R Z5704 u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,(R Z6544 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4792 u90 90),Z625,Z625⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨(R u52 Z2623 52),(R Z5852 u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3663,Z6806,Z3663,Z3663⟩⟩,⟨⟨Z885,(R (R Z5069 u84 84) u117 117),Z885,Z885⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨(R u120 Z2858 120),Z6068,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,(R Z6992 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4126 u84 84) u90 90),Z7067,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1962 104),(R (R Z5531 u93 93) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2952 121),(R Z6131 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4404 u93 93),(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u108 108),(R Z5636 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3228,Z6400,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z430 65),Z4632,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5328 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),Z5745,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3522,Z6626,Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4832 u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1759,(R Z5429 u93 93),Z1759,Z1759⟩,⟨(R u52 Z2670 52),Z5950,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3754,Z6855,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R Z7148 u108 108),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6190 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4448 u96 96),(R Z7735 u28 28),(R Z297 u78 78)⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨Z2260,(R Z5659 u117 117),Z2260,Z2260⟩,⟨Z3323,Z6440,Z3323,Z3323⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4687,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5350 u90 90) u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2507,(R Z5778 u127 127),Z2507,Z2507⟩,⟨Z3575,(R Z6714 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4861,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u107 Z1808 107),Z5449,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2738,(R Z5990 u28 28),Z2738,Z2738⟩,⟨Z3809,Z6893,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4264 u90 90) u96 96),(R Z7328 u108 108),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5134 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z3059 121),Z6248,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4494,(R Z7812 u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5263,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2321,Z5688,Z2321,Z2321⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩,⟨⟨Z586,(R Z4757 u84 84),Z586,Z586⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5831 u127 127),Z2585,Z2585⟩,⟨Z3619,(R Z6756 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4900 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),(R Z5484 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2818 126),Z6031,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,(R Z6928 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),(R Z7394 u108 108),Z141⟩,⟨Z1119,(R Z5166 u84 84),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z5606 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z6354,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,(R Z5302 u127 127),Z1389,Z1389⟩,⟨(R u62 Z2362 62),(R Z5713 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3452,(R Z6560 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4797 u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1735,(R (R Z5402 u90 90) u127 127),Z1735,Z1735⟩,⟨Z2633,(R Z5858 u117 117),Z2633,Z2633⟩,⟨Z3675,Z6811,Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5509 u93 93) u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6076,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3886,Z7009,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4140 u84 84) u96 96),(R Z7103 u108 108),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5098 u84 84) u117 117),Z971,Z971⟩,⟨Z1968,(R Z5537 u93 93),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6144,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u93 93),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5193 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z5641 u96 96),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R Z3232 u64 64),Z6408,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4648 u127 127),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1553,(R (R Z5334 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2429,Z5761,Z2429,Z2429⟩,⟨Z3545,Z6644,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4837 u96 96) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5433 u96 96),Z1763,Z1763⟩,⟨(R u52 Z2680 52),(R Z5962 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3763,Z6868,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R Z4182 u84 84),(R Z7179 u75 75),Z35⟩,⟨Z1047,(R (R Z5120 u84 84) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R Z5567 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6200 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4456 u96 96) u117 117),(R (R Z7744 u28 28) u108 108),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),(R Z5241 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2265 u43 43),Z5665,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3339,(R Z6454 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z517 u43 43),Z4702,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5357 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z5784 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z6727 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z811,Z4866,Z811,Z811⟩,⟨(R u52 Z1821 52),Z5457,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2772,Z5998,Z2772,Z2772⟩,⟨Z3823,Z6898,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u90 90),(R Z7349 u108 108),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5141 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,(R Z5590 u96 96),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z6260,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4506,(R Z7829 u108 108),(R u71 Z329 71)⟩,⟨Z1352,Z5270,Z1352,Z1352⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨Z3390,(R Z6518 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4764 u84 84) u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z5838,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3635,Z6765,Z3635,Z3635⟩⟩,⟨⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1874,Z5489,Z1874,Z1874⟩,⟨Z2839,Z6040,Z2839,Z2839⟩,⟨Z3873,(R Z6955 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z165,Z4362,(R Z7512 u28 28),Z165⟩,⟨Z1126,(R (R Z5171 u84 84) u127 127),Z1126,Z1126⟩,⟨Z2151,(R Z5611 u96 96),Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6362 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4571,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1393 u75 75),(R (R Z5309 u117 117) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5727,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3471,Z6576,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4812 u127 127),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1743,(R Z5410 u90 90),Z1743,Z1743⟩,⟨Z2656,(R (R Z5865 u117 117) u127 127),Z2656,Z2656⟩,⟨Z3710,Z6820,Z3710,Z3710⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5078 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R Z5514 u93 93) u96 96),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6098,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3996 u93 93),(R Z7023 u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4026,Z7055,(R u1 Z4 1)⟩,⟨Z940,(R (R (R Z5084 u84 84) u90 90) u117 117),Z940,Z940⟩,⟨(R Z1948 u40 40),(R (R (R Z5520 u93 93) u96 96) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2945 57),Z6116,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4372 u93 93) u96 96),(R Z7561 u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,(R Z5625 u96 96),Z2162,Z2162⟩,⟨(R u126 Z3204 126),Z6374,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4584,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6600,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4822 u93 93) u117 117),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1752,(R Z5419 u93 93),Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z5898,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3726,Z6832,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4160 u84 84),(R Z7124 u108 108),(R u65 Z24 65)⟩,⟨(R u52 Z980 52),(R (R Z5105 u84 84) u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1993 7),(R Z5544 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6160,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4428 u96 96),(R Z7643 u28 28),(R u14 Z265 14)⟩,⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6420,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z459 14),Z4666,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1564,(R (R Z5340 u90 90) u96 96),Z1564,Z1564⟩,⟨(R Z2451 u127 127),Z5769,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,Z6664,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4845 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5439 u96 96) u117 117),Z1788,Z1788⟩,⟨Z2722,Z5976,Z2722,Z2722⟩,⟨Z3783,Z6885,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4212,(R (R Z7251 u28 28) u75 75),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5573 u93 93) u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3029 57),(R (R Z6218 u75 75) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4467 u96 96) u127 127),(R (R Z7765 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5252,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,(R Z5671 u127 127),Z2308,Z2308⟩,⟨Z3355,Z6472,Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z4715 u117 117),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z5365 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R Z5819 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,Z6741,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z830 1),Z4884,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u52 Z1832 52),Z5467,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2790 62),(R Z6014 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,Z6918,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4292 u90 90),Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R Z5150 u84 84),Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R Z5596 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3124,(R Z6277 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z334,Z4532,Z334,Z334⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,Z5700,Z2347,Z2347⟩,⟨Z3428,(R Z6536 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4786 u90 90) u96 96),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1712,(R (R Z5393 u90 90) u117 117),Z1712,Z1712⟩,⟨(R u52 Z2619 52),(R Z5846 u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3647,(R Z6796 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z878,(R Z5066 u84 84),Z878,Z878⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6056,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3878,Z6979,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4121 u84 84),Z7061,(R u1 Z12 1)⟩,⟨Z958,(R (R Z5089 u84 84) u96 96),Z958,Z958⟩,⟨(R u104 Z1954 104),(R Z5525 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),Z6124,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4392 u93 93),Z7579,(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u108 108),(R (R Z5631 u96 96) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3208 126),(R Z6386 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5325 u90 90),Z1461,Z1461⟩,⟨Z2404,Z5741,Z2404,Z2404⟩,⟨Z3517,(R Z6614 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4828 u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1756,(R Z5425 u93 93),Z1756,Z1756⟩,⟨Z2665,Z5918,Z2665,Z2665⟩,⟨Z3737,Z6849,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨(R u52 Z989 52),(R (R Z5110 u84 84) u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5550 u93 93) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2965,(R Z6180 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u78 78),(R Z4432 u96 96),(R (R Z7693 u28 28) u108 108),(R Z294 u78 78)⟩,⟨Z1182,(R Z5208 u93 93),Z1182,Z1182⟩,⟨Z2257,Z5656,Z2257,Z2257⟩,⟨Z3320,Z6428,Z3320,Z3320⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4674,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1578,(R (R Z5345 u90 90) u96 96),Z1578,Z1578⟩,⟨(R u104 Z2482 104),Z5774,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3570,(R Z6700 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4853,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1793 107),Z5444,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2731,Z5984,Z2731,Z2731⟩,⟨Z3803,Z6890,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R Z7316 u108 108),(R u1 Z45 1)⟩,⟨Z1077,(R Z5131 u84 84),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5579 u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6238,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R Z7799 u108 108),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5258,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z5685,Z2318,Z2318⟩,⟨Z3373,Z6492,Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z4732 u127 127),Z555,Z555⟩,⟨(R u1 Z1677 1),(R Z5371 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2573 52),Z5826,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3614,(R Z6748 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1845 104),(R Z5472 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6028,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3859,Z6923,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u90 90),(R Z7379 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5155 u84 84),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5601 u96 96),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6292,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4548,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨(R u62 Z2356 62),(R Z5707 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R (R Z6554 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z638,(R Z4793 u90 90),Z638,Z638⟩,⟨Z1726,(R Z5398 u90 90),Z1726,Z1726⟩,⟨Z2626,(R Z5853 u117 117),Z2626,Z2626⟩,⟨Z3668,Z6807,Z3668,Z3668⟩⟩,⟨⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨Z1899,(R Z5502 u127 127),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),Z6070,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3882,(R Z6993 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4128 u84 84) u90 90),(R Z7085 u28 28),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5095 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5532 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2953 121),(R Z6132 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4405 u93 93) u117 117),(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),(R (R Z5637 u96 96) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3229,Z6402,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R Z5330 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2425,(R Z5748 u117 117),Z2425,Z2425⟩,⟨Z3524,Z6628,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4833 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R (R Z5430 u93 93) u127 127),Z1760,Z1760⟩,⟨(R u52 Z2674 52),Z5954,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3756,(R Z6859 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4173 u84 84) u117 117),(R Z7154 u108 108),(R u65 Z32 65)⟩,⟨Z1041,(R (R Z5115 u84 84) u96 96),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R Z5564 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6192 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4450 u96 96),(R (R Z7737 u28 28) u108 108),(R Z298 u78 78)⟩,⟨(R Z1205 u56 56),(R (R Z5222 u93 93) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2261,Z5661,Z2261,Z2261⟩,⟨Z3324,Z6446,Z3324,Z3324⟩⟩,⟨⟨Z514,Z4688,Z514,Z514⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z5351 u90 90) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5779 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6715,Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4862,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1814,(R Z5450 u117 117),Z1814,Z1814⟩,⟨Z2740,(R Z5992 u28 28),Z2740,Z2740⟩,⟨Z3818,Z6894,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4268 u90 90),Z7336,(R u65 Z65 65)⟩,⟨Z1083,(R Z5136 u84 84),Z1083,Z1083⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5586 u93 93) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6252,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4495,(R Z7814 u108 108),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5264 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,(R Z5689 u117 117),Z2325,Z2325⟩,⟨Z3385,Z6502,Z3385,Z3385⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4758 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z5833 u117 117),Z2596,Z2596⟩,⟨Z3620,(R Z6757 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z4903 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5486,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2825,Z6032,Z2825,Z2825⟩,⟨Z3864,(R Z6949 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z162,(R Z4319 u96 96),(R Z7491 u28 28),Z162⟩,⟨Z1123,(R Z5167 u84 84),Z1123,Z1123⟩,⟨Z2136,(R (R Z5607 u96 96) u127 127),Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6356,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4564,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u75 75),(R Z5303 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5715,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R Z6568 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4798 u90 90) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1736,(R Z5403 u90 90),Z1736,Z1736⟩,⟨Z2651,(R (R Z5859 u117 117) u127 127),Z2651,Z2651⟩,⟨Z3677,Z6812,Z3677,Z3677⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R Z5510 u93 93) u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6080,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3895,Z7016,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u84 84),(R Z7108 u28 28),(R u65 Z20 65)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨Z1975,(R (R Z5538 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z6146,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4418 u93 93) u127 127),Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z5642 u96 96) u127 127),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R Z3233 u64 64),(R Z6410 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),Z4650,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1554,(R (R Z5335 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u107 Z2432 107),Z5762,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3546,Z6650,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),Z4839,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5435 u96 96),Z1764,Z1764⟩,⟨(R u52 Z2681 52),(R Z5964 u75 75),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3776,(R Z6870 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4184 u84 84),(R Z7181 u75 75),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5121 u84 84) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z6202 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R Z4462 u96 96),(R Z7747 u28 28),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R Z5245 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2267 u43 43),Z5666,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3341,(R Z6456 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u43 43),Z4703,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u16 Z1614 16),(R Z5358 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2541 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6732,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R Z4867 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z6000,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,Z6900,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4285 u90 90),(R Z7353 u28 28),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5142 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5591 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6262,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4508,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2342,(R Z5694 u117 117),Z2342,Z2342⟩,⟨Z3422,(R Z6520 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4766 u84 84),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z5839 u117 117),Z2611,Z2611⟩,⟨Z3641,Z6770,Z3641,Z3641⟩⟩,⟨⟨Z866,(R (R Z5060 u84 84) u96 96),Z866,Z866⟩,⟨Z1876,(R Z5490 u117 117),Z1876,Z1876⟩,⟨Z2842,Z6046,Z2842,Z2842⟩,⟨Z3874,(R Z6961 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z166,Z4364,Z7516,Z166⟩,⟨Z1127,(R Z5172 u84 84),Z1127,Z1127⟩,⟨Z2154,(R Z5612 u96 96),Z2154,Z2154⟩,⟨(R u126 Z3199 126),(R Z6363 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4572,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1430,(R Z5312 u127 127),Z1430,Z1430⟩,⟨(R u126 Z2377 126),Z5730,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z6580,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z4813 u93 93) u96 96),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1744,(R (R Z5413 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2657,(R Z5868 u127 127),Z2657,Z2657⟩,⟨Z3712,Z6822,Z3712,Z3712⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5515 u93 93) u96 96),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6100,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4002,(R Z7033 u108 108),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,Z7056,(R u1 Z5 1)⟩,⟨Z941,(R (R Z5086 u84 84) u90 90),Z941,Z941⟩,⟨Z1949,(R Z5521 u93 93),Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z6118,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z189,(R Z4376 u93 93),(R Z7563 u108 108),Z189⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z5626 u96 96),Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6376,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4588 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5320 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2391 126),(R Z5737 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6602,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4824 u93 93),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1753,(R Z5421 u93 93),Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z5902,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3729,(R Z6835 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R Z7128 u28 28),(R u65 Z25 65)⟩,⟨Z982,(R (R Z5107 u84 84) u93 93),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5545 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6168,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4429 u96 96),(R Z7644 u28 28),(R u14 Z267 14)⟩,⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R (R Z5652 u96 96) u127 127),Z2254,Z2254⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6422,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z470,Z4667,Z470,Z470⟩,⟨Z1566,(R (R Z5341 u90 90) u96 96),Z1566,Z1566⟩,⟨Z2454,(R Z5770 u117 117),Z2454,Z2454⟩,⟨Z3566,Z6670,Z3566,Z3566⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4847,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1789 u43 43),(R Z5441 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2723,Z5978,Z2723,Z2723⟩,⟨Z3799,Z6887,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5127 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5575 u93 93),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3031 57),(R (R Z6220 u75 75) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4469,(R Z7772 u108 108),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),Z5253,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z5680,Z2310,Z2310⟩,⟨Z3357,(R Z6478 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z550,(R Z4716 u117 117),Z550,Z550⟩,⟨(R u1 Z1672 1),(R Z5366 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3610,Z6742,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z4885 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u62 Z2792 62),(R Z6016 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3837,Z6919,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4295 u90 90),(R Z7366 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5151 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R (R Z5597 u96 96) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6278 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4535,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,(R Z5701 u127 127),Z2348,Z2348⟩,⟨Z3430,(R Z6538 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z609 14),(R Z4787 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1717,(R Z5395 u90 90),Z1717,Z1717⟩,⟨(R u52 Z2620 52),(R Z5848 u117 117),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3649,Z6797,Z3649,Z3649⟩⟩,⟨⟨Z879,(R Z5067 u84 84),Z879,Z879⟩,⟨Z1894,(R Z5498 u127 127),Z1894,Z1894⟩,⟨Z2851,Z6060,Z2851,Z2851⟩,⟨Z3879,Z6985,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),Z7062,(R u1 Z13 1)⟩,⟨Z961,(R Z5090 u84 84),Z961,Z961⟩,⟨Z1957,(R Z5526 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6126,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z194,(R Z4400 u93 93),(R Z7588 u28 28),Z194⟩,⟨(R u7 Z1145 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u108 108),(R Z5632 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),Z6392,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5326 u90 90) u127 127),Z1464,Z1464⟩,⟨Z2415,(R Z5742 u127 127),Z2415,Z2415⟩,⟨Z3519,Z6618,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4830 u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1757,(R Z5426 u93 93),Z1757,Z1757⟩,⟨(R u52 Z2668 52),Z5930,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3739,Z6850,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R (R Z7133 u28 28) u108 108),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5559 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6184 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4441 u96 96),(R Z7714 u108 108),(R Z295 u78 78)⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨Z2258,Z5657,Z2258,Z2258⟩,⟨Z3321,(R Z6434 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z490 u90 90),Z4675,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1579,(R (R Z5346 u90 90) u96 96),Z1579,Z1579⟩,⟨(R u104 Z2488 104),(R Z5775 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3572,Z6708,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4857,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1799 107),Z5447,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2732,Z5986,Z2732,Z2732⟩,⟨Z3805,(R Z6891 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u90 90) u93 93),(R Z7322 u28 28),(R u65 Z62 65)⟩,⟨Z1079,(R Z5132 u84 84),Z1079,Z1079⟩,⟨(R u104 Z2071 104),(R (R Z5580 u93 93) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3048 121),Z6240,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4491,Z7800,(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5261,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2319,(R Z5686 u127 127),Z2319,Z2319⟩,⟨Z3375,(R Z6496 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4755 u84 84) u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1678 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2576 52),(R Z5828 u117 117),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3615,(R (R Z6754 u28 28) u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z4893 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z5481,Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z6029,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,Z6925,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4312 u90 90) u127 127),(R Z7384 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R (R Z5156 u84 84) u127 127),Z1116,Z1116⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5602 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6350,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4552 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R Z5299 u117 117),Z1376,Z1376⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5710,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3447,(R (R Z6555 u28 28) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4794 u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1729,(R (R Z5399 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2631,Z5855,Z2631,Z2631⟩,⟨Z3670,(R Z6808 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z897,(R (R Z5072 u84 84) u127 127),Z897,Z897⟩,⟨Z1902,(R (R Z5505 u117 117) u127 127),Z1902,Z1902⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6072,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3883,(R (R Z6997 u28 28) u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4134 u84 84) u93 93),(R Z7091 u108 108),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5096 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1965 104),(R Z5534 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2954 121),Z6136,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4408 u93 93) u117 117),(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2232 107),(R Z5638 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3230,Z6404,Z3230,Z3230⟩⟩,⟨⟨(R Z436 u75 75),Z4644,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1472 u30 30),(R (R Z5332 u90 90) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2427 u43 43),(R (R Z5749 u117 117) u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3531,Z6632,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4834 u96 96) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z5431 u96 96),Z1761,Z1761⟩,⟨(R u52 Z2675 52),Z5956,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3759,Z6863,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4175 u84 84) u117 117),(R Z7159 u108 108),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5117 u84 84) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6194 u28 28) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4452 u96 96),(R Z7740 u28 28),(R u7 Z303 7)⟩,⟨(R Z1206 u56 56),(R Z5227 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,(R Z5662 u127 127),Z2262,Z2262⟩,⟨Z3326,Z6448,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),(R Z4692 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5353 u90 90),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z5781,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6722,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z775 16),Z4863,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨Z2741,Z5994,Z2741,Z2741⟩,⟨Z3820,Z6895,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4272 u90 90),(R Z7339 u108 108),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5137 u84 84) u127 127),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5587 u96 96),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3071,(R Z6254 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4496,Z7822,(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5266,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨Z3386,Z6508,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z4761 u84 84),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),(R (R Z5834 u117 117) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3632,(R Z6758 u75 75),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5487 u127 127),Z1871,Z1871⟩,⟨Z2836,(R Z6036 u75 75),Z2836,Z2836⟩,⟨Z3866,Z6950,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z163,Z4352,Z7501,Z163⟩,⟨Z1124,(R (R Z5168 u84 84) u117 117),Z1124,Z1124⟩,⟨Z2147,(R Z5609 u96 96),Z2147,Z2147⟩,⟨(R u126 Z3195 126),Z6358,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4568,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1391 u75 75),Z5305,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 Z2365 62),(R Z5716 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,Z6570,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u93 93),(R Z4799 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,(R Z5406 u90 90),Z1740,Z1740⟩,⟨Z2652,(R Z5862 u127 127),Z2652,Z2652⟩,⟨Z3707,(R Z6814 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5076 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R (R Z5511 u93 93) u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6086 u108 108),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3966,(R Z7018 u108 108),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R Z7114 u108 108),(R u65 Z21 65)⟩,⟨(R u52 Z974 52),(R (R Z5101 u84 84) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1977,(R Z5540 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6148,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4420 u93 93) u127 127),Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5195 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z5645 u96 96),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6412 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4654,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1557,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1557,Z1557⟩,⟨(R u107 Z2434 107),Z5766,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3547,Z6652,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),Z4842,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5436 u96 96),Z1765,Z1765⟩,⟨(R u52 Z2682 52),Z5966,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3778,(R Z6878 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4187 u84 84) u127 127),(R (R Z7184 u75 75) u108 108),(R u1 Z37 1)⟩,⟨Z1050,(R (R Z5122 u84 84) u96 96),Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z6204 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4463 u96 96),(R Z7753 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5247,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2295,Z5667,Z2295,Z2295⟩,⟨Z3351,Z6460,Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),Z4704,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5359 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5788 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z6735,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R Z4879 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1826 52),Z5462,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2780 62),Z6004,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3825,(R Z6901 u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4287 u90 90),(R Z7354 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R Z5143 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z5592 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u108 108),Z6264,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4512 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5273 u117 117),Z1358,Z1358⟩,⟨Z2344,Z5696,Z2344,Z2344⟩,⟨Z3424,Z6524,Z3424,Z3424⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4778,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R Z5390 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z5841,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3642,Z6772,Z3642,Z3642⟩⟩,⟨⟨Z868,(R Z5062 u84 84),Z868,Z868⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨Z2843,Z6048,Z2843,Z2843⟩,⟨Z3875,Z6964,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4369 u93 93) u96 96),(R Z7522 u28 28),Z178⟩,⟨Z1128,(R Z5173 u84 84),Z1128,Z1128⟩,⟨Z2157,(R (R Z5613 u96 96) u117 117),Z2157,Z2157⟩,⟨(R u126 Z3200 126),Z6368,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4574 u117 117),Z387,Z387⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5313 u90 90) u93 93),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2380 126),(R Z5731 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z6586 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z657 14),(R Z4814 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1746,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1746,Z1746⟩,⟨Z2658,(R (R Z5871 u117 117) u127 127),Z2658,Z2658⟩,⟨Z3713,(R Z6825 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z917,(R (R Z5081 u84 84) u90 90),Z917,Z917⟩,⟨Z1934,(R (R Z5516 u93 93) u96 96),Z1934,Z1934⟩,⟨(R u57 Z2941 57),(R Z6104 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4006,(R Z7037 u75 75),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R Z7058 u28 28),(R u1 Z6 1)⟩,⟨Z942,(R (R (R Z5087 u84 84) u90 90) u127 127),Z942,Z942⟩,⟨(R Z1950 u40 40),(R Z5522 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4380 u93 93),(R Z7568 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z5628 u96 96) u117 117),Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z6378,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4621,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5321 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2396 u78 78),Z5738,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3505,Z6604,Z3505,Z3505⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4825 u93 93) u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1754,(R Z5423 u93 93),Z1754,Z1754⟩,⟨(R Z2663 u116 116),Z5906,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,(R Z6839 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4166 u84 84),(R Z7129 u28 28),(R u65 Z26 65)⟩,⟨(R u52 Z983 52),(R (R Z5108 u84 84) u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1996 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6172 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4430 u96 96),(R Z7645 u28 28),Z270⟩,⟨(R u71 Z1175 71),(R Z5206 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z5653,Z2255,Z2255⟩,⟨Z3318,Z6424,Z3318,Z3318⟩⟩,⟨⟨Z481,Z4668,Z481,Z481⟩,⟨Z1574,(R (R Z5342 u90 90) u96 96),Z1574,Z1574⟩,⟨(R u16 Z2461 16),Z5772,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3568,Z6672,Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4848 u127 127),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1790 u43 43),(R (R Z5442 u96 96) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2726,Z5980,Z2726,Z2726⟩,⟨Z3800,Z6888,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R (R Z7274 u75 75) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5128 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2067 104),(R (R Z5576 u93 93) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3033 57),(R Z6224 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4471,(R Z7778 u108 108),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5254 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z5681,Z2313,Z2313⟩,⟨Z3359,(R Z6480 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4720 u117 117) u127 127),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1674 1),(R Z5367 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u52 Z2561 52),(R Z5822 u127 127),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3611,(R Z6744 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1834 52),(R Z5469 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6020,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3854,Z6920,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u90 90) u117 117),Z7370,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z5152 u84 84),Z1110,Z1110⟩,⟨(R u121 Z2119 121),(R Z5598 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6280 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4536,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1365 u28 28),(R Z5294 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5703 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z6542 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z615,(R Z4791 u90 90),Z615,Z615⟩,⟨Z1723,(R (R Z5396 u90 90) u127 127),Z1723,Z1723⟩,⟨(R u52 Z2622 52),(R (R Z5849 u117 117) u127 127),(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3651,(R Z6802 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨Z1895,(R Z5499 u117 117),Z1895,Z1895⟩,⟨(R u120 Z2857 120),(R Z6062 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3880,(R Z6988 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4124 u84 84),(R Z7064 u108 108),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5091 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1961 104),(R Z5530 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4403 u93 93),(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5185 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5633 u96 96),Z2187,Z2187⟩,⟨(R u126 Z3210 126),Z6398,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4631,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5327 u90 90) u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,(R Z5743 u117 117),Z2417,Z2417⟩,⟨Z3521,Z6620,Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4831 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1758,(R (R Z5427 u93 93) u117 117),Z1758,Z1758⟩,⟨(R u52 Z2669 52),Z5942,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3741,(R Z6852 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),(R Z7141 u108 108),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5113 u84 84) u93 93),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5561 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6188 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z296,(R Z4444 u96 96),(R Z7734 u28 28),Z296⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨Z2259,Z5658,Z2259,Z2259⟩,⟨Z3322,(R Z6436 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4680 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R (R Z5348 u90 90) u96 96) u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5777,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3574,Z6713,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4860,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u107 Z1805 107),Z5448,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,Z5988,Z2735,Z2735⟩,⟨Z3806,Z6892,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4262 u90 90) u96 96),Z7325,(R u65 Z63 65)⟩,⟨Z1080,(R Z5133 u84 84),Z1080,Z1080⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5582 u93 93) u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6244,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4492,Z7802,(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5262,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,Z5687,Z2320,Z2320⟩,⟨Z3382,Z6498,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z564 16),(R Z4756 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z5830,Z2579,Z2579⟩,⟨Z3616,(R Z6755 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R Z4899 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1851 104),Z5483,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2816 126),Z6030,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z6926,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4313 u93 93),Z7385,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5165 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R (R Z5604 u96 96) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z6352,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4560,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1388 u75 75),Z5301,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u62 Z2360 62),Z5711,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,(R (R Z6556 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4795 u90 90) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1734,(R Z5401 u90 90),Z1734,Z1734⟩,⟨Z2632,(R Z5856 u127 127),Z2632,Z2632⟩,⟨Z3674,Z6809,Z3674,Z3674⟩⟩,⟨⟨Z909,(R (R Z5073 u84 84) u90 90),Z909,Z909⟩,⟨Z1919,(R Z5508 u127 127),Z1919,Z1919⟩,⟨(R u120 Z2913 120),Z6074,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3885,(R Z7005 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4136 u84 84) u93 93),(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨Z969,(R Z5097 u84 84),Z969,Z969⟩,⟨(R u104 Z1966 104),(R Z5535 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2955 121),Z6138,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4415 u93 93),(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5639 u96 96) u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3231,Z6406,Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4646 u127 127),Z440,Z440⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R Z5333 u90 90) u93 93),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u107 Z2428 107),(R Z5752 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z6638 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z4836 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5432 u96 96),Z1762,Z1762⟩,⟨(R u52 Z2676 52),Z5958,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3762,(R Z6865 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4176 u84 84) u117 117),(R Z7169 u108 108),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5119 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z5566 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6196 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4454 u96 96) u117 117),(R Z7742 u28 28),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),(R Z5235 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2264 u43 43),Z5664,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,Z6452,Z3328,Z3328⟩⟩,⟨⟨(R Z516 u43 43),(R Z4696 u117 117),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5356 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5782 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6724,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z783 16),(R Z4864 u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1820,(R Z5453 u127 127),Z1820,Z1820⟩,⟨Z2744,Z5996,Z2744,Z2744⟩,⟨Z3821,(R Z6897 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u90 90),Z7340,(R u65 Z67 65)⟩,⟨Z1089,(R Z5138 u84 84),Z1089,Z1089⟩,⟨(R u104 Z2078 104),(R Z5588 u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u52 Z3079 52),(R Z6256 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4500 u117 117),(R Z7827 u108 108),(R u71 Z328 71)⟩,⟨Z1341,(R Z5267 u127 127),Z1341,Z1341⟩,⟨Z2334,(R Z5692 u127 127),Z2334,Z2334⟩,⟨Z3388,Z6512,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4763 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1698 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),(R Z5837 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3633,(R (R Z6760 u75 75) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨Z1873,Z5488,Z1873,Z1873⟩,⟨Z2837,Z6038,Z2837,Z2837⟩,⟨Z3868,Z6953,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R Z4356 u117 117),Z7506,Z164⟩,⟨Z1125,(R Z5170 u84 84),Z1125,Z1125⟩,⟨Z2149,(R Z5610 u96 96),Z2149,Z2149⟩,⟨(R u126 Z3197 126),Z6360,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u75 75),(R Z5308 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5726,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3469,Z6572,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4800 u96 96),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1741,(R (R Z5407 u90 90) u127 127),Z1741,Z1741⟩,⟨Z2655,(R Z5864 u117 117),Z2655,Z2655⟩,⟨Z3708,Z6817,Z3708,Z3708⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z5513 u93 93) u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6092,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨(R Z3986 u90 90),Z7021,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4148 u84 84),Z7115,(R u65 Z22 65)⟩,⟨Z976,(R (R (R Z5102 u84 84) u93 93) u96 96),Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5541 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6154 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R Z4422 u96 96),(R Z7614 u108 108),Z247⟩,⟨(R u71 Z1169 71),(R Z5196 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z5646 u96 96) u127 127),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R Z3235 u64 64),Z6416,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z456,Z4655,Z456,Z456⟩,⟨Z1560,(R (R Z5338 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u107 Z2438 107),(R Z5767 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,(R Z6658 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),Z4843,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5437 u96 96),Z1771,Z1771⟩,⟨(R u52 Z2686 52),Z5968,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3780,(R Z6880 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4188 u84 84) u127 127),(R (R Z7217 u28 28) u75 75),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5123 u84 84) u96 96) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2058 104),(R (R Z5571 u93 93) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3020 57),(R Z6208 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4464 u96 96),(R (R Z7755 u28 28) u108 108),(R u7 Z315 7)⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨Z2299,(R Z5668 u117 117),Z2299,Z2299⟩,⟨Z3352,Z6464,Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z4707 u127 127),Z546,Z546⟩,⟨Z1659,(R Z5361 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z5817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z6738 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z4881,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5463 u127 127),Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6006,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z6910 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4288 u90 90),(R Z7355 u28 28),(R u65 Z71 65)⟩,⟨Z1104,(R (R Z5144 u84 84) u117 117),Z1104,Z1104⟩,⟨(R u57 Z2102 57),(R Z5593 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6268,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4516,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨Z2345,(R Z5697 u127 127),Z2345,Z2345⟩,⟨Z3425,Z6532,Z3425,Z3425⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5391 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z5842 u127 127),Z2613,Z2613⟩,⟨Z3644,(R Z6775 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z875,(R Z5063 u84 84),Z875,Z875⟩,⟨Z1885,(R Z5493 u127 127),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6050,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,(R Z6967 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4370 u93 93) u96 96),(R Z7535 u108 108),Z182⟩,⟨Z1129,(R (R Z5174 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2159,(R Z5615 u96 96),Z2159,Z2159⟩,⟨(R u126 Z3202 126),Z6370,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5314 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),Z5732,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z6588 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z661 14),(R Z4816 u93 93),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1749,(R (R Z5417 u90 90) u127 127),Z1749,Z1749⟩,⟨Z2659,Z5878,Z2659,Z2659⟩,⟨Z3715,(R Z6829 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z926,(R (R Z5082 u84 84) u90 90),Z926,Z926⟩,⟨Z1943,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1943,Z1943⟩,⟨(R u57 Z2943 57),Z6108,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4010,(R (R Z7043 u28 28) u75 75),Z4010,Z4010⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37766 ok37766)
