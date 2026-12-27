import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 828747003226963980) (lf 155653)) (node (lf 106113677893777) (lf 10469457948) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545760) (lf 954875276826345530) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797121271134814221) (lf 3187075) (lf 999881586957139990) (lf 9887797121271134814221)) (node (lf 15637815463) (lf 100067101294636) (lf 15637815463) (lf 15637815463)) (node (lf 7047028745) (lf 954868681233039424) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 1130525562998865952) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 1035927979182309430) (lf 909828290939273254) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 12080070708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9150611993433217990732) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 134706147819630) (lf 16712016057) (lf 16712016057))) (node (node (lf 1270064576834273307) (lf 14630838362) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1026943867457142880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 8559982879317617229832) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3473749) (lf 999900281742016524) (lf 1335435)) (node (lf 11476983971) (lf 900805695837372444) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 116556688949306) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1130507970007253012) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302667) (lf 918820094950866972) (lf 8191210137324945391642) (lf 1302667)) (node (lf 1044931881714614408) (lf 8265060173910305767468) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113813212455107) (lf 9150593972437638709312) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 1103509463061299236) (lf 811059) (lf 811059))) (node (node (lf 12147925125) (lf 136348770959418) (lf 7231979454286396899370) (lf 12147925125)) (node (lf 3959857203) (lf 8265042163909842763828) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 138004682096710) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1279039888305635340) (lf 1117019160754192486) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 2039993) (lf 918834386655871030) (lf 2039993) (lf 2039993)) (node (lf 14832853197) (lf 15435907174) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 6494001586253917896712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 747678906701889556) (lf 4630814725)) (node (lf 125906229436579) (lf 8265123215508996046876) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 1117015860944044090) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996326) (lf 1130511268676403222) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288473609) (lf 918828891312324652) (lf 792721500045443104) (lf 3288473609)) (node (lf 26941055131685) (lf 981879285223211052) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 116561655005256) (lf 5167947789) (lf 5167947789)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 918844284206678088) (lf 1071964475802632260) (lf 12282224791)) (node (lf 169328347856916) (lf 119858847760436) (lf 169328347856916) (lf 169328347856916)) (node (lf 9003002017000365523092) (lf 9150566962934502342742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 7231754255613330292744) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615939724) (lf 94568469331996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956091) (lf 8412724203990356328502) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756520526) (lf 1130491476527284232) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3391797) (lf 1044936277747367944) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188989885118226436) (lf 3244399) (lf 6493974572352735019030) (lf 1188989885118226436)) (node (lf 1324114369164140578) (lf 126454307012636) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 56630687883331) (lf 7527172407557188288576) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016073) (lf 1103503964831989786) (lf 16712016073) (lf 16712016073))) (node (node (lf 5570224147) (lf 1026919680415924276) (lf 855785095276511268) (lf 5570224147)) (node (lf 103915460010125) (lf 819754092120686644) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 13422805064) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 138000521019440) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 13691347020) (lf 1044942872669372484) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711868629) (lf 1117010363788755030) (lf 16711868629) (lf 16711868629)) (node (lf 3162383) (lf 5903633718300100444168) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777233) (lf 7084369465202851627036) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356162593) (lf 12214845494) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 1130514566271811592) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 8781650052977196253192) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 828750301761896460) (lf 548883)) (node (lf 8265006124671624773776) (lf 7527136358968959959068) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 1026932871938015290) (lf 1597507) (lf 1597507)) (node (lf 6778806309) (lf 1130525561656688652) (lf 6778806309) (lf 6778806309))) (node (node (lf 112711552835717) (lf 3383707) (lf 7010483408616565243930) (lf 112711552835717)) (node (lf 12416589989) (lf 981879282807029804) (lf 12416589989) (lf 12416589989)) (node (lf 15638012041) (lf 963875880487796800) (lf 15638012041) (lf 15638012041)) (node (lf 1648378493627318350) (lf 1130496975964553252) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 7231979452087373643814) (lf 10182981046450943836164)) (node (lf 167129056116752) (lf 7527136372163099492404) (lf 167129056116752) (lf 167129056116752)) (node (lf 5704933395) (lf 13691076684) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 120407194820755) (lf 119856096591962) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 8486367065097252634678) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 126458870415456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 828750301493461000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3408215) (lf 8781505939988143390732) (lf 1597603)) (node (lf 1351717) (lf 918820093004709916) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 14362001466) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130525562193559572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 981870490002604060) (lf 909811792090808346) (lf 1433735)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1026926276613275712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1130500274633703462) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 954868683179196480) (lf 101166881488944) (lf 117108525670533)) (node (lf 3691405347) (lf 918833287144243252) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647172) (lf 9150611997831264501844) (lf 186922681647172) (lf 186922681647172)) (node (lf 141303889002688) (lf 1130531063375659082) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 9329164394) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629402) (lf 116560447045686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 16643981418) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 747672309632122888) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 882806691967041556) (lf 10000375941)) (node (lf 12148056197) (lf 981870489130188828) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 15301640250) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1130531059885998102) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 401425) (lf 11543830572) (lf 101165807747104) (lf 401425)) (node (lf 3020251173) (lf 1008900882987483180) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 963880279876485192) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 1130511270018580522) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551422750854) (lf 981894678989979720) (lf 130854232637510) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 9150593965840568942644) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 123159664394326) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 5534689829625983565832) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 7084360458003596869660) (lf 10805829783) (lf 10805829783)) (node (lf 1432213955031851066) (lf 1026920777712959542) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 123710025195735) (lf 1130494775062216712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 8191210127429340741640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3359091) (lf 828752501456273430) (lf 1122437)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504451858498) (lf 900825487046672448) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7181459499) (lf 1130493677161185312) (lf 7181459499) (lf 7181459499))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 1071957877390688292) (lf 12013707411)) (node (lf 846771849111306380) (lf 8043600170231632674868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 8043744298613848326220) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 1130531061630828592) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458889) (lf 1035944471588290644) (lf 8781695121958818873412) (lf 12416458889)) (node (lf 135802505339063) (lf 963870381587251254) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761481) (lf 9150593986731289870426) (lf 1761481) (lf 1761481)) (node (lf 3293455) (lf 828744803935240200) (lf 3293455) (lf 3293455))) (node (node (lf 1297089471455658000) (lf 8412535038512355262492) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 175926222913568) (lf 963875879145439290) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1103512759717183496) (lf 15101321377) (lf 15101321377)) (node (lf 3506497) (lf 6051198665889813790732) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8560027917512914272268) (lf 1138821)) (node (lf 6644080675) (lf 8412580074508629049372) (lf 6644080675) (lf 6644080675)) (node (lf 5570617411) (lf 1117004865827602490) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1130491477332590612) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 828753601236353050) (lf 7527046280383705464964)) (node (lf 15637880997) (lf 7527136367765052981292) (lf 15637880997) (lf 15637880997)) (node (lf 58829979623499) (lf 8412697187890150195264) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 138001058660388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147925139) (lf 116557292929082) (lf 8191237165519779430438) (lf 12147925139)) (node (lf 12953460911) (lf 8265006135112823734324) (lf 12953460911) (lf 12953460911)) (node (lf 102157552558725185994768402) (lf 1117004866230616140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105533) (lf 138001863196740) (lf 2105533) (lf 2105533))) (node (node (lf 981870491076804746) (lf 123154363039840) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526453) (lf 864791192469504054) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 15033417824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 7453205256490795139080) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8781343814799604269076) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8043735265026314502172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 1026940568519524410) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 1130493676490096662) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 85771235967004) (lf 738678304516898848) (lf 1695919)) (node (lf 1342130966965354539) (lf 8043744281021662281772) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 12885770304) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 134701315047462) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1035933476472012864) (lf 999895880608301104) (lf 1237015)) (node (lf 12148170915) (lf 8043735278220454035508) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 1117009263874359380) (lf 186922681532436) (lf 186922681532436)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 1138814) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 1103458883646619656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8781397851398063046664) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 1071957876316946452) (lf 13221666949)) (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 15435874362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598311496) (lf 1130494776270176282) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10805715081) (lf 819754097556504628) (lf 882793492593016864) (lf 10805715081)) (node (lf 3020201997) (lf 1035922479409578028) (lf 3020201997) (lf 3020201997)) (node (lf 990904631520952460) (lf 123158724870216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523817079) (lf 1103509463463952426) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237141) (lf 1035937874518523976) (lf 1071984267011932264) (lf 1237141)) (node (lf 9002857884217955877012) (lf 9150611980239078457396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 1026938371241181270) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 6493920521460625080328) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 8043591149838238384156) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1035927976967716918) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 134702523547656) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 8191237149027105013768) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1269899) (lf 3252619) (lf 882806692101259286) (lf 1269899)) (node (lf 127005875364007) (lf 7822230229749414133804) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 8412634137495366893632) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164155175485482) (lf 1130500274231050272) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013756563) (lf 864791193073483830) (lf 1071946878650204196) (lf 12013756563)) (node (lf 12819243183) (lf 9150404814656219037748) (lf 12819243183) (lf 12819243183)) (node (lf 130856783569098) (lf 119860458373196) (lf 130856783569098) (lf 130856783569098)) (node (lf 1117028512710705334) (lf 134703329247300) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 828750302433935496) (lf 981902375571374166) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322663) (lf 1035927976698921014) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745097) (lf 1035947768177016922) (lf 1745097) (lf 1745097)) (node (lf 3227925) (lf 8559964864919107715080) (lf 3227925) (lf 3227925))) (node (node (lf 106113677910173) (lf 819740902544556060) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 1035933474257109050) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 828743704692031500) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 828759097855049740) (lf 1204359)) (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1026937269984591930) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1103478675661520916) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187975) (lf 819740903416971292) (lf 855785094605422618) (lf 1187975)) (node (lf 15637815433) (lf 864785693569187884) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500821782594) (lf 981890280339488832) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 974947) (lf 137999715713060) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 126453166161978) (lf 8560289140584953397286) (lf 117110136283283)) (node (lf 12953460881) (lf 105565196386356) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 119860995244116) (lf 14698602707) (lf 14698602707)) (node (lf 1153058959936684220) (lf 134705073340486) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 18143888236557) (lf 126453166194790) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 7896125297933001785398) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 1117018059967381604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 6125057697579801018376) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 8191075026037589147668) (lf 2483134469)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 1117012562409111610) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996386) (lf 1130500273559961622) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 2214731789) (lf 85770967695388) (lf 8781397864592202580000) (lf 2214731789)) (node (lf 95669055742090) (lf 963864886713696300) (lf 95669055742090) (lf 95669055742090)) (node (lf 5167996997) (lf 12885934144) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 1103509463195516966) (lf 2056419) (lf 2056419))) (node (node (lf 1252047979033059346) (lf 1116998269764829248) (lf 1044939579503476798) (lf 1252047979033059346)) (node (lf 819754100241744018) (lf 117659824472116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804037) (lf 1117009264277127252) (lf 14832804037) (lf 14832804037)) (node (lf 3293443) (lf 5682227753418909384712) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 8264916049926136627228) (lf 121506840682637) (lf 121506840682637)) (node (lf 12684992669) (lf 8265123229802647207990) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 1103464381204840456) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 882806691161735176) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3309929) (lf 999880487445512212) (lf 1237127)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 8456585274) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712016103) (lf 1130507970409906202) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 954862086377865268) (lf 828755800930730020) (lf 1204243)) (node (lf 95119232770189) (lf 94566456573996) (lf 95119232770189) (lf 95119232770189)) (node (lf 647239) (lf 9150611991234194735176) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 138001058758704) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376969) (lf 109960223506504) (lf 8781560010671462629438) (lf 12416376969)) (node (lf 30239992635415) (lf 98964503085108) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 1035945570495938646) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 666607516339306504) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 98966515908636) (lf 14966841503) (lf 14966841503)) (node (lf 105565935485086) (lf 12214681654) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 1103489669972656136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 1044909887320539144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 1071957876451164182) (lf 42334217805837)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 9150503900445091135552) (lf 57729259986953) (lf 57729259986953)) (node (lf 827469) (lf 1130511269347491872) (lf 827469) (lf 827469))) (node (node (lf 29139004465171) (lf 963870384875814966) (lf 828759099599880230) (lf 29139004465171)) (node (lf 16040452267) (lf 954862082686664756) (lf 16040452267) (lf 16040452267)) (node (lf 12396644405983100600336) (lf 123158993305676) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 25233924214) (lf 134705074077790) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 100064014319670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040009) (lf 119855224012890) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 828747002958528520) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454623) (lf 981870486714007580) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 105561572507706) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 1130496974353940492) (lf 7181459491) (lf 7181459491)) (node (lf 3211591) (lf 8191020978444014092300) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 7010456379322219577356) (lf 286725)) (node (lf 123708011454621) (lf 1116978477548388380) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 963882476215304250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 137998105100300) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3219847) (lf 1044917583901933590) (lf 112711552868493)) (node (lf 12416508041) (lf 864785690750566444) (lf 12416508041) (lf 12416508041)) (node (lf 12101532526851584983048) (lf 116561118134336) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826438324327) (lf 1130531060557086752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 100064887128118) (lf 999900283486847014) (lf 46732801187861)) (node (lf 1450033) (lf 1116991671687921716) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1026932873683042380) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 138004682702958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1270064576834265106) (lf 14630871130) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 125359358771296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 6051252706886319079432) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1044936278015803404) (lf 1597579)) (node (lf 12013887651) (lf 7896125283639350624284) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 981902372551442490) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099005867796758692) (lf 134700107087892) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1433739) (lf 954848891969896476) (lf 8781505947684724785178) (lf 1433739)) (node (lf 1044936279761125512) (lf 112161729380396) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416455883) (lf 1026926275271098432) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 9060728890) (lf 8781505956480817807402) (lf 14295408773)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (node (lf 8043744303020015894674) (lf 1008922873220038740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018081) (lf 1103503968053215306) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 126452897923174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576115755) (lf 112162400469046) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853149) (lf 136354877866086) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 828753600028393480) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8191102047635353419796) (lf 9463472261)) (node (lf 12148121765) (lf 8412697168098940895260) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 123153758814266) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 137998776188950) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 139273) (lf 981879286095626284) (lf 8191147090228696973344) (lf 139273)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 630797) (lf 8043744296414825070664) (lf 630797) (lf 630797)) (node (lf 1728691) (lf 134702523826218) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 954873081225707592) (lf 111063023042630) (lf 14429905047)) (node (lf 1387137825643986964) (lf 981883683269722164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 981902374967394390) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 630578719320277000) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 774704906270769180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956087) (lf 8486511180285328752694) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932669026382) (lf 1103472077786349576) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3424565) (lf 1071957875511640072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188989885118226436) (lf 3285391) (lf 828750302432985110) (lf 1188989885118226436)) (node (lf 161635054829607) (lf 1035913684658733084) (lf 161635054829607) (lf 161635054829607)) (node (lf 56630687948871) (lf 8043681241621995257920) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129425608) (lf 1130525562596212762) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570256915) (lf 1035926879402246196) (lf 101166076182564) (lf 5570256915)) (node (lf 846773498580123812) (lf 7084369478396991160372) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 116561923440716) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 1130514568956166192) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319061) (lf 1117004866834595916) (lf 1071964470836248644) (lf 1319061)) (node (lf 11437512784544503578646) (lf 900819985864540214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761493) (lf 8412724223781565628506) (lf 1761493) (lf 1761493)) (node (lf 3211535) (lf 6051207670890045292552) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 7527091322972686172188) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 1116992771602710582) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818464) (lf 1103503963624030216) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 5534689831825006821388) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 7010483400919983849484) (lf 548899)) (node (lf 1335331) (lf 7822284264148849655836) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1035940071326974010) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1103509461450686476) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552966797) (lf 3408255) (lf 720660607472500762) (lf 112711552966797)) (node (lf 11879620745) (lf 94565114003500) (lf 11879620745) (lf 11879620745)) (node (lf 127556839309448) (lf 117660629778496) (lf 127556839309448) (lf 127556839309448)) (node (lf 1648386740300070990) (lf 1103478676735262756) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10182981059645553156114) (lf 100064618856502) (lf 8191210143922015158310) (lf 10182981059645553156114)) (node (lf 167130062790672) (lf 7822284277342989189172) (lf 167130062790672) (lf 167130062790672)) (node (lf 6107619411) (lf 1117004865827848268) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 1130525565012131902) (lf 2056381) (lf 2056381))) (node (node (lf 711654513434574986) (lf 15033491552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 1035951068054077536) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 7010483398720960593928) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 999876089399001100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 112160655638556) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1117010363385823290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1130534358286712852) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 999883785980395546) (lf 1695879)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 1035933474525855808) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 138001058676774) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 963875882433953856) (lf 999900284157935664) (lf 117110136348821)) (node (lf 3959840803) (lf 112162266251316) (lf 3959840803) (lf 3959840803)) (node (lf 186922681647124) (lf 1026937271729553492) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 16644104312) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814563866) (lf 9150539923744552026166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832803997) (lf 1032298) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 7453232278088559411208) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 101165002440724) (lf 11074117765)) (node (lf 15369412773) (lf 8412724189696705167388) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 1117018059967332410) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 1130534358420930582) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940489) (lf 11543863340) (lf 909828290536620064) (lf 9731940489)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8265123239698251857992) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 138000118366250) (lf 2007253) (lf 2007253))) (node (node (lf 10805764245) (lf 1008916276754251848) (lf 1071967774337515594) (lf 10805764245)) (node (lf 9002857885867424759972) (lf 1008905281033994292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 9150593984532266614870) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 5903624711100845686792) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 7379508363183486566428) (lf 12819112095) (lf 12819112095)) (node (lf 1432213955031851062) (lf 125356540198966) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 123710025195727) (lf 1130496974085505032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 8781505937789120135176) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187977) (lf 3391859) (lf 828753600967917590) (lf 1187977)) (node (lf 12282355879) (lf 10470015004) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504854519879) (lf 7822338327135587500096) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7181262891) (lf 1130494776672829472) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 98965107228724) (lf 7231979450987862016036) (lf 14161191059)) (node (lf 846773498580074636) (lf 8264961099116549947444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 8412679180088710447180) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 1130534360165761072) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319049) (lf 14228185172) (lf 1071967769371164742) (lf 1319049)) (node (lf 101717107859607) (lf 981884780365168694) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040023) (lf 1008926171754922074) (lf 2040023) (lf 2040023)) (node (lf 3326223) (lf 7231799291609604079624) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516209168) (lf 8486322014807327686684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691421881) (lf 981890277923356730) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564941984) (lf 1130534357481406472) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 6124985642184786214924) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 828753600296828940) (lf 1204357)) (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 112158642372666) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 1130493676355878932) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3539327) (lf 828755800259641370) (lf 7527046286980976582794)) (node (lf 15637717129) (lf 7822284272944942678060) (lf 15637717129) (lf 15637717129)) (node (lf 58829174300739) (lf 981890278997311552) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040706222) (lf 1130507971080994852) (lf 16040706222) (lf 16040706222))) (node (node (lf 14295408787) (lf 117656804573242) (lf 909818389160575014) (lf 14295408787)) (node (lf 12953460909) (lf 8412580087702768582708) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 117661971955796) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 1130525565414785092) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 15301927012) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526453) (lf 8265042165009354391606) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675210) (lf 1117015861346893920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 8191075019440519381000) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 828750302298767380) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8265096193911231774748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 1035947767908483130) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 1130494776001740822) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581133446) (lf 10470088732) (lf 828753601639006240) (lf 7600842271574581133446)) (node (lf 1342130966965346338) (lf 8265105209906579554348) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5167996997) (lf 1116998268758081600) (lf 5167996997) (lf 5167996997)) (node (lf 2023651) (lf 137999849930790) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 105562176831552) (lf 882809992917844030) (lf 47832446984211)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 116556689129556) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 1103512766159634536) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 136348502573176) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 117659958689846) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 1130480481410842632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 828759097586614280) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 8781505944386189901844) (lf 13221798021)) (node (lf 125905692565637) (lf 1008892086894460956) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 126452293746746) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 1130496975293464602) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 864790093830291508) (lf 999887084515278880) (lf 11879456905)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960037978252) (lf 1008916276150272072) (lf 120960037978252) (lf 120960037978252)) (node (lf 8121147495) (lf 1130531061228175402) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805764233) (lf 13422878792) (lf 882809985267433534) (lf 10805764233)) (node (lf 9002857885867424645268) (lf 1026919679543509044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038163) (lf 1035945569153761366) (lf 14967038163) (lf 14967038163)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 8264952078723155656732) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 138001058430984) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391803) (lf 8560172030501967134728) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1400971) (lf 3375481) (lf 101165136658454) (lf 1400971)) (node (lf 8486322024707295297670) (lf 8043591158634331406380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8486421113790339317824) (lf 40136939708425) (lf 40136939708425)) (node (lf 876645) (lf 134702523744288) (lf 876645) (lf 876645))) (node (node (lf 14161240211) (lf 864791193341919286) (lf 828755801064947750) (lf 14161240211)) (node (lf 16040468655) (lf 819754096684089396) (lf 16040468655) (lf 16040468655)) (node (lf 6510207049) (lf 981896877409255500) (lf 6510207049) (lf 6510207049)) (node (lf 2039929) (lf 16443179078) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1008923973335646294) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 100062672142390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 126458467762266) (lf 2040021) (lf 2040021)) (node (lf 3277077) (lf 5903651732698609958920) (lf 3277077) (lf 3277077))) (node (node (lf 123705863954589) (lf 864776894657544220) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 105560230330426) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7010429357724455305228) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 8560081960708442816524) (lf 1335431)) (node (lf 11476967587) (lf 864776898818342940) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 116555346772026) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004484) (lf 1130500273425743892) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1302673) (lf 864776899690758172) (lf 101165405093914) (lf 1302673)) (node (lf 15637880969) (lf 105564659515436) (lf 15637880969) (lf 15637880969)) (node (lf 12175328513094859710530) (lf 8412724209487914467392) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 974931) (lf 1130514568150859812) (lf 974931) (lf 974931))) (node (node (lf 10537312389) (lf 1105978) (lf 828759099868315690) (lf 10537312389)) (node (lf 864788446912544912) (lf 9150449850652492824628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 9150566961834990714964) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 138003608223814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 15436144742) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581241) (lf 8043699250522946633782) (lf 1581241) (lf 1581241)) (node (lf 9224371956382669815962) (lf 125352782151780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 828752500516749320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 828752501322055700) (lf 4630618117)) (node (lf 12148056227) (lf 954848891365916700) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 119855223881786) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 134702523662358) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 85771236130844) (lf 828755800662294560) (lf 3288473613)) (node (lf 94569476931722) (lf 981879283881033772) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 1116998269160849472) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403))) (node (node (lf 152837888065559) (lf 1116998270033264704) (lf 1071961177267748926) (lf 152837888065559)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 8412697199984778100822) (lf 14832803989) (lf 14832803989)) (node (lf 3318163) (lf 5903588682303826657288) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 8412490002516081475612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864795044384964764) (lf 8486484158687564480566) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825498701903) (lf 1130485978969063432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 101164197134344) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3342697) (lf 1044916484390305812) (lf 1368199)) (node (lf 56628540137507) (lf 9150611967044938924060) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 16643981370) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1130511268944838682) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 963869285364187188) (lf 8560054952304818077732) (lf 1543675923)) (node (lf 103915460059277) (lf 136350985551916) (lf 103915460059277) (lf 103915460059277)) (node (lf 778319) (lf 126457259802696) (lf 778319) (lf 778319)) (node (lf 8523800663) (lf 1103486374122078256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237129) (lf 1026932874287022156) (lf 8781650082664010203198) (lf 1237129)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 14362165334) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 8191020976244990836744) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104918) (lf 9150395794262824747036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144030826654) (lf 1116992771199942710) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 134699301781512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 1071931485487415304) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9887652997286160605188) (lf 3473785) (lf 855766397270605846) (lf 9887652997286160605188)) (node (lf 15637733541) (lf 810742499382820908) (lf 15637733541) (lf 15637733541)) (node (lf 7047028805) (lf 8043735284817523802176) (lf 7047028805) (lf 7047028805)) (node (lf 827437) (lf 137999447277600) (lf 827437) (lf 827437))) (node (node (lf 46731190509587) (lf 981884783653765174) (lf 855785095410728998) (lf 46731190509587)) (node (lf 12819226791) (lf 981883680853540916) (lf 12819226791) (lf 12819226791)) (node (lf 1513252360850833424) (lf 9150593979034708475980) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 25233924200) (lf 138003608961118) (lf 25233924200) (lf 25233924200))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 7379562420672666271798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867253227720) (lf 136354072559706) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3277079) (lf 7010456377123196321800) (lf 3277079) (lf 3277079))) (node (node (lf 10805813393) (lf 1008892084880883740) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 981894675969933370) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 1130500272888872972) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 8559955859918876213260) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 693631313126834188) (lf 548869)) (node (lf 15100813457) (lf 85770363158556) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933327044768) (lf 981896874993221690) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1035953273856082082) (lf 1130514566540247052) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293049477) (lf 3416479) (lf 8560289131788860375062) (lf 95118293049477)) (node (lf 15637880999) (lf 918828887084318764) (lf 15637880999) (lf 15637880999)) (node (lf 15638012101) (lf 9150539929242110165056) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324303) (lf 1130534359092019232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122309) (lf 12214919222) (lf 1044936279760633894) (lf 46732801122309)) (node (lf 35737416605713) (lf 98964502691892) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 126457528238156) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130511271360757822) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 1117012563415990362) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 8265006136212335362102) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 9150612004428334268512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 6125039683181291503624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1071957875780075532) (lf 1335443)) (node (lf 15235113123) (lf 8265060165114212745244) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1026938369496236090) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 137998641971220) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 954848892238331932) (lf 882790194058133530) (lf 1695883)) (node (lf 1044936280432230536) (lf 9150503889449974857772) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410282221763) (lf 125357211287616) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 1130496976098770982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295670933) (lf 9329164346) (lf 1071950177185087530) (lf 14295670933)) (node (lf 3557187603) (lf 7896125296833490157620) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1026937270387376212) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 1130525565817438282) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305586188) (lf 1138794) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 918834387998048310) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 15436071014) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 7010510420318724866056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 828759098391920660) (lf 11074084997)) (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1035953265466703930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130514567211335702) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 1026915282369413164) (lf 855785095008075808) (lf 3288604689)) (node (lf 3288703019) (lf 1008900881645305900) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 8265105225299742343240) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 138001058709546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 954873081494143048) (lf 122058139484230) (lf 118209782145171)) (node (lf 169328347742228) (lf 8412724202890844700724) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470487) (lf 8412724221582542372950) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 8190984947447971807240) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 6715425576528734748700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216705591) (lf 123157516910646) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993614) (lf 1130493675550572552) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3506485) (lf 7231979435594699227144) (lf 3506485) (lf 3506485)))) (node (node (node (lf 145140366778372) (lf 3309935) (lf 720658408449245206) (lf 145140366778372)) (node (lf 1324114369164140578) (lf 10469851164) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12027664488512367419458) (lf 8265042170506912530496) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7449960523) (lf 1130531060154433562) (lf 7449960523) (lf 7449960523))) (node (node (lf 10134659219) (lf 12080701492) (lf 999900283352629284) (lf 10134659219)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220745) (lf 112159246762060) (lf 8560199085085080240196) (lf 1220745)) (node (lf 105015777091751) (lf 918834384642457654) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843415) (lf 1008926170412744794) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 6124994647185017716744) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293649) (lf 7822239228152575868956) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 900825483422728250) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321437) (lf 1130525561388253192) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 5682263784414951669772) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1161964990027153412) (lf 3342667) (lf 720652910891106316) (lf 1161964990027153412)) (node (lf 2617548835) (lf 8043645193033766928412) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 112157300195386) (lf 5033730115) (lf 5033730115)) (node (lf 7047258181) (lf 1130534357749841932) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 8781370839695903424538) (lf 6346382602072256233604)) (node (lf 15637815461) (lf 11543199788) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 963875881829974080) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 1130500274499485732) (lf 16040902862) (lf 16040902862))) (node (node (lf 10182981059645083369476) (lf 105562444922938) (lf 8781505954281794551846) (lf 10182981059645083369476)) (node (lf 11879702701) (lf 7896071253637961613364) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 136353133035596) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 1130531062570352702) (lf 2105589) (lf 2105589))) (node (node (lf 8043492070650799079562) (lf 15033524320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515703) (lf 105565330604086) (lf 1515703) (lf 1515703)) (node (lf 122610245066907) (lf 15033253984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7231844327605877866504) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3490135) (lf 828747003763834900) (lf 1089541)) (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 117656200593466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1130488178931875862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 1026906486276390940) (lf 1044919782925189146) (lf 1433759)) (node (lf 1342104577746755618) (lf 116559775957036) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 981896882577490058) (lf 126456722931776) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 981890281211904064) (lf 1044936280431722544) (lf 117110136283269)) (node (lf 3959840787) (lf 9150503893848021368884) (lf 3959840787) (lf 3959840787)) (node (lf 1531270608053633044) (lf 126458065109076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 1103509466953613406) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 16644137080) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 954863185017077814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 136347898544234) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 999900282278887444) (lf 13221601413)) (node (lf 15369281669) (lf 8486511165991677591580) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 125352782102586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 1130491477735243802) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 999900283084193824) (lf 10805715085)) (node (lf 3288703013) (lf 9150611975841031946284) (lf 3288703013) (lf 3288703013)) (node (lf 120960038027460) (lf 119860189937736) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007221) (lf 1130514568553513002) (lf 2007221) (lf 2007221))) (node (node (lf 10134659209) (lf 1008916277022687304) (lf 1044957171689521246) (lf 10134659209)) (node (lf 9002857885867424759956) (lf 1026919678201331764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 8486529212276024311894) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 6051198663690790535176) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 7527082315773431414812) (lf 14966595743) (lf 14966595743)) (node (lf 1432213954964701238) (lf 9150611981338590085174) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123710025195679) (lf 1103478674856214536) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 882780298453483528) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646729) (lf 3424627) (lf 8191102048734865047574) (lf 1646729)) (node (lf 15503581351) (lf 1116978477951549468) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854511682) (lf 7896125303430559924288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076801067) (lf 1130496975696117792) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10403111059) (lf 100064618299446) (lf 8781505953182282924068) (lf 10403111059)) (node (lf 11879702699) (lf 819754095341912116) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 117661435084876) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 134702926594110) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515681) (lf 1117009264881107028) (lf 1044957166320730182) (lf 1515681)) (node (lf 105015642841239) (lf 1008906378532044854) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 125358956118106) (lf 1843413) (lf 1843413)) (node (lf 3178773) (lf 675614715594063880) (lf 3178773) (lf 3178773))) (node (node (lf 1297089473536073744) (lf 100066027552796) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 106115691421873) (lf 1008911876090232890) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 828755799320117260) (lf 1335429)) (node (lf 3422871587) (lf 864776897476165660) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 981901273039798330) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 1130494775867523092) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 18120032272) (lf 774704907143184412) (lf 7453250302382673575962) (lf 18120032272)) (node (lf 12416589961) (lf 8265006130714777223212) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1130511269615927332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516339626131) (lf 119856096297018) (lf 999890383050162214) (lf 99516339626131)) (node (lf 11879686289) (lf 8486367063997741006900) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 1130534361507938372) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 15301959780) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 109963377180726) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 126459138850916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 8560009900915381501960) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7010483405318030360596) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 8486457122796149047324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 119853881704506) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1130496975025029142) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 10470121500) (lf 747685503771656224) (lf 1187857)) (node (lf 783720904639398026) (lf 963864885371519020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 630859) (lf 105561572851776) (lf 630859) (lf 630859)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 152835740327954) (lf 12886007872) (lf 104465953243198) (lf 152835740327954)) (node (lf 12282388643) (lf 116560312827956) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 136353669906516) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 1130534363923857512) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 7084324429206577840156) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 9150548930943806783542) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 1103463281693196296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 7231916385199915925512) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 882786895523250196) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 868410) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 1130500273828397082) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879587985) (lf 900818890580885556) (lf 1044923081460072480) (lf 11879587985)) (node (lf 103915728511147) (lf 11543593004) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 8486529204579442917448) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458903) (lf 13422911560) (lf 8781532989073698357310) (lf 12416458903)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 126458199326806) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 7010429355525432049672) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 8412526031313100505116) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550638) (lf 9150620988537844842550) (lf 105565935550638) (lf 105565935550638)) (node (lf 8265145767599913156766) (lf 1103486371437723656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440955) (lf 909801896486158344) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1663115) (lf 3408249) (lf 999900282413105174) (lf 1663115)) (node (lf 11879637157) (lf 8412526040109193527340) (lf 11879637157) (lf 11879637157)) (node (lf 7047028807) (lf 918839884214009920) (lf 7047028807) (lf 7047028807)) (node (lf 876621) (lf 138001058627616) (lf 876621) (lf 876621))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 765703200816054310) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 864790088797077556) (lf 11745452199) (lf 11745452199)) (node (lf 6510190665) (lf 8412724216084984234060) (lf 6510190665) (lf 6510190665)) (node (lf 206716307161192) (lf 16845832262) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 32437539397651) (lf 1035945571099918422) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651925158) (lf 12214288438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843401) (lf 1035947769519194202) (lf 1843401) (lf 1843401)) (node (lf 3162391) (lf 6051225685288554807304) (lf 3162391) (lf 3162391))) (node (node (lf 12953329823) (lf 918820090991296540) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 12885426234) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024067) (lf 1130493675819008012) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 666609715362562060) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 855785093665898508) (lf 1597575)) (node (lf 12013838499) (lf 8265042150715703230492) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 14227767354) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004452) (lf 134702523645972) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1433745) (lf 900805696441352220) (lf 1044936278955327514) (lf 1433745)) (node (lf 828759099600830600) (lf 864785694911365164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328519692063703115) (lf 8486511185782886891584) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 974899) (lf 1103503965503078436) (lf 974899) (lf 974899))) (node (node (lf 12147990677) (lf 1138746) (lf 8560081977201117233194) (lf 12147990677)) (node (lf 1466419) (lf 864790092957876276) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 981901275455766612) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 134705744511046) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888187405) (lf 15436177510) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 8412634131997808754742) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 136354743648356) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 7010501413119470108680) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 738671707447132180) (lf 2483200005)) (node (lf 15369281699) (lf 8412679153700431380508) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 123152416636986) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999206) (lf 138001058545686) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 139277) (lf 819749699509993516) (lf 765699902281170976) (lf 139277)) (node (lf 95668988559498) (lf 119858310889516) (lf 95668988559498) (lf 95668988559498)) (node (lf 5167996941) (lf 112163608428616) (lf 5167996941) (lf 5167996941)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 1252047979033059346) (lf 105562176995392) (lf 107764488126532) (lf 1252047979033059346)) (node (lf 29140480991253) (lf 8412697181293080428596) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295802005) (lf 981902373625217110) (lf 14295802005) (lf 14295802005)) (node (lf 3326211) (lf 6493884492663606050824) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 8486276978811053899804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130488177992351752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 909828288926007304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3391851) (lf 828747003898052630) (lf 1122313)) (node (lf 161631833481250) (lf 1026906485403975708) (lf 161631833481250) (lf 161631833481250)) (node (lf 56630151028807) (lf 1032250) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 137999044624410) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 981883684142137396) (lf 828759099465662500) (lf 1812111379)) (node (lf 97318390243469) (lf 11543756844) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 13422641224) (lf 909391) (lf 909391)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 1515671) (lf 112159515033676) (lf 8781695118660283990078) (lf 1515671)) (node (lf 65425170161687) (lf 12080627764) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951382) (lf 136353804124246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 8559955857719852957704) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 810733703289798684) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 100064014712886) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 137997836664840) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277119) (lf 8560199052099731406856) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9887797112474236461060) (lf 3506553) (lf 8191210135125922136086) (lf 9887797112474236461060)) (node (lf 12416589991) (lf 8264961094718503436332) (lf 12416589991) (lf 12416589991)) (node (lf 4899512329) (lf 8265096213702441074752) (lf 4899512329) (lf 4899512329)) (node (lf 630829) (lf 1130514567882424352) (lf 630829) (lf 630829))) (node (node (lf 46732801122323) (lf 1008906381149601846) (lf 882806693175001126) (lf 46732801122323)) (node (lf 16040452263) (lf 1008905279020417076) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256589733904) (lf 1008918475173527628) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16712130793) (lf 134705745166440) (lf 16712130793) (lf 16712130793))) (node (node (lf 1270046982634954770) (lf 117656804900950) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 14630764634) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7231817306008113594376) (lf 3293463) (lf 3293463))) (node (node (lf 12953329821) (lf 1026906483658801180) (lf 12953329821) (lf 12953329821)) (node (lf 7121298999747529801888) (lf 13422362682) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789635) (lf 134702523580428) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 8781316788803793485836) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 8781343810401557757964) (lf 286739)) (node (lf 15101075617) (lf 7379562406379015110684) (lf 15101075617) (lf 15101075617)) (node (lf 9445602263833815416992) (lf 1008918473160097850) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 1103503963892465676) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3359103) (lf 828750302701420570) (lf 112710479093893)) (node (lf 15637733513) (lf 954857684640153644) (lf 15637733513) (lf 15637733513)) (node (lf 13490495625) (lf 954868682575216704) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 1130494776941264932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182836931262867980292) (lf 1116992772206690358) (lf 1071957877524906022) (lf 10182836931262867980292)) (node (lf 1369129474381414416) (lf 7379562419573154644020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933443) (lf 1035940072937799756) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 138001460543550) (lf 2105595) (lf 2105595))) (node (node (lf 120407060603027) (lf 119855828156506) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224209946) (lf 1026943868799320160) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 6493974564656153624584) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7231979437793722482700) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8486421093999130017820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 117654858416186) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273482311) (lf 1130514567077117972) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1302663) (lf 963856091224653852) (lf 8560172040397571784730) (lf 1302663)) (node (lf 1044936280432214152) (lf 918828890439909420) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8043708269824413548682) (lf 9150611986836148224064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 1103478676869480486) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 900825487650652224) (lf 882806693846089776) (lf 99516339626117)) (node (lf 3959873587) (lf 8265060178308352278580) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 125358553464916) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248821441) (lf 1103509465611436106) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 136348770959466) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629418) (lf 8265096208204882935862) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304989) (lf 1117019159881777254) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7231871349203642138632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 792714902975676436) (lf 13221568645)) (node (lf 15369347237) (lf 119857237147676) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 125351439925306) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 1130525562327777302) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 270353) (lf 94567328989228) (lf 882806692772347936) (lf 270353)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 1130507971483648042) (lf 2040053) (lf 2040053))) (node (node (lf 118209782210711) (lf 963880280480464968) (lf 127555697705030) (lf 118209782210711)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 1008923971389489238) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8559919828922833928200) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 810733698726395932) (lf 10805829787) (lf 10805829787)) (node (lf 1432179870104240182) (lf 9150593966940080570422) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 12913288357382577635406) (lf 1103473177297993736) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522869) (lf 855758700689211400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 145140366835721) (lf 3482023) (lf 8191075027137100775446) (lf 145140366835721)) (node (lf 12282290339) (lf 85770363551772) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106405347394) (lf 109964048269376) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7449960491) (lf 1130534358689366042) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 12080734260) (lf 1044936279626416164) (lf 10403094675)) (node (lf 846773498580123788) (lf 7896026217641687826484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 954875279644983372) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 1103509463866605616) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515669) (lf 963886877550231636) (lf 8560289157077627813956) (lf 1515669)) (node (lf 105015777091735) (lf 954863182198292534) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868617) (lf 123159932829786) (lf 16711868617) (lf 16711868617)) (node (lf 3260687) (lf 6493929528659879837704) (lf 3260687) (lf 3260687))) (node (node (lf 1297071879269613584) (lf 8264961085922410414108) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1441187619047604256) (lf 954868679756480570) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 1103509461182251016) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 5903624713299868942348) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 828752500785184780) (lf 1106053)) (node (lf 2885984291) (lf 8265006121918684200988) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 13690830906) (lf 5033746499) (lf 5033746499)) (node (lf 7047258149) (lf 1130485979774369812) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 828752501724708890) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 94566456180780) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 8265123235300205346880) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 134702523777060) (lf 16040902830) (lf 16040902830))) (node (node (lf 10537312403) (lf 109960223064122) (lf 882796791127900198) (lf 10537312403)) (node (lf 106114751783085) (lf 8043645206227906461748) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 13691240524) (lf 5839151123) (lf 5839151123)) (node (lf 2105565) (lf 1130534361105285182) (lf 2105565) (lf 2105565))) (node (node (lf 981871590655615114) (lf 1117015861950873696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 136354475212896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 720650711867850760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3359067) (lf 7010456383720266088468) (lf 872488965)) (node (lf 55528894275589) (lf 918820094346887196) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943860034904068) (lf 1008926169741606970) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 56631493189671) (lf 1130491477466808342) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695903) (lf 85770967531548) (lf 828752502127362080) (lf 1695903)) (node (lf 1342130966025822242) (lf 954857687458938924) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 981897982089117834) (lf 1035933475868033088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 1130511269750145062) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 1008911878707740736) (lf 8781505959779352690736) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 918833288486420532) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 14227947604) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1130531064717836382) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 1106046) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559221) (lf 8043744286519220420662) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 16644030584) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 8560036922513145774088) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 1044936278552674324) (lf 11074183301)) (node (lf 99517413499013) (lf 1008892085552283676) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 126450951569466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353597059760200) (lf 1130493676758532122) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879456909) (lf 819754097288069172) (lf 1044936279357980704) (lf 11879456909)) (node (lf 3288702989) (lf 1026915281496997932) (lf 3288702989) (lf 3288702989)) (node (lf 120960038027404) (lf 981894678385999944) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 12416376981) (lf 1026930675263766600) (lf 1071978769453793374) (lf 12416376981)) (node (lf 9002839869819446395028) (lf 125356405981236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 125358687682646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 6124985639985762959368) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 7822230220953321111580) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1026920779055136822) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099727) (lf 1130500272620437512) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522871) (lf 7453367386077380771848) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155211) (lf 3506547) (lf 855785094336987158) (lf 1155211)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1103478676466827296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 100064886734902) (lf 999889283538534436) (lf 12013723795)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8265123241897275113548) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 138001461477438) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515657) (lf 116557293273172) (lf 1515657) (lf 1515657)) (node (lf 105015642742935) (lf 1026920777309962294) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711852233) (lf 1026940570264436826) (lf 16711852233) (lf 16711852233)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157))) (node (node (lf 10805829789) (lf 9150404801462079504412) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 6493920523659648335884) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 8560054939110678544396) (lf 1597573)) (node (lf 6644097059) (lf 105563585773596) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1008922871206674490) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 1130496974890811412) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187979) (lf 810733704162213916) (lf 792718201510559770) (lf 1187979)) (node (lf 15637881009) (lf 8412580083304722071596) (lf 15637881009) (lf 15637881009)) (node (lf 58829979607107) (lf 9150566950839874437184) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 134701180829732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670547) (lf 123154362794042) (lf 8781559997477323096102) (lf 117108525670547)) (node (lf 106114751766673) (lf 864790091615698996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 138002265882694) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236565) (lf 125353386295396) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 900819989488533558) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 15301689444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 8781370829800298774536) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 720657308937617428) (lf 1409392645)) (node (lf 10773348927599370608644) (lf 116558702215196) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311491) (lf 14630469690) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 1103478675795738646) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 8191102054232423186464) (lf 1140957193)) (node (lf 783720904639398026) (lf 117659287601196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996941) (lf 136352327729216) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 152837887811602) (lf 12886040640) (lf 999903583229689918) (lf 152837887811602)) (node (lf 12282388627) (lf 954862085505450036) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 14228111444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 7527046286976412385308) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 963870384271835190) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001999) (lf 1130484879457419272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 855785093397463048) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3228009) (lf 8191237155624174780436) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1026906484061798428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 136347495776314) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638257893) (lf 138001058578458) (lf 15638257893) (lf 15638257893))) (node (node (lf 792721505079361672) (lf 954862086109429812) (lf 828753601907441700) (lf 792721505079361672)) (node (lf 97318390292621) (lf 1116987273641803820) (lf 97318390292621) (lf 97318390292621)) (node (lf 647243) (lf 125357748158536) (lf 647243) (lf 647243)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 1117002667811340360) (lf 999903577189695550) (lf 1319063)) (node (lf 34638307680279) (lf 12080463924) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716439) (lf 9150621006130030886998) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 7231790284410349322248) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 8486313007608072929308) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550622) (lf 1035927978309894198) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973726) (lf 1130507969201946632) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506491) (lf 999873890375745544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155085) (lf 3424633) (lf 1044936278686892054) (lf 1155085)) (node (lf 12416508069) (lf 810742498040643628) (lf 12416508069) (lf 12416508069)) (node (lf 4899528713) (lf 112163071557696) (lf 4899528713) (lf 4899528713)) (node (lf 876589) (lf 1130507970812559392) (lf 876589) (lf 876589))) (node (node (lf 1220629) (lf 954863185621057590) (lf 8781415882289246978086) (lf 1220629)) (node (lf 12819226795) (lf 918833285130829876) (lf 12819226795) (lf 12819226795)) (node (lf 6510157841) (lf 1008918473831350348) (lf 6510157841) (lf 6510157841)) (node (lf 206716307161192) (lf 138002266783818) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029725442067) (lf 117656804737110) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651925142) (lf 1116992771199549494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 14630600794) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 6125012661583527231496) (lf 3211543) (lf 3211543))) (node (node (lf 15100813471) (lf 954848888547131420) (lf 15100813471) (lf 15100813471)) (node (lf 106115557105825) (lf 1116998268757737530) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 7453151215494289850380) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 101164465569804) (lf 1204363)) (node (lf 15235063971) (lf 109961632350236) (lf 15235063971) (lf 15235063971)) (node (lf 1017928978064244931) (lf 1117009263874179130) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003056068993060733092) (lf 138001058529300) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 900805696709787676) (lf 1071957876719599642) (lf 1695889)) (node (lf 1044936280432230564) (lf 109962706092076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175328519692063694914) (lf 123158187999296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 811091) (lf 1130525563267301412) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 136348502523962) (lf 1071957877793341482) (lf 14295474325)) (node (lf 3691421747) (lf 8043681235024925491252) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 138004279394374) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1279039888305635348) (lf 1117019160485757030) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711688377) (lf 8486421108292781178934) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 15301853284) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 6272640657369000624136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 828753600833699860) (lf 4630683653)) (node (lf 125905692565667) (lf 117658213859356) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 15033172026) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108013067185963174) (lf 1130507970141470742) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 2214731785) (lf 864785695783780396) (lf 828759099197227040) (lf 2214731785)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 630853) (lf 8265096218100487585864) (lf 630853) (lf 630853)) (node (lf 1859795) (lf 1103478677137915946) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 105562445430848) (lf 1044942878038360132) (lf 12282159251)) (node (lf 169328347856932) (lf 8486484157588052852788) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510330671253) (lf 119861129461846) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 828739306377019400) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 774704904928591900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356244535) (lf 981884782781349942) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 1103469878763061256) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 999900281473581064) (lf 3375413) (lf 3375413)))) (node (node (node (lf 145136608681988) (lf 3178861) (lf 6125039690877872898070) (lf 145136608681988)) (node (lf 161635054706722) (lf 1035913683316555804) (lf 161635054706722) (lf 161635054706722)) (node (lf 56630687899719) (lf 136347898544186) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1130514567479771162) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812127763) (lf 1008905281906409524) (lf 8560081973902582349860) (lf 1812127763)) (node (lf 103915728511117) (lf 1116987274044571692) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 136352864600136) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 134701986136112) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805747849) (lf 13691314252) (lf 999906875724578884) (lf 10805747849)) (node (lf 65424633159703) (lf 1116991672091082804) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150857) (lf 14362329174) (lf 14430150857) (lf 14430150857)) (node (lf 3326221) (lf 8781316786604770230280) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732817) (lf 819740897981153308) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8560289124092278980616) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9887797121270329483268) (lf 3539321) (lf 882787995034877974) (lf 9887797121270329483268)) (node (lf 11879637129) (lf 819749697295401004) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 8412670166292385923136) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639368545190641708) (lf 1103503965234642976) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 29139004465157) (lf 1035927978913873974) (lf 101166210400294) (lf 29139004465157)) (node (lf 16040583343) (lf 1026919677798334516) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256589701136) (lf 125358016593996) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 17249018089) (lf 138004280049768) (lf 17249018089) (lf 17249018089))) (node (node (lf 1270064574820999186) (lf 1008926172358901850) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 1117012562812010586) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 693629114103578632) (lf 3326231) (lf 3326231))) (node (node (lf 15100813469) (lf 85769020981276) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545776) (lf 109959619084346) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789603) (lf 138001058463756) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 828744804203675660) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4936c763012949ae0e582f107e60f621ebc3d71e0549a63c881e8a4ab037c92a526787b202cc1ef84d524cb079c04a923b0f21498e382926180e2063a919d233033201bc706525f87ba0bc420352498d7a1ac402c805b06f248b21ebcab51daa492422e8e8507ae3bac1f783d506aa0d9475e821305120a5412e8ea31bd61e9401980bf24bb1cb492dc74900bd11760e583f107b10f5e55a8ed507ae0b0475182c31c1a012c03792490e0a3a141478deb08ba0654046809b2452063c1aa836706ca399c7258ebd01be488e109922288bb031422e81d903aa07447988e4b1cce4966917925781be025492ac7610ec61d9439687310e6a1e443c1877903d205fc2d8813688bb0f741ec836507be3af4109845ca4970744910524987ae2ad476a809d01460bec1788ebd1dd6084c16082c31d463834025808d032a49241ea83df07e23a1422e828f1bd5117606281e70f221e5439687350ec21e943a6809504be019c22e8f20a4932ad476a83d705e23bac1608ea305f63af4109835506ce392c1478deb248b09743d2872d0e92030491192258002017a911c13515bf0974560c77b10c61eaa55fc1351573017c559c775156322043a44a8f8f2617c6441876e87af17c45478ab107aa0f5c38285f115822a3c55883d905f60f5455a8ed50d7a1ac41de8e4b06f248941c786db157e1c7c8c1917e951f1c1435d86b103b207547988a8f1c952ac61ef925b24ad2a3e790855d0a922ac22f8d24507aa0f5c55a8ed515662ae41ec82fb07aa2b64547922315961af43588e4b06f248941c783810a162b7c53d86d522fe0c842f88873111221a255cc6bb0d6207640ea8f311c962ae47905245a48a48d61f78f02957315742a48ab8956b01cc9244ab3a4960f7c55a8ab324b60f7c02c83dd06aa0d9c1b78ebd042609743d287a90e5a1cd43da8765246a3bac92a8306a46b0c641f98e8524b202cc26a9234a4b33a14385870900de01c470681c11cce066444a52558e161c1c77584070182054c6f5524ba4962ad655987051c962ad4798925907b202c417b85dd1daa150c912d25501b2037c912525987be496492dc2f124723baa92ccab324ad46a603a91a8a4af0f741c38f02a4ab0f541ec835505f604f475e92538efa084c12e92518e761eb255ac5bd0b5e488c56586bb0d6215743398ab495671c2438386bb0d6207640ea81cb1e6216f42da855d0bd62aca42ec88510b9493e06381e6a49b1eb404a873b0ed1492e1eb83d4a4871c14921524985ee0ae2923c21304b948de1eb8e4aa447488c1ea923705e249169208eeaa48703b40c9524187be48e291fc307247b02543da923b91021d8291cc0c9060e1ed43968761012a13647905237a44648a41ea870b0e0e1c1435c86a907ba028405781d903aa07440e58f311c96399c06f92371e5612bc20a861b0c420a441468406a46f399c7429233245e16040bf87830e621d8c91ac0c7012948ce0ca8197033238ac706923180920232917c4e51e4148b605380a907b948a604d809d07b9488e91187070d621aa432e838f0e05488e911922915b548ae20383d8a4530ef4322918715b9489e8c186f4a4471ae4354861b15b6489c3828a9f11962b5455e843d0866488c55152279e6a192c56986b90d6209bc31d5225a442399a911c4ad09223caa910c705243f01c40c951878da2461a90ec3651e050f5e1b38f0287ab0f5c05683d48f9f0bfc34b80af07b11d163a287cea4370d048ead1d50fa14866295921790461be43a1c74310f948563a391dca4271b4490287478e8e221a908c3a90d461612907c14306f1483621084d2a4171b4c32586f4a41305e40cf520790460c843a187c5068148163688720a39b47343e852038682480643a87c1910a1f028ffc8750df147e636691f88e8321dc3a087e707c51d1e3a388730df147f6281852aa3f71b7c22f854ca3f30cbc1a651f783b20f648fac0b10bb547ce44387470f7e0d028f8c6a3068147be36886f8a3db087401551eb83c6178a8f4c7470fc5479e2f185031086479640f852aa3c71fa43a188450bc547862f188450e861fa41f251df8a0a16128eec6dd0e41476e1f283630fc61f2644487c8a3b3142c2c247c38f860f943a087e6a3af221c8eac8890f7d474e18f8340a3a3168438c486d90da1a9240fc879103d473e40d882f911220ba8e6c88910e5472e3a087cd06c54726352883310f221b28e3c54d238b206c413c889104d470e43c87c2a3830ecc38c51bf85ea0ada8dec5a9088613328ddc87710f2210a8dcc6c90c3546de36e83c306c146d62818528a3671b341c883af069546c618487a511021ed28d7c3b10e3146b63fe91ab90c61dea10fc0a5015600aa10ec21d043e1b128d4c4eb095d469e27780b2a34b03ac29151a38b4a133a8d0c1cd0ba9467e26b84fca33b1694269519b8132029c1045199815a08228cbc46509f21fdc8cac881101d464e1798694a32337842c08de48baf1b3412586228ba7175c05785d2a31f0954120802aa31b16b41dc8718a31716b438c42b584420ad2424c885109146262d287188be317c435251878dee461638f918390e646064448886a2ff1b5437c517d8dae1be28bdc5150a2e00aa8bcd1790cee092c5ab5179848e092c53c5177864e0efc1d35175a2b6455c318910aa2e7088417a8272a2e316c48b7c50b0b05) (ReplayFast.packedGroup 6 0x4abc031530190e21fea97fc2f71d894bf60ea83d925f70f7c91ed23d06154be616c82b8a5ef1eb441d87fea5eb368462882ab06114bce9588308a5e31374977cda118a24bb615592cca5d71cb4973c76101294b9612f92d184160af2965c21304bd4966965925925a2031c0a98e70a5b7103c23652d18186373a92cd2cb24b2186c7548e3925ca4b6c760821325ce373c05f8e7125164b4472a825d25d3037c94b87aaa5cf186c1eb925925ca4b6c76c8ea91d82084c967870b0d721ac414d828f0c763ba4171862b04be1ea439a886115a61a241558c50a5cb4b2c0e592e3818e39c2970c70b0e0e1af43588379080e0f5296ac40f0a9211b2965d25900de0f5c967861b1d524b5405681cb012a1d9439a87a91db24b2c774862b04be082c10982bd1d814b5692c806f0c363aa496a83d6a5bf1cd496ec76501294b6e037870b0e0e1af435882f705720b641ec83dd070e0de4203815305394b663188466a5af009415e52d5a59e02543b287350f524b541aa92d107ba3b6417b8ec10426097c3158ee925970a4414d92caa5ab0974923820b1d820bdc15e52d186aa4b441ea52d3a51639c292cc3d7259e186c7549283156a3b0492c809504261d9439a87a904be18c47705259a4b20f546fd80b91ce24b461f88ed8a4b3186c92c83d6a59f139c77052c78cde103c2c0849ea4b33aa49418ab51d82084c1aa825d0f521cd43b28dfb017a490e26e8094a43b01c4921461b87ae487430d82fb24b2072c22e83d91db237fc1ef84dd2591496617d870b0e0e4b1c20383d903b23b646ff82c301764962966c0950ec21cb43da8308a58f0bec13b836505060f541ee83df03b24b1c96592c91be637d49518db2a59739c474692a31b9d4b2616180bb247d4b1e27492c589ce3c6a90ec61b25062ad417d83d71d8a0d9490e83dca587036406f924b1ca54b0606f92aca57f017c0008134a45301ec18387570f6f220c3db4abb96ea2a041558bd88c372aec13b8abb07ae1c2c383861b03b207540e881cb080e0f541aa82791c7a48a476c52bda56a0252956d2ad01294aee4388778a57332e4658868319594ade2a48e3ca56b1de4959c8710ec948a66e980c11cae48a406f92ad8ece4a5e8d581348c370bec94b8abb00de016c385870707b20f7405983df080e0dbc945861b057e4ab2958c73b0f794abe0028466a55719bc722461b8432012c037870b0d7a1aec35c86a901224aa41a680f504ae087c13d84370c352aee17d806f2532016c55d83d907ba0f7c1b2929701664aac956ced909aa032491f52ab9db24a9e9538e90a55301bc0da9230a54f0b04762525791021dd255dc70b05f601bc94c82e307ae026c0ec81d503a2072c55d8e8d1c62393c7348e9f018a13a492b92a580de06540cb808d0092384a55dc3d70396076455d8e711dca13a49518dcf05063b62951c033254302fc94fc05f253b025491dd23b0e912aee1eb82fb00de4a6455d921d03b2016c35c86b105824a741b28273050a18e294ec0c924b14a6e2a4813ca4b30c243da872d0ec248a677d84e9012948760e581d91d823b3c73684e9018a02543b0872d0f6a3b141b283d507be0c2a3c3c8630f0d2aee012924b0052005438582fb00de4a6417183d70e0e1c1413383d524520f741ef808d015e07640ea81cb032a12bc2038283243a496471c8e311c5a391472382c10cde160455d5259a4b219bc56a866f09c61c1494d82c11c9e3a7c2c08d76a53739c472a8dcf1dca02fc92b521da43a38d294bc70b0e0e026c066922a9d2b3a546e284731d3149667718e9b1cfa3c9416080c509d248fa90ece6d1d82394c7678ecd018a037c274858124e10f5e38583d724b201bc90e923505f64a5c171929984420af294bd235251e3c0a94ac62508d94a4e93c8790a51f0fbc93ec36507a948d690e8ea31d7a083492c806f24fa4a3c77582f1252648d41ee83d906aa0fbc12e87a910e249243b280b309aa025291ac3d724b20b5c76a81d91e6248bc04a87650e6a1ea4923835524694a4e1eb928f1dd649ac74280bf1bd64a440ea9293246b48d41ea52938d7a1ac414a8378a5230bc418983d8a51f48747518ebd041a0f5c15f870b06060b8c17b928f246e0314742845d1e054a3e17b925900de0af400d927d09aa48bc05981d91e6148de04a923f0eca0f7c39a83d50f520d5412e521da4b20f5c15f82d905ba3b54775923703b2072c7988e85245e031404a87650e6a1ea490e8ebd247e4a26923924187be0d541ea521da46e49641eb82dd1dd60764798922f03963a1406280950ec21cb43da82bf060e0f7c90e83d4a46f49641eb82dd1dd60afc91b82fb24820f6291bd25907ae0b7477592891bd63af415f923724820f52558cab10f494a3617d8378a51706a4931524580be00c47155237a4b20f5c16e8eeb05b23b541098355248a48da944c28f1e054a1e44087a4a4b338341eb928324d63a1405c928703b207540e88f311c96399c0cc9258a50f0f5c94182f1246a0f62942c8830f054a0e38582e705d601cc17b927ea5030bac93fc21b057949f61eb809b013a0f6418b8eeb07be49ee15f9238a32f12c438284c71e423c5426c840b08e249dc79884eb0bb217742ef8543232d49e644087f6a4ef136404a87610eca1cb439a880f0ff613e42d88464a4eb1e0c939c8830ec549c60bf878324df)) (q (ReplayFast.packedGroup 6 0x3c7e1908f1e8d0f4a5c3b387ab012a1a1c1325333855e025493987b0a5c34b849998df8a67b00bc02f523780e60bdc15c82bd057e082c91b533b842618c41325321812a4c7e9599246a5ff21c43d452fb826a38d2977c0c1017636ca970c2cb05863a22915c7951da721c43a648618cde3ad239ac095256a04f2344c70525dd0fc630d83d70e0a1ae4358925924563b4c9708eb51c66032403a86431d66139c97d88611d4a0fc41ea83550d1239ac0e5845d016212bc013924b1ca2037c04a87650e6a1de409e92ef8a8615242ee8eb68d13139c98f8ebb0c524bba1f8d2e10c363b4c75a83d724b248ac97d88611d4a3acc27386b10d72190c064868907be0fc4735931f247e3aec155862918a14bee75984e701921af4358837925f60f52396c72d0f6a0c2a970d22b07ae496430d932925c24bb417b8ec51dea084c273863104be4b9e3d4873525131d948eac0c901293c7e19f91d50751354e44487d095a318ac3188f1e90c301d438282f7057a00a425780af0e630f641c383dc8d13186c92c922b1da64a2434482a90d621af41ea837907ae1c2c35c86430e624cf414882e31d0e0b049908ad08e63186c35886b907ae4964769928907aa0d5435e922b06f21a243218213248e1e9c39887b1055e0b04430829b05223a646e284e701824b9a430d33726763c7a344c3d725fe1a247668eb500e60bdc15c82bd25da0f6415f820b1cfa076406293428d130f541aa83d70d721ac43218d5305ee3a9476584e70c62098c3d4873510c21a226a9c70500ea1aec35883d9015e0764257855d00520af46a98ea4a5ff1c147228e3500ea0bdc15e83d9005202bc25752899da648ac30d870525124bfc7228e3500ea4d2297fd2891da648ac92c861b07ae1c1435c86b1268a01d432192ff1d4a4d2617b82bd25da00a497084af070e4d1e05783dca5ff1af4358932906f24bfc38280750d761ac41ee80af03b212bc2ae8029057a354e7658ecf0c6215246a953459d9a3ad403982f705720af497682bf04164b8473e8387018a0f740ec9343a46e13a479252898c364a241eb8eab0d621ae43218ef5267718c46d05289a4b2186c1eb86b90d620fc4944863b267a4cdc99d80c525ce139c78f533d9d763acc3148da0a5130f5c30d92891cd64c7c99ac4e71d654a2692c829b265a0a441eb928905823a6427392e6a65b03140608dc09da7496430d83d7265a4cd4769866f267a0314060934307e24cec14d8dc0a6874cb4769821307ae19bc92c83d506aa491c3d387310f624d0616282aea67b0f5c769932d09c64b9c92c528984260abc3d787b10e5a1cc43da87a725120c1a994c39b26514cee35c86b10c764cdc741532f867e4c4e90086f69da74cd499683d709c649649898ab526764cbc73680950eca1cd43d4933d1b960a6c1478ed31d1218ac99fc20d04bd4cf604a87650e6a1ea43b0872d0e924a8c744805f0522000c769862b04bd4cbe9979334a6772ad406280c11cda05a46e55313a66a0f5c27192590e160afc98982e3051e372c06092cca6274a0c03782bf266a4cb41eb84e32456496430d87050d721ac417b82bd25da0094105924b246e03140608e4d1b820a6c31d8e830c5635cc9898da10922022c68253398f621ede3db8308a66f18ac6d0533587ae186c91592e125da0bdc762932d09c6496406492e6a6670b046fa532d8c364cb475553318062017a996c61b265a39ac997c3f12651480e90186f6a65b0f5c92c84e3018a02543b0872d0f6a0c2c1ef9329871a0f5298fc29b052237249518e86a5db1af435881cb08ba0de41ee522b8c3648ac97652f59d6a18c478b52eda5ea0f5c92c861b263e4ca475984e701924c8434192eca657220c3ab52eda5da3172990c61b24b203241eb8eb30c523aec1eb861b1d66139c92c932b06121ed43969320a6570b0474382911d554ca698f83d724b2032426e92e7a5ce1cb404a87b50eca0c2c39a83df0f520f54993c355248d4c9672893238c623972990c7610f5e0abc1078e87012a0a4c0608dc8a63f4bd41eb861b1d4a18c4765531b80960232983d31113ad48ae0ea807305ee0ae415e930707ba08e41b3829f03aa1c2c383829305360b8c0a982f724554c3610992cb055e1e9c984c8830f614ace95987a8a5fb080c20352f5a4b24c2416293090c361ac435c864303aa487492c92fd1ca24b2c3d2872d0f6a032497a52fda6124c6c986861b0d621ae432183d724b24c7c990806f0e0a4c4c6d08da501161a1406484ab01624bf2990d30b1d6a03241099236a63f19bc6d0531b8c361ac435c864315a54c36984861b0d621ae432183d724b24a0c0ab931b261a37dc6f9931da5960314926531b89ce4c3470153098c360f5c92c815b260e3a947658dcb09ce03049848df908ee4c3a98cc199012a01f498bc76111021d52984c15b0c364c1c6e58ecb08ee4c22983c07305ee0ae49839282a62b02ec165830893af01bc021808c937b26f44eb822d14a94c4e3828d7318a205e453053118e161c240a9814d037d4c3e017873b00c6097c3a4800b0e5a1fdc233530d85862b4a985c4e309ce3c5a957c8010e7f025439f876a8e771e943d6872d0e761d243ff92aea613186c98383d7260a4962983c06f03aa0bdc15c83dd05b20d9c14e530581923b2c6e584e7260702543b087650e5a1cd43a487fb255f) (q (ReplayFast.packedGroup 6 0x1c2c9b1536b9cb21c2c65a936385c609dc72b536197162fca65accb515154b0e3e783a30e161c1c12c92c326870e6c1ff52e78e1601cc03782e7118d4b0e1d18e59258631645f983c316e60e3472b52c38746396435e86b1171649661c68374a3d3491c12e92d11ca50e8e3e7832d07464d0c72a47d184ee0b8a3e7c32d0fa24d7c3e781d125860f623e7c32d0fa21f3c1ea83ef1cad1f3e19692c3065a1f449af86bd0d620f640ea87cf26520de23e7d35f07b20764731926b1c9a09d413f87cf1c9e36f41eb84e925451f4662a87d11cb247a41e08daa8fa3315435e86b1243a496413e837d0fa22e2c1898cb595b20f1453f4b8b97160efc1e28cb497172f741e08b8a8fa31ae4354925905120a5c30e921d0d7a1ac413e837d1d263c348f487d10c1e2f223e8cc5506060c9c3e883a8a3d34b0c65847d187c647a43e852c386262b5292cd21d18aa1af4358837724b20c4c56c92c314fd496635e86b106ee315492c8b8b196a4b0e1e28eeea4b31af4358837718aa3bbc1e083bf17b936b61e18b72962f480419f432d865a31523b7d2cb0edb1894346473183aa0de21d1d35f03a24b0c3988ed8865b1af4358832d0fa222243df83a326be1db43b7921d162e0de41378dad0d1e0fc26d6c6a90d7209d4140861d24b2366c1168d9697b71b6c2dc87208edb4ca41d1cbdb07460cb43e888890fc61db476e8dad05123a4c1f1936e9b5b0e8c777476d97b60e8c72c921d1c7e0afc3968ec7065a1f4444487bf05820b0c70093671c42036c3b68d9b86420cfa5edc3a3065a1f4444487bf064e2f6c3b74cb39dde09dc13e8e9305823b725edc355162e0afc3968ec71dde2f6c16082c71dba380414a8dd71966074c0e38f0b1cee136c9514cb3819e01c43828193251600640138e772546135405984af05e6328e78484e31e1d1cb6038872c97b73bbc03882bf1d260cfc14782891bae3b745ed8e0105863b1c10d82ba97b703049b4921d1c7e4d9c71080db26624d649b54b17a6be2bb60e883dc8edf0e8c72c93291cad0e8e6cd83a28e5b0aec15c8025015a48821d1c3a3077a0cb43e8888910e61efc15f870b0d7a1ac43838aed0ede0f0458b872d00e248741bb8b8b07fe0c4415c8ec48e5b0afc729872d00e62f6a3b7c3a3077a0afc4d4876f243a394c3968bdb84160aea58bc6a90d722f6c1c3838f070232d46598b170da21bdc19f8645045218746514bdb8d521ae45ee8b8b26c20e7419f8bdb045208b436886f71792191430e4aed87460ef435e86b106562bb2196c6bd0d620cb41de83a3075a0cac1938aed86421cb490e876f078236b4576827726c20df45c54aeda43a01c438586a90e0a1af4358870706ee2e2c5768401069a071c07381929b5b1af43588dad26c246cc1bb8aec9b5b1c2c35486bd162e2e2c1c0834a8e5b0afc3828e5300e60aec15c8029044202c417682f9095e394472a8e671cbe097427192e687470e8c6d68dab07824dcc72b936304ee0a246de8e511caa0304923872d0f494dd601a8062a6e7393c1608e551cae4dbe35486b9052e18746518b8b179208b49b04ca3870e0e0458b822d194536b61d183c5077e32d41cd8e5687470e8c6cdc3c51b552aee114839d072236b45ac833f0f8e1fb443f917c874748741d183bd0d7a1ac43b783c11b3608a455d827706fa2e2c9b0839d17b60cfc368936c9577487415f86bd0d622aea6cdd21d057e1af43588d9b15770ddc55d4d9b8d7a366c1c091b31715366e90e876f0e161aa435c87071b362bb45c5839d17b61b449b782c1045a0b1c5e4861d052e100c6fd9371838e4a2a9b7c33f26db1f1c3f6887f0df1366e35486bd0d721ac41be8387050a187433d8ca28edf1aa435e86b90d622f741bb837d04ee0a1430e867b1b350cb61d483ab065a0c9c190876d8ede1db492c8dbd1cae4d8e14a828f1caa0b04727476d857e39646eb93631c02487471f93671c4204d43ba877b1102218c3b687ab26d6491c01e8ead04f23a4a9b1c2c705863a4c1458edc8edf4d8c72c936d1cee071c9458e01016e1dba9b6c0bf0edd48760e7921c8edf4da415f805f0e921d2c44088830f4a1dbc9238ead26d6380416382c31d2609d476e536b80e21c149b38e21020e06540c781910136004c046536780e21c149b3536980e21c1401780311c0238849b3c0e7035a06429b1d35f24b24d8c1ec81d503b2072c7168e631c9a02fc09a877b10c61d9c9b2c4db01294d8e72b9361870e0e445765259a6be1c2c384870500e207449a4818f25861cc41ec925900ee07149358ed8a6bf0bfc9aec2f107e149669a4870b0d521af492c83ef069a2d5a92cc1d10e161c1c92c8dfb05fe4a2c3988406a587074490e86bd0d620c0c1f882ff0e620f749618378a6b70c9c1e283a8a553033495448879112221c90253598ede220c3a553579ca619bc72f5191a32236f29a9c4ef0d254d4606f8734a6874d0c181870b0e0e0fc417f935107aa0f740e58406a6a34d0c9a8830307e20bfc35e86b106f207541ec83df01924d4a9aac6250d1d4d4e34984d5247d4d4618183f105fe1c2c38387cf080e072c1ee92c384de1a3a94dcecf1d964b0c94d534f881e00323e7c3d504de1f3a9a6c4e51d650d9e0ea836707b94d2e06589d6a693039c9255231813602849185343a6860bfc3989345815e1a4a9a1c30307e1) (ReplayFast.packedGroup 6 0x2fc9eb80950ec21d9444088710f221de49d883e11df609f477253d783a602bc0568f1b09ce3a0e3498f3088d34a8491181c703a602bc05680a701421c141aa8e831d6e3a049c780bf1d9e3bec13b8e9f0066083c951805f0e9222043fb872b27ae3c942578f1b0052102420a8273001a3c4c312813308e611a29ebc4df1e353a0e7419392a7ab0f8491f5393a4464f4c9a69393253d4f4e01780311bee4d9c70a4e83815e02b474193d189d21a4c91753cd817e017a741ce830ff621c43b281c700ba4f3404a80bf265a09f473853cd9cea02fc04a52d587c20c2a741c355254202bc05680a701421c1496a8e831d2a086413b82731dee09ec31284af1dfe3bd4204847908cd3a5605780a100ba1c1474d84af1d32102420a85491d2a11929e5d38f1d8a09dc7445295815e02b405380a10e0a3c242578f07005210242a4929504e53a0e96a92a1038e02bc0508705254639d473e8285095e3a0c73d84090a9211e423252d5a71e05cc0c781c725aa19bc7368ec504ee4a8c74452d586aa4a849e593cd0c4a4b5474c82771de94f3e75182771e054f3605780ad014e09cc34b82191d454f2e95081c7015e02b49e586970c4a4b549518e7aa7974a8c74253c988e6119a9d6c5e109fd488e0e381d3243a4eb49118e2f1c8e02fc9d980950eca21c43d492d1815a0284923825d25a238d2911c1c700ba488c9e480bf265a39c29e4d3ad157d4f0605680a1248e09749688e6c957f4afc41d87ad04ba001c0018abea4474eb40e980ad0142488c9e092bf10761eb4923825d25a23b3a95fc7510efa4afa911d3ad038e02b405f80b71be64d9c9cd8e111cda036c91153c1a75a02bc05693c110c61d9c3d582630c4a025434b93c389d248ba9e0d3c1275a48740e886bd0d6209641be93c927864f2c5f052b3a566098a9e5c1c7015e02b438d93c6a7931e5c3bd93c1275a48740e886bd0d6209641be81c7015e02b43828bbf278a1c6c9d893c78d263a129e0d3ad243a074435e86b104b20df40e381d301421c149b48e771e1602fc02f87490e9a1d3c440887110c61dd43ca93c3026a04ec5df80d90b724f029e2c705177e0f045b553c38f2e1dec0508705026a04ec06c85b1278306440ca81e8a77f1c6c1e553bd812a0f2c3b393bb90c61f729dcce6d05a639a29d8c0a10e0a04d40f380d927614eb69d692a0a58748740e38e2f03a238fc1f081d31c8e4ecc056923f057e1cb471a82ab25862fe29dbc6931c954a8690e93b71bde00bc0e98e472766071c9508e2ea4bb49743b053b7a43a074c72393b3038e38bc05f80950ec222043a493672662383a9dad39b1bdd4ece2728e42a75b071c0e8835b26d239dc05f805f0e9222043b093aca76306540c853af8a923c1a9d6c1d1038e39dc05f81d326ca3c2a9d5cedd06b638e29d4c2f115d94e9e95d8784a74b2e2c5f95273801a0254939872ea74707541ba53a19d1a3b04039927ea73f4e7c73342d384360b4a9cfc3a51da94e762578ee28fe721c43f948018fc220029cdc06f05ae0ae29ccc4d5266a3af49cbc2f30d254c5e98b8094a4eb0e9404a927502f9465604a84ff232a1d829cac031017e065c0309359020d4e4e05f80b71cd64dc46fb53919d820e9476e538f80e60bd29c6d34307d137fe0ca819905ba37fa169c07305a60aea9c5d22b03cd4e265e983c51b49384e35c86b10c7d37b601780311c2637b416e8e1aa70f3b4c3ac538581be04d29c1c50b0b6216129c0c5b11b0d4dfe0e8937d85e20f629bdc3c107c54de644287d2a6ef02fc0f3813526e74aec3ca536f902e1f843af536b90761d7216ec06f019e0b7498d5363a4d639529a1c8770fcd1cfe39f881685eb088417a82bca5cf20ec39c52c3a43a02bc0e986932533391c38d8e4aa50711dc91dc0951b5b48ec03047438e86208a6a3d1bb0bc532d61f783d497bb1b4437b4b59911620c6442883090ef21e443b4ad98ed2025254cce59243a38fa40ed26b25051f4671e87cfa43a395a3dbc82d108e22421d1c88510390cb61908340831f0cb43e783a315321f4476e87b71cee063c05680af03a63c2c56c86931e1d2b662748c46831f48743e887b71cee3b74973870b0e121c140c9818f004a009c07381c516b22b645ee8f0f188e13542718c57895e3c22623c0c525992f7673b8e3f0e121ac438386bb0d2613bc78585eb1e0e15742f085491a8d2b6676392e70e0a02c42578f0915b20bf4756876d26192b6676e80c515b23c3a5acc0c50e0a1cb415e808b01620be42558f0f1e122b6627192cc8f6f4b9c3e88edd0e0a071c0c9818f2516039c0ca8e011c4202ec01b807b0f6e1d5a55dc2bd1d8d1f4690e92e70e161c1435c86b10e0e1f4456c8cb526c20ffc201839d0722071c0c9818f2516009410182e705d60af413b8291048e02c417c863b0bb2311c62b8b5917ba0c8455d4c57988e0f145ec4c478e0a316461a8c57187a311c62785b50c8e3cba56cd2e70e161af4358837d06ee09ac94c8277070e0b8c54547d1a5ce1c2c35e86b107be2a2c5c5837d06ee09ac94c87d095330e8c72c8a9915b22e2e1ef8b8b1b5a316256cc7070e161f3c1d18e5915324d0c9b04a99a5860e8c35e86b104d64962545ca8b15b20f0454c52c387461f3c1969363258639429b1ce5925ce1c2c383929926d64d8c5458ad907822a641c383fea6c7)))) (q (q (ReplayFast.packedGroup 6 0x1ea441d88710efa1f6c09e83cb0b7216f43a681f9177107ce1ad8c9301be0ef4098846924aa076c74181f3041a09743d687a9107621c43b4877d0fb6025409e85bf079549561ad80af015a07349e087ad10761da404a93c72473139c73d4e83877a11a40ed8efb1dca0fe43a6936b16c12de616c834917061ffc1ad81310d7a1ac41de837d192603049f9923924da3cc492a8ecf074a2de47418b72a4ab02bc05680a10e0a0af415c8029057e12bc91f84e31e4948e61ad80c127e6324c23480ad01424ba45b692390e3613a49de5239a4724e7c15f82b8992711a405780ad014249548f487a910e21f6c1e5871b0d26399a0f9c0ad16da0e949d08c9307f21d345c881790b6a27840f98b8499273b141698e9096db1c145b68b6a8fff11a49e28e5905b239dc1a48131015a4fd49cc8b83275e3bbc96487ff27e63c3a3ffceef08d2396455d8131015a1c14274931b27564fe412f87ad10761da43ff809527c202dc7848e010b024e6c649866f1d8d4fe631582971e194c6e060923ca593026c05680a103e20fe49d580c127e63c3c274923f057e0ae476392c90582380498d8e92a7e702bc0568692a78b02b409882d908d24bb472693c5015e02b473a83ef27e64f1a9fbc2bd1cd94fce34083f097070b640988469015a2e0c9f98e5925da39329fac1cd03b239da9f9c2d917060f7c9e28e7727df05b477753e1815e028438284af1e0e10242a484e508d921ae442886b0d494ebe55d80df04ba1eb441d877d275e04f29e2c34905b204c405692ed07aa0d54974d2e927814e6678592ed1d012e0e1a482d9026211a435e86b1077a0d6c1be93c517162e0c92a926d27323b940608abe9d0702bc05693e104c61eb441d8769012a1a1474153e1815e02b49f0539986b602bc056936b16f24e6441d87ad04c64f8631286830d2e3cc29ccc77d27094dae05680a1074a05e476782bd05724e6c10582bf1c12097405b802f00f64dac3d6526d86b649b299ac213074a0afc156526d839a39ec0e680c309b202543b288710f524f0292ace63039a39325c1c35b278a04c435886bb0b5e2e0c92a83c10b7a15745b4525588d249542a48e5ca4ab16bc09886b10d7615745db4b83877a04c423485af03b64f145b683c102f207bc4f84b6d96f216d40fb8b6c86930b640988469015e02b405087050d7a1ac435d8e511cd64bb40e6837d1d5a3adc1a4875b0b023ad42578eb30aba00a42a482bd1d4a0e945b483c318591d6e38293c5077e0f0c61d4349815a02bc1a4875a8e9b1c145c18c99078a2faa1a4c2d91cd6073475b80ad02624bb475684691ca21c6c1a48ea5074a07d45fc434985b239ac0e68eb7015a04c49768ead0e364d342348e51015e028438282bd057200a415f84af1d6a160464c8eab07f23aa4060923e85b30b641a4874d24aa0d5465a8eaaa4ab0b641a481d91d6e4d342348e51017e4b026ffc76701291d6e3498ebc8e9b0b6405780ad0d260fc21a4c70725420d541ea870b03ba0d24994840686bb0afc9184349a5420d540ec80bf08d232d472b8efb01be0d2474893dd0e9222043ba81370a923bd21a4c4691cae02fc6ff925526c90b661a492a106920774098846903b64e6405f80ad1ca23ab406f93850eb64ddc3bc8df7032a065c4388e150fb648c416c8ea506af0e941e3434983ba04c423481db0b5e4e6405f80ad0e9a3944756835d06ae1d6c6fb93e1032a065c70a923105b249b42348e511d5a3a941d282bf1c2a3aac38587071d52100c171834915ea0d043e387ed11262fe491f93350e390b6615f939b05b23aa474393ed80660c1c02f93eb9da61ee29f0c75b1bee11a47289399017e02b405081e70f0a1e5c1d288631d4a1eec15c939b057e0c1c754475b88d239449cc80bf015a02840cc81e70f0a1e5c1d288631d4a1d6c15c82bf005e01ea936c0af015a4e6c16e8ea51d0e0e941078785032e385491882bf055a1a4c3d88ebd11064cd4936478581be1e140be474d83ba11a405f870b0e0e0d6c72c8eef01be4f840ca93ed03ce100c3ca879710e2218c3a687790ece04dc04a93eb00c2116c78353eb80660a2474953e186b62aec05f8131013602849f593ef005a00bc01980351c023a4c782808d011e0b7415f84c727563c2426b923ea73302fc04d80a107be4e641aa83d527c20d6c9f693eb15764fbc016802f006a3804782808f098e3c2426b93f1a53a019a9f7c4691cb2037c05f80af01421c14030874911021cac0068409095e3c242078f06957702b4050820b04262aea9f6c35507aa0d6c05f819527de07a43ca88710e9a4fb29f7c1dd08d20d541ea835b1cb2037c09881db0e0a177c2e98543026e1dd4440874927db4fa49f5c4771e0d4fa605f80668f0b1c143c2878310e2220c3bc879327cf04dc0f493e58a86177c2e953e187be4e641aa83d503ba11a438587091d5a0efc1e18eab27c24f8e0b381bea7c311a47288a05032e059c70a5399817e11a49508e51270a1dec4318767273202529efce8727bb00cc02f53d1805e4f429ccd34d1d6e076475683e127323aa29edc6250d2d4f460cc807aa7633b541698ea2a7271a5c77552a1817e2afa911c47726e911a60e9922308d24e4c75b4469815e02b49d893d1018611a495093d900024ab29ecc0c3253d4f5e6f993671c214ec623492a1038e074c0e88f0b1d02) (q (ReplayFast.packedGroup 6 0x48bc04a876111021ed49e78ec985820c1a73cc161271e186c6598469015e02843828ec91cf2399c742939f039207347258f3101be48bc04a87630eca220c43887830ff6060c2c08f2b095e3c8420484150a9211942398f149cf311a40b08cb30c364e3c76492430cce49b255dd255015e0284382871b0d062aec0e68e7d095e39ec204841508ce11cc73c4abb815e02843828f25095e3c6c20484151575495691c84e924a949b635886bb1cda394c26e81c9039a025471a8ecf0eca037c38d88710ef23b2c2a4855d027a0efc6165243831e2e2c1aa92431cda13740e481cd1c6a3b3c06f87350a923b2a921c3a518b21c6c92187b111061d8c04a923924ab139c0e68f1aa4870b141584ec9a71e3a0e9fa8e771cb23c3c7638f0b039207cc71f809501be1d8c44187b1100e39243378581093e002c9a04e4983e602543b288710ff64a541aa8f071af3152439a4c5782c24e3c76380af01421c14019820f001a0abc204866f18ad32ce383870b03ba058405780ad0d26186c201938f08d21c146bc8cb3197232545fa8cb105563b547298ec70e3605ec0bc83c51d9e075c9bb8e3499674e3c1f08cb31d8d35e60b0938f015e02b4349861b0e0e1c2c0ee840308d235e491f8cb917ea32c4342939f1e1d35e61f08f0f09ba4b32649d30b1e42137c7954c439e16075c71f4bb98006018a541c3e1074a2a0a0b0c0af015a1a4c0b04b839ca62de610983c696db139472e47db815a0284105821327ed07e61d28c2e83e713947834161818605840e481d503e602b405081f91d7a3a147878f31245e02543b088810e921e643ed8ed5057a0ae4105821b057e3a8c01983c700c608cc312846f0c0e19247818f350e02198a3edc4691cce48bc04a876311061ec43c180af0136028438283a504260ab415f923302fa060400485811e5612ac2578f210962105478a847324ed07e6061816103aa07cc23481f91d6e3c2c73187db1d9e0e9496287db1d9e084c05780a10e0a02543b18765110621c43d887fb056619bc79284af1e36102420a863115774f2478947db815e02b40508705057a00a410584af1e4a138c1e386311e3507e606181610392075438587050e0e13a45b6840303f22de404a876510e21fec3ed8abb1cd63ab475a8ea90e362ee255dcb830e0e1c2c0ea81c9080602b405087050416083455d82bd27421c6c7368ecd17730f842c08c98970713a404a876510e21ea4383870b03aa072420183c704ba18c41aa8f070e362e0c5dc8e7d0b021d6a5c1c71b17720f845c1875a977313a43828c9926362e0e2c08ee296f305840ea81c909d211a45bc41f982c207540e48b6d09d211a40fc8b799cb2393472a83e126352db627480c308d202bc050870516da063c7288b7926ae02542578765264a3974204841510e2396c3fd93c896f311a405680a1057a082c99183c696db13a40618161039202543b088810e9207e45b693dd27712db627480c3012a1d9443887fb03f21f6c3b088810e921d540b081d5015a02845b68b830e362de42c08ecd05724e6c15f93d11c092e0e05680a11d8e0ae49cd82bf27a238025bcc0c302c207247658469015a1c2c384870527360b4c0e08a4903324f746fa4b6d89d2030c04a876510e21fec0fc87db0ec6220c403816103aa1ae4358864316da3ad42c0840f0cca127a5b6c4e9012a1d9443887a9015a028431892e50fff1c147638ecd0e3616046ba47db815e02b40508705095e00a42048415057a3b2475282631d9507e606181f8879718c496542638c624f220fcc0a1015e1c140b081d5039213a404a876311061ec440381f9095e10243b288710ff6098c7358e7b08ee4b62131c1f302c2072438387090bd6028438280af03aa13a404a876311061ec440381f9095612c43b08881101e098c38d83a50693178462142639e0e178423b84f883f313a40f88ead15763c242c0866f069107c638d83a50cce31620b0c1f303e202b47198e4703f24ecc0b08e3527e6392c13183c7018202dc9da8e38878f493412f416183e202bc05693b703e238cc0f98e47276607e42348e2d015a1c140b08e450b0219bc6bc871b1c7e4bb471780bf012a1d8c44187b1100e0d26157867d093905860fc84691c5a02bc0508705095e390c20484150c62390401a847308ce1fe43fd888310e21cbc3b2800d012a037405f8e0f1c5e058471e42d98d721ac43218c4e83e707c40eb8e3303b238fc0e68e2f015e02b40f993b71c7a0f8471c81f9017e0b643d6883b0ed2490a16cc25f0c560a5c72441f383e2075c71981f9015e02b40f9825f0c4a1a5c72582638c62390a0fcc0ad0142082c10982bd1c6907ce0f881d703b238fc2348e2d1c66073471780bf03e61e9444087b503f20c2c9d541f983ae07c40e68e2f017e11a47168e3303b238fc3d6883b0ed202543d488710fb61ecc3ae80af015a07e471a8213074a0f241598685276d07e623481d71c5a073471780bf015a028415c939b057e4f446f741f3815e02b4050870525a21eb43d4883b10e21da43ed8095078e0e9471a82bd005212bc72284e3276d07c635e86b102620b641a48b830ffe0ef41ad837d19262de40f980b724da0d6c1de813108d2076c74180df06b602bc05680a116da0e940fc826304ba1894105820d0d2e0af49d08e891daa37e438d82dd03e22e420fcc7050f5a) (ReplayFast.packedGroup 6 0x117476492c70d26160406184db012a1d8c44187b10f061d84440880f0e92029404f8f1708ee2ee4156809302fa48c600080608127065438482bf24620234049804d099948c626d8709099e381403c8c130b6a13e2764c5811d9249dc9188eca9d93136c7248f1688bb05e40bd8ec92482117417f92991e151176723816125323c2c1ee83d906aa0f7c9bb8e8108ba3bea920d2410e0a4b4403a84ed095612bc258840925d20bfc7448f06a5d34b1c968d2410b023b240bd817902c211a478482ff07ba0f641aa83df26ee39f422e8ef69d9305ec76492991e160bfc1b38efaa593135c96493211d9d4b2626b8073057248dc1898ee4a5330e94767807305f249dc15e8f250416086c74f80330186135c04a876311061cbc9a78f1a9d9349047648f0705fe4b22764c58124821c147649298a593160494c92c789da1a4a94ccf0905fe4a62962c2ff0d254a661b38ef6a48316041d292411d963c5c93bc07305f20af4014870509da12ba92ac625078d49061d2923189ca16043828ec91c933b3403982f901863922917c2f90d253b2603a84ed1d2b12ac25784b108123a26061847724ed392615e847704363a6c6d6c095006636b20b0c0c302c1390679885491c9538a61d281829887001403043c9a51e3b121aed38f1d8905d63b5809482c305d41e4835d02c11e161d2866f1d063b22234ce470b0239121aec27d1de90ac6438873282eb13640ba92d1012905d63828c4302ea30dc62181751c920ac41ae846903b24fd43c28e3e88d3136404a835d188611a21aec35d1887392415893f302c24e3c38286b10d7607740e581cd24aa3b1c7878e291c7e15742a48f090cde160469e417582ea136462180951c920ac41e481610ec6220c3c1817f01be48bc71f4c4382ea13640bd809505621c143b08765110221c43c8877908d216bc0ec93f527ce310a234c76510e21de43b088810f2239241e4816108d2076c9478e751c82079c92093849c83392405780a10e0a391c2c08e45095e4b1420a8e409c930ac426c93f302c24e3c09881d518863b1c78780950ec6220c4038e29258e3c22714c4d90562025405780a10e0a315e25792c5082a3c120bac2b127e605849c787050d621aec0bc817518ae07740e481cb039a495471f855d1d8e3c3c2a48d3d0cde392262bcc5703b2315c0ea83c902c24a3c26c80950eca21c43bc8e3d026e152477d4c57832a0ac426c93f307923c3c73b8197033202547108e010ec60b7491888831d260afc39787b118ad0ac626c93f3079211a40b0938f012a1d8c3b28767110621c443187830f621fec41c92d11d1207240e68cb3056238a40be92e9000e037406f82ad1c1e0afc13a92a91c620b1c6f74e29839a07240b0938f08d202bc0508705273e0e949648e351d9e3b3423b8549095e10242324cb38e0a32cc61d818301be4a62659d39f074a38d4767871b0a92171a158c19502c24e3c26c93f3012a4b4474481cd03921d9443887fb0ec6220c3d88783079205e4974930b1d2a09d46598e29057e0ab4158820f1c6138a6057809b01421c24382808d0126005c02684af099932ce35d86b10aba38a47068cb31bdd3a5635d86b10aba01dc0cd8e291c5632cc70742b1855a0ac41078ea31d3e19bc74a530b89b2025496881631d114ba635d86b10aba3b5471a8cb31d9d4b469f98469015e028438292e9095e4b1420a8e5a9d1305849c784d927e602543b3886310721d9443887790ec222043c88e8926163b54736931b25a23b3c38d85e10b854c2e744816109b202543b188830f621e0c1e483a502fa001c15682bf26154c6e7448161271e136404a876510e21de43b08881101e1e4405780a10e0a39b423b92d11d9e16042f08ecd09f212c425552a59cda065c70b4e8986ba136404a876311061ec43c18e89074a060c00382ad057e11dc9524e89832a05849c784d9012a1d844408749079239b423b81991bf20b74744803300c10d760ca8161271e136404a876311061ec41e4830302f24c6c991936b000600cc6f68e891bea0d741565393896213e29b5c4d925054d0623b8060a64706647368e69041e0b1c156531b84ea0582985d2a508f209f41408efea54b058426c80950ec6220c3c1876111021d241e4809b04ea018c000802f006605f473492a51be938a67238e291c12037c0cd817ca5d305849c7846925b3063c9ab8e66893f19bc24f52d188d205849c78e5303ae38d49c28785077e079a964c1c9039a38d476785490e3616042e352c58ec222043a49222a52b488c72d526d8bc2465292ad3f51e16072c7405243a51e3bea917d28f1c7939e6769881287930f2405780ad1cf24b3c3498eea9cf30f2473c8ee09d930ac433e849a9d070e94004800b0306125c1594e79879202543b288710ff602bc05087051cf23ba423c8e8308ce1024207939c9d0702bc05686250c524e4a73cc3c902c20a1476c4cb38a921c6c61643c9815e02b434983c8957711e498143c9996611a40b0938f0c363a0c73c8161271e186c65984690e161c1c9179255012a0f243b28e4d1cda100c43883a517f22fcc3fd866f15750f260e68cb302c24e3c73c922f012a1d8444087b507921c6c7678efb04ee3b2474f43c982c202543b388630fba39e41e4876111021d2492193dd2795490e1d2818f055648fa917c161271e3a1476a81cd1e62))) (q (ReplayFast.packedGroup 6 0x383475180b125f14ede3b088810e924f749d8539b89de4e6c9dac2fd0d254e6e9d7939a957f0d6c55f53af89b2135c78b539b89de02543b288710ff61ea49cd8ecb25ca0be49ed52e59d663b2c03982f925c94e6e382816109de17742a18e49081e4e4e23b846483e313bc9cb409381be0d6c39a40818126020478d81f101863a5478583499e620d24273935d84264c0e31883c69d2b030c1d28f311d2a3c6c2739303269f31743418c54a48712c427d41f18126020479881f11e36139c03a8ecf05ea3adc31880c31d2a4c0c78d4e9588ee3c6a0f8c09301023cc435c86b11e4a07c405f80c1016e3a047728e0924d63c2c1318ecf0cde0e9478d8e950c723cbc782c629189d3a5614b8efa891f3adc79886b90d623c6c32183678c62313a131c2ed273507c60408f2503e2098c78543499d6e490c30d4263812602041f8816105e24d3c1ec41f18126020479884e3012a1d8c44187830f62201c0f8938f0f0a3b3a0f8c09301023cc427180950ec6220c3d88eb703e23b3c33783a504260aca0f8c08101263cc4271809503e23b9403992cd057e0aec10d82cd1d3d07c6039876311061cbc3b088810eaa0204176939b05720af470482bf041600bc0f5d3b300f6123c0bbc177001902060618081012607c41318367278602543b08765110221c440787fb03d6186c5418f0683d7024c9e1808103e2098c1b380950eca21c43fd87611102203c17781eb0e121c1c9da8a8306910f2e23b80750e0a0f2a0f5c17905de02543b088810f2205840f580950ec22204407876510e21fec541c0750e0a11dc27f84fb0b6212c4232840909590d9e1d280c306cd1a2e140863886cf4ebc1b343cba64611ac20485b1272612b21b3d3c3012a1d9443887fb0ec222044078f2106ce3172131c0c3012607c404083cb0d1601d438280b1095e105420493c3012a1d9443887fb26ba024c7448f071d5a098c782468b80ea1c1405884af082a102415493c3077a0e94180868b01860252345d3af0eca21c43fd86b10d72190c9e18ebd1e423c5454184730b7a11921e5c0c30102024c74a868b276e4f0c74480950eca21c43d483cb07e23ab29dbc3f11e0d1a2e04993c31d2a3a2404a876510e21fec3b08881101e1ac40f886b90c861c2438393b50d16314c9db83499e0e49ac73d85eb06914ede23b8631275a3ab49358e6a8d1702540bc868b10c94ed60b0836727433c1c787c3d907de3bd2345c76111021e440b0868b03d73c1c0f5926b0bc239ea432c1611d5a3c3c1ec468b8ed220ec432868aa5bf0d541ee41eb9e0e0f6493583df03d639ea74ac09303e202041d293af1d294a6e20a80cf09a53a560618ebd04261ac438286b90c8601d49e180950ec21d8c3b28881110621c43a4880f0f621fec1568e951dd6488c16184151c1a131c2564e959e424f0c541836788ee0d9a541cc530c5a3cd414b8f0286cf01d438285bd0b6a119427c8409096212b2040c093278605840408367271e3b2c76382fb07ba030c1aa836f150638d21b3c09301023a240f8807527861c141b38e9501620bdc17684af1e0e3ab476e84150c62030498d8f049d2b0d9c04980811d1207c40618e949e1f0fbc7554e958e0a01d415e8029095a12c415c82bf278602543b088810eaa203c9d993a1098e4ed42da84fc9d130f5c78743678102024c9e18ec71d12030c96f83669d133b2c0f880750e0a02c474a43678ef205841ee8355253638d41b38ec4810307c403a8705010202c425780291d120aec06180930e0a07c403a84af082a12ac9e180950ec222043a492230e364ed638484d301164ed453552239e42488c78a4e8983e201d43828081016212bc20484ab09623a2476540818126030c040938f1d96465e9c78477278602543b08881101e3b5438d8dab1d9319d427d408181261c140f88075278602543b088810eaa3b2438d919705720af401484ad01024ed60bc8c5ca76700bc03f408189620afc04a876111021d5404093a1011629aa9d0cdf71c0611dc974c6312605465e38d8093278602543b4883b10ca3b2c752868b8c621a2a764c07502c21c1476a82b9057a0afc014821b095a3a8c2589197006601fc70641f18b0207c49d0858125d23b340498ec8a5d3024c9e181f10b020bb477180c101460bd479582f71e121c6c97a8f13812a1da441d88650d1507c604985811e563c4c76693c325d2025405f80c11cfa3b8c93581f11e114ba604985811e263b340b0876510e21de43d48ec91e120f741aa924725d23ad29d7c71b18b94e6679586b90d624e62789c0930b023cac9e18f13018202dc771939b1c094e869af8f08a733190c97a8c52a48349041564f1380e60bd415e8eb504164bd41e34ec983e23caa049c70501263b2403a84ed095e3c6c20a8f13006a11cc9cc539d9da61eca9ccc0c309b248ea764c0931e4a030c26b8ec901620bf417c8eb725a23b3a9b5c4d7081e4c8e23b84669d93024c78d847701263c9420784d726463b229a7c3ef1df54c8e79284d72617030c95752e986de4e142344ec9a6aa119a6d6c2bd043636b474f476d818202dc6fd409381260bf405880a30b021c1476492e9095612bc25884090eda4c2a990c80f09f54c6e2399302a617030c26d8e8916f23aca974ceb50186136c968c21325331db41e352418cee0aca541c0df1af111761618a828127) (q (ReplayFast.packedGroup 6 0x3c2c7568e890c6202546ba87610eca2204438880f0ff613fc2dc8e4897f712d49cb847709b202040b981610e0a1af435880950ec61d943b3888310e2218c3c187fb107239242a1919501aa2fec03a84af003a009c05982ed196605240aa837497f71d9443887fb0ec6220c40386b10d72190c26c808125e24c8c5fd92f50c6212649a8c49f096e3c5675282631bed2fee3b288710ff6136404086b10d72190c97893230ec6220c40384770e0a3cac75e93b7093218b41d284b31e6a2fec2428f14a5e31c1420784611e4a3cac952c71b1ae946569cb876510e21fec3b08881101e1d240fc847709b2310c99186311d6e4eb473541f98e0e1c242f580810e0a3cc474293b70bc207e2724c46508d6102420783c925ea3caa25ac47709b2020438286b90d6212d47858ead1c923a243218631012a35d43b08765110221c440787fb09fe16e42354e49816213642768f091c2b4abc6f6d35526d536b670082631d8d12d623b84d90606392404a87610ec61d94440888310e21d243c187fb232a150c6d684b5029601840028031264638ac3188e14896b02ac040817302c21c2c38486bd0d6212d40a48375029e01840df80331bd936b604a876710c620e43b188830f0602c4052808102e632cc7208dad057a152410593031c6546563b288710ff61d84440874908ee13643fb4e4989b2025427680b109b21d8c3b2888310e21e0c3fd817726aa4c8a3d7c0ab0d7a1ac425a814902ba0dd225ac0b1014a009406c80e5057a060c0bf83a5254905de0408009081e060c1d28e488103030c0bb92f1276a020430d919481031ebc0bb80810e0a05842ee84b525e24ed474484dd0a860bbc8ca83dd06aa0dbc9a88e42a5e302040b0817725e246541f8934f8e0a177435e86b105e20f641ee83ef0ab20de2982c095256a04da978c177258a465625a87af1e0d1fde6218464896b1c14040816102ee17642ef84d908ee46521e4c70503d701d4257417b8fee220440784fe82ef1ebc04084ef02ee3c1c1f8816101621ebc9d081778f5e020427784eb09aa11dc0bd81770c363c2404a87611102203c25a84fa82ef0204277817b0f5e3a240bb84eb09aa1ae4358864307923b8c97a92f082f71ebc04084eb03d605ec784928f1ded05ee0bd87af010213bc744817710cb19bc62a417b83d6020427580b10f5e05840bc817b10ca3c241ee83d924d60d541b783df1cfa4ddc722486589aa02041e4c0950eca21c43fd87611102203c9c941eb8f5e02042778e8902ee13ac26a80b102c202543b288710ff61ea443282130c624dac13292df1e1105de04084ef0f5e05dc0f5938f0c363b1a0f5c08109de05dc23b87af1d1213ac26a80b1014a0f2415c82bf03d5304e9a78c5083d707ac9668ee2879301747608ea50c624c120bbc7af02ee4e3c1e48ec682ef1ebc04084ef1d1213ac26a86b90d62190c9e48c13279605dc1318ea527734abc9dc53cb8e1201dc25b84cf1815304e97a8c5098173034609868318154f263d7808109aa02c40b0817927924f1c0bb82631d8e0f641f78ec482ef1ebc04084ef1d1213ac26a81771bf14f263d7808109de3a2427584d502ee3b329e3c02f081e12dc03e87590eae21c444187fb10223a623d7c0c30f5d4be61ad92418cde2dca6fac05b05de02ca5dcced504c638323c2c7830f62201c3c247af810237d41d28bb909d64f1c9e487af09ba4be23d7c0750e0a020427584af082a3c447598213006a11f4031874911021ebc92053c989b24f1e382808102c22ee427585d90bbe01d42578415081212ac25880950ec21d944408871101e1fec74c8f11278b11f427c53bd80ea1c142578415003a12ac17780b3019e46729cdc0930ab2390a5dccbb909b23c5c26b8bb8a5f34ed4790522387c22fca5dccdf5012a1d8c44187830f62201c5dc92230f0a3c5a911cbb901023b2479093b524454a661778692a44702047648df51d66084c94c8f209d9313bc7904bb99bea02543b188830f621d84440880f0e920e9423b8bb91d920aca5bcd2f516f13abe27793b49d331c1423b846527ca13e26fac0811bea3a64757927709b213747904eaf89b23b2a74cc70502c213ac2ee854300ea12bc20a840900524be417a9277057a0bb404a87610eca220443887490ff6488c74c846508da11cc3188eaea5f31c142758075095e102476592af25f137d6040939b1926020404a87610eca2204438880f0ff637d49c78ecd1d964e4e382840f08ee13fc9f28464a5f3058438293929beb4be404093bd02ee37d404a8e9980e61d8444087b50e923b8418482bf0576086c9ee8e989beb02543b288710f521d84440874903d63ad497a825f0006017a0f5c0950eca21c43fd81610e0a103c0f58df501624e4e2ee8543272537d6039876111021d2415e821b27bd07ae2078073012a1d9443887fb02c21c14318846d0a86177405882bd04160f1a0bbc073012a0bb4169826305720af415f820b02ee3c5c3b188830e5e1d8444087551d32380c01981ea82ef02543b188830e5e1d8444087551bea00cc9818eb51bee103c0bb4df58ec6220c397876111021d5474d8df5081e00bc0bbc17700f54ef604a876510e21fec7668ea51d964ee6318936aa5f302049cd8f2b19263b5404a87610eca220443887490ff63c84207847700e60584382846500c6150c01780330bba) (ReplayFast.packedGroup 6 0x399c1e5938f0cce394a1e5c0051cce11dc06184d5031e1c1435c86b10c863944318919726ae13ac73183cb2549465e0028263261e37c21e5c0051cce394431880c309aa13c473180950ec21d944408871101e1fec1e551958d7a1ac4139827d06ed3bd60389263032600640738ef501653c3e17980c30d2613bc27684d5014a0bcc04a87610eca220443887490ef23c3c00281610e0a39740c980e726623892787c00502c21c1470a8e5f1e4a48740c98e4501b23a626bcc35b1af13bd606780d503893b260308e9588ca38a693c87489bdb00140b087051cb23b1c0388dec9c0300140b087051cbe3b346f6d2d7032535c6957936a800b030c0024d3d9d5a3a2438286b90d62190c78386311ae11d6e1f08bea8e9b1d6c3a6486187c21d32403d2cf1dd51fe626a922e8577218475e408180e602543b088810f6a32cc1e3835504161d6c15d82bf060d001600284d509b2137479092c5010105ee1d2835b16d5020626c84dd1e42135434982f91d96020438287f91e0d0016002817b07e2201c69e8f07271e201c7004d3d82f6201c0408d3c9a871c147884d3d8d721ac469e8f2082f7201c0b0817b05fe0f746a183651de9350e0028ee102c20bfc1ee83551d6648dc04a931f1d9505ee40380810e0a350c9c793b509da05ea6a1c8071a8637b4756922f25a23b1a6f6c807012a1d8c44187831a8602043468ded074a060c00392551d6537b64038d430d1a189404a876510e21ea49724d43816202543b288710f524d5475992cb25c934f6321817698af1d240334c3b8e3618c46ba480788ee4fc224fcee50a9238e20bbc7051afa35dc3418d72800b0584002817709aa1c1426c84d7232a17649de8f1683f31c141d2871b187505de0bb800502c20bbc1ee836f06aa4a3c69e417782ee001424f81f9276a3c1c9c7808102c21c1478d85d91e424ef476583a5186a170e3378f1683f3127c04a8ec903f23c1a24fc177000a4e3c04081610e0a11dc2e18ded012a1d8c441880718ae3b1c7448f0b093e17649de8f0898af1d9443887fb0ec6220c3c18005271e02040b0870518ae17742ec8543277a11946a180091c51315e74a8ece8b8705dc002938f01021c1476480950ec6220c40381f91d8e3a2424f8f0900ea315a0fcc177000a0bbc9c7805b010205cc0b0870503f20354059891513121c6c9cf41f98ece218c41c85af000a4e3c040870503f21c6c61d85c3074a17847364ec982ee37b694c8004869310c42454177800a05dc94783491de934f604a876510e21de49c28e3c86bb4dcc0f6434982ee00140b082ef07ba0dbc1aa83d907be49ac947938f01021c1423b8ded07ae34f41a484eb06ba02543b087630eca220444188710f22201c3fd87791d92150c2e985df093e07b473e449f881e127a764c4650012103c09e8e4486bb0014947835c86930d247674d3d88ee020435886bb0b5e157404a876510e21fec95b87051a7937b60bb8005251e13bc77d8ded0129308e3828c3b185e16e46114ded89da05dc002816105de0f741b7876510e21de46f68e4501be3a662a481369bdb1d9443887fb000a0bbc6f6417782ee3c1c002938f02ee380604087051d961fe61d28c3682ef05dc04080950ff21d8c44188071d323c2c74484eb1e12103c7004e99800a02543b188830f061d8444087490ff211dc0409231271e3b3c2758d438eca21c43fd87611102203c9c793931d991fe60bb80050ff209f47774d3d9a7a11ac3418d428ff302543b188830f061d84440874908ee02049189197000905de002938f01021c14276817702f73c1c765817b1e2d05de04a84ed000a0bbc9aa876510e21fec3b188830f064dac99181771e1100160b080050ff2135426c934f23291fe63fc800505e2058478747f98ff200141eb82f102c20f641f78eab02c2001417883dd06aa18c4659d2b301291fe600282f102c20f641f78ef5000a0bc40b083d907de3aac002816105e20f741aa80950eca21c43fd87a90ff24c8c00582648ff30bc49aa44b59d123ab438286b90d62190c3188d7282f70e943358c34800b32cc0028ead096a058438287f90bba17649cb85430bbe3c1c23b817b17f51fe604084ef09d63c1c7448f090c62103c9b58e010ff23a0e4418806800b0014659c4d509b213749cb8f20800b12d40028cb29c9301cc17680b299671c140b085dd0a864e5c04a876510e21fec5fd939b1d65310e03a84aa97f711dc7244005896a020427784eb012a1d843b187651102220c438880f100e1fec0028eb31d6a3af420793511d31001604a87631106201c3d8876111021d5427580b1014a020462184771d923c5c5fd849d093219bc0028cb2988702543b18883100e1ec43b088810e9213bc27580811d063c5c5fd8c4309313a0e04a876311061e0c3b088810e920204918809525d24eda25ac4b51d063c1a8cac4db1e353a0e74184b501024e5c8ca5231874a48c40c152f1812a1d84440874900c6000c1e34e83896a3a0c7834e01893e126476384b704c63802741c4b501023a0c04091958e0a3c6c7908f118e3635f2741c4d5016202942768f171d6602543b087631102220c3aa87830f62201c5fd8499000a3a0c659cecb04c60ae470182bf00fd2fee04f80a5096212cc25b8f111c06098c0268ecb266a024225ac0810e0a1ae435884d908ee12d49cb864317f6))))) (q (q (q (ReplayFast.packedGroup 6 0xaec24f870500ea00140b086b10d7612ac7908ee11cba030490e8193004e12bc25684d509d612c404a8f1b0aba1d846a1871b1102357c40785b109f912ae382807502c2170c25581930eda009c25784ad0e77135425880950ec22204407847709f512ae00281610e0a39547168e670182139c04a87610eca2204438880f0ff612ac1e48409082a396c23984650a8615242ee8e628b87001490e8e551cce030427380950ec21d9444088710e92203c3fd84ab0792105494a44ab800a399c2738e55018213ac7318a831a85127e27693b485770f2c00282bb1dc2397475980c1243a4a6a15dc3cb027a018c382807502c2127c0c98027057612ba24fc063000a399c72a8e51264a139c0608b83093e0f2420a8e5b08e64bc224fc0051cce139c99284ab1ca1018e002816109da49dc1e48027082a488472d8e551cba3944729803508e60304031874911021e943b7413d893e3c5c09e85c3271e465c382807102c2064c07383cb0eda1cec64980948e7700140c7938f0ec222043a4873b0cde2fea39dc76111021d2492245c38796127c95b876d243a385409e83cb093e4adc2e184d70e5a1c140388161032603643b6921d012a1d94438877915761cea3bdc2bf06111cee71c8e011d51170e382807102c2064c06c921d25ca494a24fc13d079600140c7849f271e465c3b68689232e1c1403881610326039c649873b0b86389c01892828b8702543b088810f221d24002818f0e0a01c40b0819301ce498c0ca85c3278e19bc94c83e103cd1cee8cb870500e205840c980d9243a324c002818f0e7602543b288710ef21a1c3bd866f1c8204da3bdce991d9d1a1e3438e4a8e773914792868b8a924c12344cee31d8219bc775449f879604f439d870500e205840c980d9004a48743b6877b255604f41e5873b00e248743b6870502c2064c01280d90ef6324c04a876510e21de4344813d07961cec90e870500e205840c980d90d7a1ac41be876d19261a2c24f872d15770afc966449fa75638e424f87348d171cec038921d0eda1c140b08193004a03643bd8c931bda1a2c5bc928e8ef702c415e92ce8e77324c0028e671ca218c40028e5501820f1c55d820d1cca393c1488e56895701cc05882bd0416097c23b873a827b12ac9da83cb09563c3c038921d02c21db4382819301b2383c2ee8543027a38cc75a81370ef6218c3b384d7012904f6255868d09561c140b08e0f0bba150c1e58f0f00e248743b681930d260be406c8625245e4b2c10987ad24aa20ec3be84d71c8a0d6c09e4e0f879612ac787876d1c1e4f4c75b934d253d383e1e584ab1e1e48743b6869305f248bc3468e0f0426189492a92cb09c21eb4723883b06b64afa94dcabf1c8548be55f8e349e1f001472f8005245e3896729866b031d385675a8e0f957e39123b6c161017e0304969876c9bdb103c26f870500e205840c980d9243a02543b087630eca220444188710e921cbc3bc87a91bda383c344ce330d1204da707c70500e205840c980e701b24874109800d0062383c1ad92469bdb1c1403881610326039c5fdd3311c2d12ae0b08705014a135406184ab0326039c5fd8e2500624a7a5fdc0b1014a1c140b084ab0326039c34786252565170e0618e1700624d02255c005018613540588e5f1c2a39721e5c005031e05843828f0f07963964744807103264da401384ab0cde3c242578f0709aa030c94144ab879637b41768ec687973c3c0b087090e0a0f2c2e1938f05de3bd48cb8075095612bc94d8df48b870f2c00281610e0a2fec2e18075095e397401381928b872fec78783cb000a063c0b08705256e01c490e81931dea036417692530b864b9476652539c963b5475e835b24a64b42972c70500e205840c980d9243a00140c784e30cde3a9471a835b026a1dec4318767012a02fc05b8e6d251637e2947c70500e205840c980d9243a3cc496893c30ef6218c3b3928f01292fee1e5870502c22fec955c5dd0aca17625fdcf0f079600140b0870517f601d42578027081210549108e5b1cce4c9423984e72616119a947c0bf016e4a625fdcf0f192600141e5818f02c21c1435e86b101864b94038921d03263bd41be80d905da1a2c94780950eca21c43fd877917f64b442a492aaa5cb030c64980051cce39449dc8e5e9deb1c2c38487051de9465e00292d88d171ac435c86431d9e48c48cb43cb816202ac0528f0f02c21c1435c86b107964b9495b921d0326009434552e58796030c26a80a502c21c1495b921d032603647598e4325af0d6c95652cf89aa00140c792cf012a1d94438877925a219bc75a8e011c894b467258e011d794b3e26a8ea51c6a0d6c04a92b525f54ade0028e5ca56711dc06184d51ae2389c8cac03124750f2e3588f0f0796487415d80ab0e0a02940b08193004a1ae4058868b8d16465215dc0b1014a1c140b08193004a0af406c921d0d7a1ac41be92b309d60aea343c66f1c690aee06184d5000a063c3439231012a1d944388779057618c47258e0186b604d2343c6b10d72190c06184d5016202946b88f2b1d6a38043438e44a567029438281610326009c23b80c309aa13c425684b1254b02543b0888126414a66742928b1c194a3e35886b90c863cc47678eb71c8e18c4343c21306b61a1c5eb52319daa18c475251979daa3a9471a871b06b62f5a1e5c005031e) (q (ReplayFast.packedGroup 6 0x1af435c86b10c86297c1be84cf095e3ad47228f2b25ea0d6c5e88675173d12be3848263099e01cc16982ed05720afc15e876d0d621ae4321820b055212bc3d787d1052a3aaa3e8c709099e0d6c6f78e43096e4f2c31883c51a0d1ebe13182a90f5e2a0c3e88f148f5f1c143d78bba950718c470187d1896e2e843418ba48f5f2f442488b9e895f392c5dc93b11e42037c3d74365895e0d943e844af8d621ae43218705095e3af47598eb71d7616043148bba895f1aec358855d0e0a12bc5dd8baf15a2390479044af8b023cc456884ae8edb324c3b64a5f8eea324c09e807305da0ae415f826305a6056c3b647ff93e2277c1e089e08f9f1ac435c8643000a1c146e48deb1bba464461d8de48eeb04f413180050e121af435886bb099e1f3c27787751cc6397472c8e5f1b7a39446f8815b096e0df4716855d06b615245cc4775827a1f3c277870904c6133c15480050e0a1ac435d87751bae3c246d68f0b1e0e056c25b85811c7e15742a48ce88f9f0bb43494775827a01cc17682b9057e098c16981f1275e1db40ad87751d6a391478b8e051e4a0d6c06f8549017a1cd23bac1f10d621af41be826300e60bb415e820b05720afc169877501be1f3c2c087d186261d323e7cf1b1d3e38243d7c40f007212dc05e807f001a0ac615887588eeb1c24267870508d237bc25b8c0519e60f145cd476d800a37840028dc51b6600e425b80bd0b874c5c03f43658b0211a41ad8eb6827b001409e82d98b86375a09ec6b106ca1ae4321877525b21af409e837d074a0b6475a8e451e564bd41ad8b7085b31dd41b292d90d7a1ac409e837d074a123c16c87af0d621ae432183671d7a19bc5c58eab07f22fca1b3c35b1c86392c343836685b30e942478c930f5e0b6475e876d1cd50b661ad8e431c961a1c31882d88f5f1ac435c864316e62dc43378ebd1e4218b414c8f34891f00146e48dbb25f237aa0bdc48f02f51dd61b286bd0d6204f41be8ec71d9a3a9471a835b0edd1dce38d8bbe8edf3b5435c86b11d96190c91884af8cca2f421b2c3651c4a397a1b2c13d06ca1af4358837d03e205ec25785c3852a3bba257c1f1272e0e940b586bb0d62157426a87090e0e17ac3b78469095e037c75a8f171e4a170c6bc476f8e0a2dac6118eb706b6391a257c4d50b0211a475b8e8101be0d6c06392ac82f71af4358837d000a1c146e48dbb1bae46440bd43658d7a1ac41be8ec71d9a3a9471a835b1c6a1c1435886bb03e23b2c2ae8ecf0a9216045d7413d86ca04f496c876f095d1cee7858e770e121c1438385eb0bc235920fcc7090e0e07e225ac311016512be25787050ee63c2478384b50b021cec78547738d621ae432183a50ee63ad478b8f2b0c6231423b9c705091e1cee2ac85dc891f0e9439d866f18b21c6c247473b8d621ae43218f211e62160414c873a83f317ac0fc476f827a0d94257815306ca04f426a876f1d6a3c5c2e1935d1e551dbe358813d0d720d9425786430ede3ab47838e890c6219bc69e8c4f02f24c4452f476f874a1ac435c864309aa1dbc3378785189e220c3b18095018e39ac3188e7a8edf135404f8ebd1d0a084c06380950ec6220c3c187b1055a0afc919817d01ba0534715476d818e49bc3c241f98e0a0e940fc8c2f0bc23a1239dc705074a07e46198ebd0c5a3cd2257c0050d721ac46e48dd71bc237ac1d2866f0c860d9c6ee413d82ae4e5c257813c8b87031c73e44af82b6127e00280c71b810d960028dcb052a3b120b0ced50d721ac4765864324621ffa09ec4ef09aa001404a813d06ca058424f84ab9b7a0a5472b449f89aa02543b288710f5213bc002849f1bae3ab47838299259618b4786449f86aa00143a69191052a3bdc1e5c5811df5058626a80950eca21c43d480a505e605848f48e5082c3135404a876510e21ea427786bd0d6205841ba92471d5a3ad475b85810e99058626a80950eca21c43d4876311061e0c277800502c20e941e5829504ba37221e5c0070426060c75a85811d6d0d96383870b08020bcc14b82bb9c261a3a0b0c005052a375a09ec76710c620e43b188830f0613547638ecd1ca63b3c73685810bc217042a187ae80c7218c3b94005827a00140318161093e186a0b0c0c300c6170c0b0813d0956018e00282bb027a018c1f84005818604f41e5816105f60f741b283d900b61c2c3828707095e01c4931819301b2170c20382010166135404a813d02c20bec1ee83550eca21c43bc8135027a058417d83dd06ca00143e845c380e205849318195027a4d2417d805b24d63bd404f84d524ce0254708803124b912be09e83cb02c212ae17d83dd06ca001472b43cb827a1af435883cb095648743b683efa6fe4ea41f783788957030405f813d000a4d8c72643cb857604f41f883cb09aa4b1409e43cb827a0f2c9af870500e205840c980d924c6065490e813d07b20f7497683df06aa02543b08765110221c43c8877903ce04d471743cb8576001472a8e5f1ca2135c002813d02c2025491b8765232e394c43882ff0f524c9c1ee42bb827a00140b086bd0d620bc41ec83dd07de1f3c1bc413d800a058438283cb027a396403881930eda009c15d8f09095e12b439d8f0685770f2c09e800515323964382807102c2064c0738e210eda4cc43a488810eea1d8406c8095026e135427085430bba3c2a09ec3cb027a) (ReplayFast.packedGroup 6 0x5e4440879103cd06067718e7d07c21c1c38584031d9a0e945fa4081827a01e43828081030205641588e85255648e403980b105720afc1b3c0c925990d963329360856303141f087050562138c955830180e602c4159c2b9057e48fa158c3e10e0a4aac0fcc073016249ec15c41598e0e1c2c09e840300f207e415982b102b23ada159c7051d0a3a042c08f1085631c1c385840305621c1c385840302b20f8435c86b10c863c6c318866519550ac60628f312786160404a876f10c21d941aa88710f520a3c12e820d1d4507e600287051bd637048c88de507c21c6c64c41818e0e1c2c20180050e0a373c75488071dd6056477292ab1ce201cc05882bd1dc2082c063930282c301cc38592810571056635e86b102b10206383870b027a100c03c86b90d620c04040818100ae058403780cb0166135432181f9074a1dd43b188830f620ac410987851d790ac6159866f1d0a0f845fa41f99daa39b41f092b882c304f403c87070e16100c040870905ce07040fc845d027a01e4383870b0806020438481c103f2058438286bd0d620ac410984d506ca220c3b1876c86cb0e943d88785055a0b0c70641f98e160b9c7368df907c206644da8677142906060028deb1b96370433783a52445058609e80790e0e1c2c20183670eb605840c081f91d6d02063448ea91d824e444038eeb18b22fcc1e1878511061e9c99d8ee080f3001403c82f906ca020415d8de108d30a6c77b436580f20be49a240818e1604f403c807305f20ae415e821b05d60d94066801b0ff202cc27782bb08d2020414d83cb0edd020617c80051b9246440649355010111a60028dcf13c63b921b2c07905f201cc15c82bf027a0d947718e7d07c203143fc923e86cb04f403c82f9268a1c2c03982f905720af410d82eb0416006c15f80050ff20d9427780b301961f446e743658e0e1c2c20187090e0a11a42f589eb1cd60d9475b49eb8eda1d9443887a926aa097a4f1c58105361dba3e8c0051b824cb49ea44698e121c143838e711dca16042f585e1191e30bc1e08d6a80f34fcc03c445d9cd611746fb43678e0e1c2c09e840306cd01e609e807908d200143e7cde102d23bda3d7c0c926c911a676683a51dc61c2c3828707080639f41f084690e0a2fac5fc8f250b7a16d45f4856517d91e0e35e86b11dca05662c0876f0e9a05641be475b8e161c2417381c10eb60e943c187af0b023a0422e8e088f5f1c145f58a8907c20b0c6f947838e0a39c46fd8ee5033216044fc475b8e0a3b046fc8e6d1d9e06641f085811419058600287051b96373c6e09191074a1d6a03cc13d02c205ac03c8ea5074a04f4754870b0e0a1c1c2018e6b07c22fac2c084691d6d01e609e816102d601e23bac4d723a91dce2c081690edf1c2c35e86b10e0e0dd41ff874c80f304f40b0870b0e0a1c1c2018079030211a627792aa8303032c1b383a504261db43b188830f061ec415682bf13ae12bc0ca818102fa037c234476d89ae025406492e2895f032c98343678e0e1c242f587051d8239b4767836587c216042f08c8e80f31c1c385813d08061c2438286bd0d62133c0e0807909de0ac62ee855906fa0d9203cc70b05ce1c2438287070bd60ac41d283670b0227e46028c2f17d62a2403c81e31be50ac638387090bd63b046fc8e6d1d9e12dc1f085e118dd05860028dc91b96373c06484d7074a084c04a87630ece220c43187830f621f7415682bf05860b046d98dc500de012c0b092a9019a36dc04680dd032a05f20b0c3a5000a1c146e082b107c213bc2ee835706b615646dd413d800a04f405080ad02c2397c6de84af25b2399c16982630572138c7278df1057e00e425b85c3017205ac72644af815e4e5a247c0050e0a37246dd8deb232237941ad877283f316040fc43658e161c2426781c1091e0e940bd84af06b639ac1b28df6895f38bc1b28dee891f39b47528df91c6a12dc0cc835b13c50d9e7048e8106cb066425b89f485631c1c38485eb000a1c148c88de51b821784617417b8e0a2dcc5b5849116c905860b0800505b10586358813d015e4e5c35c86430d7a058475a8f2b25ea1db405793971e564bd435886b90c861c2c38487050392075c792871b273235d41d281791d9a298c13181c082c304f405793970d621ae43218c93015a028438587090d7a1dbc1be8161039a05ec1b282a905a6098c15c82bd03820afc1058367091e3acc7198e6b1e2a3a1c20780df033200e405c800d056201ea247c35b1c8638bc6f7863101720f1a1b3c005091e0d9c7598dc90c520a6475d4367891e0d9c14c8ad0891f1c145b88bbb02f227aa1b3c0051bba36cc6e08631033227aa1b2c6b10d72190c24784af05320d9c7598ea51d760e943378f0482f71ac435c8643000a1c2c38487051bd63af47258f2105320d6c79a862d16e22eec9cf817904c607044f541618d7a1ac43b7837d027a02bc9cb80ad014205ec3e7816105320d9415c476f8d6204f405793970e161af438381c903ae1f3c14a837508020f2c3a6476d86fa39141ad8bd286cf0d6c1b383a51c6912be3b784ab874a4902247c0051b960e94247416182c23b3a09ec13d000a12aa09ec13d055212bc6d682d31d2600e43ba8ca31e1201cc17682bd04163c1c207876d1c7e037c006872f11061d8c05e80948edb00140ad8dd6895f1dd409e82630e12))) (q (ReplayFast.packedGroup 6 0x25405d93d701b605ea09ed21d027a4d9c1fc80c507c2025491f8761057e22044eb8791032a079a09ec13d02c2127c1f092e1247d127e6fd8e8d1d820b1c01c85c288d30c0403887050326036407384691cd639a4708835b041a00f412e848f801a4b9c3d644698e0a01c40c980e724c6065490e83f9018a0f8493243f99d52386c74693ab041a0cae56f82d8860348747178e391c6203141f0923f057e0b043968e3485eb05cc0c7921d00e2001438586bd0d621c1c6eb8dcf034e100c9968dc106020f8439682f5057e0df491f849510c1069e0e39263034e065494580051b9e4bbc6d98db7006e0cac03d875711061d8c3ba432b800a0afc161872d1b950c0690e80051b9e4cb46dd8dc107c20c046db80db0656074c6f284e1012a1d843b2888110e21e443bc81ed026a04dc1aa85b10e990cae002921d1b761c14931819503ce1e543cb887110c61de43b38137012a150c26a84e10bba3792180c0051b96373c38593671b660b9c161866b15150b6606d813482b300140ac827d04fe374a0c0c1811d9d05ee01e800c82b301e490e80050d7a1ac41be815905b2071c9458173031e48740bd816b04c505ee1fc829502f50ac61588e3c84c700146e9417b8e9a00143848dc91bc236ec1ad8491099e05ea0acc00505b201e490e86bd0d620df4038870b0e121c140ac830104c60bb415e8025032205940e2430180f2487435e86b106fa056414a870b0e0e100403c921d0d7a1ac41be8ef70e9a48740b9818f0e1212542488ec51c7a0ac40bd84cf26ce3aac92387ad10761da43be8095026a036c0638e1085630d6c755417b82f62df20acc173031e487403880050e0a37246f08dc11b760d6c0ac8deb09c619bc6e5872d05a6098c17682bd057e37146d98025017200e42e192210922074c5df871b1bc9056600282f3093e135c04a876510e21ea40ac82650416084c15e8dca82b30bcc9aa4079800a01e40ac8dbd0506395a0acc079000a0c0403c938f0e160cac23483a502b20a1c141827905c63bdc1588eaf0d621ae431c8c131e050ac61d287051db23bec2c08a8905823a420acc469074a0cac03c938f000a0ac4247815904ee374a0acc0051b9e1c2c3828dc505c60562247c0051d5e4642158c0051bc20ac46f5446980f24e3c0028dcb05063b12195c07904fe0caa1b2c02908a50cae002827d1ba50c066eb82831ddd0ace09f80f483f305940df413d818a02e46fd4081818e02f46f94079810201e40028dbd02d2395a040c0791cbe04f472c8e551c9a031404081f91cce138c04a876111021ed496a41f983f2137c72e41f9818a02543b288710ff613bc38286930d1a02b431285dd03f23972040c13d00f23964383870b0806395472680c51cc62db404a87611102203c1f08e631c9a031472f818f0e121c1438385eb0bc2323c248919e80f301e49f78079027a3c2404082b31dde001414d8dd685673a2475686b90d6218ec7868665266d020675680810eda1d9443887fb09ae13bc38286930d1a02b431285dd1e0e07e62a192da810339dc76e80c51e16138404a876710c620e43b288710f52160434087070e16100c38487050bd61cec2f08c8f185e35ac2e086db0e3e222c44287d30cd60e9c8bb832b04b901e600280810f9e01e409e808106021af435881f905660d941ba84690cca2e2a234cbf519720f145c64365810200141b281691b910d9609e807901020acc271836508ba05a400286bd0d6205541be8dbb06b62dd41e08be086cb0d9476c417b82f60f045d242b385663c0a0fcc7070e160f7c1ff81f906ca032418587bd10761da43ba445d819248f21b2c0050d521ae43588dcf1d520a3c14d8e8d0c761874774862b0c1e3652158c0051b960e9443241f987be1c140e680051bd63bac068828f09ae032475182b1247e383415f82c113ae3b5410181f90bb10c0603c8005060237847958f250e3611a47958eb50d721ac41b243018602020403c813d000a11742478de509560a6c77d44ab9d6e1ae4358863b1e5e18ac95c8c5107823692247c6bd0d6216043b7874d02aa0df222ec0051bd61dcc798430180f204f4002870b0d721ac438383ff0602378475a8f2b1e4a1c6c14d83658c763ca43158da486031c1c09e870b07fe020403c80050d721ac415983011b923adc14d863b05710c0615986b90d620c0414d83870c760ae4797862b06af4e246284301870e055424742b98b0205da159c00502d237aa158cea301760b2c91f415985822a22040c079027a1c2c35e86b10e0e100c04080a1015a056475a8ee31e5639f41f080c505623c940eb837d1c8a4d841ad8b6117220e9434282b31d99056604080ad01421c1c385813d080601e435e86b102b2075c1be874d06020ae40b0845d1cd63a14717835b06ca2e2c248835688bb0afc35e86b106fa1d3422e83e1018a4d8424a923e88bb1af4358837d1d523bac9d58365171619d41abcb750e9a05e41e087ff01162e92180c6bd0d620df4383870b08060c041ab8e6b1cda3a14717835b09550d5e3a683e1018a4d8424a8687012a1d9c43187dd0cca3af476a835b06ad0c06344939127490566383870b027a100c00281590f06373a0c0c66f1e610206383870b027a100c03c870501023b8c73e83e1018a06041588f252556135418042b19cfa3cac38293c30e36025464c8bf90ec2) (q (ReplayFast.packedGroup 6 0x498407985928fa30b0410787d0891f123c12f4879836e1c62438c2df0e3121be2d5871890db06fc2d6809090d30bc418d4867876e0d2a432c5a50999063e1ad8adf031d1cb6118872d0ef9218e20c844c87ef0fec1fb871890c31acc24b485f865e0d2a42dc4d92285216626d92ea90af01640ea80b290a700bc23e84c100c221469c3807c90970afc18d4847816e4cf2422c5a90e3120f60ec88188f53083c15787a9046520ee2058464907307a403e932b0f2520d620c8450905b00bc0cc82b09057097c0058466904713bc3f6481985fe469a40bc7710eb120360338e7909f1201e91581e8900b0c841d34803898201f23ffc33f0f821f941f147fb826e1fe68d586868feb0b8438c47f1a5d649a23f6c2ff0d291fae0ca812e8fc304dc9d3817e8fbf042403186868fbb0d5439a47db9562491a3ecced300c11f4e20584668fa34ce415747cf8c3211423e6c7610d491f1e76980668f7b4e7403044198832105c36247b180be2acc9c247af85fe0f6a3d6c7c90f7d1ea63b987b286f702ec01c82cb24510dce1b986b706f51e9697b8466830303240c047a181724c623cec4df1ae11e6e06193c48f2f136c9d6478f81ba4e523c6c00523211e2643c886c8f0b21e4428478390f220aa3c0c8790f991de644287888c4721c4311477590e2215a3b9c8710f391dc643887708c3f220430f476f910220123b6c7ed0fd51dae3f687d88ed31fb43e347678fda1e3a3b2c84710891d8e42388348ec3211c416475d908e208a3adc8470f191d5e43388528e9b219c401473d90ce212a344c8890d111cee3f0885a8e731f8441e47378fc2205a399c7e10fe91cbe41d88588e5b20ec3d0451190c61442395c86310711c6e43187968c43220c310470391061fc2354c8830f351a9643786a48d1321a4352467f90be19fa288c8190a21003639e800c8d0f1cdc00646238e660032310c72f0019187e395800c856302fc158461d80e646fa253c075094d024603780908b371b2430e434f8d9a0d3a1a8c6cd06a112a603a84a8895b01d4256427380b609ca15ec07305790ade03982b6856b01cc15a45958e0a16522cbc7050b2d166638285988b271c142c9414980b20522047c06f011d0236037808c8a831b2431144af8d92187a255c6c90c41127e3658540869b1b341a643538d9a0d4a1a5c6cd0695125e3638702831b01c40c6418b80e2062a0c8c0710321124e382859a81031234040449180b645ca234c0051bc910160028de087fb00146ee43f9800a373a1f7c0051b910f2e0028dba860300146db42f5800a36f215dc0051bad0ae62fe841e85634e2c02f417d81ba065c0be41bd81824cc20ddc1bd0e2e06ea0f8c3b505c5069e06283e1060d064e0c7937303cd063e1ad938483031ebc26d85e10ec222040bdc80f09f905de2ec85db0a3216620b4c83b0fbd0256202871107f9020603c86bd0d62020490e83ee810301e40408cb51cae01e40408cb505e20f7413180af0d721ac404a82990d26069a04ac07905e20f740ec8cb50795020603c82f10d7a1ac40b4837903aa0f640408313156902060bd80790d6205a4935870b0e121ae404a81c10102063c0c081f10c860f5c0bb8c5502f229920c0c18f05e21ae4358828b05320aec31d83d705723adc7678e091d3e3cbc163862b2619025635886bd06f212bc03c81d52521020603c86b124d61c2c38487050d72070404081f10c860f5c96c866f1d4a39b46fc8ecb033218c45228491099e289a040c70900f249ac17886b10d7a05a41bc81d507b21c1c0408e4d1cc6394c6f884cf0bd6178425b8c0705560c4c550408180f249ac17886b10d7a05a41bc81d507b2020405280951cda19bc3499234812b1c2c38481c10e0a02542c088a9122a06646fc82ab0626230a04ac0a50d260602040c07924d605ec06986b10d7a05a41bc81d524920bc405984d503263a046f98581010239ec04a84b7081e1dac24c81f38fc220320c9c07902f60bc435886bd02d20de40ea83550d72064c14c82bb034f18ec0bb83d683270bc41ec85811d6e382405c92c882f7098c0b4d32900f105863aa815991021e0209ed24d04c901e60b08ef700f2056409e816b034d04f60b08eef00f205640b0826302e61af4358921d06ee063c383870b07fe1d3424a813d271e09e476c8e75018a0f84953923e827b01e40b986bd0d6248740b08377031e1c1c0ac870b07fe1d3424a826300e20ac409e8169015a05ec76c81651cea49fc06283e1247e02545b08765055621c470b877905b105ee90e8e2f1c7203149614169a43a0ac403887050326036471e8135256a1db20b0c15900f2487400281611bc23c247718e4505060a3c75a8e9b06b6083412e87ad10761d740b481c72516498c702819501760b2c01c807a82d301e40ac8161000a37841418eb5051e3a6c1068f09243a39141ad825d0f4a22043da86bd0d620df47718173031e1c2c38384031cfa03141f08b61060e0aac15f872d1d99058617a828305360a3c0b4813d1d5a39dc76e8f0d1d2603141068161244202b405781d31e1607cc1e386250c561a5c7444161841a05cc0c780d901ce388401e8161078e097c249848e82c318b4783413d8e0e1c2c201921d0d7a1ac41be82f502e6063c3a68495092e12441808469015a026c09e8e711cd639a41ad87db27821eb441d87690e72) (ReplayFast.packedGroup 6 0x200c0b08e808fb313e43ec88129d0b10542534e8181ba066c0bf458d8b1a487a73ec5a10946230a73dc0df032e1f825b2cb650df506be0d78cf28fcf207c3f34e778cea2e8a73acd090cfa2b52738c6751a09338e33a8ce29cdb19d451547d78fae1d8c2c24e6b8da61bd2734c6ef0d89399e39391ae9cc7050c37783d691531a6c34e88a89cbf169c2f54dd78706375a1ebc5190ab90bfe1eb82ff0d1d39761ce8e508cab17ec32a4ca38b3646e40298ca29cb70ccc08c8350888316d42c142e78772022c1734433886611040154e5987860f9272ad1411f8611cc8a44e538dca394639284969c9b393444d4e4f80de01cc12882e89c9b01bc039831304860b92723c24306a53916037807103fa06ea720c8270a9d195632a91b89c7b0ebc1a54e3585964052716c07500de133a710c0a5014201d403886b50bb6124a70dc7f905b1385e10384069c2b1a943ae852893d716b426748bb8cfa22ea4d4d033205a06647f848c790ea1f0419648c1918e23024cad36d0681231e33a88c69313091c17248d1876601bc03888d089c7138c789495d878a461a481c8750f82366a468c5a70406070245ec6450b3522ee33b895c916b141429548b18f8a1d748fe48a98a5622961a088838ed220920aac06f00e60ba20a5c0a10296007c0a4856b1359053e1da8882829701cc48e8e2b029622d405280a300ea01c434988a51152053c33286672129053e03881552062053c84f415580e201bc803819d211a055484f48a992060f144d448a58142007c0a4891d1c56052c45a807500e205e44528989078a23ea452c5190ab2124a44cc4df13d5052e44c814b114a0c4c44d48a58e2e01bc03982e71137269433b88ca912b0c4c17347cb932a19cc4d2414b913224740a587cb11e5220e12182e88f971c5c03780731c2a22f417382e9060608a41f187e50f82366c12188d08297226438b8e2b123a04c40378073064e1b5c0a5889b06c61f2c3c093790fce45dc1f18303058a0b9c44a414b8142028c1e98e2b123a007c0a4809700ea01bc452814b11060824454814f1c3601c484c48a980de01c44588e208297052c45448a58dae0c9c0988e409133385c0ae815702a238ac48e88a51c8e2262452c91d0142007c0a488bb1c2e05740ab81510ac638ac0988e47114922ee0ae81511c5624740988e2d1c6a226449683c5117538d648e815102ba385c0ab8e469c5b0c7419383211776234270bc01f0142052471e891d026223ec1938e35125b1b5c72248b19c2e40d40cd900a9153247471588a911f61b5c19381310146028403783d3125a0efc71683631c2e0ea49bc87ca914b1b5c19388a5113614141df83630f964de443591770cd222c2725d1cb1119388671090889c87390c1b14e4782f201bc0389087200206748164e4586c61be4721c74510fd39060bc83a923961f525e8c6cd17a1385633b89028297052c0a78e2b11f622a470a892c9c7f16d42c24e3d80ea01c471cc5190b3138d61e289889c6700bc0309387276538c60fe84009c5f01bc03885a703fe0702716c6d7064e0efc8ed4e2b80de01c40a881570375389e3c4888c9aeb0ec46ba4e258e2e101a710d02f033a400a70bc19703323fca70ac06f1c2e385470dd01d0332431270bc071213238561df89258786249234fc04d01211a6634c869f0a990b463e082d10689088e11182250d89384e41888410bc538462f485da9c1f138c207863108d9383606f93049c1308341184e0582420d4a701c6d90e3d37ee06a81cd016537e63268cda92b719ec6cf494f8c96191c66b4887910e21ca4a0c94f1282109c4ad494f8852108c4a74df796ca45f25accb590b0926d60f9800c88d7136423b89b508d537ce39187189be339e427d4def80e60bdc0594ded81b6037c7f24deb81e2487a6f2c6011bc31bb436241cf841e0b0415740ed839e03b40a44ddda57a04ea6ebc32f076e0d326e9c1d105ee0f4a6e7d1c30fcd372e1e292149b9316b404581c49b8b0bc41ee4dc189de464a1ccc399069936f68c0871c9b7707742f14d798a0635e26dbc5b917b636ce2f18dad8eca22426bccbdb0a56207c4464d758626101a6b8c11d069935ae121834a9acb04941c9834c9a871c9438c4d3d8a321652679c0e7031533a62108528997313bc34a4cb581160baa22ac65d0b35112e225801708a932ae02684c7194710542264c998d8212aa649c5b50bc531662818c4f874614a261dc513093d30ce1288350985f0e4c1a94c238286304e377855c97f71bbc1bb4bf98b72178a5fac3af04960d4a5f9c31f07860d8a5e8c3af0e312efe197834e97770ebc1a64bb9888612aa5d7c7d523860cb25d2c6ef02860dda5d0c5af0b292e7e1018400973717fc0154b998a0a2e468f28832971710f42694b8385ee0f625bec84110860e8c43b852b0d361be25bcc5ff0bfa00aa5b9d20d0a512db6364871896d71b5437c8b65a6860f925b0c12b06a12b7e08181a295a30c841d64abb84360ada1ffc31307fd2ad60f181a0956321dc37c4a998a0a1622545c2f715d92a2627192ea950701bc06680b294bf16842cc4a45809a023a513cc4303d610548ce49eb881e11e44eb44bb817612ec01d85c293c7169c0e249d788ce26d67148060922b010c04748c38b9e14642c94889839e03b40c5488581e2062a441c5190b3a17242c948818316)))) (q (q (ReplayFast.packedGroup 6 0x59c8a24ef79dee1bea711c30100ae059c7dd4ddd9d9e262a1ddc8750f82474a180cecf1316377402b8f590902416c0618ec51c46416402d904106023b3c237801d001e17a42f285e7206e15b43e78451077640f277bc8751d7b0e8c2984ddd88ee37721ddc7190c0e00cc10693dd0e961d3c354871b046a08cc0f481ed06760afc0ca83df0775377602b8ebd0a86016c7a780591e923d4c05480a709b205b47a580c7102e377496f8f5488270a5c7a84217842e0854344435f8c624b74980846d0012104c208873506be0d6476cc6f50d1221ca75ec0571ea63af4766c16d1e953af602b805b1e9e3d6c02c8f491b6a3d4c180846f003a003c76685e50bce15dc2b68ec51d7a136423a8471018e11443e786171e9a1c641068efb1ebe18c477b86430dda3b647aa835b02793bee02b80591d8a15b42378ebd003a003c22880c708e211d426c85771e923bec22f86571ded3bee340805700b63d3c02c8f4912f6205c8c3897c9def267c4b489750a8e152c29687430de93b3602b8ecd1eb53b3e2ef83389d3717ec2cd49af8d9a3a6a3efc8b703c624e2320c7c1068918f632086b30c791f3e00e800f0f9d06be05381ae867311bc767825b00b6016402b801d0032003c00d84f702661f7c7798fbb21fe41cc8a284811d82451c4d7904b0a7a15ec22885430aae154c30386170c321b14871803327ba08343a4874b24ae1aa409d823506aa0cec19c49af8fbe04cc27984f7253a015c9988fba8fbf04cc02c87df1dee42023efc9af0266059c05580a70fbe176c82c47df935e11bc12d84f709ea04cc3ef857b0a4a05b423e80a701320064007803101b63bdc869915f0a6614e4401902b1df606540cb808f2156131c2c9818c9df700c408480630e9e4f740de90ef051244c2401c19d10053bde4d78ecc9deb3bd4845819b20193bd60ce8197200922be4558673115d3bbe3a191b4935f150c3ef847d026613cc27b846f00b2007400781670ac626bc2288eee935f26bc2a1847d00b23bbe7628eef20fd26be2a1848100b226bc841905b1ddf00c406d8ab9026d21c62658870935f1864975874927ba4cc481e49818da21c7240bc35b1bb91f7e09980571fae13cc27b80ab014e059c7ac87df0a86176a3efc05700b23db406d93048a13022c269413389e613dc12d847508ee11c44d586fb10ea21cc1d19181026625ac8da85290d361424283930500b6016402b8f65135e1c7431892af08d9115e02c805702e104ce4c0881709ea257c2d485251302096c4d5847108ee016402b856302ce05b44bc87df08860e6c1ca8297071a24d4472890502663d9c18f892d07c23d82099c25b071a24141cd893508ae26ac23a86fb10fe1db443a87c108ee016c02b81331f0a0d6c1f247df8156029c02b8fd1093e144c2ea413393260e6c1ca838d126a239448281e3063e04cc1a0833f007a08ac3ef4eeb841a0f1a75dc9930cf623224c0c25b135611d437d8875074611dc02b8ebb1f82260405580a70ac6176a4c0c47109e613d4237825b0af625ac2a185291dd614144c04eeb88ea11dc02b81671eba3ab475d8eeb02da2542775c57d01b639ec09b8f810eee163c7418ee31fb93ba66a386fa9dcb0f049024ee3881e1262770c0a70032487a76ec12f02e13b6605480a707d70fac1ed4ecf8156029c02b87050bb211a2765c7c1067d231e46386fa9b7736ec79d819b1ee536ee0ce81971e71205e23b847100ae3ee429e864504b626ac37d887d0eca016402b8dbb02e1200e03e88170211096e12d87011d9e15cc2378057003a003c7658fbb10063b02765c46f00ae0074007847708e23b2a76acec11f753b3e12d866112a53b1e02b8fbb08ea3f0275ec0571eba11d47ac49d78016000c4eb4ead80b2015c7b884751ed9254602b8f9508ea3e3a12dc25b1d7602ac053856b0bb5096e12d80ab0152029c1d08ead07b615e44ac8ebd124e0f0c2b585db226d252e0ee817084b70e742b9872504b6125c3728eb51d76252c4a891449d7b15e447a495180b63af4881494b8af2254212dc6590cc2254c12d856b01ee252a4a0c50323f5096e330825b003a003c4a08ec508a2194c2b5894b92d6266c4bc850323f647148fe494184b6016402b894b128615ac0b8894703ba479a1c2c9430206227212dc659128200c4763805700b205c40fe856b0af2030c766914520ea11dc06d894300c2251c44e89510e921184081861f11aa096c1c288f49d9b02ac05385da9d8f15ac05580a700b6176c88149418cc21c9436380ab014e016402b801d001e3b1c4a1856b02e207f444e810311aa0ebc1cc86bd0cba11447df8fb90baa47444a04ec780ae00740078ec71d97200c7dc4ec780ae11c47dd4ec59d8a11dc23e90549d8b015c7ac84711ead3b0623b847d22793af6316914c87171ba41c58e509d77015c75d916d09023f5a75dc47708ea3f7a1c2c6e9070a3a1a3ffc31f0ffd3ade9f583089d6b02ac05386e70bb53ace1e1910a9b7b36f441f4eaf92620f0c4d14ead8152029c02d805906e61ba472883d89d570f0c8ee8ea987c63a963b688929b930ee46e44ea38f820d0274fc10926b2017a74dc3b723153a4e2d187189d23153c8e285289d1b0944744cc9906953a1e02d8059065e0de2740c5fb0c7d200e32e84508f9b1b7c3e691fa8fef1d3c3fe84770fed058605e819b0b02) (q (ReplayFast.packedGroup 6 0x241a03fc1610302016402b81bd1ed2036c26c8ec70266152447e8fb3125e14e42588057037a11bc0c080591ed2036c0b084d908e23ee4099854911fa3ecc76787770be24cac77d8ec700b63e8c6e88263015202644c787cf1f360834310840f1f7a131426383f71e7e02f4425807e931f015c02c8f6901b6016c7d180a70132149408481950ada08241f9856306e63edc1ad88f88a73015c0de846f030201647b480db02c213642388fb90266152447e8fb31d9e1ddc2f88efb1d8e3744131801d001e113422785250a7218641fb8f9b007a04240ca856d233523f602b80591ed2032498241339df606f402b816108ea016c02c8fbf0bd204cc12d898f1dea23f41b983bd1d3d3bd612d898f00ae01647b4805b1f460d6c74f4ecf9df606f402b816108ea060402c8f6901b6016c7d18e011d323efc2f4813304b6263c74fc887132124be01e828d1f3506f623b816182c23b3c76081611d9e06f42409146837b06040b080310186496c7678161037a030c49785e910b24512497c1611d9e0604061892f228a136c74f8f1522513a7e76781610302016483980db08de00c40de80c3125e451426d8ef5014e02641f98209032a3c6c09b85431e42149474f4f21803a003c228865d0af53c6e0b08ecf08de0604018805920e6030c06d8777235617c43a7810927ba14943e790e29deb0164839805b21fe4b5c89a492f9d9e06f402c90730c8a016c87f85af04b60ce44c78ef5125e0ef41ad837311f924be89481dd226a0fcc49783e726861bea77acecf08de06f402d80ab014e015c181829d0f9e158c708407b859601ea767c16d03791dfe23e848122c106f60b0877f219206f48608481052e43523bdc525089906f60c0877f02c2029c00c8ef5032a3b3c0c081610efe3bd40ca81bd0ea24ac40608099001e1dec0464ef580b2419406d81bd0e961aa42f880310212149402d90b508de02a400e800f003611f42408f0321aa1f3c22890b10c0e083411982bf05820adc85e477f8bce058477a8181017e00c43bf45e78bbe179a77ac019032a029c0c0816108fa12040c58ef49e2f007400785a10a72113277ac197032a02fc04c800f1dea426c85290ad011e131c854829709ae425c78ad29d03793c361e088869df7060407b84569d9f062c77a45e78bc20ce21f5c19d017201f20b0c0571df63eec0c0846f0156029c04c801d0032003c2b6816d0bce0fac2f2859d0b4a169c7eb818d089a129c0478f7f1f9a3f547a1803f02c1179e0c080571f763bec0b68f8f018e01647b685df01b6016c7d485e71fae136c76781e90f2a4aec16c8e0106aa3c32767cefb00ae177c0c08099001e06540ce8f43011e12c47674f0d9e1a3f1a767c0c70e7d0fae0c080571f763bec2ef8f8f018e0fac6ed83fd0e310fae02b80591eda036c02d8fa90152029c76781e90f2a4aec16c8e0106aa0fac7e34ecf814e015c00c8195032e3b3a41cc19d1071200e01b80b910053c4e8dc8f078d7e127a77dc0571f7605b47c78ddd9bba17844c54ee180ae3e342388f8e9d9b015c7668fcd08f63f62766c4750f1b11c47e9430188e23ed20c0c3010302015c3c68fbb1d8b11c47dc497f80b2015c2388f6a8f1b06040b38ec48d7716bc05580a700b2015c00e80190d761ac438283cb079248842ae85490f1a25c23f5c019001e15b4097430188fa0c023bfc80700bd104e165807e8603060423b913d02ce41520d7c5c10e721dfa0c0c46f003a003c209844d0a7a06040d7830100b2015c2b6856302da11dc7a48efb1e95104e0d781670825171602d8057018e3e12209c301030213940d7805708ee11d47ae85c500ae12c439f80c908251cfe39f84fc8b8b17847664181835e0c042e280571eb2120482d84db08de0074007816d206e06042278619254640f20c0c4b103021faa40bc20d04b91fae14b90468b8b059c0d7435f855645da11ac7430df506be02b81af0a7a3d4c23b904a835f0c0411a84e508de25fc02b85af00b6016423b84751d8e3d4c7d18f6902c615247c480c70bc206bc2f586ff0aca205c4bd8f0712f906be02b826300b23da42a4805b1f4613943f589731dc21c640d7856b1ef2205c4c780df06be04dc8c3877f0e721712770c05700b23da402d8fa30dfe263c1af8817230e264211ac3012096058c86485e100ae3eec11a90c892ff11bc180801d001e14e422685a50b4213147708f1308ee412c8a1909b0b02058c4bf85e121913c4e02b801d001e14e422685a11dc213142d28f531f7a3de42c0816312fe17847c44f118d861adc2ae4f0f8e8614a2786c0a9014e1c9c1ed4f0b89ca152406092eb260a1d249124f0786be461a77dc5e10a9225ca443c88717b93b3e0c58f7e87f30b2c966408180ae02041fc4e238dae4c4c8e947eb803a003c36586c908a10c063f5830100ae388c0b38fbe9c470c046ee87eb1c4611d402c80570bd217942f381670ada098c7b48dd11f121c640d78f7901be11c402b8fb908de016c7d18fc10f9e3e6c10680c700b23da426c930508be0f1a040c0ab00b6015c00e83c901021012711ce230fd737741808ecf1df617a478381670ada3b0411ac01d001e11bc2288607017e016c00c84770902451c87f87cf21c600cc10693dd0e961d3c354871b046a07a419d87ea9e134db41964f0782ce3c1623b90c89e0711dc8684efb88ee) (ReplayFast.packedGroup 6 0x43be025808e909f0c7c877484d909a213c3b4875d22620d0a8b6c30305c544f6137863ea02b22a480a50078786401a895d12b1b0219e467b51318d4614ba895c6750ce633d2877c229067d434635991b8a17f47c429750bd885246d285ac645110d42c612382e2962f0c7c58b441b883603cc10f81eaa15b21d441891709e9b0ec47a64f919f221be2855cf97230d42a690086faa14b193450f509f8bc6425e8dd86f4a12b16e469d508d8faa422e3688ab0a11333743398cd69e8f3d1c6d4508383c641961df8df6a0b700344ac5055801a255a493c00d124d41360f19047878637da80ec0ad015e4072820c1d107b140f60b98ad0a06f141481ac08b16e61bea627cc4f0fc940c63398d9e9be71b1c6f9451b8a3600aa817d38d0df140b636e83c30e3d107620e81ea96e716b443a83a316e53b662f986d31db140ae1e08bdd239a2012112c32d24022f7210dc2250436166a80ec2bd005207aa80ac6f91c1321d43e083a31c114036441852aa0172c5c37d50078f86474a802c65d1e51400e3808f889e430c4c7904fd5a17e17848954fb58d06336a7d7c1f5073e10027d2c6831b113e863418d2c9f2f1a0c5aa4f918c8221d26e7c1031b9d3e3629484710a993dfe2828f7f15313e1e8c08bda9eff473c2944f71877a221a6e7c1e323a6373c1f44f6781924a927b2c3e926861bda7a5c5031e953d8635387189e8b140c7a24f5fa42e14c200dc01b01520af26a1c6c71a853d7622f86329eb30f046144f578f0615327aac10323f93d4621391b49e9f1d7443e8bdc9e9b0c4c1754f4b82063d127a4c6570b353d1e3398d9c9e8b1b5490c4f438ce6353a3f3c7e723f90eee1dd917c9e7b111c12984aa9e7729a40818d349e73071c0594f358c5a1a3a798c24709553cbe1c483729e3f0f0478f4f2b801a2352794c2470a813c96123859a9e43091c1754f1ba06617848264f15801a22724a1c00d12853c3e0f1819e9df7196c31e4ef59d5a32c2770c10303c640ca767c1e3196d3b1e7278a649d5b19cc6524e9f838e0822746c31505d5393e3398a589c4319cc6c14e118ce6349a707cb550d062d72704d1f10a5537e65a7867316ad1f6606187d89b971b746e5407b818a01ea19cc0b906711fde06187f688d7030c235479d81861e7248ac6d512291dce0378772882700e42094ddd806638226ebc6471bf136ee0e68e1090a702f44294d71818a4b5230ec4d70c391a2e0e9868a9acb0edc6b843eb806e0faa284c5ad0a112fd63738e208fbb0ebc6b247af8786477235dc1d90f5d11a61c88bf4880b02dc9d943cb8e0a06440139261015e07ac0e88078810302a400c80a72442016402b83cb05ea037c1fe801d0e0a02ac0f5840509be020402d86bb08d217742a1807925da4cb43ee83dc8b1b074c2c64da7876a393a66cc11d1bad33561018e5e95670de44c7c6c10c7d25fe361837892e72acc03049698582069a4a8c04f025d253e4978d970cf23422497c6750ce633fa48ac5030aa120e636f86d50db6369a40cc4770efd1f3e66c894f19a91636079858c8ee7015c06588188e8f032c48a47418a26165239fc60300551a3e36892270e39187620684b309310886110861c8d1b010423d861108591a2e275858f0bb1179e1da8e8c8433086413945398d1a02c434745238c5a183c106864f10aa06f6943825e82f719f427d4161809a023203fc63104bd003602c8057001a01fc0b0817b08ee05b47b041818b5a07120bdc17b1bb901ee0ce807a82f700340de807f02c2179c0bd818086031d643b9823282f73ab423785df00b2015c00e800f02da15b42b28f61089a1f3c2588f6300ae016402d8f65041a00f426c817b250e0c04291417b818e05ea291d28704be189429c861f072a03f429145e788ee25fa2e2c5a9093d123e35686a70ab9116e282852888b31d1c38e4339806e20e2180c45904bd00360b0818100fe06f423a84d902da016c02b800d0b8a3e147d785e706020a5c7d0430180ae016c0b68f8501b602a4053805b00ae116c95681ed06aa0f7c1f083db1f4900360c0816100fe06f4180892f08de05b406d8057067215b43458f9112a2003420787cf08be3e0c01e820d091d1a2e2378301003a003c19c856d089a12c40b085df018e136439f433982c2060403f81bd060224bc26c816d01b60ce42a18563001a031c982446d8e821bea006c46f09b2036c05580a900ae3e444a8840f0f9e3e0c01e820d001a2004707846d27b63e5a19cc1610302136406d8ddd12d20ce427b868a92d301fc0b681bd02c2015c05580a712e615242ed8f92925f25a418084b1098e24bc6dd8181006e06f403f816d017a0a5c4c789509b7706f403f816100ae11d414b8f46925f0c0426384b1037a01fc0b681610302015c6dd8f871e7613644a880c9006e015c2e182cb125d36ee18084c7096206f403f816d0302036c0b080a700ae006474f8f3d09b2031c2f388fd08b615240f48f45032a36ec0c6c58f03193a7e0c080370172263e2f3883892d302ac00e84a8925f0a447c148fd818a4c12180c057037a23f40b0830100fe05b477080c50302029c00c84710bce24bc0f48195032e062c7be492f81b6116e3ca879125764bac22d813691fb06f403f82971d99212e3648e668c431bec2828f0e8a73259c22f89688a47236c22f88e287ef148c3624133871a))) (q (ReplayFast.packedGroup 6 0x19d4686430f85d60ba418782bca79f16d48ee53cb80de01d426853c980e201d42cc53c7828a0de21bec37704ee0df29e2c13f06f14f0e1e087c2a783110c8dc53bd871a156a9dcc0cb01214ede2fe84392371230e2d188c2a76b15042cd85fd08994ece36086b306ed4ec62ff823d04ce089a9d7c16d02d60a8a9d6c37906ee09ac1ec53278da24c9a4f1c3b30406278a99ec1d907b1230e99e85991186074c05953ab8bfe08fc2cd421b84360af26a5c1c7243d35066a58d411ad14e569ca8cba9ab3072c0dd4839907235626f2c32f1bc94ea62e48d3c952319d454853a785820f8a88dc4390a2a127a86cc69d0e4138d688d8e3521b14e6603a9398a7431c149d053a587820ea29d0d3391cd14e7e35a863ea66f061c99b4e698a3239a29cec1770b2d4e6e1de9186a733105401544ad895a17f420a84aaa72f036c09b524b85ee0af21e4c029004a1c1490f924b015e0f2403c47c38f860cfa983c09b260d15fe9bc886b0afe0ea2993c839264d2fce36e8bf2a72b317c1df8be2a7270f041f25391865e39a2981c4a509993c167828f88843f168c2908187043e4ae42cc421f8b464cf42ca84a9030e087a90ad303242a346a3d6d1970f5a2fca9c6c1850b29390e3688e4323dd4db637693390d894d569aa936c96c70f045b15389806201822a9c47509023eea10ec5530aae087208ac11500554dde198833300554ce619a93768ab7016c05493388aab156c2aa86c4a6ef0cdc01551858da2461222cc6d108b14dce8818fbf20ea4a84866536d97ee0f145c74d418b7235024c8c5d31322176a9b4ce5b06a20cc40154991830a07bc0df49879322261c2d8897ca6cf1bbc28e83370d89483e377920ea6cb30846cd8b36a6c7022c4f5536182860dca9aec11d06a5308e611857a96d30f041e18b68a6b30f041d3535797ce0f145bf535587860f045bb5351828e304a9a7c781111937ce2d38df281d303a407586c4a69b072c1ec53458382058c0e153418b5a134299ec5a30b25245e48b85b912254cee4818bdca673016405383d906e54cde29085949ab31b4c6ac51a98772022c83fc24705d1289e8d18a27094246a27b5cf6b08ee41fa99ac6d10daa357a998c6d10dae2f82996c0ed037d4ca63238b54a64f1b646ab532584520a72991c26706f14c863248da2a63f4a4437a53198a0a140c69f4bd18e4e2f42988d2ef06954c3e1e183e2a61b2b6c1168b5aa6171b6c3db871c96b31b6c2de850b16b21c72983c09f0bb94c0e282850b1a294bee309845a954f19e455352f98b6a484a97bc48505414ad637586c50e7f180439f46038c064ad2918d23100554bd621a849e8f6f1edc2a7508b97b6422c4464e419c8221ca977c23b049200aa976c6ed04de4ace300863e9b331bbc9594acd959a19dc6cc4ad58cf619cc56a4ad78cf619cc56b51db8dae476a6c0c8830a5d2b0e5618d808b8337fc39585c0a5cf1b6c28585bd16b21c82043c08703013e967d28d90a5cb05cc0df4db39b661c82920c39d248148e691c86770ce62b2a6decdbd0bc54b8e2da85b91a7d4b863d791d7232d4b7e213845a8bab13ac2ea52db8b62178a627c503189d4b6604f85daa30b461437c52d589de1752969c00d12a54b462758c42a59f092c25752c9809a070a961c3a1092d397632e8e5ca57f05b49f152b989d612a295bc6eb0c7d4ad6134863ea5670e34907521787122e92594c6d7242e116a537ca6f165148de00a80290899378636485fb1bc138fe2828e3e95432a8491b52af849a1502955c31d20154a9e21b84aaa53b34bc33b8aaca53707f404a52998b5a021c22384d2a52b0c7c36b8360a5231b4436b86d317ad4a3e2ff823d09554a2e31f863904da1a4a941c4010512100a940c1cb037d49fe04f85d4a4f701c403781c2a4ef17fc113526f823e127a547c109151e07a2934c65f2371499e20a84a895bb36ac33b8adca4c7110c73ace750cea19dc551525d9aee19dc55e525b9b52342e33b8ada954b2a9468552558cee2a02929c1dd012947fe08f91fea49b1bb413785fb0cae18ea8d3c6ed234d49262de8980954319dc33a8aa09d5340b41e18ea8a48b05cc2c452418cb2394a91fc6f314ca44c46d4523d882a12b291ccd970cf62b52854d0a9068948de67b867d158942562da9094a46b0f0c5ed523384fe18f2918c6ed0c061b126a5c5bd0b6a352a917c31f13293d960f18f64a45316f46a252279a8e1be2912c5ff047a166a683c6d10da6341a911c6eb0d892e7633a8b9ca4330f0c3ff51bb860646ea90ac5031a8142b685686f4a3ff07f40e251f1884e14a28f4c05308a1479e33b8a72a3cb1a0c36c871ca3b70c7c43591fea00f078c80351d58d4e1aac31c48a5914a14c28e8c5b90e393d7618f86e10d1134962f986831eb92e6e2a0859b088e2e6a555caab23a219ec69251d18cee2aae55486731555472e0f183e89f1b1d843ae86db0a0616e47c651c58dda0de28dfc2290b354036281900d23a544f62fd8b4d8dda44f24dfcb4d0ce626fa5a6cb4d14ad46761168b17962e45f24dfc67b137d2d3633b89ba958719dc5614a77a33a29dc33d8b4ca37707741f451af871e125a8d3c26f24b14676339867714e9465e18f833e954b19d433b8aa494df19dc33a8a6ea32313b4059517381ee4052685cad70cfa342a594ca770cfa2ca2898c1032029) (q (ReplayFast.packedGroup 6 0xda48858fc9254241f2476c05b00b20ef446ac38d06e51e763ce88d51216484c1e088ec91ab1e7446a86cf0df21a64439918110ea0e8c00680570f5e25642b8896f236a108432d848a929321fc3b6892983ca03241f4450f81b6143c2a748d58de61a642a186f0919f0c0c14e479d887624d2352c873104e21d41d1805b00ae15c449491fd0a0646d407e854f0a9a102c1ad88d51f591a6621d86990d4a1e743d2c569124d1e7634c843b0d4a1b3c37c887323020034a0087af0f1315a44ac46a58d9e1be44399181125623e43d7897c8d331bb4377860b12ea116434189768c171bbc4be444189ce08343d2443b8f124ffc21d88cf13161104367860b0d321e7437c887507460e6c05580a70bb6016c02c907522060d6c90989868d33182c36786ed071225941de921312fa25bc4d189230a064444190881b0eba1a94413887d0d32189c37a479d921623dc7ad88f88c17182c2b880ab014e176c4c586f30d9e016c02b905b001a1be4909894910ea21cc1de850b1062209c4b291710a9e153437888f50c4a0d6c3ce8fac8f131e24006857112a53f869bc8544932f029c02c805700320e240c581fd023e05c23c4c99702e64ffc053843b119e262c22086cf00b2015c00c87891fc20e244b283bd0e42062c44581fd26f205c42a280f7122635e44884fe192d625e47adc6f30de218941ef86cf0df2140c43a887310fa0e8c8c088270eca3e348fe91b5130215342f181030816139c7ad47898de60f7c367897d12de140c3c489650de2416c312846f0df2489c43a88730746209c8fe91b50a9a040c20584d91eb7031c0f3929308cd1e2628186cf077a48b437689a312460c842a287d510ee1e0c3c486f50c4e15324cbc0ab27fe029c2ed86b5003a165424985a10951261e888897c92cb016c02c8f2e922f015c7eb86311fc122e608191d281c3038406d852a8c1700342b889468a8b0c841d4443b92ca233c4c5844127fe25c421d897d001a504448b83210afa1b3c02c80570df2265443a80f701b64e5c4c393790eee229c94281fd02fe05c49ad838911f110ee4b28545131616e422093ff12e2233c36786b30d6a00348bf941110ea1f041d189230642366c196886b045203dc7ad88b90b4610ec4b791b50842182c25589969eb7040c2b8896e92cb0e6c7ad443b893e10ec21f89650cf2265a7adcf5b0882262c8bf887507464ffc00694110b72233c88ac5712223016402b896f23fa03dc081817103fa22e27add3ff0882233c7ad88f90dda25d44be838900b60164839906b0c5a4e6a7adc97d063e24b41e28916930f040c2b8896691c7140c2a648d590ea21cc43e83a30eca46d42f18035017e01843a4861f065217dc34448cf8882262c9ff88db0156029c2ed88eb0b72235402d911500b24204909914506b60e2446748d593164ffc46d88eb0b7202ac05385db08821bcc02d805900ae238c7d6906d11aa446434784e700b6016483680571f5a236c79593fb090a0e2488886f10186189498d48d591b6151c379864508f2235446d88eb0b7215c44c388d691c71b3c02d8f3511c61bb44678f170a8e3d6c322863d210b1a0422c4f5b80b2421432d8f2a9e6b18c479a4f17a4260d6c720917e9d9b01641ad907488834ffc4c5844111d2236c12d85b911d5258e02c805701ee040c0b881fd116d1bf605f81e7245601822b7d1ed1f5911069ff856f0dfa25ec4b6850313160f7c36780ab014e016c02b8019001e176c4d9940f1d9a26142bd846f130e12144b1871d1e2e210442183a310621e0c8fe84410a9e153408284df1eb63eb482bc0c32475258e281805900ae222c44883a310621d9429491fd1c7e11042f180f7020605cc25981dd116e258c0b883b30b5a4afa7adc6cf0e421c741ad8631120e1bb44cf4ecd931615bc37e89b327fe503c05580a70bb625ec4b6850307be1b3c02c80570032003c2bd8987090a3b34390871d1e2e21041d191fd01ee040c45b81fd123e05c41e28389120d3c5e2f184dd018e37fc975871b0e92079c0ca8103025e3d6c8f690569d9b016402b888b11224de41d1876523fa178c07b810303ba05c445b83890766168c0df8907123e3ad60b9935a930f015c4c3888b07464ea429449878d9e016c02c87210e3a0ef4340863d1e5e1bc237ed3ff04b63ad439286fd0af225c435386b513165044a068f1710323b324b8c98b130e16e42da89708adf4ffc4c5800d12ae096c2b79411928e16e44ac540da81a16524abc00d0ae2255aa07c9b30b7225eaa06c081014e006438c83b30315502e47c85b9121550269bc83a6a80f16d44a45405820614c2a01c56920a950062b488f4a7ff00342b48952a7fb1bb41c08e86a7f7016c87f854922054fe611490a8a7ef016c02c86c10d660de29fac3210d114fbe7d186311f754e6e02d805920e60dcc318939aa7d7167c38c53e7864e0efc1b053e59e0e12aa9f1c5491f8d4ea6210848a8447088c15e4f2187623c827d7c7251f5d01ee01b807a8fef13643fb534181164d029aec3b726b94bb632d92ec99ab1c9c66a477383b21dca209c0bb08254dd62ce93a8a66f168c99b485b89ae216a3d2c6310f4a01fa8f6c47d26e93b263fb8477235604dc00480011d91011602291eca7c3091c74d4d6b876a35aa9efd1b9244a10ca9ebc10306594f561da8718a7a7014422653d19b52) (ReplayFast.packedGroup 6 0xc9c1d3493989de4b12499c985126624e24c8c5ab093d261e1c0885e930b067449c4977a26a18b487d4975995e2fc41e28b8892e7139c974496f816e018217cc2f90579258e1c3895784de0a7a4a9cea51cb125266458f591abd24f649e91130c52445a49ec62d0c5645aa49cd009032e4002499c19b210d0c0601c82cb0602104a3ddc71b0f7524c606f813692570ecc0e0492789d6163c74249238c32014a17ac3cb05e9247e20784df08cd0ea619383a8922f074c0c5436b86de0dac04a435d86ba04d2487d0ff06b644d2485c5fb1e9123fe092835291e3030475b806090c3135c27d405380a6095a1cbc397049623ac1a5871110c2166a475c6c10b35233e9bb802b02220d3245bc5031e9e14aa455ce270e41129e27584a691431b346f2488f8eae223a41fc3af107d227633d89b890f30e2494d437f86fe47e241fc37f10bd1fe602993988f5b1c44387811f0ac626423d2ceef23dd1e7636e87ac8f1318c431591468e831b7472591dc8e3b071c0c541b9837221e2346c4b30d191a9626f840f08c91a6606e817e8c17430c860854920c115be7f087e48a77167c3a0450f87661b2c437446191620cb209ec0c100c104ce6a3917e820b04144c580ab014e176c099897911d645fc43985b91e56209c43a83a30daa016c02b857111ae140c8fe91b5244e153c2a6850f018e136496e92ad1da63c5c2b7410592f204cc05580a70bb6262c09e810508c2059c0b6838d281614ec485446193160e34006940b121623d447f84590d02118229dd085001a016c02c80570b72116429d906d216e3eb425490428a770164318891721a6420482c84a9817e0b640188972820b04cc4bc813d131645fc4399181001a02ac05385db020a16e45ed923508b21a0436a839b124e1a94757846180b63bea082c13312f204f48bf887507464de43e0800d12b215c44b7850323fa04141cd893d232e248c8bb91db042f19a416486090f5104f64c5917f10e6460443a83a3001a02ac05385db027a085c23084a8842f04f44c5917f10ea0e8c00680ab014e176c10b84a9a22a256210bd17f10e64604006805b00b216e45ed8459228a440c1de86811e6a0dcc47f8efb11e904f64c5917f10e61b5405580a70bb6016c02c855b0952502c48588f108b241d48a291031292139c2a38f35042e04f2254c98b22fe21cc8c088750f821b5402d805900ae0c7c230893d232e265411480f702e20774467902e88c3016c2dc846117b5118e1148645054504ce09984a912f504ce05580a70bb60da44c580a900b6016409980f702ce118c12d89b311d2182c483837306f20ef43618bdb1af2247c1ec888b12da265c9bc811f0a7616542a288b702f22612305c16701ee1e244d9871d1af21e941ad93fa88c7262c34c940e826702ac05385db13161e7400681330c16096a099c16d0152029c02d805900ae26cca0788e920aa15c44b68463073624e4099835507864b841ed9157113a3f223d2c5030db6016c02c80570a9e4c2c7b7906d210220a42738631017e0e8c98d91b488c73e4c81c90b721a6419c01880fd08c51e7605580a70bb6262c02c805702e20774254940f11d21c743c4c95712d91c764d986db00b6016428185e31082210c41f83a30f0646048da91fd0a9e15345ed803f12c6143c1de893908c60dcc45044a993161a6412d44638a8e1b6c2dc85e3108220fc1d19181042e46d45ed840b0ff23802230cecd220510ee9bc87e5272510a6752939286d31e742a1843b085212a43c4825b13161b3c4d983690f4a25b42bd850308de153441487610f060e8c4488843236a1c742f184bf09ba0794952436988521e2412d90550ae21e743c4825b085210ec25480ab0a86029c2ed846111421bb44cf846306aa016c02c906d136623a44c5805712da0da41de837302da059c85b904303ca03f495643699b6e35e488581dd01ee0da40b848a1936602a4053805b120e0f6c759446181561e742a180a70bb61e2412d8429136610ec25488e9131602a402b87a512da118448383db07864b847e48db7113b136495144618a061b3c1aa86ed133e1184318862f0e3a4c2c44583a310d647f40708323020a386a3d2c4290f12096c4ab479d88521e2412d879c8f1310a44c587890f3a1b9c34c479da80625ea3c4c7890852262c2a1940e8f13262c2a18699801a182e2bc94108953262c49c825b0dce12a2214c43b08521a644c587a5095324ac2dc893c885310a434c898b001a25c43c48569280d10a63ce84a90b3e168c2d086cf0df221d41d18429226225aa214c00d0d66228c44e88a10ad2229c8da8421085249a445544a98d9e1e7437c887526f2003434c85af08761ad42ca81730c1612a447689130ad2243a476c3bf0a8912a634c879d08761ad42d7859502e612a4305898b0b6e1b3c37c88750f82465c18f83550152029c02b83d311da24b495193e291db262c2dc83bf1245182e4c586cf0df221d49bc800d0c1616e49de890a8c1723b4377860b0a8a244a476d40111f112a625486988c171bbc30583c1122512a636786f910fe1db41f480c909b61ad42d78593001a02ac00e92a5096212a23cec6991e5623ac4c585b90ad2236a34cc43b0d9e02ac05386f910e6460434c85430f3a1bb42ed88ed126224f48f2893291db0d5436786f910fe1db402d805900ae23b41f281dd26e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a40498ffd17ae3cdc0d38ff509ce11e49784093800a2f5c79b809305e602cc0d3848109da3fd47fb936b10021d4c5eb8bac9057136423a862d17de204c98092ff10551f4e26c84710fa51cd639a8ffa972302fc7f3816d1fe12e1e2758efa92d338ac7f54467a50e1d249ee428389ba4b72132c2992465072639b84f8834f030c063828281273fd40d38feb01263f8c0e48fe7018e099479b847709b24bc43188ffd015e02b49ed4265812631320e3c4711075024e26c81a71fd6024c7f380c7038e15247fc81d903a63fcc6f692d6838f024c7f380c709b2071c7f981d11c1a3f920e3c0931fce13640638ec91e6e069c7f582650c5a2e1a049c4d9034e3fac0b581c7039a072c79b8fe51ff23fcc06185490125069e0d38e32856b0314060828388ce3f9a0d3c0ad1fe20a0c13b8f371fd2351c3a892b11dba3fcc5c88fe303923f9c4b481a71fda0afc15a4b919fe20a0c76e8eb31ff2321492b8b911fce071c6f68e991fe93b7664292571fea07540e881d91fc637b474c8ff8990b1d246428d479dba3fec140827b1fde351c7f44edd9c66030403384791fe93ace0ec81cd1d6532166428f369d672e447f34e339c563fba5c8ce2b015a3fbc79b8ff307c202fc5c88fe927da0afc16082b51fd938ae13e8ff0991b07540a44c8585063fc239ac2971fe11a36206868c84cb0d6c96e873525fe001c1324c5789b23fd2629c4db24d92ebe5d7825c970f2e1c7fd4c4d82b63f8a616c03300c92fd6003825c97df032427f446782d63cda03fc2c10611002e31884e726024bfc233800b00fd2f5e0b78ff092e7032423b8972975f4a1c62b4bad80ce3cda5c8c2771fe12e1e14d8ff096e32ebc2a24b63811a134a553c67b154d26a649989a8936331fc1e08c1892eb25d462983bf17ad26965e78ca9077e31324d0c9a1170e0f145f749a187860f045b7499d92ea0f0c1e08b70843308641534999a6aa4e524c6cdcd07c237524c1cc851432040c58d4961a6722fea4aac5a32719254e2d684cc8fa324cc819479f818a1f42031c0630f3d253605b8e32927f013436486cb127d2516028812e927f10547594861896621821b2c6c90d9600541b2418f841a063a49ed36f09f524de7a484750902376a48ec00908c924662828b910b0524362ec8177016524061e18b6291f72eb461083bf190d23ce6168bb7077e32323c6c4770f1923be2bb856b0ba5227e00a802908a122560f192088e4704ac39140058f96226c3228005048e150421e89a50cea2582002c955000a191432593e113391c8e1db85ab24f51b9e08e927a8d2f092c4854695a2fa47348bb414f80de01cc0a7466f8b52110c9e545dd92a61eba0bbc705014a028403a80712739052e03780730e220ba2002c0050c8a26b41cb87ca80231adc3608638800b19bc4d683a1000a004444a80a3014201c41ed814b121a24fc47983c52131052e0028645112a052c02e81770dca26820bbc0050c8a0174051802104e60a8c1148011123a26c478f88e6800b00443228895000a0294050807500e233bc4c4870f0e4605dc2cb893700e2260c48e89b1131a16d41e090a08023225449b88e71362191444a83a100ba008c00885dd0dd233bc2bb89a10e1e15e42b981571c560544716844d0efe253444f8ee11289177605180a10c8a22541d083d9014a01d403980210296268437286e70d2a09cc34b85dd054a0a8c18182291202266449e88ef0ffe45d42c088fa9203246448083c10ffd2686050809700de007c0088071092e15dc2b9870f0e224d141048edc8eff191423c877e9313028c05083d88cdf19bc4c44999933218ac31490f493332684892466f8cde19144cc838b1359268631690f693331f2c3378645135a028c04b806f00e633bc388907f063524ee322913c8cdf1f2c322866f0bf63c9444d49098146025c18d466f8f962624484866f1339242603780730c8a226c7908f25048e0a5435982e90e22125c05180a107a600841398909127624844d083bf12ed26263e58989113519be05180a50d2e00841398fad0c5a19ba4c7c4870a81262603780731311249635b898e8d2b01d403886b517ea16742cc466f8146029434a866e91df0e94486892511dd19be051802104e601d47d580730cde3ec431489988cdf3e7c3378fb09fc306640f44fdb8a7a114244ac06f00e6226c1d8889487ff0ec41ff48cb91962694155891c9f5b3f6c3158fa88cc319846774f0784864d72724c5a908863c1c5dc4a5f85d20bac00dc01b1c91245e013851f14be245c2c94f9385d23dbe067808e864b17fc11f8bb881f30c9407c83409eb70f042b793929eb30a1c0b84f4f8d921aac35386c70cc60a043214f499e2e379a79ad38708093a5e23b8e969e2f11dc78e4ecba6522d3a424c8491d961a8430a4efb8b1e46826facdf50c7508561068215067d098610682609ddf1b5c9899196997f32fc0818a1c9d9b379c75bc2911ba13ace26384529d5f17bc7ae4ea5818647b2742c4b70fb139660818a3e9c970c8415583ac9c4f441483b835b2271386e1df917707c60aa48b6486f8d960ee44374de58cb60a8a6a3c0c127b933be37491ae995f16b42d385a319dd2fc6191834097131b2c38293ea930316d44c047b78db61edc3904a8f8a061b6c5ed85b90f6d267e06d8a8e8087010c9dc4997a36a140c8e34985878a) (q (ReplayFast.packedGroup 6 0x15140b993750b2a16bc2f18a030206294c3a089e69407348c3a08ba6887727841d883b50772158c4fd843b15e627142b28aeb03c615ac88a8af093b7146474f82090ba2165221dc9e107620ed41dc856313f60efc21d8df713fe27740f18565169510ee1da843b0ad62d7a21dc9e107620ed41dc856313f60c9c38b856b0aca2d244ed81e321ee16bc69e817308764e924f0c3b1076a2784501856b1635280e1da83b113c22b8c58e83b90ac627ec4ffc6dd078a1c5c90986f90b5e21d469e93791d6927861d883b50772158c4fd83210ad6278465d8b8f13064d544ff85af23e527fe1d8856307720ed44c18b8f06421c5c69e817324360ea24f0c3b1076a0ee42b189fb0e2e14644ff89e122622dfa4ffc6d70df23c2443a887314364de48c083c526b62e848ee49fb93f62f9c57a89f3020615ac80a8bf693f715944fd8b05138e2bf457083c303c637dc2b58b0293f7150c2b589ff1406040c4fd4a03a02a31045018c5e93ff41345b349fb93ee277c4fd89fe94072ddc18f86dd200e26545014b7796ce40545bb504d9842307c4fb904d182d27ee18f8103140a27ec50183c3125a461482393970d0a079495e5233983a28040818b008e830efc19387410f5d27fe4ff8103183547ce8f991dca463306445c89fca06340c46d5522d979619cc5ec522ba5e61df2911cb83271e0dca908c281271e0b92903c30d062a24328f6c56323d93b3e6c78ecf14d147b62b591eca3f3065c9c951eda3da47e433a83b9240b48fc69751f98cea36a2441c4211c550d0e4418342a3db19d41da8b56a3af0f049094c7f9422040c63f51d194b22d3c69391311b3947362ac88891a792696695913114b926864d089a4974305cc5d050a587821512625caff183227f48988c4a991b1adc35786bd0d86088a560d0a514b10e9e1d483a712622b0496540ef81de32320c5c18b0b3103c60788190a38f0f145ed51af878a47725dbc6d70da22eda6bfcd411afd46860898123005518d636c8634a3231b6c8e8478d88ea1e3248bc4a5122d45d60608066843f009410f51718d7e4e7a291c4750a453b8e26f8ee2985b120461641c789b2071a31cc6eb0c71093e1da824ea2db16a497a4f07872a3c1a88ec725131125be017896e9fc31bac9594699832e1a622c8c6f30b210e5e32e83969cd31ac435c863f0a71011602b804491871464461430f87620c3a1b3c4dd06cd087e009821e999f16849814ccb8d9a4e4241cc7051cd1164636888388837164420d4cc39986333c2dc8cca835f06bc9cb421984320a922eac58f0ba902e605c8fe09c03158c6554bf5a5764bfc5fa8e00a233013420a84c7089d0fe605d83f89bdf07446f7511787da0fd438c497f8d6a25fa88ad393268647ba889c583091a254a5b9c50316e544463c083609b5b16e491a8dad23d5442e43a9379075108061d983190402101a718c3b31c6143de0f185dc9fd3197c7f44e419c821bd2348c26b04de1a4287ac0f725c9437e21e8f298cbe3ca286dc65f2011434e3649188a187074493050b7877e0ea40cb8df69fd708f47f550b182f20f047fe50a187620c4c858419f8206067a84ccd7d02f229aa842cda30d0636a2840c5a1094a10dc268507fa5fe1ee498a46358be61a0c31a4a1b990e040c50d4fdb80a23f6a83ec5fb244541d63828e92a0db0964181829ea0cf0c841a150618cba0e2a82dc2fb04e54166193886aa087136427d47418e82222c44987c126f21db419693931cf64e92481c90323dd40e63339408989b313431d501b87822f6a80bc319080d3b2626c8ec8a0231b2479e93a0a01310f42a050018c8e1b4c9974ffda40a3fee4459379106248420c5c18b0322074c2c94ff980ee0b0c71a4e95804a00a491b8b9b08a138c61c48e3098d30efc1e28c68834f069c26c8e949fef070402481be9feb025c05082088a37099c90740eb81d6146a450c32f114248c27f9cb7904a212aa64cc049011d14fe12887170a7e32641a84b8196d22e025f1d35517c536f62da8dbc9c2716d470985849fe335046c947cf8f9e3fc4326864b1b293fc69908d9c92ab17344aa4fef80da196c1534fed872a4d727f5cb79095d3fa69ef922516f210cc9574fe7a32e475c8164fe5876a4ddc1a84fe3888a1712617c3af185d0dfe1d7883f009e0dfa1c1c32f070604841a74fb1865e0e0c5d24fad871a4d827d5c3b9037d18e630086389f3f0cbc1c1920e9e6f1b446be4c33876a30ca78fc3b50486261a77dc07500b60bf48c84b919722406c80882c1202d3b862d88d5e9dbb359c9718d7c9d6736242da8da48bab074c2ea4e338d6a1b0c1bb4b9f8e4e0ecc5cf4e2b8206481c298453f8872112429f93689c1b1b349ea4deda6be0f625b0c3b716c1375e2d5926e9ab310843d24d4784522ee2436c86d03753216996817098af07642ed424f849e04b41a84c4d8d821acc1ba4bd7848e242a5d6c4c72479100e1d9840297232e4488e82c721bd2e4616582c321b52e1e0e88d5892d3031c42c4801875e0dfa3e7c7cf1bae337a39ac04d27310ad6263869e8127315c04980b517ae3cdc975874900ce11dc7fa41bd8bd22e1a049cff509b22f5c79b847701260ad49f8409381263fba0d3c47700c9024e39a8969012618b47fa409397ae3cdc049805b17223fac7fa84791fe20a247f4820d006601840de87488127) (ReplayFast.packedGroup 6 0x1cb2080c587028603dc1c68171077206bc07883b50ac60e3c1d8810b00fe150c15f9063210e036c09c87770be21aa41d283bd0fa205e44998b0f16622c7c1708b650202193411b90ae8fa30e3c1da83b1077227244e587bb16c90e9683180db210e03dc8628373074a09e485d90af05b600f43e8810681e303c493081d1174927be88a8b4289731bec43a8779074620c422d8a991c7e108425c848d163a2cbc55a807709a1271e59b83c1147227ba2c3c38f00fe0ed41dc89c50ac62b940d78ae9076215945718aeb03c6042c0bc85051c262bca1c7c563071d12561d68a07138e161a1c7c3b1071e12546414a078cd632024e3c5b5190d12561d881af07720e3c0818a0d0a0a281c0858321092a08a44e386450df621d41d1845b084212ac2fd8a151db2284a4e3c5411d36166c2108a130bda1b4c70a4495876206bc1dc838f02062834503860702161bcc6cd87c50ed21d7443f845b0df61be421089c70da612545094a07871e06bc1dc83b1147614940818c7f141a141411a8569140d28ee2b183b1071e320a510c3c1145915be6718d2e871f15a41c744958caa27ca1c7c10b064206bc1dc8563092a15bc08180fd071e44548eb85bb0fd2160c0f29270871f28845248505046a29741c7864b17ae298a1c7c5050df6402c43a82290746116c21084ab0bf60e3c76c8a62846b193411a91f0942316bc61149fb93f62de24f9c3b9076a47424e3c7bb0772287a3ddc3b90c9629845eb8ac08adf12542b1810b035e0ee42b78a311476160e2da91d68adf042c24a856303c6445469b44958ac6042c2b281af077212542b78d1702f228ca2b7c5650ac60ee465f81af02160c840818a410a0a15bc37d88750746116c80584210452184c52584ab149e17ec76c8a4c8adf19343258a4b17ae293224ac5650772042c3f484950206294a24ac10b0aca158c3f48d22855f15bc1f2410b8ac60ed41dc923280ff125429283b1076a0ee403f810b0aca160c08182af15f9160e29281af07721bcc1da89f9138e2ca42828b170842184c8ed8229189617b42554495877201fc24a856313ed12561d883b5077201fc08585650ac6305c157c1e3208e1eea085c9f315ea040c2b18be680ff06bc1d883b900fe1b5c1da810b055e28344e48505162e476c37c82290c1217b443a8a11074633a425542af82062c62085c3b100fe158c641407f864e1b5c2a182bf077e299c8be8df7125a21d4439887f01b64e5c9bc88310f921db43bb877d22ee0ea41b083e3261217c495881971cf6084c06288fd055e12542c1850500fe2c5c0854a678a860efc193917d1bee24b443a887f01b64e5c9bc876d25760ea41f18795032e39ec06288fd0b6607a251ccb330b6a2cc21d3c3a706c128be03782e4945b0f949a18bdc91db0ec49be88ec943719d45954a0998aa281633a8c0e9407009c00b812e93ff08a474d49fb8d821afc0a280f493eb1eec1a249f18ace318a3ebc1790a0a1f5c1d449ef82f23ff2051c0a3267227ba4efcae113be040c5b347bb960a28140818c20860f08e4122802a83db031418387bb03d927be377928d12c1279e80a8be693cb2bd49ad8ae293c30f0486c93a491db2e0c1724893817e2afa2e7c3bf07511156637842318c90f5e0f19392835f15a40d7438f94ce44c4699425b884e38aa0d7c25b0e2e0ee48e683d70ba2173c2e481af0dde14649e483b1071a156c9d69207129e0ec42ad83b90e2e245c99c922301120914172425b835e0e342b183d704b61c5c1dc91cd0ba216bc0d786ef23da14649e483b50762156c9d686c1110a0cd419b8e39071e108420a89450ff24e64808859b008e19140b881dd08aa224c6088a2d1c563392449c89311da300489889f49127224c63548eda22a1fd6517913119cd0e3e36083d70b9216bc1dc81af23da146438b93c9076a0ec438a870b0e2212ac11487f504a64ce48dc90810c8a0e3c22acb0915ee2cbc7868b2c871f0c749558d1119f630445168c7903c64f0a12dc7170772158c28c825b004e17f448b818b0cba328a12dc3b907ae17242d7825b0e2e47342e881af0dde14649e483b108aa4ce41c793ac88ab1c5c1dc91cd07ae17440d786ef0a320ec400982530316115436093ad25721c042238540912744c450443d7835e1bbc1dc87171a7a22241eb47e9a11a42923c0cb4513aa078c5894741936234aa21dc67318a906be2b183b9076a0ec44fd89e1087606bc1df83c113e223ec081901517c6159c5cb8e2b0842109c80289a0835f15943f489e107620ed41dc856313f606bc3a08781174e27fc2b58d208f030ee42b189e10fd206bc3a083b1076a27ec0f189e50ad627fc51c47419a46078c51d41af8fd210ec4f083b1076a0ee42b189fb0afa150c0d7856b0e82040c0f190151b251d061908a6d13e24054496917d1cf6442a0d7c7e9087627841d883b50772158c4fd85190afa150c38b81af03c607943c0854502e616542d787410ad6484c4f74781857e0ec41da83b90ac627ec21d832113c2150c3ea88770f0215ac8f789ee8f034de43f287d50f02470c5f9834107c648ac9cb41af864215f42a189e70e8216bc69e817311da1f543b591c30f02224c1a08bf3205a13a40d749e793ce040c80a856b178d1fa61d883b50772158c4fd843b0642278428c857d0a861c5c1f287e50fd21f049bc87650682))) (q (ReplayFast.packedGroup 6 0x415422b87a5128615b429e811f1316431c0f18f148f4b03dc3d290151e551e969fb805900b625fc00680811996251c3d2895891eb271c1f3c1dd1306415400688f50dae24d437c887f0eda02a4053805b00ae0f6c4ac83c3230a243c7db90fb12e60f9a4e3c98320aa003447a86d70df221d43e0845701ee474c79589c7024a250a4e3c45701ee260c82a800d11ea1b5c7af490f80b6016448749838af24b4a487c90f20f5251602892c891b3158c08247dd87361f746178e4d0b060ccc46c8ebb25dd237e36a86d711f12376565867d19fd23663ee86c322da253a40cc2e122b90bde17b8c8c8f1b20643c68fd8912f0494441c3930b05219622185a91e2512be35984ae83470cdc0d14861896e1012422c8650e8d207e9c782e28feb01c479c445d89ba11723ead023033a433a3e8c70d0e2a101a3e2d21f03751eee160900e8f17501408183428f13032406390c08eef1b545db4521a2f6127a28fc5210a3e00aa3b3ce6d14c91d6e26c84dd09ae45aa29bc53723491cb64a8894509551a7636c8dbc8d37197467742058996291206bc06b040a035a2e8c5d118cd18ee6248ca51dca367a2e8ccdf19c22c8c8158bfc8b130ec41da83b9035e285c5358a01205627622c3c06112de00c40494583876a391a2b3cfa51b19158629080f48abf032423d88608a5f074444244d197262f0c22f8bb0897b48a46c344b98b6a16c466444958d96211223fd17d230640b222ac1890ba234f21fcd1510f1244121d2c4dd1ecd0e3e01893cc85c342146d742af8d6e1b0431d425b899e0584266423595ae2b320d7c3b914d104361148d9a821705cc15740f1866e0aca03bc56b077201fc534856500fe06bc2b58077046a043462080f11ad205e408193d70f7e1f146a9875b02150436086807f0ad606bc6bd410d821a01fc2b5817918b5067e08188b4821b08d4086810300ee078c03f81af0ad6067c3c591c3103e22d49eb8c38821b01dc0f1807f035e15ac2b18d1b183e05e403f856b00ee307c11a8f5b1a7101de11a807f0aca06bc1dc83b10e2e04345f68c8f141e32840bc856118fa159c9eb81030a0a1efc3e2882f0eb61d7454c8adf0a5e123403b842109a21152086c1af07620ee411a807f021a325c5068beb0ac231ec1708c9104b627c2170c10d035e0ec41dc807f192e158463d8beb141a08d44419004821b01fc1d88cb7076204342b08c82821b08d403f83b9076a0ec415f810d0ad62fdc0bc8a18821b15ac282852517ee28644c1810d116a2b4440d8825105e1d9c3b485851532067c83385b30cd6078411bc20f266508d62b583b500fe2d6a09cc1d324c104363ea881f1169042e8528f0f1b2503c62b18d2080ff04e408680f1021601fc463864b0c9a08d41d88cac846b0ec45eb8ca482730ee40d7807f01e2042c09c8235065a1efc6a9882f0aca3c2434d8f3702f22b442c4866b1b1908d6196876910fe1f143ad91ef21323c3a09cc0f100fe042c196876910fe043437983b90ac6405437d920b0c9a28d45eb89f2821b158c078807f021604e419687c50eb604340d783b9046e225411a423780fe03c41dc9015146d08d680a832d0f821f9451883d71a3904e60d783b107720434078810b00fe158c80a832d0f7e354c417832118f6282c0bc8494821b04342b283b1193d0436078810b064201fc0d78139021a05e411a410d81e201fc085832d0f8a1d740868565035e0ee450e8a410abe28cc282852f08423ca209cc0f100fe042c19687bf1aa615941dc90a5046e04e4529423781e201fc0858321035e08d679b89948347050c1c68bfa827303c403f810b065a1efc6a990a50f8a1d6c417810d0aca068c03b8cd30abe04e425e8a991a4504e6078807f02160cb43df8d53214a0ee42af87f50e2e2e2a086c0f1021601fc2b281af07720ec40868c9b1496358c0bc832d0f7e354c8528d86821b19cc2b28d8c8217159461f810d0ac601fc07883b9202a042c4fb410d8ac603c403f83b113cd042e0f1810b07d240bc3f2869d1d45042e085810d1f221b4462e410d83c6183c08686f90d3a0d043e2875b0eca06948f584db07f1043643a87790f8206945f884c30601042e0f182bf0df642a443a887d0ef21d940d291eb007202ec26d84c30b8504064808bfe81e301fc2b281af076a0ec4078810115fa2bd457d810b0ac62be2085c1e316fa324c5824101876a15945a380f1035e0ed41d88101161e078c4f7410181e215940d783b5076201fc0bc810103c6042c2b18b0b116a473c8ef410b83c616d458e4101a4121e2c40f88b50202158c58541018ac6271a078c3b50772276203fc5630aca06bc1da83b9071e0ec4085871700fe001446f88dd11b2225c0bc84b880ff161c0a183b5071e15a40d783b9021601fc2a183b1071a03c408081dd02d608d417083a502f241747bc823701b604e4018878b0eee46ac40f85f10e9e0434032847f08b50e9658f864d0c962cf45eb8b3e85c31bec43a8779046e05e44f78b0e846f41747bc81a101b604e401880b7157108d61c783b50aca06bc1dc810b076227244e989d10b062772080c3b9035e161c1c680f102860e3c1da85691e56158c03f80f70a8605c40348101046e273c4e589d10a0a08d43dd89d50df6091c43a83a308b610844fd84aa846f0afc499819705b60b8482e9093211e036c09c803d041e) (q (ReplayFast.packedGroup 6 0x343fa451f801a147a183c00d060d23de00691a08147003405148f5801a37ba29fc00d0a7d23a60068fe491cb00347f948df801a3a52075c00d01d51cfe006873e91b7003495a48a1801a228239ac00d0e691fe600687f891b300344b048d7801a4db2467c00d16f1230e006890c896b003425a48af801a233a453c00d1fd1220600688c2908700349cc483d801a4dda400c00d26711fae0068b9a8867003421947e7801a37ea305c00d15051766006883c8b2f00348c740b3801a02ca015c00d0055118e006917a88af4b6c42186d515610fce28186df0bde38521f6c8810b2d0e161f182a906060b9a1b4c3b901164d040e1848d248906a61d883130b06058c203411599ae19ec54f410581160ba2055c67319b902a68b391650b02429a053c0cf06350266006931080b70e6c04a4059801a3faa02bc00d024e045200ec0251a9500364c1800c8033102c215400f88161102006c01927fe00341b48099051a003c02b88af12d5003e1b4800d051a00649ff89ab0c8a003c43a83a30132007407b8057985e041200cc00d0c8a26ac9ff88a7001e1f9c07b85750ada250c43a83a30039003e5ee86f50daa25f2006c9ab001a4b4c2b48099072615c402d80570546003c07b801927fa029c02c8874814f237c37c40198032016443a8bdd1cd6268a02cc3a312d600768fe8978801f02641c9805b00ae0a8c1258571035215d44c58569075e02ac0538059003a003c4008171069a237c0ee86c3124a221405485e31b7625c424585950b42114a054d09700330064323899a81030e4c1d78727040e100200cc24b1325003604c8463114e006439387e7040e1fac72f8b9f0b5e0ef4006401991b2118c45383690132020402c80570032003c2bd80a912ca182c2ec83f307da0fd40b88e93025d003600684568153250c054901511c902a64c588a7015602a402d86930c7a4a441c244638aea118a464c25105d522ce2d28bd086d322cc04c805b00ae0e4c14e809907260da2459c8e513564b4c459809900b6015c4828387054a0a7432f865b0452264c48d899b06424002459c9ab0dae1be443a87c1063e0cfc114809900b6015c1cd829c915f0494082436986d2092c75d48a7873602623f3c09900b2015c10381708f4b1c9c1d992fc88af484c4ac4385801a026407b845703ba07f491383850b5e3cac3f38bba8bb302ac05385d90f49228e0958b610d862642429d0af0bc243923f3c0591e211f0e36e83c51b65182e02d80590d5e1a9c1bc41a98132016402b81fd03510da604c805b00ae0c4c1b4459f8a0638521f3c59f18750f4e26c846482670efc9d39176813302641c692d3026615c44b54133920a016c02b83e702660c0c30587c307a60a8432f88e51326467433c88c912be1f7e1dc8cb48f8702641ca822911ca182c58b89048c1702641d089aa88c715a4082413381320e844d58099120a118c2ba816d1316140c371893500ae45fc43a88730746209c294842109160a5c32f860b0a9a04cc0f284d922fe21d41d1800d132642f495244638ad225e21f3c463126a0f9c482917d10fe1db42ba898b239622ca305c0590b5e1784305446381320e54181890507ce016c02b8463054208a458b88e488c7197c4729131115d0f9e04c83a101320e5447a88e887a70e5404c436984860a7204cc099126a0f4c3e1898b0fbe0f9c4b386d522fe21f43b283691146078c45391ea86d3016402b836902e20474082436992ce45fc43f876d03ba0da446b8cd911ee25cc488436992ce45fc43f876d00b6015c19d83e906d20c0c23188f7264a2c5a1f3c56907cd1f7e2b883e687a702641f389830ae225b204cc3e70aea24d44c18099121e23a442983e70152029c02c805713161f7c66c811d02e207742b483d312f641bc89a83e50a92478a3efc983131624d404c885307ce016402b919b0fbe15a40b883e512f603dc3f3485380b601641de8373120e0f0c4d940998132262c3e1c57507cd026649a890f07ce016402b809903ba078c2b481710f8603dc7a2409980b2016c04c8373077a177c48783e7126a15a44298cd91d0e1b3c453922690a72dac46d4099926a0f9c04c88530ad2237c47c86f910fe1db44898973877e0f92453c93500b2015c8cd906321923e24785902e90a7026449a890f07ce07740f185690f87016402b88db114e06a608e81708133016402b917f0a0621d41d1852b01ee252c281917f10ea0e8c29591b5007e03dc2a185df121e029c04c805900ae271c4b98ea50e9617c40b88209032a214c08380db01ba3ffc0d4905c88c7016c02c805706e60de41de831d0f86118c5b249c791be489a4b9c05900ae3da42a48fba921f0f9c47ac569067615d408247a580b601644bf8c1287cf260c49a87a507ce115c47a812508ae03dc82a80571286243c4c58b7d023a3c540f191eb21923e242728947806a4f62487c94320aa115c07b800d0aca3d144a348f587ce115c07b898320aa3cac47a9015128523d649a83e7130641542b6898b08ae003402c811f0ac63c544a381e30266418c2a490c88ab704ac1db89910d860d321f3c55b07cd1e9649a898311ea1e9402c805b06e60ef44bf890f1286077449a800d12e6466c2b283e5189e251a4b9c1dd03fe262c61185af23c1243e49a898311ea1e940ee805900b60dcc1de9055001a158c5b589468f4b) (ReplayFast.packedGroup 6 0x1b5c8be9131162e265443f8a59045203dc3b68907125d011603f85f5008a48e40868bcb048645f443987c9021a2f2c36886250c8a312419383c5230a0d843408259055e46cc4ac8ca488ab45f443f876d08a90116022807f9142367a022d239057e17d4022807f0fa347bc439887f23021db465287af08ab11fc2749047188e4c3a03fc10d1795011603f86eb021a0014322839b0626257c6c18b4f1796349c18f91ef10e644c48c087c914b207f404a87d1080e0ef43839185252a390c9e7868104b204c46b68639055e0a9414f84550a32011251acc510c962ff2519c3b916d928c62f58e5f0e2e08141744a1d94362d5a50cc443087b283c325843c941f39c46d0496396022d744b18b1894172c8c3258b5492773ca473a443d94623372086c43d0ae204323dbc517141d04363db810d0c96338466e8683198e10f44bd856d19a1043649d843d021a368450584431ce1282e49d810d1416091c4fd47b78ac610f22b0c67714f111560878560887b24ec22a810d0c8a1edc50c8d2d0c96330421e856e943328646d2864b0aea338250cca1d0aea286221ec43d00da122a50cc64b198e286466e4a318cea32f250cc10d0c8a19dc50c8a9e943b3554086864513f628661238d590a81285639391c08f6f24ec22a87b71a3e34dc6978fa114291ede49d810d0f6e36946d5864b19c22b7433a90df1a1d1ede1c6845512764cd408680050c8a286450e806d146239d4453813f0f6e3c941de93b28f6f28cc6ad87b71b1928ce3419184946301b40868645087a122a50ec64b19a2331c66e868312f5286622a9335021a19146d08d551b1216e44fd8675048e34142a090090842336c23a8996927724ec0864a1592f6344a4c3c24b130d28368988a6088ab15a40868455048e28344fd864b1427337433b8a9e88ab15a41c68143021a19142cd93b3077a28342b285fd0d821ae42a092250dde1b240028a1310c600ac22a8a150c96334467092f9199928566d28d731d66484a22ac10d0c8a166c3608d9904d60e340a193b30d721b2400285a11cfa1154059806b054e445c9be4a138c8a15040348051054e49ac0b84a0d8d9219142fd826f249a3f8473493671419283e126823d00552836002864512164894126802a941719142a04a078bfa17fc08c49fb9b4219dc56949f79b5619d468748bd8bf622f24f9c26b0165045e08b899093e3233c8dc49ef82820dca4f3c43723711fae2a084370fd5274e2d88d8a93a316e48f549cf800a1914432d3b7088621948dc85ff11ed272e04f80af04112726567867d1a05252e28193f48f6f16e428187b71af236cc07b8131129516762ce8718938f29d48988aa893670ecc8ff44bd897a358a4d5c09b25b1268e365846311ad266e62c888a932710848da412d80ee0ba208cc12d0231260e2ed81d30b3122863268ce08c7b47bc7c6887c831715a43e7410d821a19348448569031518ee3398d2e8323039c0c845f58c9a42220c5c10d0c8e062c37987cf1aaa191c8bf8875074617d42b88d2c83170434326818b211117d630691b484e319cc6ad418b8dda09bc1c687e9000a4bb4322806d13060a8a086c10d0aca1bcc0c5863a82330464015418b914204341c482071892191413886ed1a9e17d452c8d9f04de1fa431e818b1ada05e44cd89a316b1062e2ce9171031518f6963863c914332946a785f514b2367c4508d6d0b7a42c462448a19a9e09bc2fa8a59021a0014322870522e222845a78f4b0ada349a138c3cf04e2264c04a49a38d020aba450c6ed04de0e343f486cd12fa22824cdc5bd0a160dd41bc83bd02621eda4c9c6ed05e20bcc62647e9866e4f122fac5f50de618ee3e785750219189e6e4894e8beb367c6a786d5021a00143228cd9169e17d41d983870e4e080c200840718920ef41e783d106320c8405984591ada142c2de88ab0bda2d322facd4f22fe21cc8c086270bea35b2313d1811b3e16f431d45f599b22d3c137810d0b4e19148b88ca51b3e312431d8ba10fd111662e58cd4821b360c0868cd908b115860c3856088b32d3c37984590f9e36542fa85691a9d17d636986f910e6209c43a87c106aa31247848d9b007a15c4693850301fa4fd431385f70bea245494b868688b309bc322838d08b2353c492920e88b30e3413786451b3e1bb42dc845924261a041de8c4c9317045c0154983860e48e24b1c3c1230904360868e4f14ad0436379810d0f9e258c4c1410d821a31246c18ca503c644546cf49838ae225e24b1cf1f247104363228c491b3e47bc91c88751e3e0c4c3e08b4f021a258a1a1c50302060d0c295497d84920e0a4bdc5b908b125e652c8d2722622d3a46dc0eb0222236a4b8c39b12bd25b61e293cf0b6a05e47fd496b832e47f24b3ccc30b6a16f466249658772258604585ad03810ea61e291811aa647742d783a902e614ea201c7270406100a4afc7271c2d25661e283270da211fc8be906510ea21cc43f8dcb26f21f243b684e9130a0d8498e937a9203169470643698b5a0da2080c10116f604046348be4820304041df8901172d250e1cd83fe8fbb04943ee4935861a0c54059491b813a466244cc0c31131244e11489069223465c8e98229121f03dc483490d90020de2483cdc923761f7a482c16b053904161dc810491f30a4c642452183a24a0225ac3190969003600685208feb)))) (q (q (ReplayFast.packedGroup 6 0x446c224883c95c3049450bc3950b05049e09380451d5a234c58c86d70dea21d43e091d3232e03dc1148e49109d234e58c86d70dee21d43e08a171172320a093cead132a049a296c4371079049e0938ead008a2b842ba852d153607fc6e4884e8a5b1b5c37a8873104e21ec3ab887507461f0407b811b021e474c58688d3160e140c467852d08420d648dc865716292b862b68c82824f01140938c83109e322c28190351535046608c834c824f3ab408f8ae1109e110c724812b0452049a570c0450dae1bd443a8831023e213c2218e491bae04ac1f382290a022c5c5878b0d0b62444a56fc67317392ae618f8ab895af10dc6674acd845203dc7244acb8a12210c9b14ac18be641620d3c40b034d2a4633b8a9094cf34dc5338d2c94c7298c8168b5c953719dc54d4ab9864e2bd24c5c49105390d6628186d706b1245632f824b20110bbe177827286b317cc76c845f0c6e0d6448a45fd8cea31b2094c5ab09564f9494785fd0252262a1afcab706be30a2503cbb90cde281c724424f876a396c47284ab0d82093a08cc6c3023110ce32f843291bf008446f49e7817e3b223eec3af0fb904ae391812a8a6f105c29b49178b42245a1b6c5fd13cd03be1b680ee956314548b64aa98066415a0d3c477034d2a0e1818ff891bf005446f4a77818a4baa53ac4811e2d14fe6d3853e91cb369c4724a398cae28e244bd13f08e2451a3eec391112e1f724c9c3a3132507c62508a7502bf0e546b5858304860c4c0f8938f05ee0a740af809494eb12841ca82431ad60c7478f8bd70c4a4cc41ea80450dea21cc43f91810f921db48188ef5245a0f0c823847f0f5e4c3c8708361018a13a47754a6d81063a3251ac6eb0d82190a4cec2eb120e0ba24c8c1050fbe241e18682bc914f09b4186829e89431a5c91c4369849201441a94119866204647f1883c81330e5441e809886931284945421f88420da203fcd97194a349c03f8b4e808b043410f922d021a087c5ec80450cea19dc5d190df1501087e1a4821f24723c1c6fc9239129e022c36b86f9162e48bc43f822901ee1db47a689071de9087e02283490dae191410f900904522c5c8bc421f808a001445380270ae228d42b7821f0df2108443a83a30ad22672307c3131ce90d263078348813322bc01280988baf0ebc91c82430626175a307c645000a0114219860e91471c44171484f8cea31da219c24b08660e541a78111114d04ae09588a3132209544274a678d0611fa531ce0f16ad10ce3608331066610cc9674a539c2234ba500c9ed14ca270450b835f14010d26307804500da0e540028645129e48e41da8d6b0b060cc40908349115d293e1248121185d293667886751aed284e5eb8e748c1f01143078a13149a10fc32285a909a6122c86f934a949b183c0228a13087e28d649d80449427183c0228645142628d48bc9008946b284c50e41a182e60682509c60f008a28d486f8a12947746d451f4a35821a28641dd856f02061d9a50ccba30cea2f62307c0450ae2183a50ac503147d284e08692051417282c33b89c094174a7433b810307762a024bac975175125c61d8831312e1267698c852892eb44c44f6481f99da19d46ad460f821a1bcc6fc91d10c1e19cc58b8bd8897b425425e464b89220b8a2ebc81f054114be4ce897488ab26fc555913114ed045e35f8117119d0ede29781d119e60d32093cb171621015e09382490476015a093c3b710ce0d4c093883c80af0edc02b883d069910f633b867b17910e9e1cd8fee808b1bcc0028645008a0e9c3e7843d14761b5c52793ab1e4a175c36085fd084230cc07b81191ebe330221ec0450de61f3c1d3810d000a19143258bd3149a4eac79285d70d8217f42108c3322fa03dc08c88751d7a34b21d3c0450c8a0e9c21e908908aa091c50c854088ab284c21ec0450c9619346ca83a70c8a293412385410886283a1d3c0450c8a293c1d390891416330412385410842115450f8a1506060c4c63380452112091c32285410842115450f8a3b0dae40bc1dd81dd01ee372421e4a158772294a22aca3b063e28d21d3ca4f057e011408686450c9a192c6ca8b5517a634b436482471e4a0c7c2a086b908420e9c51a8a610b4e285465684551b4928d608188a4874f04345e98d89146a0e9c6d24a538fbe0bac04293b4949f284c526c64b008a27ea51dc10d172928365068d2c808b28ec5eb80452111213e12084628a2f145c2cb4045808a15b44274a4997960afc22a8d9e94832d5c53c8b19055e2c0251dce750c8a011491c8a398bf64f02427c84f17ae191442780450bf64f0473a499584963fb244bc24b11fd213e3268625021a2f2c6c19239057e213c652889718912566483894e925b1b5c0f1902f09ee228627992cc912f45f443f876d10e61f2436b83bf0d2a41949f383e3259607948d8484f808a1934189810d17961b5c44b8b4f0df20c7c43a88730f821f24427839b0c8a0a9c14f825906c20ef40b58094874f1b5c37c88730f92460443a9379063e0f148e383a712591dfe3bf847508f63f32022c04517ae22841148045021a45e445ecb17116349545ec48a1917a01123e8c45b168118f63df87c9236d17d608188b0808b011408690890c9a367c6a78d27179648e415f85f50fa111561e18455242517d684483b1062618f44b88d82855f0aac34a407f863e) (q (ReplayFast.packedGroup 6 0x8a47c889c503c6068422b8ae88307018c5c6413388861422095c063245901fe73b806380c604ac12082af026601fc1af82c506b2159436b80450dee21d41d19379253a299462a81831ab50d7e0958e74855f04ac03182c50dae011403f86f710ea21fc9bc876d06be30f41578ac486bf29940f1906518a90d66337812508910b160998995048104ce0318b57008a09043038cb118aa1b5c37b88750f82465c43f876d26f204cc1b142af877e45dc16283e2848348e4095c6d700c604ac1da807f008a1bdc43f876d10ea4de462a82431c3504ae095824100c61b5c0228b57063e0abc1af835924050d8e36b86f710ea4de4777831f240600f43d4917686bf0c7c36b804524062b3458b42af80c62d5c18f82410dae01146589203055e0d6653281031a5d0abe2b88a650ada0afc844892d1b1904ae03186d700fe011437b8875055e253c9bc83b510fe1db4128812a855f1b5c02286f710ea1f040318b5706b215b4022806316ae1b5c37b88750f820abc1acc359117215ba1acc06304822992157c0630ae2342412acd8d09ea3372120cf0700c601fc36b80450dee21d443f876d26f20ee45ab8eef045204ae70d8c54824f3924221832501c7094c006407f9962018e031856501c601fc36b8127008a1bdc43f876d10ea4de433b8a01151a04ac56340e380c6158c03f81270a864a740ca86d7008a1bdc43987c910ea19dc0718a8c80ff01fc031807704aa09040228063024e09542b182af0dae1bdc439918106be150c1ac8bd714c50d6636b86f710fe1db443987c9230221d43e091d3117203f453583c3261e28b4816835917e50d7e2a18a370dae1bdc43f876d10e61f248c088750f8234dc59a83c3261e28b48168bf301f20d6634288fc855f0954031807700fe0abc08e8180855f049c03f806304aa158c157856500ee16b43828b6d06a31bcc39442af808a1b5c37b887f0eda21d43e08911055e2cd210fc8b508b603dc10f42afa06e2d0212ac6d7024e011437b8873230221d49bc867320620954624412b83c625ca071c3bf26f21b5c19385cf02560d8c07185050fc109568bb86672059049e54d806300fe049c03b8ead0483369c0c081210222239421b8098830309441a881810d824a9a0c0c2511b4e0d4447486c11e79049e54d8063008a158c469806300fe0114093808b0b5a01dc0ff81c102e6060407b86d70dee21d49bc8ab92406279458e41278de6018c03f8ead0ac6011464181270b5a01dc382872916d9049e81b8c9480ff39d4427917d10fe1db443a937900c601dc03f892f04a20aba03fca1b008a018c427807722fa21fc3b6887526f23bbc11482ae80c7018c120807f0dae049c02286f710ea0e8c9bc8677253a2adc4e091fd216e2a320c1d0b723f9018e03f8063024e095436b80450305095609386731491060e37b887f0eda21d41d19379076a094470d8c1d185209440c1412b8dae04aa120c063132a0902127c333066212ac21b8447005509060318f072471060e28b91b482571a54334905880ff15b4031812500fe04ac503866f0b52110c1208255001904ae093806300fe04ac092824f0cee19d455089b721062a12095c125049e498c095407f80c62b8491c406386b2158403f818306b2018c5eb8045166a15d422a435986be01fc0c18063024e0114777822908fe15d494e890b22620d6223fc47f226215d45eb83598dae1bdc439882710f61d5c51f8a1f06b2298223fcbd714cd0d7e0c1812706be06542ef86d7008a1bdc43f876d16ba11fc3429047261e03143f844558dae1bdc439882710f61d5c59c8b2306b22d520c1c063024e011422a85130a76158425882bf0dae1bdc43e876510ea0e8c3bc89d9168e2ce459a81e323d647f48da9065205e115c26d803f01f603246ff85c30f0e060c55a453b8a261154031807f024e011450586d70dee21cc15f8bd721be28342f98f5d0a7644c450a453b946e347c4968cc08a271154031804506be290459c8b350a0640d21afc45500c61b5c09380450dee21fc3b688750f82244436b80450dee21d49bc8677253a0d7c54685030d2a19a48ed445580c6115450d86750ade44c451544559cea0ee403f86d7024e011437b887f0eda21d49bc8247055f386c50240638ada018c03f86d7024e011437b887d0eca21d43bc8a1b0b52110c15789d9168e2ce48f585b11682144c1f380f703410abe50d84430cde047c6eb8e4915621eda0d0d1eb17423c3a031c56d0dae049c02286f710ea1f048e980f700fe3bbc1148e4900c6011477786d70dee21d43e091d3007a21f43b287790cee19d440f8a2b19f247ac7b281e30b5e16dc2d88cf1019214ec2e181a080c71b5c09380450dee21d43e091d301ee01fc77782291c9214943038195140a3bbc36b86f710ea1f048e9803d063e21cc3e49379055e0efc2e7869506c6037c107823300c6042203fc83d0b8a19cc03f8454907b37e436b8127008a1bdc43f876d10ea1f0477791d3045203dc4ac92388b8b15b491c8df9024e011415f85c50ae24224710892d1c9d171636b86f710ea1f0443f876d122224ba28bd1fd084203dc2e284aa824f2a6c6458ef5024e1b5c02286f510ea145c1d18c8323fa03dc50b45c58d8230ca28bc1250a2d14fe22183e68a2f093c33b8a91117e11262218a071562145c2e2424f8a7e369c128824f1866) (ReplayFast.packedGroup 6 0x9fc7e242f985d61d1c0d442e99f260b8a032c2490692253c0a780991ad60cc436086bd0d86090c15f815f07aa0cec3948e0d05f211bc036843100c60ba44cc839105c243b48aa8fcb0082019217cc3491ad61af44a7815f0e523834124814f01320cc412188ff0b0603dc1ea90890b8a018c2bd82f90996267217cc3310d821b0c12182e905f2198c3e7881885f31b0436182430c7228d420f84c924210ba617c82e90992107a2e2c9a11332175c32684270a621d7443e93310de90196032874b0d5208c46ee820f221a12448914425884a171469445d791f64d5c1e083c316cd09261248e048b8712e4128915a8693060c2e142ef8c020d220bbc2a705de0a8a00fc177122e007c45745cf917623022e2c423084e3402212c425084e3392155c8cd055624822e1d25b0b3b057c03144a180c6496a234c39704e510ce382859c87f7018c1eec99905c244ea1d7c0ad01360c6a0bbc9170b4205dc015415f82be0204726843324710e4632d801086ff4e046b743539a6a2f7c5348d7b0fae316a199c487090a0a9217dc70f07f624aa139c8dd0cf219ec551426d8cf6367208acd411fe235fc2d88d6081030454040816508d1045691c808102ca220a040c39104c602042b581151e3e04541d78987247108666b592388243198c1ac4115822a39340908a4f075e026410c82430477092c91c421987220ebc1a985cf0b8a0c44331823a8243048412184a0824302043758391075e0d4c71e86c30666058c090827304da0c4410c9353002109b614e809504da07641ee421986220a049a9853a822b02042b5821901021bbc197837f075e1b344c38f1f05f6198c3ee886302290bee040826f1f3d086610c856b01010866307821884e705442ae423b9c7a0a8c198827284330e443ee823b043211a4844844b0cc611fa10cc3910b9e092c3318219054a0bec2e145cf872238f414e833120b6170e0b1809484771f741c8823b08d20d1e22582dd211108ee72680810d9a170c02783470476236a2e1c0810dd60e4471e829d0d8609b40b1809502a215740ec85c28a771bac39f86428a6b16047ee41a9835211f429a41a99f8a11dc8a940ef804e1142040c0ef03520e4407780810a761e94145935c8b8720fc1ee41198e4604642ad40ef8102170c39280ee8b87020429d872701dd14ee3ee857a81df07f408e80ee8a6b11c47e340818fba02021c9c3931f45145e7b5847d08e23db2128c25119b9144e289862b0c5a4522289d0ff0c52441a08ac52d02290e660618066872711dc87f434d80a21142077c393075e03bc2004081810206a41a689710a26496a1a6c0810af606a61c983af0a2e39440b286b70731060e1cb92388103060c1c881a90aee02044b88535107e46cc1518331069a416a29ac1830496175a1a6c1f124b506a62bd8183072e175a0d0c5350699060e1c883af034239345278099030625c40d485c51ce906a629d85c283430f7c19d81a9049614ec0d045c3867606a41ef81a0840b14c494e41a983520814289c393075e144c1c986f3075e0a2c2e74205872606a41d785c31c7a217c198820503e20a9c151831104e5173e4af857a8b8b10dc7444205835214ec1c983af0b8638f435e85c50e4e257c45982051ce91716379857a8b87092c0d485d70a771bcc0f8866284470d4c09086cd02662324171808f013a088a25cc967198612e4669434d9f4e11c47d440ef869a03bc0b8453588fa11dc887452d8efe1e3228bc3af0526144e0b2835288ff115c240847b1f71115e7e0847d227d11566ae8d7b0b7a36ba1acc55306b110d6954901701190b7616e8ed4823314f421a81188893083483f825e877f15248a443599f8211dc8a3434b86960d621dbc6c1083d0c5e36d8d2484a33ed467041a98352060a103c7cf0cc645420d4c57701020ebc1c9895f040e29a40d4816504c619cc6ce8727075e0e4c4af8d0b040b0e4c1d785e704a204cc18b8b6d040a48dc1874183830615ea1b1c4f51a190d7e2dc8a6a86b335246c885bd1db90d2e9718ee11db90b767608ec4858b02c49a342af83b2315c05883dc83432d5c0d08cb08483496c09993d083530d4c1db82dd135106866d48183872e0e4c39281a9247106068018f9482571c142d18b6c822f19bc22181168097012c724411198c23494639404b8cde110c2d4911b09a6012c0068325011a027c0f591bc81c7245c400407fa14a47e4196406380c62f640c1807f034204ac031804524aa0ed473b81810eee044409086f711ca21d421083a3175246d45d9407f80c6068403f89ed17522ecc7a58aee80ff038c03f81a100c607fc02292551b9203dc5d48be1116e2eca0d0c56d01c5060e2b280e2822719bc7248bb90226048c4674133876a06046d382510bce0d2c090852c81c7018c022807f01c604ac92a8359076a060407b81110242239421086fb10ea0e8c2988ba881c7060c0318aef008a018c03f80e3171a25d437d887f0eda21d43e08ba902662bba0c1c06324a904ce81a90150d4603dc489833e81c7018c03f812b0cde110c2d480450cee04cc5758a7d064a038c07b8113024642a44678d468267018c0959255008a018c37d887d0eca21d43bc807f0cde110c2b185a9064a04cc0c180e301ee044c09181a1119e2b9c9fc8bb881c7038c9f241a18daa19bc2d480f70226048c29a88cf1772))) (q (ReplayFast.packedGroup 6 0x11b2168c103068a184c85f41a585a206921c1c26f069d0e06094894e86d309545a7434f80da3792010c01500410d261ad8bf4866337b405783d504de1fb430d827f24fa098a02cc0c718a500860108058860309ec90842b38cf2343a092c8d108b2049212ac679165506ce296816f112d04ae1d990748253284c04241118d661fa4467408584aa04441a486f30e52021473a83b902aa04ac29e8128825716ac1dc886f025612b403c935f0a420f62042c6f304aa0d24022801102221ca473a83b902561bec43a83a302aa0cc450e856f202a0c0407b84210956021435f86b90d8217fc1598a330366267212ac56d022239d41dc833103fe38bc12a84ab0a82021436086b3071a043c09f8f5906f102161dc808484ab15942c880450dee21d41d18421069d021625585ff119e02144ce411186d2044421f893a82230e540088349008a0da412a83811a1e341c37d887f0eda21f43b28873230221ec3ab887526f21f0408843818de61ca437d8873230239d450780771712343c684868319f226046784255872a19d412a4111870604441c08391072e406c03f8a24872f301c6059190870731d45148cf707ae30321c0c383144601fc59241118cea04441c043958ada0da6008804506d10e4659389d113990e0e6018675184d0e062fe8c8886d7142c9fa43698ade2874177876686a707f4203434f8ade46d440f4349840a0cc4307865f070e263c153421b8b5626ca102c60f066208141a7865712ad0816198804504360d241d985ab1cea0b8c15483870f4a158c08f887903fa06fc1de81730b221bd443a93790756081210dc33106920ecc73a82e310f20f3c10d419182ca06421a7c38706610d261988e7507620b8c175938f0e8e0e1c14e433b870e0a741b5817082a70e2404a81531e5d0cc650c80451cea018c85082a90dae1bdc43a9379141226144fb421b84360af432f9237251d0cbe18983f0860315bc22d8a4c85f31f4459a42ef820622a470486f485d3040c6c088b885773cd4423427387c207b2080c0650202117c297424b890a15ea120cd2d1a26117c6604219841a0c02102cc0f187e13d45fe41c58e3207140ff872883e31c9c21941838daa39020afc09b24fd053620789b51dc503ae540867d1745039607b804a80a301445da86df17a9014637086e31aad012e29f804a802301440088f1f030501460088f1f00a208d41ca80510481023613c837280a3057c0288f1f00c501460f892390496057c2ce8381130e0cbc5df88670e2e39d402884ab27961afc359808d029a09ac10c837701ca0e0c4674051a472092c73a8a070b3a0e045df8051086e08141c081431f3e028c13380ea840b108407b810d0b221bd443a83a3040902362698049011a133404f841c849f05441b9424988320fda075c6ef02be25f47d8814313124cf4075855c8477430c1b9414d865e0de49d1814c84472a9c4e44219a0824cf42ca414d865e0dd40af8bbf26fa0de40a6829c829f1b543698d4c826711f4781412592aa02ca008c395002104769128176803f28f422f8a548023057c00883b5003e15e42504119958619ec5634057890e05da00fc01f0aee015a00fc011076a08ec0088717003e38b408c834f0d82093c09941198232049408e813380220ed491c411d872e15ea08cc56b00af057c00883b50941007e00883b508d2057c00883b500c62a92008c057072e0864008801f00ae1af46f9405780ae14e40af806307aa0f7202bc01f1aca004402b801f0b4e046408e935d03fe06fc076817104f2249208cc057003e00442d3811d26ba07fc47c40578aca004600f801100ae1b9c2d6814e802300a400f8133023200441b69238802304cc00f80290232004448a92388023007c0998029023200440c18222848734dc7d08d2e8233090c4c840118232092400f80111ac909260af801f023204cc031865913321a5c32d90890e520f54124841500f226ba124c55b0cb6196400b8027004615ec0d482870a7508c636183b684472654331414f829e173a08cc2230266007c11883970232254c1b48249003e04cc11182310a721964372895306d2180c1cb8027159648e2124c57908a108c60af83d5044601e400f81330e5226ba111c133003e057c03a805700c613b4349853905fa088c32c86e505dd088e0af83d513321ca44d786bd1cd20aec149886683b700cc44c4191808605ac0e24133803e3c1c4ca827280cb019447940998dba1c7c888888c80cb2e041e28b6917d1007e1a4801f0492090c09982e91ad60cc435b86bd0d86241c111401f869235ac03282f90a7209244a7814f0132160c19882430aee007c0c888ff14da15e418e86bd02be0f542b5816302ca0544477817703b61bfc70682310b860c74118853907aa06a420a84cb09e2297a17cc2490692253c2c18d6b066201942bb801f02be15e41ea86590ad60594477833b05f212e489b42f987aa0d2c17c433b86b2040217ccfc908ee455a118c9a10bae040429785ef0696252498c87cc80cb0d2412188ff00ca35ac35e8231120209240a5809902be245c03189990aca11541a9423180ca15d41a4858301ee090c47f815f07aa112c84485c500c6109411886630f9e0b8429c9168846335ac198824304920cec31282f921d60afc1868f6f057a409c8908039041e08c43cc86a9250e1d2c96588472212) (q (ReplayFast.packedGroup 6 0xe6c0fe80df08de003c1d9840106261c3c5cf88c303a63fdc17d809112a610843d687250af606fc08780f701420d642a9828103264fcc0d0cfc308ee45220c9c6810a76090c77b82e0826702fc9c593e881bf064c06f81fd073604cc7c4419381be0e6c0c981331f75064e0c980df0736065418883df081e4d4c0d081a9053209fc145851321ce4414220915083533f0c31486311f820a047d141a1923e1ff438d924e8327037c007839b1f7a04ce03680aa81bf003c0fe839b032a030c1ef80670e9e1c6c0f38ed32192183c865400f83fa0e6c1d9819506260c641ef807509d612d40ec81d303ae100417d82b501be064c1468281026606841a78dc1001e06a40618abf21c20ac486241a98186019c3a78ed30e36079c14190b8801f030c033874f0e36003c0f3905e801f41e48349073001e41c20d0c0ab0267017409981a10a2e224c0d4419383fa0e6c03a84eb096a037c02e83b303a6076420082fb06260c6415a852d00ea13ac25a81d303b20c4c1cd81fd076610043878ff706320bec15a80df00ba06fc08789f10916422206fc1fd076601d427584b503a60e6c0ec84010e1e06fc0b280de831f2f7c1738bca81bf0f7c1898195073607f4246807509d612d40ec81d303ae2e7c1d984010e1e3fdc18c82fb01220ad40df80f70776064c7b480df1ee63dec7bb924f06921e5206fc0df249e3e2c0c78f84832707f41cd807509d612d40eb83df0626065424681d903a62e7c1d984010f5a3ebc3878ff706320bec04882b5037e03dc08783bb0e1a1c1c0ca8193051a27c410e41939f3a3e647b18f7503263e0a10ec01104ae0874245857a877712c42d7827504fe0a041dd40df8f264a143ca92bb01be24c40bf8543085f15f42e943bb9f123e6c7bc8fb91ed23f0423f80c70082037c30881e70f2a1e4c3f99285085e24640bf436d8056200499143358cc61f3c82741e5845241b2055c0ab01c2011466f40ab99c242240f28c6701022c8c0708cdf17ba21d43e080ab04520cd2055c1e518ce020459180ab143e0ecc0708cdf17ba21d49bc81290b5a2ff411280f703fa37240df8a9f02e6392c66e41e581c2337c5ee88750f8242240088b2303ca0cd66cd8bfc83cb0f7c0708cdf17ba21fc3b680ab143e08a40948bfd0ba24dec15482c1020a2a7a055c62b01c2337c0558381197a19e433e8cd7048e2a7a055c0e119be02ac66082ef01c2337c055810d03ca2e52055c0e119be01140ca80ab19ae038466f804b01ee42a4114811283cb330408180e10776337a070d08906da03841de856b198e079463380810e4a38c42b98b23143e3304081846117f9079667080e107822ff2070c56b06da03848308c6681c333841b6857719a2331c5ed888d0f06222c1d185b90db60d542b98cc11b6e0cd447180e103ca1364956436d8c5618e46708b9517fa0f141b68c67064e15dc3178cd119b616e432989ff25c10db66708b9517fa0f1419383a10e4a15ac1b68cc719b618be67086dd0ae615dc6608cd10a0616e45ed8361115622343178f568c7315ac663436d8dca0db21b0c6dd06c24d3c8ee44298852406a315c0111645094e1d187c105a101fe3b687690ed601fa11fc253047e00aa30dc0cd21dd183e26f92dc897b329452c81e31b0504567de8fbf0b023de2077c11505ce03bc25e8d508c07135c259879a89cb11c4821437fa4ae49e42a484e5123a3a62077c4bd06fd004e00980ee89cf13a427391448c03436c04245fd888615022f3ce490109173e3878e248b9704348c342ab8556269a1b6c653092d084e1099332866b331c6688a8f19c10c3e00a825301120c3a051c24700ee028c4ce8089119e4a9c01541cd848e0c4c79080890b96073414e8335119e0db22e5d0a104ce09ac15e45c59b5e35ec6d18ecf0d39073637781cc86db01a4015836d086e0a4c25545c38db647944478d24876f040c5cc83b68a3b044c09441458cae44f2051c013004e051428e80a311b1167654d8cb0899f133c396870901d1160e27a8cfe8abb29742ae8b528adf10dc22388008abb040c69541cd866e4f1a0a3c147039a38cc609455b862608d2264c14711b10fb62e584a307d90e0e03680110dda13241c1865b0c06014c245411b876607f408d453f93364642297c5030dbe38521b1cd8f06c6337a11dc13f047603c2151c2a302b60dca28dc26f238913360cb9382866b0cd428d44b99f2e2d5a051c0a309711326376826f0fd24bb4183838281af020c18a80d689730f6499e935080ab01a402a4445a4964e3c1ba41238c0e3bd202ac0890246111402a44ad80e628ba250c2e308db4e3c14e44699cf2019a22cc04708a1021e228834d010d10fe3e0937907ed10ce1738062886305ac0b28dc8883b3f0415d9022830716e40c1405b8626107402d4425a4be100220fc31306a5064e063819285cf0e5c0fe839707ba2b5404585ad1256107c545831305cd107e56a805b8626016a20eca8b05cd10663588f60856300cc158411b8236021a1a9c3b307360d4a1fbc32d21ea15121eec607129d0f3e33d8a86876f05e471f439780c601141cb83b58c0e40c21d3c6071d8e44c469743978ce6004456a8bdd10ea1f043038b5714ca0e5c91688b91a5e1b446c6856306260e6c6ad85b92116427c1de9252872f25c456a4395873601b418983b105c60e9c4c54391877a) (ReplayFast.packedGroup 6 0x83c020840b04661e643d192870e66491c2169107050e395200ec65d21be091c00d8bd700f21b2479e8bb9095610dc09684ad030a0ec40d4801d05b601440318801276200ac06c81850762018c04184c705b601dc25686450962092c37d838d027e21cc41380d7146216bc074828702ca25fc1b9823b077a1dcc2be8887027243a48a4914b20a2447c107803d029904e612882431b4a25046af40e9827e0e342ef84b1057e0a740b8869101d20dc43ad819081af0e340b581f713e60a72028c2470956007404186c900f204b40c28bb921be06a45eb8077095a1974028824b02d605b40fb829d01660bf417081a119bd01463648079048e12ac09681850cba2f5c5dc90df00360044028829b035e368c03b842102ca337c06b845f03ce412a028c6c900f2091c255812d030a19745eb8da3003a131c5dc90df002201440b381af00ee108466f8f0501ae117c871885b25463eea028c6c900f2091c255812d030a19740d78bd71b46007404184c705b62ee486f81a900ee1c5c25684210022006c09c824b146216bc0f781fb053a05c409881d7016609ac02881f91052153c06b41fb8e2e01dc0f781af1b4600441c6805119be07e441491fb01ad07e61d185291a622eac5608c1e83df14042cc921481af035c68a41398496222451881390b9a163444281710d8a0e3437840d7985638ac59d401d97ae091c09682e5003a1b2403c84ab030a12441d8865d0962181c031853907aa266417090ed225e40a410c910c803b0074123812d05ca0aa40d484ab0d9201e40c2865d0c8a0e3406b81ef050e05ac0ad816506e623d44d4858883df0e34236401d848e12ac3648079025a061403b8bb9003906a63648079048e12ac096818500ee1c5c5dc865d00362f5c05881a905ca0c040f78c8d0496061405780b105ca0af401280770e2e0fb4378824883df02bc12583ed144e0e3448285ea8353091c25584c70d9201e4096818505b62ee45eb80770762197412585390351079e79d8b5a835302bc2ef865d09aa02c45eb84b1057e13c42f483d903520a6c142838d00c62664170910d1f96448c06191590cd6084a0d4c191050e056c1b983fa832306447d98fb704e63e220c8c0c3101a068423b83672251061638c84cb05d504b612384ab17721974008807900361b24189830d05320a5c18a81850352064405781e7041221c4125812d191a15540b884f10aae133a0f3c0790d92468c16f91888323091c0c8893502aa1c5c716419197ae091c255843703ce06a4140829705320c4c5dc8f3d0cba01e425882bf0d9207bc12580770e32132c0fc80630322368a0fcc0a1099107be03c86c923120b7c0f381a905020a5c14c83130cba2f5c25882bf0322368c4f7806283cf06a41408297048e12ac14c83131772197486f8bd700f21b240f381cb03b207e40318da303de12c415f824b00ee1c64265819083f307640e581d505020a5c4bf8c2303df16942f541e783ce091c49a806f11da05520f3c313015e4df20d4cbd70a71061614082970cba2f5c0c284ed232506163648079048e12ac262871905aa01dc86f8bd700ea0c541868313086e2ee479e81850d6a1adc93b802b0de204fc1b9926b267a28c461141858d9201e412384ab098a1c6416a831317ae12ac2638075086e3cf40c288ed07aa075448641858956131c03a8f3d030a15bc1fd418580ee01d425586c90d8a49dc1ba851f0836018c29b82e1133206bc82990a3033640a203cc6b90e0a1c2c5eb82471e4a14e4255818500f22eb41758299052e098a0c2c6bd0d620cbc1f88ded07aa0cc414b8730803b1974125401b80360ee44b08071048e1f7c00e818526c6128c49a401da3520ee400d89611b92039c90f901d26c5006e0f781fb02c6091c1dc85ad0116070c4f581050fbe006c251801d1339064e9d5899c832306447e182bb204906469f782bb203e18c4809412584521db4487410b821603dc19687bf0f82354c3f283851009042e2d6808b077237240e181dd0215043e05f87f081eb453c1df907881e7163c25340df8d7e1b0407a40918ac22d5a013c53308a1003e0fe839b01be009c00782991e09003e01381fd0736433c1cd81fd01be009c04883b3021e003c0798400821f11d42408f8e81e71c9438780df08de009c087809107660c4c145826501e606443f587ce821f07f41cd8005219d02461889352804f0c449a9831906260e6c06f81fd08de0244034829904fe09940c981a9015e043c14583b302b6009c07987eb001e100415187250f9e389c0c7400f81be0c6423780690532043c189800f032606a407983f5015e488418c8311243e16340928881058a33bc287857a81e70c4c1cd80df08de01a414c828b04ca064c057831904fe06a4013818702b603cc15188ef03ce011492d41e79c4e22c2079c5ad07660fd420c87e91b89009e0b281fd0766064402187090e2616ac2d3858b276a37ac3e28025004e03cc30286c50aae174a0d4c1fd076605944364193873607f408783b3096a07640e984010e1e07e2087c1651c890246048893907360c6406f846f06b20a3416e83130342064c34f821b021d064e06f839b08de0d647a7809104c616b488b410f88961974485820505c102460ca83df0122135408780bf24c9043e04883df0736003c27780c7032a493c3c88fc315123ef2048c3110632))))) (q (q (q (ReplayFast.packedGroup 6 0xec263869f27561cd4030804d0076131c04784eb266e48f2030c4c724cd001e01d84c70d3e01340478415089a44643038525003240fc0428fa30062065487f82bf00ea11dc06180610e9617c4354810901b2001c11f823321ad0216026803b098e1a7c20a8487089a44642b6857317ae091c04283628113025c00c903f0136036c044409b8136025e7d18019207e00dc1c980968137026c21080bd003240fc023848702d642cc0ad906b21fe136405b9101082a034400480cc81a300dc19c899f09621dea066c5df0bc2440c2ea9091019a13d405540cd803240fc01b87a0816f136405e8037096e103c03e88030eb21d543b892bb0c461dbc08393970646126c2a3854b0bf23852051c47121fd026e87e8019207e00dc87f84d9098211c404d409789860342004c4150a86025c237848721fe3e8c061896f09b2028c3a4881324f2119400480f320d6156442c9102812f025c7d185630199025e05e811121fe136400c903f006e10542a180610e921d4c93c873708ca0024079906b0ab2440c05b8097216502de00c903f033a178405b40978a86105487f8111017a006481f803700c21d4c39b84d90e9249e42328009012e03ce3fb91ab09b224c474c90912206490c07940cd9956404c088841521fe13642a18047089a12c400c903f02d6056c859906b07d603343aa4111882a150c00c903f08de0e4c0238e0102d6158c22690132166056c25883eb20d61d6495d939681cf41ac06d8e9881c3152404440d788ea02aa06ac16b1f45027e7528e790c0501ee2cb812e803300640b28fa30bbe43fc06a839309b2030c04f90fd0a7a01ec25884f90146204a03dc09f21fa030c03d80190bbe00ec52293d3202610544b791010ea612dc0e440d58aea006204fc07b0032177c04f8ea51cf21e6a03dc07b202606d485981950032177c06381e90f2a3b4c0b28fa307264fa205bc0b7100e25ba03dc1651f4602dc06a807b25d503567d18749072625ba068c96f016e2142066d27924ae119400481368197031c2344019a1fe058c8598165018e006423784d90173028c96e40b5808a08d2051c7c71f45027e01d84b1098232648094035863e18f48e9401982ca006401a857b0726038201ad0ff0a8605947d181632166279c0514019813e14f487e80b50a4a05947d1803500323a9205ac47d02ca3e8a04fc53d097e43f200cd0ff0e961c0c00c409b817a24f403e409782ae41aa03dc4d921fd00ee06a80b521fe032c809809701a242cc03d90fd098200ec272881310224c04741932b038e026c2a1857d260d01ee04b848700f602aa04bc0cb202643fc26c8fa301ce03540659013098243f404b809f013a43fc05c90b30fce01ec19980aa8173404c7d1802f09b201ec05a812502221d643ca88091026033487e80d709f202e425884b72122249c88040d78bbe057c2be84c3013702d404d83eb00fa3b8c06b40cd89b2130427d40cb80f6032c0668fa321664fa406a90ff01963e8c06690b30222033c87c84d900f602d404f87510ea64ac439b84ff0bbe35c462b90fa8223150c2ac89e720d503a626e84fa81ab03a406a90fe81cf01ec05a8df112dd035604d809d013e440c2f090b30c16404c0889101025a026c04e809f0bc242cc305901301aa43e4073809b013a027c2f090b30c16404c0688fa300f62532088c5e12166035487c809b013a027c305901301a23e8c26d807b081e12dc08888610eb21d54980876f0d4a16c424c4111813a039a074d1030222404c09c90b301a206140749100830b03447d1802f09b601ec3ec812d813e12c4260812c8273136c03d80b5013e25a440784f9096212dc260812d2201049603d81248223440c06790f909b601ec0888bee825b499c87e4111819a044485941259da625ba088c969101d03a67d1802f09b601ec74240e7857e0b2c16190d7157643ca06bd03f01ae440203dc46f016a0e4c87f80d30196034426c847108ea43e480990b321fa441498b807a8113056c835407b808e022425884b72202105403d844d0a7a40fa044c4130526435a03dc08900f6186486b40d7832a066484880e70319028e0a8906a8113113c7ed84b107d640fa041c6c9231501460e182a92079010619086fb118e402c092887e8057091c094401d848e00742a08bd721be010403b86c900f200ac2108f250d6617b42fe801b00224b0c028804500c60e3437d914710ea0e8c0558241010628fc22f8a60810746d4a028b3880a301dc2108da318b634d45ad8d5d064214ba020c247003a150436480790e32132c0c9402b87620c4c0c2401d803a020c12380510cba2f5c6d1801d0c2e1acc36085ed0c8a437c03c84b1057e1b2430382e10a7201042d0871900ee337c6d7932700561c7c44687850c66117c6ae402b877a266492c8355071a4e3c01540418cba2f5c00e853900a20b841238da30c2e191486f82bf0c0e022438b807709a636bc16d8cdf1aba117c8b190f1224a01043d484550b850226028807921a619745eb801b05c217146c74051803a17fc123805100ee05540418063071a028a041c5ff2142492c4a14051848e044c5eb90df003a185c2ff86b30d821974123807909620afc36486070af616948c489712796018c1aa838d088a14e4015825100a20a1c16e40518d661b0492c811106f202240ea88ec8057450488f90e92292) (q (ReplayFast.packedGroup 6 0xf8c1f29197236e031477542058192136c56c41fb877a0fda0fcc515057107de33b8c5483df169403c884a83d70f3c60c41e18bea22e20efca4703af44c468c40e58dee21d43e081df068a03940eb41df8dee21d43e08d9b13f244c460a41d7808a1bdc43a87c11b3630d433a8c04839f19ec59e41cb848e04e20e4c2470a39045e09480dda532045c06e41c79c6a2a0c16390dc81d72c5c07541bda29a18b48a241b58116278a0d7c0f700a106a6008812c834321d43e0819d868a04b20cdc33f02590236147808c833344a489a83e12191064e7a393d10036496a0c8ce1d1c3e1c620c6c451009a0baa0c2c67919cd05fe32480aa82fb366c61f41638a8a065c196415f899a4b6a0acc5a71465009e20b8026828f072c0a34037806200da09cc90b0c01038e33780e2826f19bc4324021804a0082096c0bd16b5049e9b8881d0d7a487438583c9133a1ac41be4049809210d2092c033253d044608686fa821f366c1968105845203dc48585e6803b091c00e812881f70bbc68f40b7874620c405b40f3a22a30fa073c3c525cd038e2d4812681c336bc1e08cb6807f0e3477e4037806e00fc7a040dd977204a206acf4d0e5103464ef8344819b144c1fc40cb8d9241f2060c17923d6078c55a8a990b660fa416784ba817b02445ae80bd0182108406640bd96ba01145ee8873230202f45a089812492032c5a340c196ba01145ee887507462d5c6fc80b9166a02f425c865516460be42118b2b0036199406040cd817a02e48f7874305f100ae00d802a81832d743688b01017a2d0405c8b3513b205e454c8833106e21dc3b586f726b60302065c565167102f66fc80bd019604a205ecb01017a2bbc193804516ae2d745ee83c510ea40e48c340bd96ba03345a38b571602011437d8875017a27642b0887f0eda21f43b28873104e0e8c6fc88e707ae2c6418780e301a20ef406a8bf9242e2ce206ac6d106aa02e459a81e1242e2ce428191fd0b7225ec07d854f09ba4ab2068c0450df621cc8c08b570e0a37e45ed90ab167214646f040cd96ae02e458080450df621d405e89d90ac20e8c9bc85a11bf21c142be86c9166a177c7338b1916ba258c8eb8a2107821a1433381df075625ac2e040cb848e29ba05cc0b914de032c5a780b90055032e12a80b99bf202f42b6804b16ae02e45a388e70cee29e419280cb16822b5c47b40cb8daa0114856848d237903060868aee817b2d5c6fc801b0ac102e62b18b3880b70ec40fe85ad0116016c0e040b78a0a087a028c5ad0772022c0288104814700a400b8256813f3b2c5ad409d8182073c01987bc81374fbc7e1409782f24d6a044c3c10b9502162d2838080eb1f6c4b7403b92ee44e200cc09d05e637d2003c03b2166001c06180d4800f006481f8007220243fc26f803b216605ac7d18393232900ee00c903f0076021403a80c70bc2404c04490fd013612c4522819503d21e5495d90ff012e039a04dc09b20d6027c04bd0ff012e056c1c94097800e44042078ed32602031c00c903f07a6025c9c48fa2813f02142f080c7000e4404409919e8137006481f80db010a178406380072202138427e881321fe4aec74c4089811201d480980850bc2001c88084e1003240fc20684b3013e3e8c0518011007e108406384f9102620543f9871b085607a40818195108a2c82044d0ff08de026c04490fc8137001c880840f010a178406384e10966027c27c8fa31026025c98083d2812f0384042d103000e440400c903f21fe137c207808500ea0e4c06384752026441414c829302b643e486b906b007a036c04790fb0ee6441c95688fd24e61b8c22f85470652084445584e2811f35c453b87b4810b440c05590ff000e440400c903f08de02242ba80850a861564352809720d502262378007220243fc26f8487018e02e2042d0fd000e440404284891f463a943a4876f085e1872042d0fd000e440425980c708de43fc882848b010a42440e984e5102620449808e830fa61874289857d25a902160028007220212cc0638019207e00fc20784df007603740cb80892026023c2af80e9010a43e488390d705e6176434690fb0fde49d430f90f304160b5c15b408f896600fc20788130fe618342164085800e44042af828b21f100264c185d2800f001c8098009216601d600c903f033a0222003d0ff001242cc03a84b1000e43f423884d9018e4a9203ac0092166001c87e80c700ea13ac0424075800e43f400c903f011e01d42a1855921fe41ac26c84711076025e8d6939680eb43fc0478009003201d47d187470086025c2f28fab0b1e4b4204bc0751f46010c3a3808f001200642ea8fab0b46310a03ac4d9000e43f42058075011e16bc00490b3018e006481f803f091a3a9498d874924f205640e386df012e177c2ea909101ba065c3c7817f02fa187c8b7850b064217dc8e4409789b2023c00490b3003240fc04b90910b1e310a04bc197021d023e00490b3018e001c87e8085a206178404281e9032a1d1c7d1847d01961e5a042d0ff000e43f43ca8ed31d4a3e8c980910301c2071a03ac007014643f2004c00921fd01862be81ea8013136400390fd02d6251c7d14007803240fc0039013001243fc04480bd033a066c859909102d63e8c1c985870e92055c835837f037a440a003c415098e013400380610ae2114a030c007090a) (ReplayFast.packedGroup 6 0x371c06480751bb202741508dc30cc60834312825f08924bfc6d8893f1bb6183c6ef409d80a6376c23a8ecc80eb014c2388dda80a700fc23b8eb108ee014c53a82911de5014e237803f000a1b2436382a10cc63a5c31280c308ce4cfa024c0051b9a0124029800502ce3b5a029c0051c321b1c36586cd00ea079c04e80051b9a00fc75380c30e1a0d4c0028ed7032a00c4029874b0be21d2494392570e261c540ae8e37157e036c76d8107021205b495f8e6f1ba612a437e93971d7e1ffc1f185032596085c7ae87e280eb02740028dcd007e3a9c06180530e9e1c6c3a4925700ea065404f80051dae47bc0ae816d10e638dc7379181157e07a45ed9396813f1b242198d9e813b00141c68ed680eb001476b838d072e01ce36486c70d961b340968d2702062962029c067000a012623b8ede807f014c039803f009201d415f82850d921b1c05a80051dce3a841608ed0809300fc029804900eb0e342484049807e0a1403980050e2a0b8c04e8f49007e0a14002871500e60b8c04e807500910276363804515b501d60028ee7013a3a8201fc00500e6014c02482a70d921b1c331846f007d01ce029827704f63bf402286c70315012602482771ba1012602980491bce011436386c9000a37346ce86cd013e032438a8dc300ea4c3411682eb127e377c26b92cc80a7029c0398149000a014c06780a70c4a1c5478e8f4901de3bf413b80e8813b00cc16688f080a7001409980c304d2033c05386250d921b340a48f1d1e9203bc26c805313ae3a84019813d0e921d2c93c86a9123e3c9c49f82211da22e4404e86730465052632d8285056202aa099c0a700e503be7a4848b015503a61758ea1127e00cc09e8f271c524daa067c0a7000a3b9c6e68edf08ee196c05540a7819e001405382771dad033e00280a71b9a12043128e8b185a1d44137872f019d029e31280a7003209bc058c46f0162033e32884330c9d02c639d875322e9029e05380ab08ea376a053c26f0d8e1b3409680c90c4a1b2423780a7266210cc3278bcb1b3e1dd437c87b910e621fc8c0820b0615029e23780050d921c5436386cd0ca2367442a92791ba209dc6e18075261a0bac6ed893f123e377a03acdc30c223762039cde700930a146e8403988ee02aa00cc4810155001600280ab0072006449b4039852a3bcc14a8299000a02ac23a8efc8033006414b8ef2803300140558477003200e46f382951df9006606b80058e2a0064002804900e60af40aa40738092006403988cb1d85012600c80730e2a0014037846f0d921b1c13e8295052e0a2475c8de71da2382c750815505560b1c03a88c506aa10ca00cc019051a01b414b846f1ba200fe7478ef309b22aa201cc2970532374200cc0190072018c022803e80731b243638f46803301b423787150e1a0e6c00c84b503ea10041e88575009100662ba839b1dfa01b436486c700320e0c0868da31de618a429c8f0080330c6418980190072374423783990ea61cdc3a480c3015e3bcc24580a7004a0d940a484b11c7603a41bf8f0109de3be2053c6c90d9a014c0bb4039815e006438986ab0d4e1ab4312863f23aa09d42778efb0b2600e46f18f2d1e323a740ed8f2280930e6c18c831306220f7c00c87130e2a1c3435684b503ea100462b885703a205c42ca80391cfe378c7308133105a06540248e0680731b2436380ee8033006413e82811dfa00e46e88ef308f215a405540198d56029c12480ab007200641cd82b480730ae40534019814e006432d80ab05320a5c15a4019834e0ebc48480a70c4a150c35580190636034c06792b704fa09d46e88dfd1d1e3bcc01c846a80331aac35380b10031069e15d81a7059e07640ea848e859f0c341ed42bb8576029c35586a7052e09f431f42bd851a3bf215dc1a71dda1b1c031899885731aac353827f053218fa15bc4b107d5069e05386af04de36620c5c53905c23c02053c0a70d8e1b2414c8297051a198c2a18e8f1ba200cc2428ef3034e3bc2053c6c90d8e029c2ad85650d8e1b240c586c70d96029c18186c90d9a3bf415b8d2716a23614653838d179a373c52d86c703250ade77e82951bce0adc36386cb014e0c0c3668d35025a4c346c78cb70cf219ec68682bb071a382c5ef808b1b9e29a2053c6c90d9a011429c8f3305720b4c1768ea1057a0b0c21983551dfa19e43398b57045a09f41c382951d72379c40b87a72656101470582d7014d0b0e6cb86831b3d0af63648d950ce6368215cc0450a723ccc0228ed10cce1b246cb80451dfa0e3421942b79d420a2477e42b59ba20ac623b8ef285470f0c3f2888b07c61ebc06285bf0fe1041677781051c450a3e51081dd07820fda0acc72700f20562139c04500220bbc05e4265968e03ec5254255802202f2128d23113bd03ae0758a6e83ef07dc54641c79c6a071c3dd901884970a6c14c80948493196c95b424194b202f41778d26831b47a40c6421f8452087a007c00f06a508fe173821f86d22c5c10f423b808a0e041148eef043f2b7c5e4421d8452004410c421b8cee299210cc6f3117a04b2109c31f1149029636f894a8143028405285da8423044498f417d82fa2d1a107c1130af50306088887f0eda21f43b2887510620e8c3e087791afa4d941078b47163a2c144ee80c108b5083e6cd89f4841740b43d784e907860c7c3b687690e8a))) (q (ReplayFast.packedGroup 6 0x3cc54a4159822221d41d1810d02b10556088887f0eda05540888875074604340a681599dd216bc69e80050b6a116c906822282ab320c3a083e4829b326c0798d8682931c244ce83c9038104f6383841e813b056404e894e8267040c5b840a78b4a029a095c1110079037e06f88ce821319ec693410794f2040c55641059efa16047e740ff9b360cb411481ae8007000c43840ef800604aa075c00303e103a600181c481cb000c88b40dd8006235a06dc0032319033e00181b8817b000c41a40b58006218a058c0031071029e0018e66813f000c38c4097848e00f2047c081012e023c02585630de6004401e822901ee1ddc4e781a10de9025e040803d0452004412380ea811f02040158e75010200f411480110036086201ec081025200f406e8081025200f42d6801b008a004437986fb10ea4a7404791730259023e9bc806307661bcc096821915ba07dc0fe81bf087e05cc1e28ad124aa0b2453f403d81021474055801101020114485803d0de60844439918110f61d5c43a87c104864a440968d2f1a5a28dc69b8ba90be60c5c31a80f9232e474c07f91db0c66344c10684110d0e159428889811a3d00f60088081008a04a4258890b25221bd443d875710ea2174379812d05de29944f68a6114d60c7c7778e230be61a0c31a8ed9007a03f4319895d041a141c2828623029a1ecc33b82ad0ce1020e2d080048103018c91c808101060e04114823e8107020404f808305ce25e2041c2e7011e360c258809f010602ac04b80b1014e0012058c09705ce48b48f7887307523122053d1ef10fa1d9443a88310f820afc17386f31926031c2798a59031e474c975815f0cfe158c7a1409f80b6023c05582e70b06360a047c08f008a025c2d382030e4e0c4c20183bd110e16bc2f5409d8006080c39383b1036a4634045896507924d24941899c812f0b9c6cf408f81060b9c0408045011e2f3c18f86d7240615b42ae408f800601141d8808305ce020404781f1000a02745ee8e2310ea1f049bc80970ada094204ec0030106023c1d8809d03e200142d28e6707960b9c0228b6f02f20bd4732829b1cad0276173823a811f011417389e914ae0c7c5ee887510e6460400193790da20ec40f889fd000a25748d783c5130a19b42bf408381020b9c5a74075a6560ada039c6e9092d019e16e80aa807f1c941d980830d623972002c0051ada00fc0338abd00362932033c2bf24b901265ee887f0eda21cc8c0902b14423b949bd8089018a13a4999403f807e01246bd4059884e02aa024ca47009209cc68c405390fe1db443a937927264dec3cf9358809315b46b38049007e35ec0888873230235f4029805923ca00146b981451ad9014e03385df0696012401f8d7b021a35f43478053057e044443a93790da200445a08c37148e0c84112933b213e13740cb80c7046e0eb202cc0670bbe0d2a029c073002201d402c805280eb479c5ab4073802201cc55e8067009200fc6bd811110fa1d9443a93791afa043433d8c31148634ec190822526762fe40cb82c9075901ce0e78a7280cf00fc6bd8011017a158c0294059807e35ec6be86d10092043407282290a39014e01f81df1af500fe0088b410ad600fc69f8c3708c2040c52340498092014c6bd83971ad9014e0248d7b00a62ef45238045020a075a029c011168101260088b410ad600fc69f8bbd03c2291a01fc5731a3100163398d76800700140b78002800b000c0368005007e3bf477986c70156000c365857b02b6150c71d804908e23bc2024c0030e261b2438a870d0d96011c228840902ca0a4c14381911d1e001c01e820d01b61fea01fc0490155001601f80ab000a012623a8ef2800b00fc0028ed70192000c36486c71dfa198c14382930c4a001c7478ef3041a13641e3403f800600fc2448efc807f001476b85df00061b2436384871de63bc4415800704f23a3c30880451b39002e0d68a028007001400580c300a602ac024803f0d921b1c366812d00ea023c14e82a50452191432d80071ce6016403380030e9223c49438072811f0124029800b0186019c3a892b106121d4c39b808f013a136c0bd409d871a030c033875125620c2404e80c300ce1d44958830906161b242ee895a811f002c061804900a6019c3a892b106120e3402c8d71011e0276364843c811f002c061804900a6019c3a892b10612023c36386cd025a001400580c3009200fc02980670ea24ac4184830b071a02ac364809d045208b415090b51b3d027636386cd025a1b249708eef1b3e191c05840038d8e1b3409680670ea24ac4184830b0d92000c0198baf25c2256a03ac16d00e9023e36386c904d901d636386cd025a001400580c300a602ac024803f0d920a7415282290c8a196c00380670e921d4494392b1061201ce1368eef04ba084490082148017002c6da81671ba1002e005816d1ba1002e03a80f700a601246df80591bc6002c6ec84b31bbe032405587130e2a15a42ba8ddb0baa13640df80730cf64b32005c053007e371c0248dbf00b2378c002800b054a0e341cd815d1b720e946f486bb1baa26341ad8b8c8017014c6df80ab0cb6376c029803f1b8e012402c8de300ea376406484d909ca023c4098dd50016208c6f4407580ea3adc36486c71bce01147a34075807e014c055800525ed014e024803f000a1b24363846f00a6) (q (ReplayFast.packedGroup 6 0xaa49c78153077a20140224049822221d43e0801d002201146cd80b8808b00cc01ec023189100ce0e4801d807a1bcc0198247003a025c094814b071a01140e685650e51011601e803300a6011412a82ef0056405451f803d00662f5c2c88247039604ac43a83a300a609540558097071a140c8da84211e6217b4435833d08e2438a019c053007a0954011808500b6044443a87c126f203ac07b80330116372407f804916e63092019c05300b6044443a83a30046018c2b48033236a353a019c08100b600cc031805301d603dc03f838d00da05c4011912b0262149c2b4810d097e060c67540818046367a03fc05b00c615a4019811110fa1d940ee84bf0046340c03f8cf480c700cc05580231b06008c2c14033810a016c08888750f8200f412a81ff00660d1407b86268067021402d838d00a607fc01e809d021a0afc1148063006612c404589650fbe372420e937f0502093a019c38d0aea07fc08683550de6112c04090c7227e3ee433180bf0066017c312826f0e92001c94382608103044443a87c10aea02ac01e83b90b4e02749bc810d04aa008c2118d0318e20a3c6044063810a00f4218894e80b7018c0408085007a0044011805b043e0e52042c0450022008c1204053807a1bcc0428053048e007404b812902960e3404481ef039a15ea044cd37007a014c04b8bd70112090c2e5408999060f0460e4085807a008c0e58d2680a7008c693403d808a00f4088887500a608a43e082551b3607da029cadd2472014c3798139010a12ac35f86c101120e345d283bd1422221a044d239025204e402986f3041d021691c81390252014c379820f247204a40298139253a108431080050b42044443a83a30a5214049e4856f088e2b7437980b1119e308c2d78f71034500f691c821d0079014e56e804524720954029803d04524cec0fb405383ee014c1c38add008a2f7443a87c1253a09546cd93d70452021407793790f820ecc10181fb173d014e56e804517ba21d43e082550b3a07dc044902b0642366c333805281df086c4e0403d827200f2075d01504a9025e0e5809681a3465c6cd80d081d3043c09640d5947628da064c571011d01fe5fc8cea806f0444439882710f61d5c086835508be18dc195855080470f7412a8433022221d49bc87c115aa19cc01180ff18a9008e01186071d8d008e33982550866044443a80230ac6094c69740238ce6356c0118433022221d412a93790f822b54303867318aa03fc76340238866044443a83a3004602ac7a882550f8219cc697803701ee01fa01bc2550ce610cc08888750f8200dc03fc32d18a900de219810d04aa0ed40888875006e0f9c21088490c1208ac11786730f8203e436a887d0eca21cc8c0887f15aa0cf4344850d18aa01fc09183b101d636345fc91910c46031c141403784aa10cc08888750f8221cc002843b1b3603243048036819303242b18270819310cc0888875000a0e8c01180ab25be18ea060c5a927960032011c673004615c41d38254804710cc56a86f30b5a0ee404580231b92070c0fe812701d1008e56a857104aa10cc088887501160ee443f876d0746181c37980f70c8208a43ef83030046052406d857501a9008e0ee81ff03fa008c1f48c8b23fa320a05bc0ef000901462c98004806f1b541b5402380a2044443a87c102861bcc011838d0a3609bc18e936124d605ac1378011053a08a40cd40238092032402880110ac6044443e876510ea1f040ee8023000a00dc114817d1926030201bc0c900a201241c680b700ee0e0453681470411008e02480c9123603cc9a68023016e01dc02880110ac6043401b838114da16844ed403783461c740a1838d06aa2544183808d04f615a448b9077209e3f0484e861b089600dc06187b081e70324024891b269a3eb402840c980a21bcc1c48569015605ac0904023816e01dc0288563021a012437980231fea0c4c2b48663031a06cc05540b78022158c028811110ea1de402481dd016e16bc731800501e6032407d85b5168e347c5258103034903ee4d28b5281e7044443a83a30cf603cc2da89c314f6067c55740f38cf6044443a83a30f822d1c68f82d1137102de0ee804900a2158c05b40c9938e26ea05bc10d1dd22d1c07d889d04c9012602480518ad20202024c05119b207fc5a38c3f0ac6347c024811110ea0e8c9bc87c1021a07f40ee80b70cf619e406480f308b603fc6578c6f051e33f2064c7c10c2605f205bc1ff00a207740fe814c80a307740ff856303fa33640aa811110fe1db443a83a326f21f0408683550a863ba426d80b702b22d4c654901507d20f9407b80c902ea37fc39c93bb0b8e0f3422d8d9b097e08a41668d0300a22b3a0acc1dd022221f43b2810d1dd216bc0ac40b7822221f43b281dd021a3ba42d780b702b3324c7318004816f07f40868cd9022221d40ee8ee90cf6136c43f876d07461f041aa8543016e29ec54e892907ca37fc9dd872b079a171c97d8d9a816f158c0ff810d03ba3ba42d786f3016e14642b48c22816f044443a8005016e0aca0aac10d1906347c5558155021a3ba4088887f0eda0d541f283e902b22cdc1028169079a01040c24159a22a19cc60d4155990634ac4d88a2c8093336408681fd03fe158c0ee871700ee06dc0d581550cf619cc0798159152629c40f58aaf120608ac02440f39592) (ReplayFast.packedGroup 6 0xecc20385ad07160a641318d428103000c39280b680ff000c392813d01b501ee2bc800280db4904001405b800649040088033166a01b4210805b00222d3c03cc0031cba1974868406d802201dc0368b4680ef15dc001406d80da01be0088b5c80db012c008806d0a7e2ce2036c0110971016e0018579000600441cf8577168e00cc59a805900da19640018011073e15dc5a38033166a01640258b390a0614a4410874d0e7a016c5aa86df01fe17bc4cb80ab0c2a16dc08b812480db000c0198011166a012c59c87251ca6125c5ae8b550d9e01962dc814280b7000c008864502fe394c5aa40559ea600e4825404b8ad6000a00cc04b0032043406b8fcc8097012c7e9811f1fb1014e0298055003204340824055803204347e840538252043c054404b821e00e48b04049a282047c8a44045808a3f4408f8fd6808b043c01c915e806f051c7dd81470032451a019c573000500ae00186e50ca63a02011c0650bae04044cb401f91121c740b8401d8cb2000e022802b003a00dc02d80030ac6007c040401d800615b400185630102016c02a8079004601dc019806d00a625b405d80e7003a07740b9896500dd008e0018571006e025c00e80230006006c0718325009203c447b4049800616a4716804b00f623da019c049000600cc04740798ae2000a03bc049028a008a024c39b000614e404485710056081c0018443026e044c1498110808b15b4001403d815a47d2001c02b0006008a00fc05500da01fc085808b0851000e0d4803d003e01bc024804500aa05e40018132808b052c01b807700f200f400f808316da0154074806f0092000c394813301d6048201ec03700b601e4053806d002204b400f806f0092025c0a580450162015418793d7076e1efc04180e92302032c04e808523ca380c2d783bd00a203c401e40cb81d217ec06580dd0ade03c411840b197ae016c00f8011016214e4042824721420c4c248839b053a0594828414b80aa007c0408049002204b40588460822b045401c9145213616048a141499aaa16f44e9414781ae00e47e040cb81d2032a088c09d0a72022413d81110135050e07f899682170154001801100fe042c0964033947200ca00bc25b002e10545b14111a28204448a4412b8aee04aa09cc05907e504ae2b6812b002202c2095c7270b4e080c2f58727001d04a67ef85351f01049e093803901ae3e52093cf8f00324352091cd5502fe353a090c173000902ae24180aa823f11c4055411789ee02aa088c4730155043e23e80aa821b11ec05540ff88be02aa07dc57d243d00162ca800481f3166400240f789260012079c4a3000903c6252800481df062400240eb8b920012074c51900090396382800480f710e40fc404f809e01ea043c087089503862c288370ec61dac44889e081930f0c3f282a307c9030638090c8817716d43e140b9830e0012001c00301c102c600181e6813b000c6d14097800626b2047c0031549022e0018ece8113000c170408580064212040c0031ab901fe0018cb680df000c534406d8006363a02dc0031b5d01560018c5a80a7000c5ef4049800634d2022c0031b5100f64009216806f000c92d4033800608d2015c00327a1008e0018f46803f000c0c9401d80060d8a006c0e510d1000e00e8049011e000c00f801d0a3a003200fc00d003a110c947811110ea1f0400886f30452093406080f70339000e0018e74801b48e4001c0030702091c4a74003801a00742b6802b019215c42b18003048e08e41c682450452044443a87c101560afc008802302fa00cc558801f100205cc444851b006e27546cd89fc806f008c0a78011022221d43e0817d10fe1db43bc803d008a366c19f8c25188a1a843518323006d0116022802300560044589878107d22ad405d88a0807b01140088023068a3c3c5894033803a032408888750f821de401580450022008c07b88f7068a245c58989d515fe2254002401f8006091411c801d001a118c0648ab101e20c1a006c01d0ada03241c68003048e08a408888750f8200ac0228011004601c403788ad11c20d147fa8932800700742d48e2d0006003413f828100a5003600e80c9008a00cc011856d071a15c40158055021a1bcc33182a702d612f48674003803a03241c68055006615c437980030cc60a7a001c01d01920e342b8802b0ac6015401e8033021a02ac01186f30cc63bfc0069147275e14f4001801f0faa0cd202ac01d0066032408888750f8204340228011004609bc3e5805b063a01544008ab1071a03dc0a88165053a0d041b9830307222c4a02ac0550039016e00e8055003a03242d4803d04de1bb4022838d234e47143f48e2d03aa05440ad873f1bda2ac414e89a3044e0b5424a4053803a03242b8804181560e341ac403d80a601141a8400d803a03240868571015616a41c6805508ae05940ad849f001a099c4bf402b80da19dc02d802b003a0124047811110ea4de43e080450022008c01e8041162603fc54b404180b600f491c804900560074047810d0022010405c403d80b600f2036c05b0046365a031c2c31b29016e00e802b022e093411e8443023e0302015c94f005639d2024c57100390116024811110ea1f04022801d00221bcc0fb80e92471014e2b6801c808b0114024c0c9003901161d8831302220e1c43a9379009208a412a82e30942)))) (q (q (ReplayFast.packedGroup 6 0x1d400e804f0e221c3c28493630842227c0098415091a1fe45658087114e29b44a287f502e603cc7bf8a52811302a40324025804a012c04480a7015329645e58d4f1b5a367a053cec7009648b481886731b5a356a012c07700f600cc68f8bc5009600445a380a71a3e040c6c880251b06352402c8c590191029e0088b47014e01641098bc4814f2f048068d44807f00fc6d240a3a266449c1f090c6813b00f465c408f811e0dca04bc27904fe192a011c02323b1000e32280970072000a011c5b10b7a3642010c00f047a0082006c00d0045000e0608002812f0604001407380e6000a04ac00d0b39024e00689ca811f00349a6408b8d36000a044c00d1de9021688e800281030034820407f801a47da03cc6e9000501d6372800280e3003464e406d801a322a035c00d190501960068ca480c3003464d405b801a2c62029c00d1959013e24b8002805300345c24025801a327a00fc6ff0005005600a8a3680330e840014017800602fc018865d00be112c03a874a802b000c2bb8d37001a320c68f81e3002a10a460e40158096344a006c003073a000c2bc800300ee00cc0068d1f002a07742b580171752344c69b8db7078a3072006c00300523974359865d002a003400c81dd0ad6005c03b805b003e00945288bc5063e46fc1a140258b72178c42089932371007e0018e5d0d6619743038017001a016c51f8bb3063e007c21080248053000c2b58029008b09c46a74029803200540ee800d00b6140c01485b90bc621041d191b51eaa016452c4029802e01dc036805b00a6360c5e28d890a563abc40d4019800600642b5801700da016c5f08da51b3e357c18f86e100b217bc2cf40198006005c006805b0cba39743598079084229ac0308be0802b000c2b580150842006402c801f801a005c02d807914b22f2c0f08d4e8033000c019801508421c946ba8aad0cf601e46934015800600cc00a87251aea4a7200ac003005215ac036800d002a006472886cf003e298451f806514d5007e0018029002a006472886cf0ad6005c036805b0f160c7c5f08bd300ca2eca00cc003002e016c322865d0032040c3c5884d0d420c7c30a8bca8033000c2b5803300da003400f8a60802b000c01487251aea15ac019806d001a004400a80190cba26f400fc0d51036209c51f85030dbe03fc1af854c803308a400b806d0066007c00c40158452007c022804f00290116001805b020622943519405104a1da445c881b0e4a35d400b806d0cba01145e54015802e01b40068171002a05da027c15b002e01b4019801982ee237c00c402980061c946ba856b002e00cc03b806d001a016c0298d1f14a201ac32e8e5d0d9e007c03885311036209c0278171026201fc3c5822902ee237c014407f802e01dc036805b0d460c7c5d884d10aa1013e0018053006601dc68f856b0e4a35d4035865d003e01c4298881b104e005c72e889b0d9e00341ef8a5100da016c0088a03002a05dc0938229009e031c3c580d90d460c7c5d884d106ba1542038c421003101ae03b811880c30c7c012d1bf0f15007e00187251aea15ac006801f00d639443598061012a0a2c2cd8025137d0186001856b003e01ac00687251aea4d2c00b806d002200cc030849104fe09e40e38107138101861de801700da003416280610622464c57680cd12662982030c053002e003402d801100660a7c11480d100c201c47c387be80d7000c029800d0e4a35d49a58017006601dc02d801107be0a64125829300c201c41de85b91b6e2f6c44582af24661f049bc8fd510a640840b1837a803f000c00687251aea4d2c0b2856b002e01dc1ef90330126007c827829904960a4c822903b05960abc78d81ec803f035c82540178006005c02990610e4a00cc006806100e216e40408421003e07742f18db710820ef41d183ff236a2aaa00fc00300fe003400b87250cc201ac83080330102004c00f889f071600446ba892306760c640b08933137d020600187250cc2019c035c00320c21c940b58d752471005e001807f0e4a198400b9049023e412a00bc0030e4a198403f906107160034019844b00aa05ac14c806b08b235d42e7801680ff000c392866120c20034008803314060d34001857902ca019a038c00d00b600cc69b810314d5018600180330ad6016c51f81031a25014e095800d00b600cc68f810314a1005600880330029009602d80110066040c0848106802b0054012812e808b08b45698eaf150100360fe800c80871b6436d8d54807f16e46c4400f8cba000a006c00307661c94203800d00f60a2c1468036801b000c1d98725080e0c4c001800d0e4a0ecc200840705e2003c02180d302ca06ec5c3829900e202cc1c582c48053000c2578e50801f000c03d80332482003c32e906102ee008646f8020801f01ec0068033068d00360018579000601fc2d683b30e4a101c20080110066046c007803f011202bc0e8852102ca0204006828d04ae028c44f8044801b000c392800f0766100404481d10b5a02042908165015e0214920840700660034140905b0052237c022c06100a5003600185ad0e4a0ecc20080890a4205940e8892b248215ac2bb8201001e01fc203808b098e0114006814905fe0fbc31883fc8117000c2d6872507661004044852102ca074400781148113000c392808507661092042c0030e4a) (q (ReplayFast.packedGroup 5 0xddc042808101bd008600a888901f616b4028401ba19243342a49062802b045407b400d801a056c03b802100360034025815102ae03b400a83b9037e16b44a74015801a0544025803300f600840088015004601640148025168e35245288bc50a060ba2014c01116ba29ac0818054804b00cc00a804b001a04c400880250052396459c40298db6140c2dc8e90804b00340a88054804702246c14021801a056c00d82471216003c08e401b8036003c91c401b80f600340ad8036801b01ec012800f003600340158279006d006e00d8025001a05ac13c828b0052003c003802109b6008c01a80ff007641cc3c4834925b900d60148077007d008e010800d003609e40148077004a003c16287ed019a00fa010c0290a860094007807700420abc8a680d722890086012800d003605ac13c828b0052150c007807700420274066805306ae066406b91388043003400d8279000e00940079137037a0d5a00dc025001e00da006c033004a003c2a084210b3617b448580290022003469b8b5d17c202c46d2400d804a242c007922502ee05942cd8541008e01dc359804f0e1e00d447586b9006602d471680df02e6233c38884210d7e00a42a186db0042006c04b8015053e46d440d9181105e008c077893501e601442d7800d0e410086012890b001e48940bb81650b36150402386b3009e1c3c01a88eb0d7200cc05a8e2d01be05cc46784210bda00840148043017216f428592e701c20f0c5ba4043802200548da881b012227ec05281f68043008401ac0251216003c91280570a810086012800f121600a403b8033004201ac0bb816500d2166c2a093b50d7e1acc210804f236a1c3c388881b1c5a20bc06f81730046014c07f86df012a265c4ce85af098e0142014c06d0066012c02180250052242c114800f17ae01d403b80111d022ecc59c8d491a262adc12c8035010e1e7490c830501fa16ec9824043805200945eb8adc805300a40258d548053029c0258025001e00445d98b3900521a0c6ad4029863e0f0c7548fe703ca0262012c04b008a01dc03780a9004a012c021807b002200a45a38d89178a0c7c09c8d82805300a42dc805b01fe265c47180590ec22f2c448923480b73654281801100b246d440d882516aa02ac5e940298052014c2dc80ff015a0192014c07100c2016c01440b1863e14ba056c059132d02ae8c08eaf041502a60198a528147066408f80a280df01bc053c04b1abd01be0198be11a6e01bc18f807b014e04e46cf40a7804a3692036c04b00d9016e28180110bde01648da805b1eba206a012c07b0049021e18f83c325c23aac0f28360804b253c01980252472) (ReplayFast.packedGroup 4 0x1ec019844b096200447c48171018e0d345018135032a06b4000807d1e7d0026002807f02b6003446a808d04fe0a1c039802b11460092003c07b001a01e44d580a1007a02cc6dd8c570282074c719837711aa0cdc003806904fe0a1c1b680730e1e002420a8049006a028c22e4007801a0d547e18f891ed23de426e80c72581001629c800d06aa0014011815b052609e40b58007019a355407a801b09ce031c6594023800a003403d80411f7e3f0c13d828d1f6600dc00680071f863efc274835502ae3e24062809b19650016006807b06aa008c00280411f363efc7e1828109d2001c106825d0f564bfc8d5802902ae3e2406392dc805300341aa8f6906e64e1417880811ef10016006815b04fe0a64003897f06e601cc17880810e1e0014066814921ca453429191448047003403d8355004600a47e190e902b6059483c905105b21df49288817000e0a1c8a880f5024500a6006835500523efc14e8fb309d200dc0ab836f1f123edc06283e115b205a49df40379ed213a400683551f76152409d92bb251100a6014815b005500d6896810d224d00ae0068079271e0de417b83728053009415f816b001a01ec1aa88a300e60a1c003856710a63f5440b81172361009691c8023801a01e403d800f01160104475829f02b601a40b2826b0b36))) (q (ReplayFast.packedGroup 3 0x1ec0618033253e004c44f803900ba00440168031005e1144013884300aa407c0058014800b01ec02e80668007000402e807b00ce000403d803902ae0544006813f02820174020800f0066112c001805509620e3c00b8749203e1dbc02684c708a2009c8a1840909ae126421780208003003403c803300f60014217803d013a039400380af09d600240208fbb00ce3ef400f800f089612c40418ee31012202c0f992bb0f0e1d7c000815102ae3d4c7c4869907d63de479f804d017a027c0d88884800301ec0068041001e00cc22584b1003e0004049808f019e09ec1408f3f1f36104c7d94001801a0d547b493851ef2) (q (ReplayFast.packedGroup 2 0x401c80030a724522001c00d00f6000402e8041001e00cc00280130896227c01c8011000e10bc0418003005a00c40178451004e210c02a901f001603e2001c001001a01ec02e8041001e000c0028007085e1374019844b096200e483980c306aa017c3d8874921361dbc3459143093a19cc031400789ba) (ReplayFast.packedGroup 1 0xc8077001a0004001807b003a0102001c00102b6003403c826f003a2aca000c04b00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40096 : (runProg 6 (evenMask 217) (s40096,get4 s40096 0) p40096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h3 h5 h15 h23 h28 h30 h40 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z6922 u28 28),(R u1 Z5 1)⟩,⟨Z798,(R (R (R Z4976 u56 56) u93 93) u120 120),Z798,Z798⟩,⟨Z1655,(R Z5532 u93 93),Z1655,Z1655⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z271 u5 5),Z3866,(R Z7275 u99 99),(R Z271 u5 5)⟩,⟨(R u84 Z1003 84),(R (R Z5219 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 Z1837 40),(R Z5613 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2825,Z6340,Z2825,Z2825⟩⟩,⟨⟨Z458,Z4352,(R Z7591 u28 28),Z458⟩,⟨Z1177,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1177,Z1177⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R u108 Z3117 108),(R Z6566 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z4638 u56 56) u120 120),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u84 Z1422 84),Z5434,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z5839 u117 117),Z2310,Z2310⟩,⟨Z3441,Z6777,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z6998 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5001 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5550 u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6136,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4078,Z7367,(R u71 Z324 71)⟩,⟨(R u84 Z1019 84),Z5261,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1898,Z5636,Z1898,Z1898⟩,⟨(R u57 Z2946 57),Z6394,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4416 u93 93),Z7652,(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),Z5356,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6652 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4704,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5460 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2382 126),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,Z6807,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7100 u99 99),(R u1 Z45 1)⟩,⟨Z899,Z5029,Z899,Z899⟩,⟨Z1754,(R Z5570 u93 93),Z1754,Z1754⟩,⟨(R Z2664 u99 99),Z6204,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),Z4212,(R Z7437 u99 99),(R u7 Z340 7)⟩,⟨Z1077,(R Z5291 u127 127),Z1077,Z1077⟩,⟨(R u40 Z1937 40),(R (R Z5669 u56 56) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4470,(R Z7747 u28 28),(R u76 Z525 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5394 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2187,Z5794,Z2187,Z2187⟩,⟨Z3333,Z6723,Z3333,Z3333⟩⟩,⟨⟨Z702,(R (R Z4934 u56 56) u120 120),Z702,Z702⟩,⟨Z1557,Z5488,Z1557,Z1557⟩,⟨(R Z2423 u15 15),Z5972,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3564,(R Z6846 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3821,Z7191,(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5048 u56 56) u120 120),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1779,Z5587,Z1779,Z1779⟩,⟨(R u84 Z2712 84),Z6282,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4292,(R Z7522 u28 28),(R u1 Z402 1)⟩,⟨Z1119,(R Z5313 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6508 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4544 u56 56) u120 120),(R Z7801 u99 99),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2271 108),(R Z5816 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3382,Z6749,Z3382,Z3382⟩⟩,⟨⟨Z773,Z4953,Z773,Z773⟩,⟨Z1614,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1614,Z1614⟩,⟨(R u40 Z2463 40),Z6008,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3613,Z6882,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z6936 u28 28),(R u1 Z16 1)⟩,⟨Z808,Z4980,Z808,Z808⟩,⟨Z1659,(R Z5536 u93 93),Z1659,Z1659⟩,⟨(R u54 Z2567 54),Z6092,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z292,Z3881,Z7298,Z292⟩,⟨(R u84 Z1007 84),(R Z5227 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1864 108),(R Z5621 u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6356,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R Z462 u12 12),Z4364,Z7597,(R Z462 u12 12)⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z5341,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u57 Z2093 57),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z638,(R Z4648 u127 127),Z638,Z638⟩,⟨(R u76 Z1426 76),Z5438,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5844 u56 56) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,(R Z6783 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,Z7008,(R u65 Z33 65)⟩,⟨Z864,(R Z5008 u117 117),Z864,Z864⟩,⟨Z1729,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1729,Z1729⟩,⟨Z2619,Z6160,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z4092,(R Z7377 u99 99),(R u71 Z328 71)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5642 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),Z6408,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4430,(R (R Z7690 u28 28) u99 99),Z484⟩,⟨(R u57 Z1250 57),(R Z5369 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5777,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6668,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,(R (R Z4720 u117 117) u127 127),Z680,Z680⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5470 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z6811 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R Z7129 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R Z5035 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1758,Z1758⟩,⟨Z2669,Z6228,Z2669,Z2669⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4242 u56 56) u120 120),(R (R Z7446 u28 28) u99 99),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u54 Z1083 54),(R Z5297 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1959,(R Z5679 u127 127),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6464,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z545,Z4482,(R (R Z7753 u28 28) u99 99),Z545⟩,⟨Z1328,Z5401,Z1328,Z1328⟩,⟨Z2207,(R (R Z5799 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3351,Z6731,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4939,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5495 u117 117),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2428,Z5980,Z2428,Z2428⟩,⟨Z3572,Z6853,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3833,(R Z7205 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z947 84),(R (R Z5054 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u3 3),(R Z5597 u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u54 Z2726 54),Z6296,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R Z7530 u28 28),(R u65 Z421 65)⟩,⟨(R Z1127 u118 118),Z5319,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),Z5717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6528,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4570,Z7817,(R u76 Z589 76)⟩,⟨Z1374,(R Z5422 u93 93),Z1374,Z1374⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5821,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3388,(R Z6754 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4960,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5512 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6026,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3618,Z6887,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z6957,(R u65 Z20 65)⟩,⟨(R u1 Z821 1),Z4985,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1674 1),(R Z5540 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6112,Z2576,Z2576⟩⟩,⟨⟨Z296,Z3885,(R Z7322 u28 28),Z296⟩,⟨(R u84 Z1011 84),Z5236,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1879,Z5626,Z1879,Z1879⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6364 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4382 u93 93),Z7609,(R u76 Z469 76)⟩,⟨(R u84 Z1213 84),Z5345,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2105,(R Z5752 u127 127),Z2105,Z2105⟩,⟨(R u126 Z3203 126),(R Z6604 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4670 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1431 84),(R Z5442 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2339,Z2339⟩,⟨Z3469,Z6787,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7067,(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5013,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1739,(R Z5560 u93 93),Z1739,Z1739⟩,⟨Z2632,Z6180,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),(R Z4108 u117 117),(R Z7404 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5277,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1924,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6422 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4450,(R Z7715 u99 99),Z493⟩,⟨(R u121 Z1270 121),Z5374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5784 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨Z686,(R (R (R Z4728 u56 56) u120 120) u127 127),Z686,Z686⟩,⟨(R u126 Z1541 126),Z5474,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z5954,Z2402,Z2402⟩,⟨Z3519,Z6817,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R Z7136 u28 28),(R u65 Z70 65)⟩,⟨Z908,(R (R Z5039 u56 56) u120 120),Z908,Z908⟩,⟨Z1762,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨(R (R Z2691 u20 20) u56 56),Z6244,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4256,(R Z7461 u99 99),(R u71 Z365 71)⟩,⟨(R u54 Z1095 54),(R Z5303 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1975 u118 118),(R (R Z5690 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3019 57),Z6486,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4494,(R Z7768 u28 28),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1339,Z5406,Z1339,Z1339⟩,⟨(R Z2213 u44 44),(R Z5806 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,Z6737,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4944,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5499 u117 117),Z1585,Z1585⟩,⟨Z2440,(R Z5990 u28 28),Z2440,Z2440⟩,⟨Z3589,Z6860,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R Z7249 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,Z5198,Z961,Z961⟩,⟨(R u40 Z1819 40),Z5602,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2745 u61 61),Z6308,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4318,(R Z7551 u99 99),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5325,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5729 u56 56) u120 120),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z3069 u127 127),(R Z6538 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4590,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1385,(R Z5426 u93 93),Z1385,Z1385⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5828 u117 117),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3415,Z6762,Z3415,Z3415⟩⟩,⟨⟨Z787,(R Z4965 u127 127),Z787,Z787⟩,⟨Z1638,(R Z5516 u93 93),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z6891 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R Z6982 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5545 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z6126,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z319 71),Z4064,(R Z7353 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1015 84),(R Z5243 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1893 u5 5),(R Z5631 u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z2939 57),(R Z6376 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,(R Z4404 u93 93),Z7630,Z476⟩,⟨(R u84 Z1225 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2121 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6642 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z654,(R Z4696 u117 117),Z654,Z654⟩,⟨(R u76 Z1436 76),Z5455,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2346,(R Z5858 u117 117),Z2346,Z2346⟩,⟨Z3488,Z6793,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7079,(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5019,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5564 u93 93),Z1746,Z1746⟩,⟨(R Z2660 u99 99),Z6192,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4118 u127 127),Z7422,(R u7 Z336 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5284 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u54 Z1930 54),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2958 121),Z6442,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4462,(R Z7739 u28 28),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1282 u93 93),(R (R Z5387 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2173 108),(R Z5788 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3325,Z6715,Z3325,Z3325⟩⟩,⟨⟨Z693,Z4930,Z693,Z693⟩,⟨(R u126 Z1546 126),Z5481,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨Z3547,(R Z6840 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,(R Z7155 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5044 u56 56) u120 120),Z917,Z917⟩,⟨Z1768,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1768,Z1768⟩,⟨(R u84 Z2701 84),Z6260,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z387,Z4276,(R Z7502 u28 28),Z387⟩,⟨Z1108,(R (R Z5309 u117 117) u127 127),Z1108,Z1108⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5696,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3029 57),(R Z6496 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4510 u127 127),Z7786,(R u76 Z580 76)⟩,⟨Z1355,(R (R Z5414 u117 117) u127 127),Z1355,Z1355⟩,⟨(R u108 Z2222 108),(R Z5810 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,(R Z6741 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4949 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z5998,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3596,(R Z6867 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R Z7256 u28 28),Z267⟩,⟨(R u84 Z999 84),(R (R Z5205 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6320,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z446,Z4334,(R Z7578 u28 28),Z446⟩,⟨(R u71 Z1171 71),(R Z5330 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2052 40),(R (R Z5735 u56 56) u120 120),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4610 u56 56) u120 120),Z609,Z609⟩,⟨Z1391,(R (R Z5430 u93 93) u127 127),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5834 u117 117) u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3425,(R Z6769 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z794,(R Z4971 u93 93),Z794,Z794⟩,⟨Z1649,(R (R Z5520 u93 93) u127 127),Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z6056,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3644,Z6898,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,Z6923,(R u1 Z6 1)⟩,⟨Z800,(R Z4977 u93 93),Z800,Z800⟩,⟨Z1656,(R Z5533 u93 93),Z1656,Z1656⟩,⟨(R u121 Z2548 121),(R Z6076 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3868,(R Z7276 u99 99),Z289⟩,⟨(R u84 Z1004 84),(R Z5222 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1842 u44 44),(R (R Z5614 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2836,Z6344,Z2836,Z2836⟩⟩,⟨⟨Z459,(R Z4356 u117 117),(R Z7594 u28 28),Z459⟩,⟨Z1182,(R Z5338 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5742 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,(R Z6568 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4640 u56 56) u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u76 Z1423 76),Z5435,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5840 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z6779,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R Z6999 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5003,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5551 u93 93),Z1723,Z1723⟩,⟨(R Z2612 u118 118),(R Z6142 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4082,Z7369,(R u71 Z325 71)⟩,⟨(R u84 Z1020 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1899,(R Z5639 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4418 u93 93) u127 127),Z7659,(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),(R (R Z5360 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2131,(R Z5773 u127 127),Z2131,Z2131⟩,⟨(R u126 Z3302 126),Z6662,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4706 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1458,(R (R Z5461 u56 56) u120 120),Z1458,Z1458⟩,⟨(R u126 Z2384 126),(R (R Z5866 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3496,(R Z6808 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7104,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z5030,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,(R (R Z5571 u93 93) u127 127),Z1755,Z1755⟩,⟨(R Z2665 u99 99),(R Z6208 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4224,Z7441,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R u54 (R u40 Z1940 40) 54),Z5672,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u121 Z2963 121),(R Z6454 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4474,(R (R Z7748 u28 28) u99 99),(R u76 Z529 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5396 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2189,(R Z5795 u127 127),Z2189,Z2189⟩,⟨Z3337,(R Z6724 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z703,(R Z4936 u127 127),Z703,Z703⟩,⟨Z1560,Z5489,Z1560,Z1560⟩,⟨(R Z2425 u15 15),Z5974,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3566,(R Z6847 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3823,(R Z7192 u28 28),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5050 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1782,Z5590,Z1782,Z1782⟩,⟨(R Z2713 u120 120),Z6284,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4294,(R (R Z7524 u28 28) u99 99),(R u1 Z405 1)⟩,⟨(R Z1124 u118 118),Z5314,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6512,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4546,(R Z7802 u99 99),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1364 u28 28),(R Z5419 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5817,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3384,Z6750,Z3384,Z3384⟩⟩,⟨⟨Z774,Z4955,Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6018,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3614,Z6884,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z6937,(R u1 Z17 1)⟩,⟨Z811,Z4981,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5537 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6094,Z2570,Z2570⟩⟩,⟨⟨Z293,Z3882,(R Z7300 u99 99),Z293⟩,⟨(R u84 Z1008 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5622 u56 56) u120 120),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6358,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4366 u127 127),Z7602,(R Z463 u12 12)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),Z5342,(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u57 Z2095 57),(R Z5748 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6592,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4662 u56 56) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨Z2325,(R Z5846 u127 127),Z2325,Z2325⟩,⟨Z3454,Z6784,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7019 u99 99),(R u65 Z34 65)⟩,⟨Z873,(R (R Z5009 u56 56) u120 120),Z873,Z873⟩,⟨Z1734,(R Z5557 u93 93),Z1734,Z1734⟩,⟨Z2620,Z6168,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4098,(R Z7380 u99 99),(R u71 Z329 71)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R Z5643 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6412 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4434,(R Z7694 u28 28),Z485⟩,⟨(R u57 Z1253 57),(R (R Z5370 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5778 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨Z681,(R (R Z4722 u56 56) u120 120),Z681,Z681⟩,⟨(R (R Z1471 u30 30) u61 61),Z5471,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R (R Z7130 u28 28) u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z5036,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,(R Z5575 u93 93),Z1759,Z1759⟩,⟨Z2674,Z6232,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4244 u56 56) u120 120),(R Z7447 u28 28),(R u71 Z361 71)⟩,⟨Z1088,(R (R Z5300 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6468 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4486,(R Z7758 u28 28),(R u76 Z573 76)⟩,⟨Z1336,(R Z5402 u127 127),Z1336,Z1336⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z3352,Z6733,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4940,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5496 u56 56) u120 120),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2429,Z5984,Z2429,Z2429⟩,⟨Z3574,Z6855,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3835,(R Z7217 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z948 84),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1790 u3 3),Z5598,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u54 Z2729 54),Z6300,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u127 127),Z7531,(R u65 Z422 65)⟩,⟨(R Z1128 u118 118),Z5320,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z5719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z6532,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z4578 u56 56) u120 120),(R Z7822 u99 99),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1375,(R Z5423 u93 93),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5822 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3390,Z6756,Z3390,Z3390⟩⟩,⟨⟨(R Z782 u15 15),Z4961,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1633,(R Z5513 u93 93),Z1633,Z1633⟩,⟨(R Z2504 u104 104),Z6028,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3619,Z6888,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z6961 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),(R (R Z5541 u93 93) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2579 54),Z6116,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z297,Z3886,(R Z7333 u28 28),Z297⟩,⟨(R u84 Z1012 84),Z5237,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1883,(R Z5628 u117 117),Z1883,Z1883⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6368,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4386 u93 93),(R Z7612 u99 99),(R u76 Z470 76)⟩,⟨(R u84 Z1219 84),Z5346,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),(R (R Z5758 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6620,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4682 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u76 Z1432 76),Z5447,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2342,(R Z5852 u127 127),Z2342,Z2342⟩,⟨Z3470,Z6790,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7072 u28 28),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5014,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z5561 u93 93),Z1741,Z1741⟩,⟨Z2634,Z6184,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4110 u56 56) u120 120),(R Z7413 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5278,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u40 Z1925 40),(R Z5648 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2955 121),(R Z6424 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,(R Z4454 u117 117),(R Z7733 u28 28),Z509⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3321,Z6710,Z3321,Z3321⟩⟩,⟨⟨Z687,(R Z4730 u127 127),Z687,Z687⟩,⟨(R u126 Z1542 126),(R (R Z5478 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z5956,Z2403,Z2403⟩,⟨Z3521,(R Z6829 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z7144,(R u65 Z71 65)⟩,⟨Z909,(R Z5041 u127 127),Z909,Z909⟩,⟨Z1763,(R (R Z5580 u93 93) u127 127),Z1763,Z1763⟩,⟨Z2694,Z6248,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),Z4264,(R Z7471 u99 99),(R u71 Z366 71)⟩,⟨Z1103,(R (R Z5304 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5692 u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z6488,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4502 u56 56) u120 120),(R Z7769 u99 99),(R u76 Z577 76)⟩,⟨Z1340,(R Z5407 u127 127),Z1340,Z1340⟩,⟨(R u108 Z2216 108),(R Z5807 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4945,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u93 93),(R (R Z5500 u56 56) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2448 u127 127),(R Z5992 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3591,Z6861,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R (R Z7250 u28 28) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z5200,Z969,Z969⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6310 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4320,(R Z7568 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5326 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2035 40),(R Z5731 u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3071,(R (R Z6542 u28 28) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨Z1388,(R (R Z5427 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5829 u56 56) u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3417,Z6764,Z3417,Z3417⟩⟩,⟨⟨Z788,(R Z4966 u93 93),Z788,Z788⟩,⟨Z1640,(R (R Z5517 u93 93) u117 117),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z6892,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z6990,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4990 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u118 118),Z6128,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z4072,(R (R Z7355 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R u84 Z1016 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1894 u5 5),Z5632,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u57 Z2940 57),Z6380,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7633 u28 28),(R u76 Z477 76)⟩,⟨(R Z1232 u120 120),Z5350,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2123 121),Z5766,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z6644 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z657,(R (R Z4698 u56 56) u120 120),Z657,Z657⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5456,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2347,(R (R Z5859 u117 117) u127 127),Z2347,Z2347⟩,⟨Z3489,(R Z6796 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7085 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R Z5020 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,(R (R Z5565 u93 93) u127 127),Z1749,Z1749⟩,⟨Z2661,(R Z6194 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),(R Z4120 u127 127),(R Z7424 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5288 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1931,(R Z5652 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6444,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4464,(R Z7740 u28 28),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨(R u108 Z2175 108),Z5790,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3326,Z6716,Z3326,Z3326⟩⟩,⟨⟨Z699,Z4931,Z699,Z699⟩,⟨(R Z1547 u93 93),Z5483,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2409,Z5964,Z2409,Z2409⟩,⟨Z3548,(R (R Z6841 u28 28) u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3800,(R Z7156 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,Z5045,Z932,Z932⟩,⟨Z1770,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1770,Z1770⟩,⟨(R u84 Z2702 84),Z6264,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,Z7510,(R u1 Z389 1)⟩,⟨Z1110,(R (R Z5310 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5699 u56 56) u120 120),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3030 57),Z6498,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4530,Z7795,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1358,(R (R Z5415 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2225 108),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3376,Z6745,Z3376,Z3376⟩⟩,⟨⟨Z754,Z4950,Z754,Z754⟩,⟨(R Z1604 u127 127),(R Z5504 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z6002 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3609,(R Z6868 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3862,(R Z7258 u99 99),(R Z268 u5 5)⟩,⟨(R u84 Z1000 84),(R Z5207 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u40 Z1830 40),Z5609,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6324 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z447,Z4340,(R Z7588 u28 28),Z447⟩,⟨(R u71 Z1172 71),(R Z5332 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u40 Z2053 40) u56 56),Z5736,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z618,Z4614,Z618,Z618⟩,⟨Z1392,Z5431,Z1392,Z1392⟩,⟨(R u108 Z2289 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3427,Z6770,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z795 76),(R Z4972 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1652,(R Z5524 u93 93),Z1652,Z1652⟩,⟨(R u121 Z2535 121),Z6060,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z6899,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z6925 u99 99),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R (R Z4978 u93 93) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1657,(R Z5534 u93 93),Z1657,Z1657⟩,⟨(R Z2556 u117 117),Z6080,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z290,Z3875,Z7290,Z290⟩,⟨(R u84 Z1005 84),(R Z5224 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 Z1858 108),Z5615,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2839,Z6348,Z2839,Z2839⟩⟩,⟨⟨Z460,(R (R Z4358 u56 56) u120 120),(R Z7595 u28 28),Z460⟩,⟨Z1196,(R (R Z5339 u93 93) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2089 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,Z4642,Z629,Z629⟩,⟨Z1424,Z5436,Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z5841,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,Z6780,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7000 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5005,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5553 u93 93),Z1724,Z1724⟩,⟨Z2613,(R Z6144 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z4084,(R Z7370 u99 99),(R u71 Z326 71)⟩,⟨(R u84 Z1021 84),Z5266,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1902,(R (R Z5640 u56 56) u120 120),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6404,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4420 u93 93) u127 127),(R Z7672 u99 99),(R u76 Z482 76)⟩,⟨(R u57 Z1245 57),Z5364,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R Z5775 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3303 126),Z6664,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R Z5463 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6809,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7118 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z5031,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R Z5572 u93 93),Z1756,Z1756⟩,⟨Z2666,Z6212,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),Z4232,(R Z7444 u28 28),(R u7 Z342 7)⟩,⟨(R u54 Z1080 54),(R Z5294 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1955,Z5673,Z1955,Z1955⟩,⟨(R u121 Z2964 121),(R Z6456 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,Z4476,(R (R Z7751 u28 28) u99 99),Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5397,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z5796,Z2202,Z2202⟩,⟨Z3339,Z6728,Z3339,Z3339⟩⟩,⟨⟨Z704,Z4937,Z704,Z704⟩,⟨Z1566,(R (R Z5491 u56 56) u120 120),Z1566,Z1566⟩,⟨(R Z2426 u15 15),Z5976,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3569,Z6848,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z3824,(R Z7195 u99 99),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1787 u3 3),Z5591,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u54 Z2722 54),Z6288,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4302 u56 56) u120 120),(R Z7528 u28 28),(R u65 Z415 65)⟩,⟨(R Z1125 u118 118),Z5317,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4550 u127 127),Z7806,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1372,(R Z5420 u93 93),Z1372,Z1372⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5819 u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3385,Z6751,Z3385,Z3385⟩⟩,⟨⟨Z778,Z4956,Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5509 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),Z6020,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3615,Z6885,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3670,(R Z6939 u99 99),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u1 Z814 1),Z4983,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2572 54),Z6100,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z294,Z3883,Z7306,Z294⟩,⟨(R u84 Z1009 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1871,(R Z5624 u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6360,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4372 u93 93),Z7604,(R Z464 u12 12)⟩,⟨(R u84 Z1209 84),Z5343,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),(R (R Z5750 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),Z6596,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z647,(R (R Z4664 u56 56) u120 120),Z647,Z647⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5440 u56 56) u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2334,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2334,Z2334⟩,⟨Z3456,Z6785,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7058 u28 28),Z35⟩,⟨Z882,Z5010,Z882,Z882⟩,⟨Z1735,(R (R Z5558 u93 93) u127 127),Z1735,Z1735⟩,⟨Z2623,Z6172,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z4100,(R Z7381 u99 99),(R u71 Z330 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5274 u56 56) u120 120),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z1922 u117 117),(R (R Z5644 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,Z4440,(R Z7695 u28 28),Z486⟩,⟨(R u57 Z1254 57),Z5371,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5780 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3318,Z6702,Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R Z4724 u56 56) u120 120),Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z7134 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z5037,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,(R (R Z5576 u93 93) u127 127),Z1760,Z1760⟩,⟨Z2680,Z6236,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R Z7450 u28 28),(R u71 Z362 71)⟩,⟨(R u54 Z1089 54),Z5301,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5684 u56 56) u120 120),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4488,(R Z7766 u28 28),(R u76 Z574 76)⟩,⟨Z1337,(R Z5404 u117 117),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z5802,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z6734,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4941,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5497,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2431,Z5986,Z2431,Z2431⟩,⟨Z3575,(R Z6856 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3837,Z7224,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z950 84),(R Z5056 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1791 u3 3),Z5599,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2732,Z6304,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u93 93),Z7538,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5323 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5722 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6534 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4582,(R Z7830 u99 99),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1379,(R Z5424 u93 93),Z1379,Z1379⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5825 u56 56) u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3412,(R Z6757 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4963 u56 56) u120 120),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1634,(R Z5514 u93 93),Z1634,Z1634⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z6972 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4987 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5543 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z6120,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),Z4056,Z7337,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨(R u84 Z1013 84),Z5240,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R (R Z5629 u56 56) u120 120),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6372,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z472,(R Z4392 u93 93),(R Z7615 u99 99),Z472⟩,⟨(R u84 Z1220 84),Z5347,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6628,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,(R (R Z4684 u56 56) u120 120),Z652,Z652⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5451 u56 56) u120 120),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2344,(R (R Z5854 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3471,Z6791,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7073,(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z5016,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R (R Z5562 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2635,Z6188,Z2635,Z2635⟩⟩,⟨⟨Z334,(R (R Z4112 u56 56) u120 120),(R Z7416 u99 99),Z334⟩,⟨(R Z1070 u93 93),(R Z5281 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R (R Z5649 u117 117) u127 127),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4458 u56 56) u120 120),(R (R Z7734 u28 28) u99 99),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),(R (R Z5786 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3322,Z6712,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4924,Z689,Z689⟩,⟨(R u126 Z1544 126),Z5479,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,Z5958,Z2404,Z2404⟩,⟨Z3545,Z6831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3793,(R Z7145 u99 99),Z87⟩,⟨Z910,Z5042,Z910,Z910⟩,⟨Z1764,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1764,Z1764⟩,⟨Z2695,Z6252,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z368 71),Z4266,(R Z7472 u99 99),(R u71 Z368 71)⟩,⟨Z1104,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1104,Z1104⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4504 u56 56) u120 120),Z7775,(R u76 Z578 76)⟩,⟨Z1341,(R (R Z5409 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2219 108),(R (R Z5808 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3372,Z6739,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4946,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5501,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2449,Z5994,Z2449,Z2449⟩,⟨Z3593,(R Z6863 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),Z5202,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1824 40),(R Z5604 u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6312 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z436,Z4322,(R Z7571 u99 99),Z436⟩,⟨(R u71 Z1167 71),(R Z5327 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2041 40),Z5732,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6544 u28 28) u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z605,Z4602,Z605,Z605⟩,⟨Z1389,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5831 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3422,Z6765,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z790 76),(R Z4968 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1641,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1641,Z1641⟩,⟨(R u57 Z2521 57),Z6048,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,(R Z6894 u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R Z6992 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4995,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u118 118),(R Z6130 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4074,(R Z7360 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R Z5246 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1895 u5 5),Z5633,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u57 Z2941 57),Z6390,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7641,(R u76 Z478 76)⟩,⟨Z1235,(R Z5351 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5767 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6646 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4700 u56 56) u120 120),Z663,Z663⟩,⟨(R u84 Z1438 84),Z5458,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2377 126),(R (R Z5860 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,Z6797,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R Z7088 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z5023,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,(R (R Z5568 u93 93) u117 117),Z1750,Z1750⟩,⟨(R Z2662 u99 99),(R Z6196 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4196,(R Z7427 u99 99),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5289 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u54 Z1934 54),(R (R Z5660 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4466 u127 127),(R (R Z7741 u28 28) u99 99),(R (R Z519 u3 3) u15 15)⟩,⟨Z1296,Z5391,Z1296,Z1296⟩,⟨(R u108 Z2177 108),(R Z5792 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3327,Z6720,Z3327,Z3327⟩⟩,⟨⟨Z700,Z4932,Z700,Z700⟩,⟨Z1553,(R (R Z5485 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2413,Z5968,Z2413,Z2413⟩,⟨Z3550,(R Z6842 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3803,(R Z7178 u28 28),Z141⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5046 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1771,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1771,Z1771⟩,⟨(R u84 Z2707 84),(R Z6268 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4284,(R Z7512 u28 28),(R u1 Z392 1)⟩,⟨Z1114,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1114,Z1114⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4540 u117 117),Z7796,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1360,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1360,Z1360⟩,⟨(R Z2241 u99 99),(R (R Z5814 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3378,Z6746,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4951 u127 127),Z758,Z758⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5505 u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6004 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3610,Z6872,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3863,Z7262,(R Z269 u5 5)⟩,⟨(R u84 Z1001 84),Z5215,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z1831 40),Z5610,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6328,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z450,Z4342,(R Z7589 u28 28),Z450⟩,⟨(R u71 Z1174 71),(R Z5333 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z5737 u127 127),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u108 Z3105 108),(R Z6562 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4618 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2295,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3428,Z6771,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z796 76),(R Z4973 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1653,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1653,Z1653⟩,⟨(R u121 Z2541 121),(R Z6062 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z6900,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z6931,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z4979,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1658,(R Z5535 u93 93),Z1658,Z1658⟩,⟨Z2560,Z6090,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3880,(R Z7297 u28 28),Z291⟩,⟨(R u84 Z1006 84),(R Z5225 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z1859 108),(R Z5616 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2842,Z6352,Z2842,Z2842⟩⟩,⟨⟨(R Z461 u12 12),Z4362,(R Z7596 u28 28),(R Z461 u12 12)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5340,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u57 Z2091 57),(R Z5746 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),(R Z6576 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z632,(R Z4646 u127 127),Z632,Z632⟩,⟨(R u84 Z1425 84),Z5437,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5842 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z6782,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7001,(R u65 Z32 65)⟩,⟨Z859,Z5007,Z859,Z859⟩,⟨Z1726,(R (R Z5555 u93 93) u117 117),Z1726,Z1726⟩,⟨Z2616,Z6148,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z327 71),Z4086,Z7375,(R u71 Z327 71)⟩,⟨(R u84 Z1022 84),(R Z5267 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1919,Z5641,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z6406,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,Z4422,(R Z7689 u28 28),Z483⟩,⟨(R u57 Z1248 57),Z5366,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R (R Z5776 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u126 Z3306 126),Z6666,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R Z4716 u117 117),Z679,Z679⟩,⟨(R (R Z1469 u30 30) u61 61),Z5466,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z5868 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z6810,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7121 u99 99),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R (R Z5033 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,(R (R Z5573 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2668,Z6224,Z2668,Z2668⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4240 u117 117),(R Z7445 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1082,(R (R Z5295 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1957,(R (R Z5677 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6460,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z538,Z4478,(R (R Z7752 u28 28) u99 99),Z538⟩,⟨Z1322,(R (R Z5400 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2204,(R Z5798 u117 117),Z2204,Z2204⟩,⟨Z3341,Z6729,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R Z4938 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5492,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R Z2427 u15 15),Z5978,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3570,(R Z6849 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z3830,Z7199,(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z945 84),(R (R Z5053 u117 117) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1788 u3 3),(R (R Z5595 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u54 Z2723 54),Z6292,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4304 u56 56) u120 120),(R Z7529 u28 28),(R u65 Z418 65)⟩,⟨(R Z1126 u118 118),Z5318,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5716 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z6526,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4554,Z7815,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1373,(R Z5421 u93 93),Z1373,Z1373⟩,⟨(R u108 Z2276 108),(R (R Z5820 u56 56) u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3386,Z6753,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z4959,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5511 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2486 108),Z6022,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3616,Z6886,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R Z6949 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4984,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2573 54),Z6104,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z295,Z3884,(R Z7310 u28 28),Z295⟩,⟨(R u84 Z1010 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,Z5625,Z1876,Z1876⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6362 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4374 u93 93),(R Z7605 u99 99),(R u76 Z467 76)⟩,⟨Z1210,Z5344,Z1210,Z1210⟩,⟨(R u57 Z2099 57),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3202 126),Z6600,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4666,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1429 84),Z5441,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R (R Z5850 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3458,(R Z6786 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7059,(R u1 Z36 1)⟩,⟨Z884,(R Z5011 u127 127),Z884,Z884⟩,⟨Z1738,(R Z5559 u93 93),Z1738,Z1738⟩,⟨Z2629,Z6176,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z331 71),(R Z4106 u117 117),(R Z7401 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5276 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z1923 u117 117),(R Z5646 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),Z6420,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z491,Z4442,Z7704,Z491⟩,⟨(R u121 Z1265 121),(R Z5372 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩,⟨⟨Z684,(R (R (R Z4726 u56 56) u120 120) u127 127),Z684,Z684⟩,⟨(R u126 Z1539 126),Z5473,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2401,Z2401⟩,⟨Z3517,Z6816,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R Z7135 u28 28),(R u65 Z69 65)⟩,⟨Z907,(R Z5038 u117 117),Z907,Z907⟩,⟨Z1761,(R (R Z5577 u93 93) u117 117),Z1761,Z1761⟩,⟨(R (R Z2689 u20 20) u56 56),Z6240,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4254,(R Z7451 u28 28),(R u71 Z363 71)⟩,⟨(R u54 Z1092 54),(R Z5302 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5686 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z575 76),Z4490,(R Z7767 u28 28),(R u76 Z575 76)⟩,⟨Z1338,(R (R Z5405 u56 56) u120 120),Z1338,Z1338⟩,⟨(R Z2212 u44 44),(R (R Z5804 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,Z6735,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4942,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5498 u127 127),Z1584,Z1584⟩,⟨Z2438,Z5988,Z2438,Z2438⟩,⟨Z3579,Z6857,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R Z7248 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2735,Z6306,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z4316 u93 93),(R Z7549 u99 99),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R (R Z5324 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5725,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R Z6536 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4586 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1384,(R Z5425 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2282 108),(R Z5827 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z785 76),Z4964,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z6890,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z6980,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z4988 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5544 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,Z6124,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z318 71),Z4060,(R Z7346 u99 99),(R u71 Z318 71)⟩,⟨(R u84 Z1014 84),Z5241,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1888,Z5630,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6374 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z473,(R Z4394 u93 93),Z7622,Z473⟩,⟨Z1222,(R Z5348 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R Z6632 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z653,(R Z4690 u127 127),Z653,Z653⟩,⟨(R u84 Z1435 84),(R Z5453 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2345,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2345,Z2345⟩,⟨Z3472,Z6792,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7075 u99 99),(R u1 Z40 1)⟩,⟨(R Z890 u20 20),(R (R Z5018 u56 56) u120 120),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1744,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨Z2637,Z6190,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),Z4114,Z7420,(R u7 Z335 7)⟩,⟨(R Z1072 u117 117),(R (R Z5282 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z1928 40),(R (R Z5650 u56 56) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2957 121),Z6440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4460 u56 56) u120 120),(R Z7738 u28 28),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1277 121),(R Z5381 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2171,Z2171⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨Z692,Z4926,Z692,Z692⟩,⟨(R u126 Z1545 126),(R Z5480 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2406,Z5960,Z2406,Z2406⟩,⟨Z3546,(R Z6839 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3795,Z7149,(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z5043 u117 117),Z915,Z915⟩,⟨Z1767,(R (R Z5582 u93 93) u117 117),Z1767,Z1767⟩,⟨(R u84 Z2696 84),(R Z6256 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z386 u104 104),Z4274,(R Z7491 u28 28),(R Z386 u104 104)⟩,⟨Z1105,(R Z5308 u117 117),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5695 u56 56) u120 120),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4506,(R Z7779 u99 99),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1353,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2221 108),Z5809,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4947,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5502 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z5996,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3595,(R Z6866 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z247,Z3860,(R Z7255 u28 28),Z247⟩,⟨(R u84 Z998 84),(R Z5204 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1825 40),(R (R Z5605 u56 56) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6316,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z440,Z4330,Z7577,Z440⟩,⟨(R u71 Z1169 71),(R Z5329 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2048 40),(R Z5734 u117 117),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6548 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,(R Z4606 u117 117),Z606,Z606⟩,⟨Z1390,(R Z5429 u93 93),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3424,Z6766,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z791 76),(R Z4969 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1646,(R Z5519 u93 93),Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,Z6895,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z6994 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z4999 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1706 u99 99),(R Z5549 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2610,(R Z6132 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z4076,(R Z7361 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1018 84),(R (R Z5255 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1897 u5 5),(R (R Z5635 u56 56) u120 120),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u57 Z2945 57),Z6392,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4414 u93 93),(R Z7651 u28 28),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),Z5355,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6648 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4702,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u76 Z1439 76),Z5459,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3493,Z6806,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7097 u28 28),(R u1 Z44 1)⟩,⟨Z897,(R (R Z5026 u56 56) u120 120),Z897,Z897⟩,⟨Z1752,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1752,Z1752⟩,⟨(R Z2663 u99 99),Z6200,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z339 7),Z4204,(R Z7434 u28 28),(R u7 Z339 7)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5665,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u121 Z2961 121),Z6450,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4468 u127 127),(R Z7746 u28 28),(R u76 Z522 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5392,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2180,(R (R Z5793 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3328,(R Z6721 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z701,(R Z4933 u117 117),Z701,Z701⟩,⟨Z1554,(R Z5487 u127 127),Z1554,Z1554⟩,⟨Z2418,Z5970,Z2418,Z2418⟩,⟨Z3563,(R Z6845 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z3810,Z7189,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5047 u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1773,(R (R Z5586 u93 93) u127 127),Z1773,Z1773⟩,⟨(R u84 Z2708 84),Z6272,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4288,Z7520,(R u1 Z398 1)⟩,⟨Z1116,(R Z5312 u127 127),Z1116,Z1116⟩,⟨(R u7 Z1990 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6506 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4542 u56 56) u120 120),(R Z7800 u99 99),(R u76 Z583 76)⟩,⟨Z1361,(R Z5417 u127 127),Z1361,Z1361⟩,⟨(R u108 Z2270 108),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3380,Z6747,Z3380,Z3380⟩⟩,⟨⟨Z772,(R Z4952 u93 93),Z772,Z772⟩,⟨Z1606,(R (R Z5506 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨Z3611,Z6881,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3864,(R Z7265 u99 99),(R Z270 u5 5)⟩,⟨(R u84 Z1002 84),(R Z5218 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1834,Z5611,Z1834,Z1834⟩,⟨(R (R u54 Z2795 54) u56 56),Z6338,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z457,Z4350,(R (R Z7590 u28 28) u99 99),Z457⟩,⟨(R u71 Z1175 71),(R Z5334 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u40 Z2055 40) u56 56),(R (R Z5740 u56 56) u120 120),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u108 Z3114 108),(R Z6564 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4622,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1421,Z5433,Z1421,Z1421⟩,⟨Z2308,(R Z5837 u127 127),Z2308,Z2308⟩,⟨Z3430,(R Z6772 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4975 u93 93) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1654,(R (R Z5531 u93 93) u127 127),Z1654,Z1654⟩,⟨(R u121 Z2542 121),(R Z6064 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z6907 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40096 ok40096)
