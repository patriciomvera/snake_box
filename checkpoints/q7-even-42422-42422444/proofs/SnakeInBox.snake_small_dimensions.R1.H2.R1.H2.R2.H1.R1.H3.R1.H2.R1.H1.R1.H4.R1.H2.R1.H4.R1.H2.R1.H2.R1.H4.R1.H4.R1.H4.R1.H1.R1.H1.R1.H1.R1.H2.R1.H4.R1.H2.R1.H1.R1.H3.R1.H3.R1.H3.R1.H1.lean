import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s41220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 130854232637528) (lf 57349)) (node (lf 95669055742090) (lf 1035953265466703912) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 1130514570432561222) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 170432221601830) (lf 1144037462198173792) (lf 170432221601830) (lf 170432221601830)) (node (lf 134154714497220) (lf 1130488178260787212) (lf 134154714497220) (lf 134154714497220)) (node (lf 2105569) (lf 7305793433487435923464) (lf 2105569) (lf 2105569))) (node (node (lf 1220755) (lf 918828892184739864) (lf 1220755) (lf 1220755)) (node (lf 1153027620231151792) (lf 9372062982216054931510) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202833862863) (lf 134701985955872) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 90165859352608) (lf 3195179) (lf 3195179))) (node (node (lf 1564831) (lf 9372062965723380514840) (lf 1564831) (lf 1564831)) (node (lf 44535120453641) (lf 9371927884122838220872) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1103489672254357546) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 7453367402570055188518) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 11543863336) (lf 8781541999571487998020) (lf 1597573)) (node (lf 3288719399) (lf 1035927981396901942) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 9371981940512506298464) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 1103503968455868496) (lf 7986798647) (lf 7986798647))) (node (node (lf 11610988677) (lf 1008922874092453972) (lf 11610988677) (lf 11610988677)) (node (lf 105565532897432) (lf 8412580088802280210486) (lf 105565532897432) (lf 105565532897432)) (node (lf 48933972287513) (lf 1103492968776024076) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 819738702179123224) (lf 14295408773) (lf 14295408773)) (node (lf 15235342531) (lf 8043735284817523802176) (lf 15235342531) (lf 15235342531)) (node (lf 53332555735073) (lf 1103473179177041956) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 936857579513495584) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 981884780365135912) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 8043735291414593568844) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930565173291) (lf 1130511270421233712) (lf 59930565173291) (lf 59930565173291)) (node (lf 3277151) (lf 999900283755282474) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 119858310889479) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 981894681473007688) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1103463281693196296) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284664) (lf 74772696530952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187979) (lf 123152416636939) (lf 1187979) (lf 1187979)) (node (lf 8523358271) (lf 8412634131997808754742) (lf 8523358271) (lf 8523358271)) (node (lf 12765561280206010400794) (lf 1130496974890811412) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 7453277320681902964756) (lf 3244303) (lf 3244303))) (node (node (lf 10268876937) (lf 9150485864056349065240) (lf 10268876937) (lf 10268876937)) (node (lf 117111747322053) (lf 9150593972437638709312) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 936849888569327652) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 954873077803057192) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 138001998348358) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539303) (lf 882802289893998640) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122313) (lf 1008906381418037302) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 1008922876307046484) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 7305703361494888349704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731785) (lf 94568200863768) (lf 2214731785) (lf 2214731785)) (node (lf 1144019871287591070) (lf 9150566945342316298294) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7305676349792728727578) (lf 3244321) (lf 3244321))) (node (node (lf 12684796045) (lf 8412697165899917639704) (lf 12684796045) (lf 12684796045)) (node (lf 56630151028807) (lf 8486421118188385828936) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603340847750348836) (lf 1130512369261789222) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162443) (lf 7453250308979743342630) (lf 3162443) (lf 3162443))) (node (node (lf 126455515504802) (lf 1026937269984591912) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082885) (lf 9371954912317672259668) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712305) (lf 138001460691006) (lf 1712305) (lf 1712305)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 7674728344649111994430) (lf 548869)) (node (lf 97318390292621) (lf 126450951569448) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1035947768177016922) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 138001997561926) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 954873081494143048) (lf 1269899) (lf 1269899)) (node (lf 12416639143) (lf 1144039661221429348) (lf 12416639143) (lf 12416639143)) (node (lf 14967005383) (lf 1130493675819008012) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 7453376393276635529224) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 1026915283241828376) (lf 1269907) (lf 1269907)) (node (lf 4765294659) (lf 8412616123096857378880) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 138001460477984) (lf 14967070879) (lf 14967070879)) (node (lf 3326251) (lf 909823886718533664) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293657) (lf 112161729380392) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 1130514568553513002) (lf 1892581) (lf 1892581)) (node (lf 3539285) (lf 7674755353052736733222) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 125351036780551) (lf 936857580050448454) (lf 1335443)) (node (lf 4228243499) (lf 900825490133680192) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 1035953265735155812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 134705073340504) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 1117009263874179083) (lf 139275) (lf 139275)) (node (lf 1116998273120780440) (lf 7527172402059630149686) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769369) (lf 134699570364428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 12282224793) (lf 7822284261949826400280) (lf 12282224793) (lf 12282224793)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 1103478676735262756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473719) (lf 114355115524128) (lf 3473719) (lf 3473719))) (node (node (lf 12013854883) (lf 100062672109608) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 1130514568956166192) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3440993) (lf 7453376411968333201450) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 125355869429860) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 109962706370632) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 137997836353544) (lf 6107603027) (lf 6107603027)) (node (lf 25502253148) (lf 7305649318299359805448) (lf 25502253148) (lf 25502253148))) (node (node (lf 1302667) (lf 125351439925259) (lf 1302667) (lf 1302667)) (node (lf 8523341871) (lf 9371864823832450269238) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 1103486372243030036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 855765298966937620) (lf 3178773) (lf 3178773))) (node (node (lf 101165338624136) (lf 8412634115505134338072) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111478853765) (lf 9150611986836148224064) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1103512761596231716) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453340379872779288612) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 1035937872303685672) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1117004865827848268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 138002669437008) (lf 16040911055) (lf 16040911055)) (node (lf 3457387) (lf 909823887658270768) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79790579942186610048679940) (lf 900825487919087680) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388643) (lf 1117009267364134996) (lf 12282388643) (lf 12282388643)) (node (lf 51132995624981) (lf 1130512367248523272) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445881521099734106334) (lf 882806691161735176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5436088337) (lf 918817891967893528) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 1008906379203444790) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 1130507970409906202) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 7453277323980437848090) (lf 3195173) (lf 3195173))) (node (node (lf 103364428988556) (lf 8412724187497681911832) (lf 103364428988556) (lf 103364428988556)) (node (lf 12027736546106405347334) (lf 8043735289215570313288) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 1130517866820010022) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 792724799788285990) (lf 3342667) (lf 3342667))) (node (node (lf 26940786663461) (lf 1144030862041055272) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260804) (lf 9371972926716181774420) (lf 114362968260804) (lf 114362968260804)) (node (lf 974931) (lf 1103490773510832196) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 909835988728627270) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 864774695634010119) (lf 891817185730150462) (lf 548875)) (node (lf 103915460010125) (lf 1144050653250650152) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1144034160576118874) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1103496271471706186) (lf 2007269) (lf 2007269))) (node (node (lf 1206973497100812292) (lf 1117002668079775816) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388647) (lf 136350985551978) (lf 12282388647) (lf 12282388647)) (node (lf 1827015) (lf 1130496974353940492) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 7674755336560062316552) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1144008873553674264) (lf 1220629) (lf 1220629)) (node (lf 5570650179) (lf 9371846814931498893376) (lf 5570650179) (lf 5570650179)) (node (lf 17114587295) (lf 138002265882656) (lf 17114587295) (lf 17114587295)) (node (lf 3260721) (lf 114361557975072) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207516225552) (lf 125355869110312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12101460473106039078920) (lf 9150611991234194735176) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892553) (lf 1130525563669954602) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 936839987864404006) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 999913472794493008) (lf 1089541)) (node (lf 7449600047) (lf 1008911881190768704) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 1144039658134257764) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 1130534363252768862) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 1026940571136852058) (lf 647185) (lf 647185)) (node (lf 21072691226) (lf 8412616117599299239990) (lf 21072691226) (lf 21072691226)) (node (lf 52233044189259) (lf 1103512759985618956) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 1499295) (lf 864774698452910104) (lf 1499295) (lf 1499295)) (node (lf 55531042086981) (lf 8412697187890150195264) (lf 55531042086981) (lf 55531042086981)) (node (lf 17181712606) (lf 1103486373316771876) (lf 17181712606) (lf 17181712606)) (node (lf 3440955) (lf 7453232293481722200100) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 954868679756480552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 981896876067078220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1103503966308384816) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 909828291610361904) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 11543592971) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842846736) (lf 981896880496263244) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1745107) (lf 1130494775062216712) (lf 1745107) (lf 1745107)) (node (lf 2105533) (lf 7010510420318724866056) (lf 2105533) (lf 2105533))) (node (node (lf 1695903) (lf 126450951569419) (lf 1695903) (lf 1695903)) (node (lf 140200686117047) (lf 8486457137089800208438) (lf 140200686117047) (lf 140200686117047)) (node (lf 1126020317460381850) (lf 134700107235348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408153) (lf 909811792090497050) (lf 3408153) (lf 3408153))) (node (node (lf 10404368998033136959498) (lf 8043735262827291246616) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 9371981922920320254016) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 1103478676869480486) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 882795692824231972) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 954875276826345512) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 8412697198885266473044) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773452463) (lf 138003608961118) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 1071953475720118320) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110511187435657) (lf 981890277923356679) (lf 110511187435657) (lf 110511187435657)) (node (lf 2523156) (lf 1035947772606201946) (lf 2523156) (lf 2523156)) (node (lf 48933972254741) (lf 1130517864806744072) (lf 48933972254741) (lf 48933972254741)) (node (lf 9408965512754617893054) (lf 101164197281800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14026940557) (lf 1026904284635398168) (lf 14026940557) (lf 14026940557)) (node (lf 106115691421873) (lf 1026920777712959542) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913288357382577569822) (lf 1130517866014703642) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 999900282681540634) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 8486529178191163850776) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 954873079279550536) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 1130525563401519142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 909828290939273254) (lf 3178833) (lf 3178833))) (node (node (lf 1333091880732508196) (lf 119853881704488) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 1117009263874359380) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1103496271069052996) (lf 2056437) (lf 2056437)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279800709144) (lf 8191291221909447508030) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 954863188104085558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1130525565817438282) (lf 8121147495) (lf 8121147495))) (node (node (lf 1207006482650996740) (lf 1035940071326973963) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 106115288719513) (lf 7527136373262611120182) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 1103489670241091596) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 936823495189987336) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 7822239225953552613400) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161584323) (lf 8412634137495366893632) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 134705073340448) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391797) (lf 936853181466918944) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 139649520484392) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 9371981927318366765128) (lf 14027399367) (lf 14027399367)) (node (lf 16711983305) (lf 138001058758704) (lf 16711983305) (lf 16711983305)) (node (lf 3490139) (lf 7453277332776530870314) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 109962706092039) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1116998272247857216) (lf 16040468655) (lf 16040468655)) (node (lf 15101206733) (lf 9372063008604333998182) (lf 15101206733) (lf 15101206733)) (node (lf 206716307161176) (lf 101164196823048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 1117012562409111563) (lf 385055) (lf 385055)) (node (lf 1581245) (lf 9371846809433940754486) (lf 1581245) (lf 1581245)) (node (lf 50033349713947) (lf 137998641659924) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 909808493555613716) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233365) (lf 8043681219631762702360) (lf 48930482233365) (lf 48930482233365)) (node (lf 117111478853827) (lf 9371927879724791709760) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 1130512369127571492) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 6778331173) (lf 1035933474257109032) (lf 6778331173) (lf 6778331173)) (node (lf 120410416455883) (lf 8486511192379956658252) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 134702926594110) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539301) (lf 7453340386469849055280) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 139649520484363) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 112161729626188) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 1130500272620437512) (lf 1794259) (lf 1794259)) (node (lf 69826975227999) (lf 747672310840082440) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1140957193) (lf 136347495776267) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833759) (lf 8265123229802647207990) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869901) (lf 1103472078994309146) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 954846691000483864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603340847750594628) (lf 1103486373450989606) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342663) (lf 936838888352776228) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952419553286) (lf 1117004865827602472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 1130512370872401982) (lf 1958065) (lf 1958065)) (node (lf 3391859) (lf 936853188446388286) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109961364447364) (lf 1008911878976176192) (lf 109961364447364) (lf 109961364447364)) (node (lf 65425170161703) (lf 1026943871886327904) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544182333624451366932) (lf 1130525561388253192) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249067201) (lf 7305766411889671651336) (lf 17249067201) (lf 17249067201))) (node (node (lf 936845489248239752) (lf 1143997876691861528) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115557171377) (lf 9150620988537844842550) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 134701180551200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 7674755346455666966554) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 9150620972045170425880) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 8412697192288196706376) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 1130500274902138922) (lf 15504007367) (lf 15504007367)) (node (lf 3293521) (lf 1071957877524906022) (lf 3293521) (lf 3293521))) (node (node (lf 7181000739) (lf 1035951066443415592) (lf 7181000739) (lf 7181000739)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1103503967650562116) (lf 2056439) (lf 2056439)) (node (lf 3416479) (lf 114361558040656) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 1071978769453793374) (lf 90117)) (node (lf 94569476931722) (lf 125351439925288) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1026940568922259546) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1103496271203270726) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 1144019866924613643) (lf 352267) (lf 352267)) (node (lf 12416639155) (lf 1035953270164340836) (lf 12416639155) (lf 12416639155)) (node (lf 134154714497172) (lf 134699569905676) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105537) (lf 7674728314962298044424) (lf 2105537) (lf 2105537))) (node (node (lf 10403094675) (lf 954857689203769368) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119024) (lf 7822320312737077985344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202833862815) (lf 138000520839200) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 101166210138144) (lf 3244331) (lf 3244331))) (node (node (lf 1826975) (lf 100067101294632) (lf 1826975) (lf 1826975)) (node (lf 48933166964745) (lf 8412724213885960978504) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1130511270018580522) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 882796792335859750) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 109960491499560) (lf 7674755369545411149892) (lf 1204363)) (node (lf 4228259887) (lf 100067101720630) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1117015860944126048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 1130525566220091472) (lf 17114800375) (lf 17114800375))) (node (node (lf 13758472325) (lf 1035944469373550603) (lf 13758472325) (lf 13758472325)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 1130514566540247052) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 909804095509102604) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 9371765728147973521432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 8265096213702441074752) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 1130494776941264932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 108857557303328) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1008906378532012072) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 8265096220299510841420) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 1103490772168654896) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 1071957877793341482) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 119858311290970) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1008916279237279816) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1130484879457419272) (lf 15101206673) (lf 15101206673)) (node (lf 2089211) (lf 828752500516749320) (lf 2089211) (lf 2089211))) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 69823350956087) (lf 8486421108292781178934) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 1103478675661520916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 909828289731313684) (lf 3260687) (lf 3260687))) (node (node (lf 12416393365) (lf 9371846792941266337816) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024067) (lf 134701180977188) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 101166076330020) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 981894675969933352) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 9371972922318135263308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 134703731900490) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359083) (lf 7453376415266868084784) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134925950981) (lf 1026920777309929483) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879686289) (lf 1026937274816561236) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 7453277314084833198088) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473609) (lf 819738698689347608) (lf 3288473609) (lf 3288473609)) (node (lf 9371810785588483047582) (lf 9371927874227233570870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690034767) (lf 1130500273828397082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 7453250302382673575962) (lf 3277089) (lf 3277089))) (node (node (lf 10335977612) (lf 981868288764755992) (lf 10335977612) (lf 10335977612)) (node (lf 12027628456416746422278) (lf 918844282260521032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789637) (lf 1103492970520854566) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211))) (node (node (lf 126456052375714) (lf 1035944469373550632) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082829) (lf 8486529211176512684116) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 1103503967247908926) (lf 17248690353) (lf 17248690353)) (node (lf 3375481) (lf 909834889216999492) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 882809986475393086) (lf 155655)) (node (lf 95119232770189) (lf 1117019159478976552) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 9150621008329054142554) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1103503967784779846) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 1008916274136809479) (lf 1400971) (lf 1400971)) (node (lf 16577405111) (lf 126455380787302) (lf 16577405111) (lf 16577405111)) (node (lf 1827027) (lf 1103473177566429196) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 7674737322161552801800) (lf 3195139) (lf 3195139))) (node (node (lf 1466515) (lf 1035922482496585752) (lf 1466515) (lf 1466515)) (node (lf 5033730115) (lf 8486403099391829803072) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 134703328296992) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 104465953177632) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 116559775957032) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852041) (lf 9371954905720602493000) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999717) (lf 1103496269324222506) (lf 16711999717) (lf 16711999717)) (node (lf 3178841) (lf 909818390100131878) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 125353654517800) (lf 999907975236354118) (lf 1597587)) (node (lf 7449468971) (lf 918839888643194944) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 9150621013826612281444) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 138003608223832) (lf 17114783975) (lf 17114783975))) (node (node (lf 139271) (lf 1144030862041055243) (lf 139271) (lf 139271)) (node (lf 136352328261784) (lf 7822320307239519846454) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426767385) (lf 137998105247756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 8043645190834743672856) (lf 1302681) (lf 1302681)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 1130500274499485732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 1116992771199516712) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9371900864724097204300) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 1103496269726875696) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3490145) (lf 7674755355251759988778) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 126455380754443) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622121) (lf 1117002670294368328) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933443) (lf 1103472077786349576) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 7674584199774221926408) (lf 2105595) (lf 2105595))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 69823216672799) (lf 8043735279319965663286) (lf 69823216672799) (lf 69823216672799)) (node (lf 1126021967331868874) (lf 1103489670777962516) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 8486421091800106762264) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9371972915721065496640) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 855774095059959844) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 109958276907048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1144026463994724428) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 16443179096) (lf 17114718415) (lf 17114718415)) (node (lf 3506539) (lf 8191264192615101841456) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760533807327459983364) (lf 954868679756480519) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1144030865128407124) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1103492968507588616) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445881521099734106302) (lf 891813890416492552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5436219409) (lf 954846689523728408) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 855785094605422618) (lf 3227941) (lf 3227941))) (node (node (lf 12617678988) (lf 8486511163792654336024) (lf 12617678988) (lf 12617678988)) (node (lf 12027736546106338197510) (lf 8265096218100487585864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 134701315194918) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 855785095410728998) (lf 3440973) (lf 3440973))) (node (node (lf 22542605918217) (lf 1008926169741606952) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260748) (lf 1035944469642133588) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 1130512371275055172) (lf 811091) (lf 811091)) (node (lf 3473785) (lf 936857586492899398) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 864774695634010123) (lf 7674755366246876266558) (lf 286739)) (node (lf 846773498580123812) (lf 864791195556511798) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 9372063002007264231514) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1130517869235929162) (lf 2007253) (lf 2007253))) (node (node (lf 9887797105876965343236) (lf 954875280517398604) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819292327) (lf 139649520484458) (lf 12819292327) (lf 12819292327)) (node (lf 2023647) (lf 1130500272888872972) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 909801897425715208) (lf 3260675) (lf 3260675))) (node (node (lf 5704425491) (lf 7084369463003828371480) (lf 5704425491) (lf 5704425491)) (node (lf 6644392003) (lf 7822338327135587500096) (lf 6644392003) (lf 6644392003)) (node (lf 9371954918371161129118) (lf 134704133701664) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 12348751904) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 126455380754472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455614661) (lf 9371972920119112007752) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999689) (lf 1103512761998884906) (lf 16711999689) (lf 16711999689)) (node (lf 3391835) (lf 999890383050309670) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 139646432772107) (lf 1071971067906162768) (lf 872488965)) (node (lf 11879702699) (lf 1026926279700283456) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 9372063007504822370404) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943))) (node (node (lf 253963) (lf 1035947767908483083) (lf 253963) (lf 253963)) (node (lf 172627486654490) (lf 8486403093894271664182) (lf 172627486654490) (lf 172627486654490)) (node (lf 52233044189211) (lf 1130534357749841932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195149) (lf 7453340366678639755276) (lf 3195149) (lf 3195149))) (node (node (lf 100066162573458) (lf 9150449835259330035736) (lf 100066162573458) (lf 100066162573458)) (node (lf 97926090784102505085681668) (lf 8486484164185122619456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668560) (lf 1130507971080994852) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473723) (lf 747687704002871332) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 1130525564072607792) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 101166881636400) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 11543863402) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430800) (lf 1008918478260535372) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698586323) (lf 1103475376321282056) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 7231871349203642138632) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 1117019159478976523) (lf 1695919) (lf 1695919)) (node (lf 140200686117039) (lf 954863183674900534) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956382669815962) (lf 1103503964429336596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 828752501724708890) (lf 3162395) (lf 3162395))) (node (node (lf 10671579283) (lf 8265096191712208519192) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 1116998268758081600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 7674737337554715590692) (lf 3227975) (lf 3227975))) (node (node (lf 56628540137507) (lf 1008918473160097832) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712428351662) (lf 134706147819630) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3342703) (lf 882809992917844030) (lf 3342703) (lf 3342703)))) (node (node (node (lf 83572548509828) (lf 981890277923356683) (lf 83572548509828) (lf 83572548509828)) (node (lf 20669825044) (lf 119858311020634) (lf 20669825044) (lf 20669825044)) (node (lf 51132995510293) (lf 134699301928968) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249067257) (lf 999900281473581064) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456905) (lf 1035911484024356888) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389105) (lf 9150611981338590085174) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 137999044771866) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 1071957876719599642) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 1026904285038542872) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 9150539933640156676168) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219142) (lf 1103512761730449446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211601) (lf 936849888703545382) (lf 3211601) (lf 3211601))) (node (node (lf 1333088032240467976) (lf 1117012562409111592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 1144030862041235540) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130517868833275972) (lf 2007267) (lf 2007267)) (node (lf 3219847) (lf 936859785516154954) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 1143997876691730443) (lf 999903577189843006) (lf 1138821)) (node (lf 846773498580074636) (lf 981884785868357686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297862) (lf 9371972933313251541088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 1103512764146368586) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 1035940073810214988) (lf 11611021453) (lf 11611021453)) (node (lf 136902151184567) (lf 7822284278442500816950) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 1130511268005314572) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 999873890375893000) (lf 3326211) (lf 3326211))) (node (node (lf 14295408787) (lf 8043600154838469885976) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 918839884214009920) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 138003608223776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 104459510726688) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 900819985864507432) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 1117002666804592712) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040009) (lf 1103486374122078256) (lf 2040009) (lf 2040009)) (node (lf 3539291) (lf 855785095679164458) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 112161729896524) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1144019870012129344) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 1144050653250650218) (lf 14027432081) (lf 14027432081)) (node (lf 25233924214) (lf 891787497707929608) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 1117012563684425818) (lf 647199) (lf 647199)) (node (lf 1548461) (lf 7822338321638029361206) (lf 1548461) (lf 1548461)) (node (lf 12765570287955625001034) (lf 1103472078591655956) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 8265042148516679974936) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289283) (lf 8412724209487914467392) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1103492970386636836) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 792723700276658212) (lf 3375425) (lf 3375425))) (node (node (lf 6778298373) (lf 105560230330408) (lf 6778298373) (lf 6778298373)) (node (lf 120410282221763) (lf 1008918473831350348) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 138001461477438) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408231) (lf 855780692129726512) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 864791188308672523) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 1117004869317623884) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 134702523547656) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 828755799051681800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731789) (lf 136348770959466) (lf 2214731789) (lf 2214731789)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 1130493676758532122) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 7453232287984164061210) (lf 3326235) (lf 3326235))) (node (node (lf 10403094669) (lf 9150539907251877609496) (lf 10403094669) (lf 10403094669)) (node (lf 8412670172895966150788) (lf 8043699260418551283784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603340847750594596) (lf 1130507971215212582) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408201) (lf 999889283538681892) (lf 3408201) (lf 3408201))) (node (node (lf 88859811120685952352403462) (lf 1144026463994478632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 8486511196778003169364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040730801) (lf 1130514569895690302) (lf 16040730801) (lf 16040730801)) (node (lf 3424627) (lf 104465953390654) (lf 3424627) (lf 3424627)))) (node (node (node (lf 109961364504713) (lf 1026926274868150283) (lf 109961364504713) (lf 109961364504713)) (node (lf 170428463505446) (lf 1035951071141085280) (lf 170428463505446) (lf 170428463505446)) (node (lf 12544200348022960848916) (lf 1103512759717183496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105593) (lf 7453340364479616499720) (lf 2105593) (lf 2105593))) (node (node (lf 1204243) (lf 819749700382408728) (lf 1204243) (lf 1204243)) (node (lf 869299194305118384) (lf 9371981917422762115126) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321423) (lf 134701314785312) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 909811793030365210) (lf 3408169) (lf 3408169))) (node (node (lf 1302683) (lf 9371981900930087698456) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 8486484168583169130568) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 134702523826218) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 7453340380972290916390) (lf 3342673) (lf 3342673))) (node (node (lf 10994736874783047434250) (lf 123152416636968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 1008926170412744794) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1130525565414785092) (lf 2023651) (lf 2023651)) (node (lf 3441021) (lf 999913478834339920) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7305793463174249873470) (lf 155653)) (node (lf 95668988559498) (lf 1117018059967332392) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130517868967493702) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 918844284475113544) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 125355869159524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 137998104789004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 882780299661443080) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 981879286968041496) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620096901296) (lf 8043681241621995257920) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967070927) (lf 16443179040) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 909818389160312864) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 105564659515432) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 8486511190180933402696) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 7453376409769309945894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 116553870016523) (lf 936856480538820676) (lf 1335435)) (node (lf 7449485359) (lf 1116992774689718326) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1144037459111002208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 1103512764549021776) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758734477) (lf 1035944471856726100) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780440) (lf 864791191127326774) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769417) (lf 1103496267310956556) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707))) (node (node (lf 12282175635) (lf 7379562404179991855128) (lf 12282175635) (lf 12282175635)) (node (lf 15235375299) (lf 8412670166292385923136) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 1103475378200330276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 936859778536783904) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8412670172889455689804) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 7453340383171314171946) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 123156845821963) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 1026930677746794568) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 1130488177992351752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 7010501413119470108680) (lf 2056411) (lf 2056411))) (node (node (lf 1433745) (lf 1117015862219309152) (lf 1433745) (lf 1433745)) (node (lf 69823350956079) (lf 918834386655871030) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066907) (lf 134702523645972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 101165002588180) (lf 3293455) (lf 3293455))) (node (node (lf 12416393353) (lf 7822338305145354944536) (lf 12416393353) (lf 12416393353)) (node (lf 112713432342661) (lf 8486529200181396406336) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 1103503965503078436) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 999900283352629284) (lf 3178821) (lf 3178821))) (node (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 9150621000632472748108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538181550126) (lf 138002266783818) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391851) (lf 891809489148756016) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40134926016521) (lf 1144014369366392843) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953460881) (lf 1035944474071318612) (lf 12953460881) (lf 12953460881)) (node (lf 48933972369429) (lf 1130511267736879112) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310388927) (lf 792708307113869320) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5435957257) (lf 864774695634141208) (lf 5435957257) (lf 5435957257)) (node (lf 1144019320927797406) (lf 8412724203990356328502) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 7674611231267590848538) (lf 3293473) (lf 3293473))) (node (node (lf 12617728148) (lf 9150566928849641881624) (lf 12617728148) (lf 12617728148)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 1130514568285077542) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363))) (node (node (lf 126456052433063) (lf 116555346772008) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713566560397) (lf 1026937270387376212) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753461969072) (lf 1130525565012131902) (lf 140753461969072) (lf 140753461969072)) (node (lf 3408249) (lf 936856486981271620) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 3539327) (lf 7453376422963449479230) (lf 286727)) (node (lf 103915728511141) (lf 136347495776296) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 9371981937213971415130) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1130525565549002822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 1008916277022687304) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 1117019162968784998) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 1130494775330652172) (lf 1728711) (lf 1728711)) (node (lf 3219847) (lf 891787498916200456) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 94568201404440) (lf 12013756563) (lf 12013756563)) (node (lf 5570601027) (lf 900825485704495168) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612319) (lf 138001863180320) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 108863999754272) (lf 3211569) (lf 3211569))) (node (node (lf 10625612834976808763408) (lf 119858310889512) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12101460473106039095364) (lf 8486529204579442917448) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15504023753) (lf 1130517867088445482) (lf 15504023753) (lf 15504023753)) (node (lf 3227993) (lf 8191264187117543702566) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 126450682626055) (lf 1071965570348023878) (lf 1597603)) (node (lf 4228243495) (lf 954868685662224448) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 9371981942711529554020) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 134706147213400) (lf 2089207) (lf 2089207))) (node (node (lf 253969) (lf 1008926169741606919) (lf 253969) (lf 253969)) (node (lf 4228210715) (lf 8043681236124437119030) (lf 4228210715) (lf 4228210715)) (node (lf 12691792317210304249880) (lf 1103503963892465676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 1499289) (lf 8265006119719660945432) (lf 1499289) (lf 1499289)) (node (lf 55530505183301) (lf 9371900858127027437632) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668560) (lf 134702523777060) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 7231871364596804927524) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 900825483422728232) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 8265123241897275113548) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 1130517867491098672) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3514795) (lf 909820589123387434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 126455381057638) (lf 13221568645) (lf 13221568645)) (node (lf 35737416572945) (lf 1144024268058640456) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933395) (lf 1130493675550572552) (lf 5704933395) (lf 5704933395)) (node (lf 2056381) (lf 738665111585325064) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 106115691372719) (lf 8265096208204882935862) (lf 106115691372719) (lf 106115691372719)) (node (lf 1126021967331868826) (lf 1103490770289606676) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227925) (lf 909808494495481876) (lf 3227925) (lf 3227925))) (node (node (lf 6107160603) (lf 9150503878454858579992) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289221) (lf 1035933474525855808) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1103475378334548006) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 7305793448880598712356) (lf 3342661) (lf 3342661))) (node (node (lf 125355869642884) (lf 1117002666804314152) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 9372062994310682837068) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 16845832280) (lf 17114718383) (lf 17114718383)) (node (lf 3539307) (lf 8781560002974881234992) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760605864921497911300) (lf 954868679756480523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067571941522) (lf 1008926174841929818) (lf 100067571941522) (lf 100067571941522)) (node (lf 51133264076869) (lf 1130514566271811592) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445881521099733975230) (lf 909828288926007304) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9731940489) (lf 981868287690604568) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028256) (lf 9371954895824997842998) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424664121374) (lf 1130512368456482842) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 909828290133966874) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 1008889886529028120) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 8412670170690432434248) (lf 13893181639) (lf 13893181639)) (node (lf 61029808365607) (lf 137999850078246) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 882806693175001126) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663433) (lf 1026940568519524392) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 9150621005030519259220) (lf 112713499443340) (lf 112713499443340)) (node (lf 203417570787410) (lf 1103492972534120516) (lf 203417570787410) (lf 203417570787410)) (node (lf 3506553) (lf 108863999901766) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 900803497686532120) (lf 909831584239665214) (lf 548883)) (node (lf 792728653582860428) (lf 900819992575541302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 8486529217773582450784) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 134703731114058) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 981896878281670732) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16577454263) (lf 1144050656337707128) (lf 16577454263) (lf 16577454263)) (node (lf 2023623) (lf 134702523580428) (lf 2023623) (lf 2023623)) (node (lf 3285391) (lf 8191264170624869285896) (lf 3285391) (lf 3285391))) (node (node (lf 5704458261) (lf 7379517368183718068248) (lf 5704458261) (lf 5704458261)) (node (lf 13356277955) (lf 8043699256020504772672) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 138002668584992) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 130854232637472) (lf 3326257) (lf 3326257))) (node (node (lf 10625756967207516176400) (lf 11543593000) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490512069) (lf 1035937872572366920) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 1130534359763107882) (lf 2040037) (lf 2040037)) (node (lf 3440987) (lf 1071947978161979430) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 100067101294603) (lf 1071978764487606360) (lf 1409359877)) (node (lf 11879702695) (lf 1035933478955040832) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1117019159479009382) (lf 14027432137) (lf 14027432137)) (node (lf 2023607) (lf 7453151213295266594824) (lf 2023607) (lf 2023607))) (node (node (lf 385035) (lf 1035947770391609434) (lf 385035) (lf 385035)) (node (lf 21072527386) (lf 900819988146356278) (lf 21072527386) (lf 21072527386)) (node (lf 51133398278171) (lf 1130488178797658132) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 7674755338759085572108) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 9371810764144247308312) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 981890278997311552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17181712592) (lf 1103489671851704356) (lf 17181712592) (lf 17181712592)) (node (lf 3506491) (lf 7453250307880231714852) (lf 3506491) (lf 3506491))) (node (node (lf 2751766563) (lf 1008911876090232872) (lf 2751766563) (lf 2751766563)) (node (lf 99740291233317385788735498) (lf 9371927886321861476428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 999900284157935664) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 136350985551883) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681310224) (lf 1026932876770050124) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 140754267570364) (lf 7305658325498614562824) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 927837191354318986) (lf 1117019160754192486) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 140200686117023) (lf 9150539923744552026166) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321755) (lf 1130534358286712852) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 14698143899) (lf 8412670144302153367576) (lf 14698143899) (lf 14698143899)) (node (lf 7822338331541218279556) (lf 1144019866924957760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 134702523793446) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 891802892078989348) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 1026932871938015272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 9150566961834990714964) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105583) (lf 138004682702958) (lf 2105583) (lf 2105583)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 1008911876090232839) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 20669825044) (lf 1117012565899018330) (lf 20669825044) (lf 20669825044)) (node (lf 12544200349672429731908) (lf 137997836812296) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2105599) (lf 1071957875511640072) (lf 2105599) (lf 2105599))) (node (node (lf 14026940553) (lf 83569997578264) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744825) (lf 9371972910223507357750) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 1130525562596212762) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278210) (lf 9371900862525073948744) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13208400242012121219110) (lf 1130534359494672422) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244369) (lf 101166210547750) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 1144034160575987752) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 9372062998708729348180) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 134703328460868) (lf 2007251) (lf 2007251)) (node (lf 3375485) (lf 111063023157322) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 11543052295) (lf 7674737355146901635140) (lf 1204357)) (node (lf 1433647) (lf 1008906383632629814) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1035951066711900256) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1130534361910591562) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758505101) (lf 1117004867103031372) (lf 13758505101) (lf 13758505101)) (node (lf 136901614297241) (lf 8043645207327418089526) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332377) (lf 1103490769752735756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 1071931485487562760) (lf 3350935) (lf 3350935))) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 134706147213344) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 999903577189629984) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 918834384642424872) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 1144024264971468872) (lf 13490512009) (lf 13490512009)) (node (lf 136354878750920) (lf 1130507971886301232) (lf 136354878750920) (lf 136354878750920)) (node (lf 3162463) (lf 909828291207708714) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 116559775957003) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 918844286689706056) (lf 12819226795) (lf 12819226795)) (node (lf 15101206729) (lf 1103458883646619656) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161176) (lf 909801896485847048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 1144034161448697946) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 8043699250522946633782) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 1130493676355878932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 7453232284685629177876) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 8412616101106624823320) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311491) (lf 8486511185782886891584) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 1130514568150859812) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 855785095276511268) (lf 3408193) (lf 3408193))) (node (node (lf 10773348921001831055364) (lf 1116998268757737512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416439491) (lf 9150593979034708475980) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324271) (lf 134703329247300) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424615) (lf 7305793455477668479024) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 900819990360948790) (lf 319495) (lf 319495)) (node (lf 12953460911) (lf 1144026467081896012) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 138001058430984) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 7453250292487068925960) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288473613) (lf 139646433312779) (lf 3288473613) (lf 3288473613)) (node (lf 1144019871287656622) (lf 8486484158687564480566) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321741) (lf 1130494776270176282) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 828755800259641370) (lf 3178785) (lf 3178785))) (node (node (lf 12684845205) (lf 9371900836136794882072) (lf 12684845205) (lf 12684845205)) (node (lf 8412670172896167501956) (lf 8265060189303468556360) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 1103489671985922086) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 1071946878650351652) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 981901273039798312) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1008922871877861460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105553) (lf 1130517868430622782) (lf 2105553) (lf 2105553)) (node (lf 3473779) (lf 999903583229689918) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1138699) (lf 105560230330379) (lf 1138699) (lf 1138699)) (node (lf 1396180759832092710) (lf 123156845903968) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12544200349672429617172) (lf 1130534357481406472) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17249018081) (lf 7674701293364533772296) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 864785696656195608) (lf 1812111379) (lf 1812111379)) (node (lf 9445602264933595545776) (lf 1116992771199942710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114603743) (lf 137999849668640) (lf 17114603743) (lf 17114603743)) (node (lf 3457321) (lf 101166075904032) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 1116976278525526040) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 981894677043822664) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 138001058709546) (lf 16040911047) (lf 16040911047)) (node (lf 3277139) (lf 855775194571587622) (lf 3277139) (lf 3277139))) (node (node (lf 96218878664867) (lf 1117015860944044072) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1103512763743715396) (lf 2023635) (lf 2023635)) (node (lf 3473789) (lf 1071971072872398928) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 7453367415764194721854) (lf 286725)) (node (lf 97318390292645) (lf 1144039658134208552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 9371972930014716657754) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 134703462678598) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 954873077803057159) (lf 1155211) (lf 1155211)) (node (lf 12819308727) (lf 1117018063457157220) (lf 12819308727) (lf 12819308727)) (node (lf 134154714382484) (lf 1103472078054785036) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162371) (lf 8781532959386884407304) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1008900884732313624) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 8265042170506912530496) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 16845832224) (lf 17114587355) (lf 17114587355)) (node (lf 3309867) (lf 909820588183601184) (lf 3309867) (lf 3309867))) (node (node (lf 35736342700049) (lf 109962706092072) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 1008916274808094792) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1103492970789290026) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 891803991590617126) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 119856096297000) (lf 1071964470836396100) (lf 1597579)) (node (lf 3154468903) (lf 1144014372453990454) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 9372063005305799114848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 1130534362313244752) (lf 2040055) (lf 2040055))) (node (node (lf 7527046280383705464964) (lf 116555346771979) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136351858475160) (lf 9150449851752004452406) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287234073) (lf 1130517865075179532) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 7453232280287582666764) (lf 3178761) (lf 3178761))) (node (node (lf 1253523) (lf 7527136356769936703512) (lf 1253523) (lf 1253523)) (node (lf 8338874188302428700867) (lf 8486457142587358347328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 1130496975964553252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 111056580591648) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 1035927976698888232) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 8486457149184428113996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13355938164705535475786) (lf 1103492971191943216) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408225) (lf 7453367404769078444074) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 125355869110279) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 1035937877001551944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 134699301470216) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 7231862342004387381256) (lf 893021) (lf 893021))) (node (node (lf 1695889) (lf 1035953265466703883) (lf 1695889) (lf 1695889)) (node (lf 8523341879) (lf 9150503894947532996662) (lf 8523341879) (lf 8523341879)) (node (lf 122610245001371) (lf 138001058529300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7453340371076686266388) (lf 3326223) (lf 3326223))) (node (node (lf 101715094446217) (lf 8043699234030272217112) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377215173) (lf 1026926275271098432) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1071957877390688292) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 9371981929517390020684) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114718439) (lf 134704134553680) (lf 17114718439) (lf 17114718439)) (node (lf 3441003) (lf 7674755358550294872112) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926082057) (lf 900825483422728199) (lf 40134926082057) (lf 40134926082057)) (node (lf 864788446912544912) (lf 116559776137300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51132995625029) (lf 1103490769484300296) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773386943) (lf 855785093397463048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288604689) (lf 900803493189976088) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 8486511180285328752694) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 138001058578458) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 8191120065332397817882) (lf 3326241) (lf 3326241))) (node (node (lf 12617728140) (lf 9371927857734559154200) (lf 12617728140) (lf 12617728140)) (node (lf 12027736542807803314182) (lf 9371864833728054919240) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1103496269055787046) (lf 15369543845) (lf 15369543845)) (node (lf 3293515) (lf 7453277330577507614758) (lf 3293515) (lf 3293515))) (node (node (lf 1035927981531652258) (lf 1117009263874179112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724033677) (lf 9150611997831264501844) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 107764488273988) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 94568200732683) (lf 7674737351848366751806) (lf 286731)) (node (lf 97318390243469) (lf 139646433312808) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1117012562409242714) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 1130534361642156102) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1035937872303685643) (lf 1155085) (lf 1155085)) (node (lf 12819292339) (lf 1144040760733057126) (lf 12819292339) (lf 12819292339)) (node (lf 16577716423) (lf 1103475376589717516) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 8781541966586139164680) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 1116987275789402136) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 17114587343) (lf 138001997414432) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 111063023042592) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884619280) (lf 123156845821992) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12101460469257547055112) (lf 1026930673317609544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040039) (lf 138000118513706) (lf 2040039) (lf 2040039)) (node (lf 3277145) (lf 8781559997477323096102) (lf 3277145) (lf 3277145)))) (node (node (node (lf 873787397950750852) (lf 126450682626059) (lf 999910174259609674) (lf 873787397950750852)) (node (lf 7449468967) (lf 981890283426496576) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 1117018059967381604) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 138004682096728) (lf 17114783927) (lf 17114783927))) (node (node (lf 385041) (lf 1008926172627337306) (lf 385041) (lf 385041)) (node (lf 21072691242) (lf 8265042165009354391606) (lf 21072691242) (lf 21072691242)) (node (lf 1794139) (lf 1130525561656688652) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217))) (node (node (lf 1499283) (lf 8412580072309605793816) (lf 1499283) (lf 1499283)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313232) (lf 138001058660388) (lf 15101313232) (lf 15101313232)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 918839882200645672) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 8412697194487219961932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 134701986283568) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 855785096081817648) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 11543592967) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 954875282731991116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12470404363979179180050) (lf 1103473177297993736) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2105589) (lf 828753600028393480) (lf 2105589) (lf 2105589))) (node (node (lf 1433759) (lf 1144039658134208523) (lf 1433759) (lf 1433759)) (node (lf 106115691372703) (lf 8412670160794827784246) (lf 106115691372703) (lf 106115691372703)) (node (lf 1126021967331803290) (lf 1103496267847827476) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 765696601867157530) (lf 3277077) (lf 3277077))) (node (node (lf 6107127827) (lf 9371864807339775852568) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311429) (lf 9150620994035402981440) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7674728330355460833316) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1144024264971190312) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8265123246295321624660) (lf 51132727140427) (lf 51132727140427)) (node (lf 140203773452495) (lf 134705074077790) (lf 140203773452495) (lf 140203773452495)) (node (lf 3285391) (lf 999895880608448560) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014209030) (lf 954868683447631936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2523172) (lf 1026940573351444570) (lf 2523172) (lf 2523172)) (node (lf 51133264076821) (lf 1103496267042521096) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445881521099197104318) (lf 936849886690279432) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879456909) (lf 1008889885857480728) (lf 11879456909) (lf 11879456909)) (node (lf 106115691421881) (lf 8486529194683838267446) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357932668928030) (lf 1130514567479771162) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162407) (lf 101165405241370) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 9150593950447406153752) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 8486457146985404858440) (lf 15503794375) (lf 15503794375)) (node (lf 65428391780391) (lf 1103503965637296166) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490125) (lf 891813892429758502) (lf 3490125) (lf 3490125))) (node (node (lf 26940786647049) (lf 1035947767908483112) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968211596) (lf 9371981933915436531796) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023669) (lf 1130514570298343492) (lf 2023669) (lf 2023669)) (node (lf 3539321) (lf 999907981276201030) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 1008889888743620632) (lf 936853182003937342) (lf 548899)) (node (lf 846773498580123788) (lf 918834391085056054) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 1026943867457142880) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 138002265997386) (lf 8523817079) (lf 8523817079))) (node (node (lf 1207006482650996746) (lf 1008918476045942860) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 1130507969470382092) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 5704425477) (lf 7527091320773662916632) (lf 5704425477) (lf 5704425477)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 16442392608) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375413) (lf 909831583300042784) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 136350985551912) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150620998433449492552) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876169) (lf 134702523875376) (lf 1876169) (lf 1876169)) (node (lf 3473755) (lf 828759099868315690) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 105564659515403) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 105564659859520) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1144040757645885542) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 7453178234893030866952) (lf 2039929) (lf 2039929))) (node (node (lf 647179) (lf 119856096428122) (lf 647179) (lf 647179)) (node (lf 12953559213) (lf 9150485880549023481910) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 134700106776596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7453178241490100633620) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 7822320290746845429784) (lf 18143619751945) (lf 18143619751945)) (node (lf 112713432342723) (lf 9150566950839874437184) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 1103490771363348516) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 828759099465662500) (lf 3522875) (lf 3522875))) (node (node (lf 6778298403) (lf 1026926274868150312) (lf 6778298403) (lf 6778298403)) (node (lf 113813212455107) (lf 8412724216084984234060) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 1130534360165761072) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506533) (lf 1071957878195994672) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 136350985707640) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381381648) (lf 1035940076024807500) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14295916691) (lf 1103478674856214536) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 7453232278088559411208) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 1144040757645852683) (lf 1187857) (lf 1187857)) (node (lf 140200551833775) (lf 9371900852629469298742) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869909) (lf 137999044313114) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 14698111123) (lf 8486457120597125791768) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 9372062987713613070400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162274341) (lf 138001058676774) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 7674755351953225105444) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 112157300195368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 9371927890719907987540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958097) (lf 1130511271360757822) (lf 1958097) (lf 1958097)) (node (lf 3359091) (lf 909831590682116158) (lf 3359091) (lf 3359091)))) (node (node (node (lf 109960827576452) (lf 1008911876090232843) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 1144034163663290458) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 1103503963624030216) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17249067233) (lf 7231979435594699227144) (lf 17249067233) (lf 17249067233))) (node (node (lf 14027202705) (lf 1116976278524985368) (lf 14027202705) (lf 14027202705)) (node (lf 141300197744817) (lf 1035927976967716918) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862875) (lf 1130534358689366042) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 9371972893730832941080) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 1103478677137915946) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260753) (lf 999900283486847014) (lf 3260753) (lf 3260753))) (node (node (lf 7181033515) (lf 1026943867054456872) (lf 7181033515) (lf 7181033515)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 138001863344196) (lf 2007219) (lf 2007219)) (node (lf 3391869) (lf 1071967774337515594) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 11543052299) (lf 891820484265033796) (lf 1335429)) (node (lf 3288719403) (lf 1026920782142144566) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 9150621011627589025888) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 134704133767248) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 981901276328181844) (lf 112711552868493) (lf 112711552868493)) (node (lf 136902151184537) (lf 8265006136212335362102) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865737) (lf 1130512367516958732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 6272586616372495335436) (lf 3449251) (lf 3449251))) (node (node (lf 14295441557) (lf 8412535036313332006936) (lf 14295441557) (lf 14295441557)) (node (lf 14161600707) (lf 9371864829330008408128) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 138004682096672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 909834881834975264) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 954863182198259752) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 9372062992111659581512) (lf 14027399365) (lf 14027399365)) (node (lf 61030211084331) (lf 1103489672657010736) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211615) (lf 101166478983210) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 116559776407636) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 954873083708735560) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1130480481410842632) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924184) (lf 936823494652723208) (lf 25233924184) (lf 25233924184))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362592311) (lf 8265060179407863906358) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287955624935450) (lf 1103473178103300116) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 900803495471939608) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125908377182403) (lf 1008911876761583680) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 1103496268921569316) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 909828290805055524) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 918844280247222312) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300482) (lf 9371954907919625748556) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438291535) (lf 134703463465030) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457383) (lf 7453367408067613327408) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 981901278542774356) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1103486371437723656) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 828759097586614280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5435957261) (lf 1144050653250650123) (lf 5435957261) (lf 5435957261)) (node (lf 1144019871287656606) (lf 981884781439172662) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 1103475377529241626) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 7231889373497756303386) (lf 3211553) (lf 3211553))) (node (node (lf 12684845197) (lf 8265123213309972791320) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 8412634141893413404744) (lf 1630279) (lf 1630279)) (node (lf 13134568224772871192612) (lf 1130511269750145062) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490121) (lf 828755801064947750) (lf 3490121) (lf 3490121))) (node (node (lf 100067236438178) (lf 1008922871206674472) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114897932) (lf 9150593983432754987092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105521) (lf 134702925807678) (lf 2105521) (lf 2105521)) (node (lf 3506547) (lf 1071961177267748926) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 105562445267008) (lf 106507) (lf 106507)) (node (lf 170432221659191) (lf 1117015864433901664) (lf 170432221659191) (lf 170432221659191)) (node (lf 117112149942421) (lf 1103463281961631756) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018049) (lf 855758701897170952) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 900814493675225112) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231151800) (lf 1144014369366818870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 138000118136864) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 909817289648668704) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 1143997876692402200) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 9150566955237920948296) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1130507971483648042) (lf 16040911015) (lf 16040911015)) (node (lf 3342675) (lf 7305793449980110340134) (lf 3342675) (lf 3342675))) (node (node (lf 783720904639398026) (lf 1144037459110920232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9371954915616207143002) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603)) (node (lf 3506557) (lf 122058139484248) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p41220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc88f8277226d45260fc915f225e36dc10486950c0218140d88d1f010e448c07080e918fa389c0238181229144de89b82dca29308dc32186030c020b9406a8407081241840398327024a41fa897c6951a9635d40cc915f010e07e43268249042608f4102802919aa33dc0409149225e44f28a4c23d22be021c89183f1221e03540c28e30a27b088402e8643017e446c36082e70d220b74379827703a91a560c08694a1d744f437746959a3e43ac34a8c7d22d205148a44695a2be07e41058d9522c609046ba820f1b6e087c32190eb05ba0b9c34a5169a2be01448918072a2cf093c84581d4a2cb1fc43775163a2be07e4107864d0c96190c17091450609457e326915f22c305f40b3515f83f2456c11b8643226e0b828aec7f30da9456e3269159842e086c045823d22ad448e0fc864d0c86030406180c505c2097c89182170436455e0d08204a24707e40618643018a0b8412f8db705ce443406380c10c9a192c322809f01e203b41e28e271a3e0c1463e8e1d22460a1402d80851aea08840f69114a0d70f2c3228643211e0f941f18e0f1bfe389c02f83f506120de48a98e310822144c28a906aa2ab1fc43a7515387ea017c0bb80bf0d821a443a98362a2a31fcc35f514f8dba063a899d1330d894406326864b0c8644028a6c18d017e452e88b86dca2931934325864305ba0b9411b8304a28f030c13351458302190c8a1c28705c933560be90f08d2b1a5409a813719aa450608081328d2b07b40739123031a1b8c34a871104a944fe3268164a27b1fc4353513b8dbe43f63f986ca83f344f46ea82f31b6e06040fc90fd0c8607146a581e91aea44ec14282e4a27b060432182e1227707e487e8241046e35d46db81e9038a352a89cc8050fad44de1798dd4a24b022c892513587c60f1283bc08d20ed44ce0ea91318d321bda897c0e71a3d44ae0238072a24f201c3e2c7f90f8907e64ca8821224a36540fb81f9103a207c0e6864d0c96060488e8d1f02ce05940278101224e44ac1828287225b050c099512b8302190c11b80ef05ca0354053827705260fc42158d751c4e075407491298dee02fc34c86c4a24f190c87582dca23b191488e5125847a08020e6d1231a3d07160e2801f0399448e0b6864502de33dc890c0892239447e0ce81d4a23b04240ac511b849e446605f870b222f1fc435e51158c8a03ac127870b0d121af405f83f307ea4412889c513222314540c8510f8c8a10041fe91059c1e423c70e50fda20a43ac8868643057a443c12082371aea36dc87e89972086266287ec1ed18fa43f42cb8076a21f43ac321818105c94436321910b8186031417251098482441e0cf81dea20b190c87582dd0b16441400f90fd03c631f46ba8dd5053e0bcc7178db71a3e04f40f688e0a20b166432190eb05ba441c6ea829f05e638bc0e18db71a3e067c88280791aea07b463e51078c860b746a58dd5053e0bcc7178db71a3e44140f7807918f944164708079027a31f2881c19f03c1440606280f321ff0c1417050fd8c0217c4025804d0ad143ee30b90cf0cbd43e6010802d038543de0269060a1eb03b403b50f38cbe1a9640186a50feb1fd432450f18c8a43be0448158a087185c82150ed882a14b2875c2871ba943a630b863a85bf061429842dd85be033c16e50e78c8609142e980d105c1439633a85c70cd51cae309834109011a8e351872aa1c70ac439686a50fc618ea858d0b10e5943863098640835706a40d5860ca1370ae484d46a188ee1e1c31e86a10fd9437e85f90cf90061a9486750dd813a0fba86dc6190c71436623b90d78f0e1a8438f8270a1ab185c33050a5a14a1cb2869c7e521a31fe438c469f8fce1a7c39f82eaa19f1f8c31c50cd883a1792865c269005d43260888270a18f18a4307867f05361902862c6170c79430e0d1802ea1831a9439d50bf8c3e198285ec18905d942ee352873b05d942e639d8723900a1c8a85bc5250f021fe43d350b58c26114408f84828e371c6c176869f0e7d42ce40190b1900a1c5a857c271034b19240d2871aa15b0dc419350ab83a209f23edc7db0bd942a621d85e48f071fa43c150a78c86188c3354791900a1e42852c8050fc5428e34f872704fd42863f4871aa13f0c0484ec26504ba035284dc09d02cd426630085f320a5425e11d81fe8f5314943f387e90f51425630f82c304f9424e00e802b06a942460798072a0cf0c74833508f811a103c18e83c8a11b0944845c6ef21131fc438550878c8619e4842c2b70ca9420e3188374a103103c2bcc3750af21604306507f819a00ba83ec56120f719243d981a58fd21fea0d1c1a3034a183283cc08d18f241de20883c8a0eb106406a479d8fe21e72839c3a500ed41c630786230c8141be0798076a0db0e8c03b506b86c6108c3a790698fe21dc2833c08d081e0f02295c52b0ca9419663684b718f1416e046831720b5418e2048393062a0dd2830c0f5074201da82fc40b0a25417607a83a100e9416e1f084070781416632482eb0fee1fe439e50578576195282ac6030bea414e15c8654a0a313641d585b1097619243c8904f900a1fd2826c23f0401412e31d855b20931f943d8c7f90f61411e26c83ab09814116216843f01a9410e31d865f0fc641064028802a07f129431f503d8c3618f281dc45508ae00ba81cc2bf055d40de0d3823b03cd) (q (ReplayFast.packedGroup 6 0x1a5636587f30d51054e15e86450c86054c87f81f9044a486c4cc898d132a207c40e869523e216ec4cb86170b221bbc871814d23c2446290ecce10b4a33ba377c64d22021bbc03b521b849243fc8b481531aae07a40f68d2f18ba486c880c0c32201486e124864b2316179287fc15304921934321864b048a060487f5065a0ca3112274c14d09d233d290cc21f0442353a908c30f0031471602491c482a7054c124914d048a45128f5c40107fa47aa8a1c10319a933062bf85d282a71934908824502a633040a3914302fa05928a1c64322854856321829f053a0b72660c1532422091466091c58c8601cc03c80c70b22174a0a9c153003a44f490882450c8647120a9d211048a190c0a991c58302450e172829905c1054e0a9913d83024852846c6430ba60fc48bd43ad848a088402e8643033a44f41f885d30ad642348d14153a42209148f09143224a190c90c80d10ba615ac011802b0c8a03441e480290442073c02e815322ee070c8a4898d132a44641d691c4a43300ac0118029242209148f091430442073c02e91250c8a190c17082e7038645244c68995103e446c1f883ad0ba60f242b591c5a38a36228a1d211048a190c0b69142a42347f4908921302da447290bc4070bc9484e8dc9212a42b0a1c0995213828a0a1c8868072a42347f4059816d0442017489286450c8648445398995152607b48a4814d09d23154622819d21e207ec014801d005603ec0818703038e41e462187e10ace31b43478c650616010c00c521183f244948fe92110b4a05b40e786010bf2447490a817702de346c624849103da484a90ac1cf0c8a18042fc8c4519de07b484792138b0e1a52908c16d19fe05bc88e8ce0a41f161c84791c4a3fb09248fe520d83f602fc8a88700a4171fc437f52098c36477a903c64b219948160768072a40703d41d2807aa403100c1ff83f907e2478c8da8ca31c260e6c87ac04721e947f60fc85b922991a463228d89211e3612344c05d044a02fc36086910de61af4344870b23f947fe045823d040a065c89e51fd8c86447c13b82dd23f70b9c12a51f98c8a0f148f183cb23ef00cc04951f5833a15c40ed517da2fa447a8f9c7e10de547c62c78694a29307a40f68c4c99831934377c01d008e33540b345b98c86060414382dd221a0b94173823d0b72039c06e91e1229232122dcd11d22ee19342dc8cff0dde04d40a2814318aa33040c6919b23df1b8465cc7e10d5516e688e864d0b721bbe8f881328b7304d40a281430b721a2435386dd031a31248cd8cb88b73017411286430d7a1bbc05f83ff0806476c0f691a30b7216fc50751db8c8a31b48478c68a33701740f691daa29b07e411291690c8647b48f7919b030244741438cdd05ba33f4173816f23e604cc09a814518a2016c8a651f3a23a19348f8c10102c9466e03e8081010633746a7817d233547be0738cfca3db19141ff840323d735948478d60a3d309bc85882b0a3cf2014396517581c603748ba9135187d479606882e4a3c71914046908f078a327c1f18e04a3c3039c0718c48a3bf09bc8eed0d30c75460e380918304a1476e01a80688e331c6413751d99aca15c47005185a30a0252359c7f30d65446688c8250a3af09dc88f51d58c8a33746778571211e33b2827c5ed0c92413c3eb51d38d4a19828e8ce050922388a8e7c55b227317b489c87ae8d1b06042488d91096e05dc042805d223a1a3405f80d701d6038c6c68c55239b0e6c8de468d810a017435f86c10d1a1a4436a86f303ae004c0a851cb810601740ce91a303f61bc48e4c7f30e0145f68be86f2a38f01748d151c59aca31b48d180e32119470e0b791c1817e46fe04986bd0fe21ac28dec64d237201d48ddc14102c946e63268047009205a28dbc0330d3201b40eb86a7002e1a243a78364a26b101c89a51b587fe100c70051798eb21a7605f869d0d8d1a6637786f70d121a64353875722f146ce34891b18d8202fa8d7c0bf0d7a1b0434486910d4e1d4c8bcd17900d946b63f08752a357144c24b51a98dee1e8c3ab51a780ba017c6b051a5832e08128d1c19d03ad46866d2919f8ae2467a89ac0870c8a44d28cfc30f06d546762b88364a33743c411e9199805208128cbc05d03aa447c0cb8d79047a08128cac64507fe100c8c9cda9211e36928c8c5a5061e12dc1da511d811244728c7d08f1c194636676908f19dd462e0259072a31303ac1fc917aa30f024412791858d66460e3f9870ca3030124039517f811a101c06a517d8fc21b028bdc0bf0d8a094c389c6990e2545e60048364a2ef02040418ce0a2eb03ac0718c70a2e701440e15171808e45be2c88076a2db01a488bc0bf222e1a9a8b5c241050a077a8b4c18122d11b663e786d8a2d31934120864b0c860b8417282850609457e14982e49bab19343258643018643fa34ac643132a26642db899283f319340fc915f010e1a540e682411baa084c0d382049bab07348918dd4a2c70e4c1ab51238c860bcc14282dc839b1a546a5915f224635d40e681eb18fa37548a4c047225f051403941cd839a44ba89bc27705ce459a845d08b049d44be34a8d4b1aea066402e915f010e448c0fc8643225e36dc11b82091b2a020c1139149226e0b9413b81d50de61f8436080d507e202fa89bc1f922be08246ca82270106017432181851c62443c05f86c10d22) (ReplayFast.packedGroup 6 0x1014968880302da0344064805b0c8a4b548e28cdd25b245dc670921d017e169484783c90d8247546768307062e1f84675875325394b66401816d01a2033c064805b040a49dc935802d032e320466d807f006607ac05f91290d7a15ac2b887f119da4afe35392bea5ab1014968816d00b6020405f86c10fc21d4c0318d0d0d861f3c3d086bd0fe21ac40c080cf25b2196c96a84b71b1249dc9588ca2a5b302040678d7f24ee4ac464b52d582da13c28cec6450c8635fc6c4865b096e3032686c0d1019e032402d864507520f240168307062e08146c18d4f25ae1a42031c40525a205b402d8081017e1b043f086f30ea61afc3f987630daa1af43f886b103020344064864525aa423c1e283c907960c1c8ce8317083a44d46868c9b00c647e264dc0811abe323401c809280c7020402d857123460d94031837d2386326a686c05b19fa343c68692d78ae24a728cec0c901a219140c0840502da016c04080bf0d7e1fcc36a876325aa0f24183908f0d821f843a992d719fa3454687838123394b5e064864501a20604202816d00b6020405f86bf0fe61b543b192d5078a0f2c84786bd0fe21dc41568ddd1bb2147c1c08422a5ab0204202816d055a376c25b92cd8b4a4b32969c2ad1a114b460c08803019e038407180d919ae34246818c8524ee4b3e1568cfea25344a40eb52cd876a4b2e00a8150a59319141ff8403251d076684581d8a58f16946bf52c5845e016c071911aa587088406880cf0c86174c2b5908b03ad4b061028cfea57f0dd41bb806c8fb31fe43ec85eca57b0ab46c85291857e4a4295dc6450c862a741638b38a573016c0f5803700d14ade06880cf0c86163c2e952b599721c3a959d11700dd422606780c9032e067484452b180660242957c56b0ba54ab66ca926b1a954aae0488c8ca55308a410f8d9ca54f0344067864307f60ffc7068e31254b16142e951eb8c8a47aa951c405252a443a950c2311b294a7e1748254a20f033c883529d86fa0d9294dc56b03c14a6628f8428a52f029410c529581a2033c3218cc0a527101488752918c8a190c1608ae2a51f34448478d0ea51b176468f528b8f9e1b8c0c6514b817e452c0c9424f849e1af2944c3fd017d454618483f5003202fc8a8868aa50f1e8c3835285827a3732695cd2b1af2455e0459156a1c70a1c8715283a50633da935c1a124d54a0e1568d948e931f843a45281838a072493fc1a1042d49f6080913ca4f71ce43ac527982de33f293bc0870412080293ac051041606840e152738d7e02fa834c0bf085241a435e52719af249be1568d9ca4db022c921526b8116081c1015269a3de0632933c261042d45ae0cf916aa4cb016c06c809100d6498e65c86b4a4c308dc17046fd8dfa1faa92fd0e924bb1f9438cc7f90e31496e878810302d54966326925780aa01440b5524d84660812913c2c105d54716401863ca27f201c397c7f90e5d32d6913873c8e5b16240e4463d8e5a18f49268ce3196a31140f68ce70512337265ad257249a44fc65a864b009201cc06280f5238a179292bc12d0e59493689f8cb5249a01240799251828201ca926cc4524a2487c92652558ef6494e39c86baa48b190c9225251a49a190c11b818105c1493689f8cb50e5a18f42f886050bf2180c674924d052e33740f5822d0202050c66d8055024612042b381c50392083c1038197190233848bb80d9006607ec048924f8e0e1e8c35c524d8e5a0a24673524b81de083c13352498fce1cfa34ec69d0ef5491e16091e8a48b25fc1608930a27f044489f5243834e08ec102523386fa33aa396c64d0e5a48ca920c23503bd48fe31d923d8c921f943fc87f68dfb1f5437e81f0a44b1c743ea86fca437011c0b5472d90061cb2909c7cf0d851cb639682bd2436484c912523b84e21c843a187ef21d147768ee8270a473030c8c052258e5a486c15e864d0c86192c080813303060c0466b8cf5244a48e467b85db19e2147c61282c715d148e666b86430cb6309428e8cf2a44b192c29852138c9a192c0a182fe8d43112425184d70d41438e32182f305b91cb639681b323d11cb691186432476438c396921302fa0b9411e8aa505e619341098a22a4272a94179863d228a0904122921322991cb687182b10e5a20143f19239244a2bf291cc64321d22bfa916c5350a25484e67181ed242631128a6d14d1aa51e4e3fc8792a1c748b432192391876186c8715239a476190c5aa863d05621cb44028717247a36ec673817d05ca090411b8d572472366291ec5f10c86180c14f897f04e2044408a848317e548ee32182e705ba488a91cc1e904dd48d630d863aa17742ec39647e78fd21f9a917c6c5017d18f63218a0f0c9a192c91782bd05820b1c4dd89a905fe0a6c14c8a0d11ea185c91a82710e421d0c3f7863d095212ac4fd89cb246f10f429a52358c9a0444919c80302c948c64018cd6a45f488c91482870c86283c4d4922d8c3e48ae13f92270e4948a64018ce68f031fe43c052278ff21cbc15852258be217e43258640a447200c6745089840a35fa127d089049d48863218a93058228da90fc2f319cd486e321921b057e0b1c5aa521b8c862bfc1608aa4a1830bac860872ca3e310e42f2511d9bb60ffc6f3481d8112207287fc17d05c9207610182010052033c878480382f64472377c2c705611b2e402880321a9))) (q (ReplayFast.packedGroup 6 0x3840318d0322e6448c68351739a4e0384031926d25a633fa887c20f22e5349e031880301a2033c32291911a4e33b484792a525c1349e0c1806324da4a9c88780cf01a2464497681f90456349c973d1231af94a9e88780631a4e464495392e7100649b48bb816d00b602fc0c086bf0fe61d8c36a917702da19140a8801525e20ab46ec8de7211e4b746ed52f18d861f3c3d08d7f19fe36446ca865b09da14746c746c78d8e02fa977d26d1b0a4a9497452eda5da08a41158dd9254a379a976d26d1afe361495292a0a5cf060c97352eb9b0a0ab46ec52e98d220ffc6ca52d5a5424b52973c063232249b49678181055a4b8a953c0d1019e191497392931c1a4a9c88352e7a54a176c70683f71c0944163229104a5c719146ec8de5211e12dc6ed52cf8d2212dc6c851919006018c936917702da016c88792cf232233dc67092e7045602fa96acd7f0456379a8c8d2e3259e443c401806324da45dc0b6805b03024b546bf8de7045602fc35f87f30ec64ba48c88ddaa5d3200c031926d22ee4b3c0b6805b25c6443c6f38d7f045602fc06880cf019219141e4929b062e375a278c65b09e14b8e031910f100649b48bb92cf02da016c95080bf25c64b9e967910f00c6200c06880cf0192191497083c925360c5c67552e3a5c6200c031926d22ee4b3c0b6805b221e4a8405f86c30f9e1e841568d951b1a33fc97381831b22196c28f84eca5cf4b8c401806324da45dc967816d00b6443c95080bf0d7a1fc43b880d1019219146c68cff0702060c6c884b70a3e362421192e587960f12971c5e11a4d4b86031926d10064b7e8e2921d19ed4b762d283b4a5b70afc0c652a184524a8294dc6c10fc21d4c183802d00b60df494d8364a5b319340b352cfa21e018c9368803080633dc6ca81f9055a379a834c51f20d14b268918dd0a52b32e43ba4d2780c6349c94a91691b394a9632192a4a52b200c6938ce300c649b41568d789a4f018c94a8d26a35f016c8d75221a2f20da2693cd271a3e016c40180631a4e45a4936869d1a1245dc0b680d1019219149108cff0b4a4b2405f86c10fc21d4c1568cef211e0f246769233860e0c5c9198362a4434b3c31e5107a11e3862693c80300c649b48bb816d019e016c326864b220e443c8b485e506021a746938213042e067c89a81e10b0646d48bd82e925a946d68da8e0f07f63872693c80300c649b48bb816d00b6349c09e92d52442363a96ac1831bc9349e96a8d26a443190c17482ad244245ec51d85bb19ed4b5602d803703de01a4968c6ab0fc247ae38782509a4f018c936880323d6349c69951eb80c6033c8f552c18d7a02fa951d1351bb5441e03192a31006018c936917702da016c8b4869d223207bc94691069a4f336c1568d26a3d7067c0f085890389441e8838d32a21f4a5403151079b760a24883469da552088c6bf4063900605b402d81830302443c34e8cdd19fa356c6b891eb010203840318d53251b0ba48bd5089855a353a031c5d900c51a7606780630306032402d90890d3a346c07092c10bb236cc17492c3032e067494652c18d3a018c0c181ed0bb236ca946c2051b211a7688780d1019e190c03185d30ad6200c0b680c900b61914946869d19ae03848c6928f040a00b40cb83c922520214677528fa2ee33840ce9128a31b19141fe840123191a76946910f01a2033c32180630ba615ac0b6805b0c8a020434e92c125a244a41fe8401251d4b4607180e51a06176c68a52c1819e03240cb819d25811a760708081251a4224887806302da016c2ec92d10d3a093e05f82e9049d4b4606880cf0c86174c06483fd08024a7417492c3032e06741028690a53b15f46d2528d80c616d40f6928d0bb203842eb869d07ee36b234ec80300c64b1404085b5251a443c0b6805b0d3a4a72962c5d919c54a369468d02a53b034432180cf00c6174c2ec857d0bae36946d6851f070210a2844d10f01a2033c32180630ba615ac0c0818302da016c9118d092112379404080e1253a44a40f685d91b394a7632283fd0802376c8478dd8a21f033c0c088030c9a4a741168221044e35fc8878d9ca53b033c0c088030c9a356c11482231a9e354c887d27702cd018e0c080631a1b343411782311ab534366ba822d1bcd018e96881810306200c0b680cf0192016c0318d7519ee347c6f38e31221e020405f86bd0fe21a9c6868d95040a06846a592b9027a38ba686c803055a33da031d2d10302060c40180631ae2379467a8d0d2579463e8c78e189a1b200c67a808102da034406780c900b61914102802d032e06841e48d471c3207ac01b83ff225202fc2b585710d7a38343f892be80c74b440c0816d00b6193432286430c96101494e830100c64b5404080bf0d821f843a98d0d258a33f46ad8d651aa6196c96c52c5819e4b6c96281ed03d634aa96dc64b0c9a060418080cf019219143218197033242241028d2b0cb633fc6c492d985d212dc59c52c5880a05b402d8081017e1b043f086f30d7a1fc4385864b0c9a060418081d504ee4b6c32d92d9258a344425b9290a5b709446ce52d98cb64b1417492d925214b1604084050c8a190c59c92c525b312dc6d452d58c9619340c08301080a200c0b6864319ba33a466b8ce30cb607b417488832589018e0c0929d080a200c0b6808300c633746748cd719c607b417492c4a53b) (q (ReplayFast.packedGroup 6 0x1d4c2b89210a65309dc17252e5811a4b92993c22b00c6016c3218d691bba06742b882e504ee076a990c6431bb20b8417381911a1d4c7e1568cb2a6070c5c97fc0ef07dd4b96203915381ee0352659c0630c8632cc8a9926d1afe4a6e120915ea2a7053c6598de7194602349498177010219148a9929b01a6087411e823307924b8c6ad8d9d062e15c407181ed25fe375a94dd153029e32cc6f38ca300c6190c98c929b1a1a089411782e11aa64b3e1798d56a53719140468205005a0f1c1e583c9080e0684847929302ee020402d864b017e1af43f886b125c9379e0fc8de6a2a732cc6bf91f9029e36546a7822f196635fc9678ca3011a1914069823707920c1c18b9153260547e68a28d7c9967328c046814f252605dc040805b0c8a32cc069821d078a0f241e58307062e47e49368235259e360c6bc91530072038c8e09172a3f3328c65980d3043a4a6c11991f901c60394982d305226a36b28fcc14f0c8a328c847808d07920c5c94981770102016c05f86bd0fe21a9c95f865b263a107489a808100b602fc35e87f10d62023432283c50796025c8fc8c8d0ae2171298ec64b0bc94afe02d8d751c1e36dc6ff81ed00720df4036529b994602343228cb301a60f24183821d029e4b3c6ca9153257e03648b94cb3994602340a7929302ee020402d8645263232cc93692cf254202fc98e905b080e360c94d83c8a63b49b46c68381252602040bb805b254202fc36087e10ea61af43f88771242215ac046864503c200b41e383cb08494c66046806301ae038c06c80e522e603542038dad24ee329a659c14f057a34343228ca3211e023494981770102016c32580bf0d7a1fc43588cb3257e081401681a107920f1c20383cb25cb179493b91f7194e323464f8c89070215c40f591aea57f053c949808102ee0af4686805b017e1b043f087530d7a1fc43588645194602349678d4f0ae248446c6917320d7101c6f7c03325ca024a659c08d0102018c3228d95040a00b40d083c71a960f2c8358037012a32ca651c4b7029e4a4c0bb80811c3a328c6f78d892632376c1208237257e4c9a98cc4b71bde4b4e1568d889bdf053c949808102ee328c10e805b096e08cc6d480e3017e1af43f886a70196490c6b281ed1c3a08f46ed865b263e17142b591d920c637bc01c806d0712385a2e2c0bf0d8a1e8c3e885c4a57f03846884ca3829e12dc70e8ca31b1208ac98f929302ee020402d92bf017e038c96952bf829e12dc70e8ca31b1208ac03186430d821f8437982ad263a376a651c14f096e387494981770102328c98c92be9947038c06c8da924ee328a98fc14f096e387494981770102384c072931f264236241568ddb048208dc993cd651b524c960f68688a643192c11985e4a63f12dc70980e5029e387494981770102018c02d8643263e4afc6c4822b017e1b043f086f326420ab4991d15f1bb54c8611580630c8635941568ddb05ca0b8413b931aa57f016c0459243040a35940168197034208bc69e80bf03d600dc35e91290fe215ac95f91d8a63f12dc70980e5029e387494981770102018c02d864308360d7c98c8d89045602fc36087e10de60ab4971931d85ca0b8413b931b1aca0a146e2531b80b6447c0f68dc505e636a298cc0cd029e12dc70e929302ee0204031805b248608146b28029032e06841178d3d017e07ac01b86bd0d821fc43f086a70de601a40ea8135262f09dc099531599721c0a989c41325f94c460b78d1aa61f07b4983530b87e6016c187930aa61b016c985c38106c94c2604d821aa60f422c88f4dd185e63742970c05b248608146b881a1045a4b846a351b380b610048d98da0a60b038c06c8c929b43016c3a986f306ca0df46af8da1033a07b40eb5303896e05dc040805b22e635e43488d4f1b060364019840103da0df4693cd27017d4c063f8877108494bfe1be91aea5fb1914046930107894be6326808b0402081406a81a125f94bde1fb921180b60e041b4414f829e053497b92111bca09148a28dd0a4230204031864d055a36440459243047e080497d82051ae238640cb81a1045a351c0f580372422388c20692fea423016c32180e507e644a405f856b0d7e174c3f984170d16484470652f7a5ee4c0c971824500c6190c1709145096e4be4046841301aa09946ea53038bae12dc97b864525f2023420983c507920c1c18b83ef011e4c0c10e824522a64642981c4b725f202343228413078a0f2418b83ef00c6027406a52f99bb6091497c5133a26602fa980c43b01a94be68a28dc4a5ef12dc0a6808100c6193415692f7259e022c921823f040208140cb81a125f6380497c840925ff03542ed92fd81e2086a97dc08b047e0814016864508260f2297cc05b0c8638047098d651a7a105c07283f7045a07ac2e9856b22514bde156814d0bae100425b808100c6191497a808d08260f141e4802d060e0c5c1f7808f25ee454c8b9823f0409454e04080e50702454a97bc21d0446035410280ef1af14bd602d8d111b12384c070808b248608fc10283811aca06841168d3d25c302fc0f580371a4f1b0465c806c80c7200c69380e301b203940318ce3190233c489a85db25c14bce9528da50bb63812969c5e11b514a9e65791351c454a8e65991351c4d46466f28ddd192e12dc95151739b2232446c684b7226a3622031cd2701c6) (ReplayFast.packedGroup 6 0x5349958deb1912328c6bf82e105e635f2644cd5f029e10646f383f119223224646532b9abe053c20c8de708220fc46c48d65191308bc6444deb80660c3c1e980930d6a1f843a98dea9abf357c07080e301b2340c156932aa667102c20a8e04a65b08d406a532b99fe328c6424ca7994e328c6c64d5f855a357a953c64307f24a9c882532787060df46fb5313870e108a97fc08d0c8a0f2418b83c5046a4b9497f80d4a54b090c95252bf80de4aae8f78192a547190c95351e3882a106470751858706385a6ffc40b0832389a6f5c05b2659357e0ba814f0102191495583a9011a423c20883c507920f2c01683171abe4bd492192fb040a08cc6ff91051ac236946f583f903da00e48f19185264d37fe322908f08060fd46ff92a3257e00e49318094a5eb0ea40a5864d0d220fd46c692c9a26a059a6afc645082202341e48317060e00b484782bd00b64b2492192fb040a343411980bf0d7a1b043f887e10d4e1d4c95f8d5f265635826afc05b06c60dac1be85711abd4b26322864300c610442898515011a0f2418b8307078a0f2c1d4805b0d22360c999837d0e9e1d4c3f887e10ee21b0421180bf1b1a087498992a0a557053c34492f5259208c40ba814f0102016c05f86c10fc21d4c955926d1b124c4499ad26d061e4cce02d83630706363a996c38106c54aae964823102ea053c9828c892556053c0ba8081265a4cc62488d60a65b08c402d80bf09224cae35e87f10e1636940f6932784620942955c231010205d402d80bf0d821f84379875306be4aac6b291d91b5207b40eb801706d54aae040805b017e1b043f08753061e41ac9558362a64b022c35e87f10d4e016c10281a11a4600dc0f7806d25570e0c6b6506b861e016c05f86c10fc21d4c8354c898116020402d80bf029e018c119926b194608140cb8c8925564c8632286430c96105428980d5263303dc29a52ab8d7a1fc435880811a72327c01b80909913020402d80bf0d7a1fc43588c89006e4aac98bc05b0ae207ac8944c898d7a1fc4358808125623222982c231010205d402d80bf0d821f843a98d891a9e4c14988c4911b094c1602d919ea593053c3448e1d25924bd624891b4a59336540459243057a34340ba808100b602fc36087e10ea64b2496bc4911c1d4b2618792c91c5f0e0c71752c980b60d8a956c6c10fc21bcc35e87f10d4e365404592431aea0af4686806300b64ab411981eb03324ae410281d5026a00a498b46898c86106434492a784863302344c5d91ba21a2493bc491232337ec70083f30bae38126fdc3fb07ea175c7094dd1844608b46a946898bb210640ba808100b6190c05f86c10fc21d4c37986890922361464d823f255d32ce321823f0afa174a64dc05b1ac236146d2808b047e08140f6819703ad1a26321841900b613a4187836b06c615ac1c185d3047e363a274c5d725e9053e322814f193613a48478e0d1ba237ec1568de5262238c4344822b0806020402d819d196615c48c891289bf7036407292a69ba3053c64d8e310c8a13a48478e0d080602340408d91248635c411785711bf61b146f281751ba137ee64d8d9109d2038c98c82331b65374604692431ae237ec322908f1c1a37448d7919183da36ca6fdc645211e38341be83811bf6416c7114dd18c8a423c706808d00c608cc97092e50702388a274cc9b09d2038c6d980e50bc2388a651c23324ed13a60a78c9b1c6238641ff8ca31bca1b146c885a509d21a266b892c922d113a60a78c9b1c621b146c880810296190c6598db303da283c27486889967018c32182371ba20b82362c08100c6016c321808b248608f46b8820505ca08bc0cb81a104ee351c0f581d50dee1e8c3629311017d328e64d8ca324da4af2651cc9b257a326c6b8814f1c620ffc040817500b608c405f8ca31b6607b4659506b8ae20daa659c2312231328e35e87f10d62326c040823324ee4ac46574c9b80c6328c6598c9b055a41ac07080d901ca46441208da122d141ae659814f1946326c1568de70456023494981770102016c32280bf0d7a1b043f887e10d621dc43a9930522d24b8c96b8ddd20d64642982c14f252632cc6518c9b055a4c146f352d7811a016c96b530580c608d4972808102ee08ac982931f9bba448c6e45305846a016c05f86bd0fe21b74322908f00c64c8402d92f7817e1af43f887710d821f843a9808d25af19141c0842507960d8c18383c6a367038468a4c9b9966328c64d82ad2366038c06c80e5232208dc98251b3829e328c6598c9b055a379c046864501a60f2418b8307043a423c94981770102016c05f86c10fc21d4c96b8237264a46cc2b8914ca5af053c6f3805b25c6356c96b8dd69937328c0318c9b01c2038c07293051b434b9468a4c9b9966053c98f8de704561914651908f011a4a4c0bb808100b602fc35e86c10fe21f8435886f326564c9497b9327226a416c20383c507920f2c1838da10ae2326a97bd293010205dc6f3822b00b602fc36087e10ea64cb42b892f6a65b356c8a6d14d1aad4c966f38dd91ac24c946d2532b829e4a4c040817719664c7c6f3822b00b602fc36087e10de61914651908f00c64b94996808102ee08ac02d80bf26564b3a997cdd905c20bcc6e0532da64e3812995c6bd0fe21b74031932b26434c8428f8d0ea59f018c3218d5b259e0b82995c6c10fc2)))) (q (q (ReplayFast.packedGroup 6 0x1afc3f987630d7a1fc43588411082a053c274838123c638046af83b3075e16940048c9e89d302040ba805b017e1afc3f987630d7a1fc43538419082a10440a784e91c02357c64683ae89d30ab4040817500b602fc36087e10ea64ab4982857124d646bc98581eb1a7902560a7808100b619142748d8f012a37946ec8177211e376c2ec8d0d1bce02fc35f87f30daa1d8c70792529b1f19141fb83f3231d025604a84e900c61764686931f010205d402d80bf24420ab4322908f0d861f3c3d086bf0fe61d8c0ba814f0102018c95691850cb613b428d92e11b1d4c7e1568d8525c308cc970531980b602fc35e87f10d4e01b40039128a5c3022c1008e2b84c6035204ac4e9029e020402d864507e238ac6f28dd902ee423c20b8ddb1a1a379c05f86bd0d7e1fc43f986b10e021d8c9298009002e02546bf92cb8b4a07ea04acca3192e0f4c04a5253a5ba0ebc6bf83d31946325a8c2ce191b220ebc65183d3195d38ae274805b029e46141f8808102ea343405f8c891a721b0c3e787a124a60e2c0ba83f109e238aa94ecd7109e235d2929d2210c8a423c36187cf0f421afc3f98763191205d41f880d3019a053c04084f125c2386496e8d90a4431afc3f986d502ea383e0a78081259534e60a786450c8638346b08e0f0cb60ab46c2926b1a7207ac4fa518582ea0fc40408413082e38046b0822d017e1af435f87f10fe61ac43b18d5f075e00241568c9f9b0a328c04a8c9e9abf0f4c64f8ca3055a3612646c05b00120ab40368d8503d649ac69c44e98102016c1fa838109d217646868d5f1bca05dc6464d5f89d21764686838107ea020402d8175191b02fc36087e10ea61d62644c2ad25591d661af836306d20c1c187932f23b23872274c38107ea020402d84e91bca356c0bb85d91bce34342b8922089d30fd4040805b02ea13a468680bf0d821f843a986bf0fe61b540ba838107ea053c040805b25960d8a274c41302ea0e041fa808100b6321405f8229045a13a46a7830f19460d8c646875907a6494c8fb4c8580b61b043f0875306c60d9e0ba8081061e0ab4274414f80c6053c6af836701ae038407180d901ca34246818c85046e021c68a85b9881603521b3c367191245a48c2436786ce053c94e9185191212446b08d0f1b4a05bc2dc8dc0991346140a780631912052c3269207046e03dc06a808702cd4a7694e83671912357c6f385d9230a4bf46b48dad0442076297ec5d71bcd4a7620e814f00c63224903c6450c86144c3258534a30b0d9c0a78d5f077f12446ec41d980c6016c321824505c20b942e982e704ee15ac2be929d1ac207b40ec43679912357c040805b077e0d9c9518de722d2100c6ce8de11a1208941c1816f027a37ce05f86bd0d821fc43f086a70ea601ac38ac00906c50d9e1df8c891abe020402d83671bce100c6b68deb26710d9e90383bf0c8a018c6448d5f26464c641fd836707060df48c28de1011a0f24122831725fa37ca1b3cc89077e481c991931907f6357c0a5864d06ce09146ee92c91bb50d9e991806300b6190c2e9856b0bae37746b48dad263e0b840f6836705ce1c52991c5d71ad208846d65319a40e0efc32180631912357c02d93190706378412282e10ba60b9c2b585d7263e35a46d6836b03da1c563ac82550e721c5298fc307061e4cbc7095319877e3224040805b029a02fc35e86c10fe21f84353875306c60c1c004830f265e01b46d481ed1ac9481e1df8645029e190c0318c890a2614546af920722a70e041fa805b22a609146e48363060e0c3c9978dda877f0d7c322814f0c86018c64485131abe020402d83bf25fe08d4995931f1bce46d499b822b267602fc98c9322a677190c0b7915f1a114c66187823500c6016c32586c10fc21d4c1b5856b03c2009498c932ca66f49b4321915f1afd4c7e2ed931ea6570efc11a80630c86322497f8d5f2646016c644814f0c8a190c03185130a2a0e041fa932aa2a70fd432185d30ad64cda6d0c2371b410efe6af8c890bb2379c201808100c60efc8a9805b1ada4ce63a987e10d82053405f4d6d88060d7c02d8d6d060e0c3c99791d9230a0da2997c64524f302341e45153843a08ac1178d4f1ad2022c8a94d6d8806016c1b1836b070615c46b643bf9abe32242ec8de7080619140a7864300c6144c28a808100b60e0499783bf267215c499d822b24f202fa99cc05b1912053c322864300c6144c28a8d5f0bb2379c1c09338a6770d7c32291d90ae202341e48d4f005a493299cc403266f37241b443bf88060d7c32286bd0d821fc43f087710ea6108c1b1836907960c1c1df91d8a65f0e046af8c890bb2379c2018645029e190c03185130a2a016c995c30f06c637263a787f10ee210a2644c14f0c96102c20c85e500c6190c0698d5f029e1054997814f0832102c32585e500c6190c0698d5f029e102c6448ddd05c20bcc6e44c89829e1064205864b19121792967c38100b64b9a644d2cf029e10440698d5f00c6190c99183f10102357c0a784191bce3224115805b029a4ca605f86c10fc21d4c1c092e7861e0d8a967cd5f029e10646f38c89045610441f880d30102018c02d8643029a02fc36087e10ea61bcc967819d0ae24c2c0ed93291bb532260a784190816192c64485e49bd708941178d529913357c644926d25ce35fa644cd5f07e2034c04080630c86) (q (ReplayFast.packedGroup 6 0x36421e7c0d3019a08140cb916684af025412b81f5079e486432cc2271aa50f3e12b80630c86034c1e782e504ee0b84209808100b602fc36087e10de6196498d8d648cb3020402d932884af034c0318643079e0b841738413019a0e0404a808100b6196410281a1117a37041108d23006e07bc03686ab0fc21c3c12b4dc181a6025402d8d531b5234ac187803703d6322603686a70fe21d3c1b148bd81a6018c32182e105ce104c02d80bf0d821f843a986f3117a423488d856b03da4c2c6b248bd80c6190c06982e504ee03346a98d2b03d6465a32cc05b1af2353c11081ed22350f3e20980d3019a0e0404a808100b619641e7820503420b246ad8d9d1a6608840f680371a4d0b261c080950102016c6e882c88cb3104c1c080950102016c95480bf190a356c6ce84e983da44621e7c41306230254040805b1af235fc11182c9990a02fa04ac14f00c619143218249012a08d416483f1062213a497792f3055a379c1ff83cf01ee035445e85bb116d13a618883f1046a0d7c1fd83cf25ca176c8da43cfa5fe384a188c3f107ea0fe41f99105254a4bfc70042c9812a08d40318311012a08d4031864322be19641648095046a49b4124814f00c6322497984e9079e0ab46e044e99bba379c07b92e509d203526e0c6450c8636546bf8d8d0cb603dc45e80d4991332241568ddd08123762644cd8d0812361232cc659012a018c321823522bd19661648095046a49b40a7808100c6016c64485d925aa02fc35f87f30ec619646e04c8985920254936808100b6322470492d5017e383c6ee840b1bc9383e35f87f30ec60b2404a926d029e020488f92bd081610446ff83131c25382620c840d1c4532261648095046a49b40a7808100c6016c64492d5017e1afc3f987631c1e37066bf8ddd1bce4b941898dda991310346ee8765855a3632164c095046a018c164831182ea4cea164c095046a018c321915f0592025411a814f00c619143b2831125460f3c6f38de51bb2423c99084e989d2376a1e7d26d257a0ab498843118102016c1648095046a1d9497680bf0d7e1fcc3b1926d029e191432185d9079e35fc6f38dd9211e0c446ed476585920254936814f0102018c02d85d925aa02fc35f87f30ec619646bf8de706264bfc6ed4659812a018c97f82ad220d0f3e36187cf0f420254936814f1912196c27682ad0a3e33fa164c095046a018c321915f05910ece20b8dc086270c3c96e42c98eca0b240ba8c8d082a3762164c765012a49b416492d5029e020402d86450c8602fc35f87f30ec638246bf8dd91bce423c20a8ddb1bca0c462d2925318220ecc18883130cb20f3c1e8904e9c13025493682c925aa020402d80bf0d861f3c3d08765029e322427882ad1b2210546c24765859202540a7808100b60e047178175191a379c2088ddb061e494c3b287e10ea63822717c09524da0b2496a814f0102016c05f8e2f0d7e1fcc3b191a51bca379c2088ddb061e494a8d2c09524da0b2496a808100b602fc71782ad223f49b46c88411220f1b043f0875324da4cd46c44e2f87020b2404a808100b602fc36087e10ea6383c704ce091b75383e040805b017e0ab436187cf0f42053c27892ac9c1308d414481e50ad60da2164c09524da106420b8c8d05924baa646c17502ee3792164c08100b6323405f82c91c1208a46dd4e09812a49b41648d7c83ef1074325851f0a6607da646c2c908260e046428dba8593025411a85c9051207920fbc6450c862ffc5fd81f7059235fa1b3c6c10fc21d4c985930d06ce376a04ac063012a323470485d9046e07e4949840307fe474497291b509223862704c3f1083a0fd49038d8e8d8b1b146c84e0580c6190c11b82e105e6341a646c09500c6190c11b82e105e632340b78d06991b176404a81f9046e018c32182e105e6355c0318643012a08dc17082f305ce020402d822f017e1af43f88d070dba4a140c64759844e447a274c64501164b1c45b4095812a13a42f08ddc89d3025403184e90eb217646468dc98922343e0a5864d236a4b247024c8d80c6052c1af8403236a389c972823325051d661f886450bb24a4c718840307fe441c98f44e989d2025464681750102016c03185d91a1a02fc36087e10ea61d646b686bd0fe21b7432286430a2614542488d0f1c1234e609e818e8eb3016c96b8e2f0eb132360a786450c0217e432180cd01a6102c20a8419082237fc9998d691c26161c2b88c09181a169416093051666098410044e982ea020402d8095191a176468680bf0d861f3c3d084e9055a018c69c8e231b2203dc6af4d3982ea053c2784c8d82ea0254040805b0bb2343405f86bd0fe21ac46468d3908120ab49588ca6991b05d4040805b017e1b0c3e787a1029e18042fc835f0b0e4a740ba808100b602fc36087e10de6034c066814f0c8a190c2748571181a0ab4163865b1b2246940ed44e982ea020402d8c89017d025670784e91ab6025403186450c86488428985d90a2a0efc1c08dc9191948860a78081082a10642088dd91bce376c2b8830f2616494c8d7c751230b1fcc3b144e989d2383e1fa83f907e6176488244e9812a107403186450c86192c274922c9abf022c11980d4993f02341e24c8d80b60e043ac44e982ea0254040805b082a10642088d0d017e1b043f0875309d235849678d6489d302040ba805b017e) (ReplayFast.packedGroup 6 0x1d4c908468d900633c2278c22d1a9d13a6044815902060354077816a875b45543534367812a018c3228ced1b0a46640ac431182f2200c67a4257817e4c0435e41cd80b602148bc930a812b025407080e31a06073404a80e11c0907666ad8de70c8a18042fc85871bb215c460441cd812a038c0708d03012a038c06c80e50bc236b46ee82ad194d053e07180e11a0502f607291b2812b053c0318095039a0fc405e831103b207e48b483b309e2100c8f6871525d207b434641d98bae02540ec81cd0622095c1f880bb010236b49518d6903da0eb212bc5b5057a0fc4031825725fa13a2188c311055a07341b381d90c8a44746f3908f0806343a1b3c5d706ce0c42344d29125750c460e681d9012a053c188929307661a2420183ff1b9219148c746898c9a19143258de71b2a022c9218d750602347c0f682e9136513c60e681d90c8a389c20183ff1a1e423c70943b3a32a36da188c1cd052635fc188869107520ff43448d9086234bd46fd429387e24bec659919084af36b46bc823f25f1073604a814f04ae0c4414981f922d2073427883b30d1b016c03086450c0217e432189f513e216dc2d2920f13dd13c604a8311052645a40e681f904ae07640a780630c8a18042fc864309d213c438a8d4f03da27d44f885b713de161c1af868d0d2113c60ec8257062213a404a829322d207340fc808100b6102c27880bf02ee1b12278c0630c860c4406982e504ee0b8417381d904ae13a42048095052645a40e691f9079e22f46b043cf80b607b41e744e99b1a08f42744293862207640318643048a0b9427885d7052635a2278c25709e2087c03186430622196612282e504ee0b84173805b261d13c6188824504ae07642eb84e980c6190c172827705c20b9c02d8d8d0116490c1028d69032e07b411091668623095c04a814f0102016c3228659062249b434e80bf0d7e1fcc36a876309d213c435582ad1bce376484792cd1bb51aae27884e903b21964040805b04ae0254188926d0d3a02fc35f87f30ec61af43f886b1029e19143558ddd1bce0c4c6ed808d226a101c6f78c968d570ab4278c31124da35f4188926d1afe02540a7864d0c960a249488301257513a60ec83110c86090c27882ad09d23772278c24324da190c6c684e9881a3302188c6590102016c1888d0d04ae13a435586590102016c1888d0d017e1b0c3e787a1029e32146ba933109e1321632c808100b60c4468680bf0d7a1fc43858257029e191432181ed13ea0b0412a46ab8cb2020402d83111a1a02fc36087e10de6095c35582ad1ab6379c0f68571234513a62748d5a8d570c4432c808100b6343405f86c10fc21d4c12b86ab1aea353c45e8d6c89e313c46b848bd81a64c92355c3110cb2020402d8d0d09d2095a32cc17502de3422188c3110bae0d9e0ec82ad1bb90c462eb825703b235a46c68ddd045a022c11f820502ea065c188425783b202540a780630c8a190c6d6836704ae36dc8b48d530d56369432c84090e2a35e42d28c1113e207ac6cc839916fa019c4b1921524be303a38ac23d25f11aae8b48d531b6e193432286010bf20d7c2b88587181227bc0f586ab03ea16946d48a71226a085a355cd79047a34aa1b3c0950102016c6ce817504ae36dc11880bf0d861f3c3d083671b4a36746db8175029e12442788db286cf02546ce81750102016c12b8db7046202fc36087e10ea607640a786ab24da0d9c6bc46ab9b6e36b4355840b1ad9095e04a81d90bae36b20ecc0950c8a095c1f880bd07ea0fe41f98d8f220a4a9c0ec8715211e376c15686888e2b0fe41fa83f3220a376470092fb055a4bd232cc6452325095e20e80950c96095c2f243b383da4532188c08100b602fc36087e10de6053c0f6911b03aa09dc948425784ae018c3218311048a0b9432c92a3050a0eca32cc0950cb21c540ec9219044232cc6b0471580c6190c12282e504ee020402d8419082e358470681ed044205dc8ff80bf22fa361232ccda5082e32cc95281d90cb235e2188c257062249b4951841725d50c4612b831102ea0efc646431184ae1c54040805b0622356c0f6822122310c4615680950102016c12b8715044602fc36087e10de622f46428d85062215f41bb838706ea0c546c14c858c8608fc65985d30ad6326a45ec08100b6106420b8c8d1ac2376411684e88e2b02546d28417196649c212bc41d012a192c12b85e48d570d7c2fc86010b0e19143218d9d1aa636dc6d982c98cb615c4606425784ae0e040a786450c8616d416482bd048a174c2c8858f1702410c5bf42c984ae4a8c03186450c860b240ba8c8d0a2614548a942c987020254040805b05924aa405f86bd0d821fc43f086a70ea60d9c1568d5b03da1c540364367812a49ba164c09505920d9c6e882211ab50d9e16482570702020402d8643017e0c4497d823f255e0d9a188c08100b602fc36087e10de61af43f8870b0d4e353c6bf81ed00da001c0ea82bf04a90b2604a8d9d1af24bec1644257883a025432585e504ae034c031864308320c448af8c8c8623095c06980630c86457c20980950102016c18892a9017e1b043f087530702016c64292e71bb50c46209825724da0e041884257883a025432582570bc907366868deb0399095e069809500c6016c321841904ae02e40bb8c8d1ae236cc17082e503da0b9c13b83cf260e))) (q (ReplayFast.packedGroup 6 0x470a05ec14d00c6311405e808b046608140ec8ce6829b05342fc806318c202f40458233040a00a4651864d0c0a1a420a6c0810bb202f40458233194649ac0ba83cf0d3a13c40a646c581e6007c355c39d00ed0536031814d18d91a7607b840901a913c605e808b046608141e7801f01e603541b68076829b018c63e83ff18a201740a641d981e607621e7c175010217e42ec91b5234e02f40458233040a00a4651926b0c9a18141e7865909e21a4607981d9052e04cc0a081688cb303dc2dc42c98bf218042c380630c8a190c6288c7d18d241941648c7889e3018c0a68c6c879f17e4301849683b3007c897414d80c631446388c4d187e08b401e83d301be470205ec0bd0bb24b7c0ba8c8d1bb635fc6f384910b4a05340ec436780c631841af92e3239a0f3a05ec0bd0bb20d9c96f43cf9bca3424322864b0a66377428f8bfa86cf0f3c079864d23720d9a1e7c063055a31821e4cddd01d234221e2c063189203a463841f99b2a18042fc8d850b0e1b148ce40bd9b1217646ca83ff1a9e01740318c5501e6338405e91770c9a33fc0fc80bf01b632440238367a4a205920fccd9507fe353c02e86c10fc21d4c0fc84911b0a0c3c362836a83f336541ff8d91096e4bc20a7c047240902f605e8229044e356a05ec4f11afd02b625b80958a3e13aa031c64300c602f494d880306ce02341e2814f015a02e405e809500c619143218cdd19c607e4670823d05c20b9410282e704ee00b41e783c883f30f1404a8ce319ba07b43228367211e33b41d4814f017602b405c80bd00b618042fc865903f2161c8ea89932346456c34c9135070233c232cc14f015a02e405e80630c8619621b3c80306cd1a363e786ce86cf0f140a780ad017202f404a806300b6190c66e8ce303da0d9c045823d040a0b841728197226d0d9e04a814f015a02e405e80630c861a3432c8ce0829f02f4348814f06ce018c321929a829f02f403180e101ca36840a7436790061a441e28645211e02f404a805b0c0217e466e8ced19c607b4110836703f2161c2018571251e20bc8ff4691817a018c321929b0d22200c070809519ad1a463488803017a018c321821d05c2025466e8221243e338a348c803078a02f415e809519c633bc66e869107fe0fcc97e8cf08d2307b404a8cef010a02f4031805b0c8602fc8ff86c10d1a33843f082450de6475c17243c5817a02540318643046e0b841799228817b025405e922282b30fc41fd92a51bb102f60ac8095017a0f1493682790d3a1a440b892308d23191484780950d22025402d880319c645dc67b80e3080602fc36087e10ea61aac919932e8d57192c90b469d88264a8a1e2c645017a423c0ac809500b60f1405680bb062210449978307062e200c6758ce319da3374993803903da32221e2c645017a423c04a83c50d23200c67643c582b202f44018dd106ce0ea404a805b19ee338c66e91d50806038c0f683c5265e0c5c675837d26321a6400781d6878b025420384110d2233c21b3c645211e0254031805b08264bec997802b062e43c46758ce319da33748bb803906fa038c0f6806d0d4e1fc435e80bf07ea175c67840bd817a1a741e280bd06ce1a7693688030d1913a6174818c86cf056405e8d0d10060d7c8da809519ee33bc66e836702e2335a1b3c085012a338c071906a817b02f49518367078b05644018dd1012a33bc6768cdd092202540428ce303da038c02d831119ea463488c4367900602f404a8cef25460c3c1fd8159012a338c0718cdd03da33cc04a805b07060d8c3a787f10d4e01bc09e8cd684f34aa434e8d78817b0564401809508320c4420680bd082e0fc402d8ce319de33c46768223010a4ca20acc09524461764031864506ce0564936823509d21aac346841d011a0f141e49303265905661b3809500c6191413c86d5011a423c1e48ced0056056236ac5d906ce200c03192e10d1909e62ec8d0d06ce0254031805b0c8a1b541d4808d078a0f241e5802d00560c1c18b90f119d633dc66e91d500720df4201836b0e9e1d443ab87f10fe61e8c3a2868b0dee0cd4199924d012a47142d7853b00b645dc670819d234647d400c81eb04f211348e746d58bb23434401835f236a025402d8cf719ba33bc3468571061e49ac1b58cdb0eae06640f587a30dee075a274c64d0c8a13a2346c09525bd0d9e1b3868d01a6176493688030d5702548e2806319e233dc972921c8d1b02541b386ab0d1a200c678840919d91aae06980cd012a47140318645081637fc2088cf11c2605642d28029040a3632346c36701a6025403186ab25ca1a32355c09506221764686880307e2034c0668095238a33dc66e8cef243a02149358ca3040a336c640819701b24c5a1b3c5d9012a1aac1b383110e2a49b495086d48e2b025435583670622176468686d486cf034c0668095238a018c8f1932108220d9c2d28e008dab200c07283f1012a471402d864519da33dc847921d19de49ac651808519b6320405f803707a646fa355c5d910061aaa362cd950ae2353a355c0e507e202548e2805b19ee08c4355926d22ee4874208831125ed1aae04a8cf704620e0407283f1238a33742b886ab243a104434846ab812a016c9358ca319b632040f591b68d23025467b8cdd0ae20d7c2fc86010b0e08c407283f100b6190c1888cf50cb6235c05f86c10fc2) (q (ReplayFast.packedGroup 6 0xab4079926d19fe03a406d8d8d1922102c0438183265907de2f0809524da45dc2ec81d902ea0ab493692d5046a36546c683ff03ee3614362858303c107de079805f061e02fc36087e10ea60d8c936837706f201dc0268d8283b349b40ec4187812a49b48bb80630bf2180c646818718c2376c6bf8de501e612dc0fb8de70b4a0d9c24b41f79bca0ff4684926d0bb602f46ee83c91bb207dc28f805f059302fc36187cf0f4213aa0c3c09524da4b4c04a85d9079e49b4326818702ce03cc0239072830f1d9495e864b0a66191432184b7055a36541648cfe817b105c9524095812a33bc05e8ce91ba2338c66b818719d233741df83fb092233b21dfc08501ce05c402e928c83f3022c8264187817a0254674864b0c9a0c0466e8dd119c6335c0738cef010a05c402e8cf5231a02fc35e87f10e161b741748187253e018c62280f503d2462c66d418799ea335c0738063188a33bc31e86450c9633c4299851f165e064c1d58135162e053c1f5414d809a417204ac14d017a376c0408d0902de025488e8d9d1a12039c6ad805d044202fc35f87f30e02379c0318c61263a03d41d281f900ee35fc00d818683f308840ce92ca830f03d432683a5231601dc00f80470436080a04acd9d1a12356c04a818709e207e41fd83be8d1308fc2e941f980c6318407a816f010207e2278c4190c8a190c21e84ed8306144a0fcc0e7044201740fc91188767012c03b41f980c631840f48077009634ca0c3c4191b3a3424073816f1ab6088402e806318c202043218ddd09e21af43f886b1240e033c06185d322e245bc64b803101330f4c04c40958bae34240b780811b3a039c02e82211bca0ff405f86c30f9e1e8425b80951bb905360a680bd1ba207e40c38d651b52344402e82e901ce13b40c18e18830f07e40c1864b0c9a02f4180814d00c61a2462c8d531a060ecc6db8db300ba061a0fcc0bd029a37440ba808100c6191432181f918da35946d48e1d1a22017417480e725a613b470c92d9011e1a7428991110dc61f3c3619201017d1a761f886ce89db34440ba8081252602fc35e87f10dba064428e8e1683f302f40a681f909da1a2496c869d1a0e018c62486d5808e1b5234ecdd102ea0204322864305d2039c34e8d7523da1bcc28991110dc61f3c36180bf0922469a379c64b049d1a7607382e902ea0204322864300ba1a741ff80bf0d7a1fc436e91130d9f017404580d3081608041059189223607a46a0469d80ba039c174817501021914321869d0a26444437187cf0d8602fc1fd92d68d3b017404580d31bfe0804105911503d2352a344c64b0c9a02f4180814d0c8a4b6434486cf05d21a746ba91ed1ae212dc43881868d9f011c3798d1a8d3b03b4023869d02ea0204073805d1ba20ffc05f86c10fc21d4c325864d0602061c367874526391b3e1ff805d233e383234ec0470de638c2344c0630c8a190c63e8c4920ca31e4174865b167113b6325864d060237440318c591aa6340c1d98db700ba061c6d984ed00c6316402386d51b3113b602e81750102324c06d80bf0d821f843a984912341061e6e881750102191432184b70cb61a2459c814512ce06240c384ed017e484c3d041f98c9602f40a6824703f2076496c808701da0354127c40b0bc907e615681f8829b1b3c11f808b040a068405e8dd102ea02040a68d651b5234f4688805d03d20ba407382932235053605e86cf011608fc10281a1032e007c321814d018603442e9824f22de018c6288c4923c2452402e82e92585093e00f806322de31620a6c64d011608fc10082050342086c00f8dd102ea02040318293029a106406a80ed049e31620a6c64b0c9a0c046e881750102191437b824f01da035420684170a66469c34e8d6919fa05346b8469d810205d46e8869d0d7a1fc438586f31a36351c07381e9253d093e0318c51189247848a4805d049d1bde03186450c86192c62c8d031b6603b425b80d5081a14cc6d6851f165e0b045ff46cf8c861b3c06880cf0ba6030c37b4745873601da37bc1d922e24b620fcc64b0c9a02f418086f703f11b3e9699089017a1b3c02e86f7055a191420686430a2614546e88d7919fe0ba407381750102064437187cf0d8649dc05f47158d8602fa37bc0bd03b24b6415686f68de712dc37946f7808e023c20e91730de71a2436ac14524091a2632686050bf2192c14b82fd0d111b3e05e864d0c8a190c32583010d9e106491646cf855a07e234ec4f11b5a345471180e7251113c61f980bf01d603a468141f98c9614cc3228d7919fe36446c6814d85d212dc28f8b2e817b02f406480cf02da05346748cef19ba021402e822d03f24b7c67b926b194608141ff8cdb1902007c01e84f12382036c66b44f180c631141eb83d319d6418467841f984924b120a6c0bd03f2053403184f118c11a460d8802e83f319340fc80bd029a0764278c0c325b2011c35543cf80c6193415681f918a90b2632d851f17fd053605e814d00c631843268dbb02ca051c91c414d8bc205320fccca302cd05362fc80bd0bb218042c3814d1c3a476470986430c96060c68885331c32147c32d8c2083b3018c1568c54829b02f42ec8d0d236a469c04080cf0192193430285f90c96060c16482ad03f249ac10281d9052e0bfc34484b71a8e388c68d8ca3029a32ba0fcc1f91b2105361e980df007a) (ReplayFast.packedGroup 6 0x1c2a644c22103d23222657c101028a048c228816703460aec3ea4c8981ba00f46444ca38d820884379819d03f647243868ca31dea3b4475082e901b6094a651c6c1017e09dc0ce82210de607ec38191f303aa07b40f492870d72329c6518c96994f0ab473d4ca3993603740a282ad1e92012c0488079007e0e8c8034c9b855a3aca37bc6f10deb1acc04846f38d7a1bcc36080bf0dee3b8c7d28e5d02ea3c1c3d082771f4a0ba40f682210dea075400386c48deb3e9417480e325161bd237bc6c104421bcc05f8277033a1bdc73d81ed0eb21d9637891c903f51bde37b81ed055a38da37bc2770eb21bd437182ad1c6e3b4407182e902e21d9235ec6bd1f711bce37b86f3029e051464bc2ad1fad324e8d48364991b00cc04846c19db61b047bd482f80b620ba644c07f230d201603f91c09003017489441cd87f6073234cc05f0d311ffe18e90808ffb039498947fb87ee4a623fcc08525b90c4e04283128fe7017c8fa47f180fe49923f4c0f322551f8603f91f68fbf089c8e547db80c641923eac05503851f4e0628dd48fa3191483c406d80b601b2034c05b00d101ae02d806a80df016c03741d580ba07520fdc08303f50546040815086cb017c1b2409180fe02421d8c08507610d8e02f836286d7017c1b5436980be0da20edc05d03b5075e02e81d6875f02141d7409380fe024a04bc07f012d0ed604283b48f931fa43ed47bd8fd21ef2393c7e90e4d1ece3f487b28f5b1fe43ef468f8fc21a3a3c6c7e10f191bae3f086ea8d9b1f8436647618fe24b02343c7f10d0d1d0e3f887608e831d0c3a047378e861cda390c7430e411eae3d687aa8f331eb43cc47878f5a1e1a3b7c7ad0edd1d7e3d6875e8f871f543e447bf8faa1efa3b6c7d50ed91d763ea875c8f6b1f543da477d900a1df239cc8050f85113e39c844e8f9f1ce43e9477b8e721dea3a6c7390e991e8e3d187d08ddb1e8c376469b8f9e1a6a3c7c7cf0f1d1b8e3e786e28d171fcc34547478fe61d1a374c7f30dd1192640086488fef1ffc32447df8fee19223eec7fd0c911f5e3fd86488bdb1f7c2f6477f8fba17b23bec7d70bd9113e3bf844e8d371df422740198d36006234bc69700311a4e34980188d1f1a3c00c468b8d160062343c68700311b16070805b0d89321602d816f01c604dc0f680350d89320611e82048eb301743ac4c7d8c4e438263cc64321c931d6045909698e3016483643c1811a0f02053c087014d0f0e04683c2878f02341e34205811608120ffc08b03fd080604582008407022c10146718c8619c2337c6430cdd19ae321866a8cd3190c334466d8c8619b2241c6130905133632284cc899f191426744d18c8a1342265c645099515a63088568890f184c24344818c261202242c61309091906307864089a71914269431182ea0c42636c06323b531a60a1927c98cb012c8374c6181ea462a62ec06318f931660318c7898ab018c63a4c5180c631c2626c06318d931260318c68988b018c6324c4380c6316261fc06318a927be0318c5090e3018c626470780c63122380c06318851b3e0318c3e8d87018c62246bf80c6318234ec6770ca902fe3618f7b1f723bd47d2805d044202040ce8f1702de039c34e8eb303f61c0438387f30f461afc35c80bf012200c4019803f00761b3c73d469d9f723bd47d2808110e239ec0f6819d04421a7245ec13d20291bfe073819d0102088409b919b0d4e1fc437f81fa90e3053c3b4c1451fad1b1693480688d871af436286c31dc63d8472e817503da1da4783482f8a460e2c95f47698ed21e8609e8fac8ed30ba4071818d01c6088c37187cf0e224a7a361c6c50d8606741568e371da20ba40b880e30106088c3b487f30e0207ea3b4c6df0ecb06343b1c13d1df51d4e071919a8e8b0adc10946d38baa1952362c6bd04461b143698ee301023c1c07382e90dee3ab43a787451f391d3e018804b1e6a07a48c34745828a1c2c080923902651c2e7568f0701ce3b8c040805d1d7e00ec039807901ea0e741d18fab1f523e9c1fa83d923851bde36a8f9c8da701741118083033a1bdc1568ea11da203740b881fb0e021fcc35f870d017e1b4c0f48eed1daa0514025807300f203d41ce8ef907ea3bda369c2230da51bde15686f38daa3bb2369c0e7253d1b3e8038ec71fae051c03c905d072e404c1fa900c8d7b1af477444e981ce13a234ec0e30d391b167b086c3855a3b6a360c2ad1ec11af61568f988d3b460c0fd43038a26116426842fb8606194417d463d8e721da2278c04b21210f3e0249250879307648718094877f1fc4369436780fe037401e809084f31b740c641f7811205fc32c41d980c6317204ac803012902f6024864d243502b60dc904a812b025493680ad25be07649368ce919ae05c4670822919c6039c1748ce3017a33b402f824324da45dc2bf908c83b302b404a926d0bb24b7a0c3c19f048615fc0f04159805a0d6a056c06303b2318405680f5237a018c1d28c60815b07646ed809524da45dc0c3931d0bae0564684816f1b3a039c9368279017a376402f80bf0d861f3c3d08ddd254610640568de483b3025496c81d9237219348dd9204830f17840c38ddb012a49b46bf85d91bce16940318c6101e634243258ddd25b2011c03b83a31bc214d41f48dd70a460f345dd4187830e025493692d2830f061c04a81d903ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad21b0c0bf1dda107c09a8361033a088437f81fb250e0374041805d017e343c0b784e3245e338c018803f1cda3f8c0a68ff307ea3fa41cb8078883f02fc7768361033a088437f81fb250e1ae438286e301ba020c02e80bf1a1e05bc271818f245e338c04b803f0a2a0fc41e5841f1fc639b47f980f50742111237fc0bf1dda02fc7588d0f06c202fc6388c4d1cda1bfc674c13d1fe91bfe0b786ff03da370c674882f1fe533a60738d991fe91bfe37f8ec298e331c468d804701da02fc674804300ee0e8c7f14c719a36011c0768d0f02de039c1b0819d0106088402e80bf1afa33a40f480fd00ee3cfc1d28c71073a3fcc7f191511fd1346e0768141225533a605f8ec299c700cc06c8ce2817f02fc6744cfd81ce00ec6714ceb9d7e04e47d64cdb84de330685882ae8e270f6404944e381ce338a1b0cedb19b63d8205fc0bf057a021c36a84e31ece3ba47cc8e6300ba089c0408f0902de038466087131f8e03c41b081eb030233ac3b083f101aa09147e6840508063f2c2488fc299d71b740c687df84de434439e82ea86c303c466080e102de0204113819d00ba021c15e836100d21a9c35483bf22ca1d8487e8759238e0fc4310827f030231a439280d51d821e4c12280fd02323f3434381510896101426b84ba86c3089c0ce805d00723efc0fd87df0e0647242b58cb924e6418c03783611f85330609b8c691d811c4e070816f18d23b0401a871300d61ab43718fc9190b148c0c7471387163f22372c4090889138e36a80bf0dca3d8472e84e318d23afa271c0e31dc60204110805d057a03f401a8f0702de04dc3a986a70d521ab41df876121fa1b8c0a88119031e0abc22484d709c61cd43cc84ba8dcb1b5462680bf1afe01740ce86e5198207b46358e371a1e1c4c417c1611a81084610886548e2738d46b0821f1c6e38d407e80e701060a1c68d46e59afe067402e86d5017e33ac06b86e503da38dc7488e3d0e2631a471a471382de358410f808303f60a1c38946e59afe1b5405f8cfd0dca38dc6c7819d043e0af409b87530d4e45940ea91c70c4248aa372cceb19fa35fc05f8d690dca31a409a8c8502de035c06180c5043e3644766882f07160b9c69e806e990b030c062821f190a1d4c1738d3d9a7a1a9a372cc690dc9363601683568dcb36446c686e49b0f1d8436386a724f6361a372c16f01ae017410f8083013a23a4372818f083e108495946e581ae1b92675cd7f033a017410f80830daa021c05f8ceb198136661c5852300de365635686e3031d330667e8cc11afd364637f8eca99d707b471b8e911a1e05bc0758ceb2419363e6348eb685eb0bd432a4d8d826e04f47664d8780da3616004836299fb33f47684d83808e03b48394d5b88e2010c6ad4d7f99b63b6a6bac0e91ae935f66878cc119b535e62388118998306740738cc09ad302fc66d8d0f18d235a26bac5231ae31d848a74ceb87e20fdc1fc8e951d2e06146754d6d828e01ca6b4cd69026a039c0ce805d043e020c0a28e35050e03f468dc1fb02de1c148e486d90dc649cc0a8818f031a138c1738e9505ba199c74b840309223a22389c70523921b8c939818d07ee0fe468d46e58186031410f86e50dba1c4c8fd8d3c9ad335a447a4d239a460b6a6b4c14f1c6a358609c8e929ab70c2408c8d538d1a1a4a68dce951d2e0b9c33382dc9a1f336c0ce821f19fa07a40f68d1b1d4638f477f8f0f01ba012c0fd92870d72343c0a380790746024401f8f1e9a3707b468d4d418bba195269ec19d22ca075413b82da99fb3c3c05f8cfd1a7a35046348eb89a8304ec7934d3d817e34f46348f0e9a7b33f46a08cdb033a017410f80831a7a3ae26a7c1a30395352e65c806c9947038c1c58ca29a6734cc08c4d478ace0fa26a0c0e3043e33c269ec0fd0ea600d435386a922ca1a1c87e81d5238e150c08c86211a6709bc2258d2b8efa1c5a691c2450cd133f667e80dd1a363a8a68fc30906c9346e71e86d51e1d345631686689a2306048a04d0f9d463ae4686c03b012133f667e8cda9a0f0c541ca835899ff1dc42114cfd833a330610f8cc099d7091406a4cdb817e3c1466d8d071cae3dc4675813719fd33ae7b88ceb1a0e395c0f780e7043e3dc467f8f3119fa3e2a684c791097533f607e805102de342490581fb032e34341bb838919f9343601a80fd00d61aa487e81c90232159c2388f809a1300d435386c90dba01ac08c8499031d341e7b88d0719fe04e47c54d078daa33ae634821f01ce3a9c673816f01063af407e803b01221ad435886b70d9a0efc90586e3023205440fd818f0892135c137800d0e2e1d843c884e30975336e78280bf19b6395c6758f709a0705bc01a86c499d733ac67fcc691d7933f61c583831f023e247c2856707ce0c541ab4cf581e20f9c0534cf3862a0d62678c19b006e07ec98a806899d7039c10f8137006a4b440344cdb99b63dc4674c0bf18d2058a673c03d0336338e048924f03f5336e0a781451ee1335e10f819b1983460c0fd4cb38c921d041764caf86360c643064ca387f21092644c67320e11c2e33b862d09fa19a2379c7230e2d1af63758702817f1af437986c1012a02fc6518fa50e163e723a7c7f70f561492385cead1e0e0ba477181750e1639740f680330f421b12385cead1e0e0ba47718c891e6a03740408d8704421d3c1458145195e) (q (ReplayFast.packedGroup 6 0x3a9e34086549d471f9c31d4e9789c2133274ac4e5097d3a4e11e82e09d231f9431c4e898d061952463c675118d39ee09084849cc7152c2a4802e9cbb10742924e57893611dc088816a9c7b114c2654e3788b21332715c25b1c551e6e3cd8e358e6e38ce0408083056938c621c85329bdf135c6f74e2f8b9a172c06a84430a65389e2e680d49c47492417648c7918e22fc70ec4fd0a61384e08f848291a318b433648c79c26387446385af11a1387632186111c31384e3218e1309b6228c3098e198caa0aec4254e138102020c707c7f523ce0ad2706c5070cd91e5e3b687969c1306840ff4e05810a020c6fd4e01a47a18e26ffc40b088603526fdc53b0b5537be22484c09bd708f487f46718c5a19c23abc05d0eae46b489891b1001e075a6f2c08507fe1d826f0c01d0385377664f9279062e0fba6eac055039136a6359875086cb0d941d6c3ad00d9369630881c89afb03741eb803f012535b601c837d06ca351e1d6806a99d733ac7e283891f7933ae1be83831f81329e28288bd88b2132a3f4c62d0cd51e86079804d20d91d8e22c84f309951c4e0a48132841b037c01f8712817f02fc10687630fd239743d08f068fd33c1c7ce8da919d51da6040805d045a05d48994763817e1d8c3b480e11e1e3b441568d6d1e2d1da63b1820d026a02fc3b48e371da2036c3f48ea08ed31d8c10680bf0ed222f46538e6d0ec6035c6be820c994f36a471e80db1c6636a46358c4d1a8d22f665381350fd2058a3b4c763041a04d405f876901d237543f48e908ed31d8c1068135017e38f43f48dd48ec708343b488bd0ec63b42674c03700d922f605f820d0ed222f46d28c6919d23c3a45ec2ad117a3c5a6d2cddd1ada0ab46d24ddd9d8604dc7874da59d8e04dc78b4ca79b4a329a6bec1352301356e317866898e319f432a432189fa14b217bc321063e1832106c20d05ee31c472e80e11e0d31c617b820d017e3c1c06d8ead18e23e726a3c1610bc50bde10682f7017e039407085e11e49325e65783548eb310241ba42f7841a0bdc71b87591da203a477c804701ae41ca3accea101b63b4217bc20d017e0bdc6a38c970eb236a46ad4d0388a2120264bcd47192e013c6be80d720e6340a6a3cd4702c537566ea80db01d23ad26eacea301be3c926adceb101b63c3a6a3cda5010e08dc06b804718e201dc671842f1a073c3c0748ff285ef083417b8d028eb338cc06d8e3c85ef0bdc10680bf0eb2325e71e80e90bc23a423accd7d192d0bde17b820d194e1d64681c2ad1d66036c78b4759833a02a406b805d008e01dc1568ec71e2e405407e80e9202643dc1cd90071ab64032106c0bf0eb208346b68f9c85f3172c334428b889212ea106c7591f3a1d6417b8dd5017e0a2c0f58f351a06351c0a18167041a0be40e282ab0b32159c49f8fa707123eb26a3cf3502c6340e0778d4685170a2c756803319e301a437ac6f50d510a2e7d2822d1dc633c46818ebf0286239415f82c111c623e41458ddb1e6a492c11c82ab0cf619aa6edc199257243ac0ea4d03845a00d403486a722ca340c15f81d5032e06648878f349a07340c7834cf185ce3c1c6818cf11d7d37563ac80bf1cba37547ce4dd98d060bfa6eacc711b52058a3acc2f7017e1d646ea8d6d1dd937566ea816f1ada3c3a6eac227033a01746b68dd49baf0e541ba4dd5810648342f085d91fe60fe47fb4ce787ee1d82671c18101a91d663b48ce7017e0bdc3ac8ce31d411d6677a875902e23b423acc0ef1dea3b443ac81eb1a8e3b523acceed1baa1a9c35691650dc64b6c3ac4dd580d200d46788eb69ba318b433b84fd0cd9339e3b482f7017e339c07782ad1d66338e0ce822719c537260358dc1a4c6024a6dbc38b00d636ce357877b0851339e3b482f719ce07ac113819d017e36cc1568ce31d6536ce1568f491a8f083c02880a7038a17846a34dad830604ca699c5df0ca9339e17b8769055a3f5c1568ce71d8e33c60a188f499cf089c0ce808300ba03f401a80690d4e1aa48b2868721fa1d648e385430c4233c4699476985ee02fc3b48ce71c6e03cc6d08eec9b5303cc64d4ce799ce03cc6d24ce799ce36966b68e6c99cf339c04783cf02c536860a2913d003a01ca673cce71d6235b60c0823705e60a1c16d4ce7830208dc113819d010601740438c7101aa0fc4787816f2419326e0248d6c8ed30bdc11380bf0ed238dc64d8ea119ce3b5427881451dd9326e6388eec8ed30bdc05f8c9b194e089c67382ad1e921da42784d9d89aa1f5a64dcca7193602fc1568c711fad35fe1fc82569afb051c3f442f7817e3d846bf80bf1db635f472b82f71d4e3c140b780d90066016c04085d91f1e02443588761080a100c7c684911f09364611591b09acb034c22246c18cf219aa17bcd7d1cae3b6c0408d651ec2358c05f8f0502de038436082371b220bdc7984d9180b6066c2ec85e11f1e3e2411583f92419363e0c282da9afb02fc6be8f051ee2363c798814509e1363e75380db1ec2339c6bfc22b0bb23e3a6bec0bf18e23dc22f1c5e30ca935a611b81850cb10bde92582f105ee19526b0c18509c51af60cd81fb0d7a06f269ec4510e55346e29184229a1f0c241b14c71828a1fa21b0c2bb043102fe05f83611f611c162b583748dff063c04986b30dbd0d8605f83611f391ae626f864889c7091483a441f8d9a) (ReplayFast.packedGroup 6 0x493e0cc81d49fc3493c73583891fc1493e1c1837b1cd149361c08ff8a4870e2c7f55237a23e15826edc1eb1bb548ce36590e8a3eb07a48fa523189ae11da788cf1107023c326cacd95257148be31c922d8efa1f8a915c53b0b5e156a914c5390ab13e4691481eb03de3e442f08f68a4533ccc7ac81ed0bc23cea911d25d0c7d3f961be8fe4a443131c1f28162a43f184432a521d8c2e197290dc0a507dd435616090d4a42f0c3c1d75215837209ba909d1370c7d48463419052883f024c20f811886cb48047354007802e001c1b2520f85863f72903c3cb06b5481626a91d2a4030e041c38fe09ecb1a9c8aa83629b5336a40494d6d861235b2797cf2f03de3d92732c1e903d6399270bd11f04dd1e9670b87a4a3ff0b0c85f91fb85d647e63a0880c9e1f0aec7874f3783da07ac79b50898ca642228fbc6ad0eaa0e041b1800900d547d611088008d331a640eb51ed8c0e182c0d851e386120dec1b151db8332476611781d69a97108c6a58774a3af011c0768074a3ab41fc1ba4417882e0dd217cc67505f1474618b83c0a39f030c062850705c94736317866a898b131487751cb8a0e43ba3b3c3b10b861e8c3b351c788b60c9430651c5898e419a8e1c3b9194d47062b885a5033a46fe0fd87090f9e170a711c1891c4618fa8ded1b30c1946ee15d91b982ce46de0b591b5820643ba8d9c413064a0f0a8d4c6771c39469e3ee87c30b4d46960a582b0a3471f943d88558a343171c3158668a33f11448cec6350c19463e2d9918ea10b1a14842519b809201e28ccc32f0f1211e42f5855f232f447c13847898f1246563908272a3270cbc8c8c53b0ab143662f490d8a14718bc16890a2a31f0cb42ac518d8b4e449c32e518b8bd611ac2af476f8ede1eda8c4c7dd0eda0f7a8c3c635092d460e26a84e50975460615d80a5042d45f67af8f710b4a3de28bcd0d104e545de31091738a82413a63cc62b18f1459e29c904ea2bf023404484cea2a710cc29a51518bda453e3c38474a29b021c011801b0112048c0b44e8985723a2289bc7e5226743441384e898c263a22897c2710e421fbc31c512b8b62214a894c0870036022c01281c90431447e3da871ca0e30adc838511d858e410a0d2c1a504dd4456046808708720faa889c53b0ab54446046808909ee133a887c49d08ef112423b50ff811a022487f51078222058a882c7210f1143fe22984d0a1cb0ae482e50e3810e022c10c50e1803600940e150df806601a2851c6790cd9425e33d9014a11b0adc043801b0116009484390899b4a0862840c7c30e6541e63ee87b50ab141d610c9073803600940e45061a0c218ea838c0870116499a269c08d0112116428384d2a0cb186c832506fa1462022836d06104fd419613f863920c31a8c3f7504d88b213426e4c0331b91217601180c90266021c044906520c221e4826885c90f30324065808701120b6c437c2b902cd21a630d82710de609fa430c89f093622ba42ec85d10bf0ae417f485da0da42d442e885f10de126c24f88791da221a242fc61b010e022415f827f0e4a058c86890c890bb42d442f849b093e2184768885ca0db022c044906b9dde3e7c1568fdaa0c3008c064813320ca417432882bb20c1419604380890286058a830d01510ad4176043808902cd41363288166a047021c0448162a02b189c32050138f922022806c2b704c20c12803cf0508e93fde313867f0c813fce11d81a703c13f8e11a91029f9b014c0534fcb93c2274419689c09f93193c32581af835a06bc3064fc585763c221dac3fb061e0dac8d783b48d0f01740cc86869baf0c546eb4fc39c6e49e27dfc08507fa1d827dec0ef0412029a7dcc61d0cbd3eb602580748d971b2c3f14faba09218ea7d4c53b0abd3e9e19683ab20453e9691e903c9f3b0c3c1fd83831a8f351c1b14f998cfa189c7c7c2a10c813e3620b8668875b0fd41c083ad06d1026601980989f1701540914f858b4a0ec27c0c23704cd3dee3d587f69ecf039495c4d79808635e27b0c08b047a03527a4c24103bd3cfe36681188d2b0e24238806b0d2a0462086c10d21dd3cd602c802e9e631534319860c9e4f087c0cd81fa9133103c44c4f2582fa08f416d4f1fa1421cfa78bc2c721bd3c3e052816a9d7308dc1724df79bee0c1270bd0410cb937de6b48534995707447b548d38a72156a463c539239d22fe33f86549097212c463859b11a522ce22984809147183c7874899863a0dd2425ceb91095223e3d987c686bb029410d435386a600841ae484b9132223c76188a3116622fc42582bb0932231c469860f00fe37dc7838caa9bef223c76188a3116622fc42582bb0932385a44cc88f1d86228c45988bf0932212c15d8df70656226446388d30c1e01fc0528caa9bef223c76188a3116622fc42582bb0932231c469860f1bee3c3a655ccab1e1d385e46388d30c1e021470b8f0f8cf61952784c0f1014d3c1e02983e5062e0d5270cc4390a6922ce76188a3010a02043cd8def1c3222ca782c7870fed386632288c711a619f43078e1891af114c24148c79d821f9446390e911ad38162d78e049dff1e043d885590bd611d277dc45309093be616082b29da31a0491b4ecd89c21972765c2c304fd3b1e3ee87c30b553b0e22884829d831cbc7194ebf869615a275ec4f309993ae60888eb79c663ad639890a104e1))) (q (ReplayFast.packedGroup 6 0x18645e353db865204448cad19519dd4f662d78a32a7af0ca40888484a7ab306c26e8bc2a7a7016402a8484a24f16dc9be91271f714f465eb84d917554bbe2d885af174907fe97781fea79f327c1e3840708264b9c9b753cd94be1354530469f8d3e18ea9e5c619247d4f262da93c7849217929e2c2c30fbd4f0e19493c18b5e3eac8c8514fa29e1eda9dfc1d11d754ef60dc8984a77710ec86e53b989ae137c5d753b7a0f64642977c54b25dd4ed640393aca73f101c9cf53b389ae137c5da53b180b20d62751cea326f94ebe30c8e00a75b16dc30e865ca757112480353a986623bfa825c1b320954e9e21a921aa74b135c26f84db17594e8e26b84db17fd4e8608a90d8a73f10e464f539d89362b929cdce1711a511f686b847ca73306e44cc5397803e49029cac4df0fb94e4e310877ca72306e44c54529831214a29c7c899092d4e3629d861f04de1c7438b87b50efa119c677538ba4ba40f29c4c6230cd1469e2da91a6a70b4dbc9c253878c3218ea9c2d37307854e0e20e85b50bc94e0624d8e00a6ff1f743e1937ca6ef16bc9bb536f805a00849b7537381a6031c9b9537d8a8216dc2d3537b8fae1ecc946537981ee099a52cca850b6629629bbc5b114a94dd62fe84cca6e7099c9af5371a5f2161a9b7c325062e4a129b6c5690b2e0d528cad1950f714dae1248212a6d3126c86c53678b6216bc58c50d9a1b244ba9b2c1e905d54d8e2d885af176d4d862d885af17814d7e20384130bc94d760dc88d2a6b7101c1e153598b66468a983c5b1260d3c16782847ca6af0c7420783c2a6ab2b2c1618bd6a6a72b8c81e8c12a6a31124916534f8a7616bc9a6d07b0ab54d2e29d85af234d4d261f08407090211542299278a687190c9a15347a68e2e0c2558968a68f1294254893ca68b49e421583eea68718b43065341805649e273dc34d1cf522fe15b88bea67f1f1c3d9919091a319d4468533d8ce64b6299dc029005608140699278a62f033c0689316a673052c15a53378056008409153258c22029415d93250caa4b6e2ef92daa66b052c0b353338686486a998c11504e131c63078c708d4304543504dfb8b5e37ea996c49b1cae18fa995c2ab1a594ca630f82c30cbd4c9e088814b02d14c9630880a505764bfa991c32524f1395e3f287811cad4c8633c8668a63f18c424b531d8c62161a916c5410c3248b298dc49f1701429616090e9214a0aba98cc413047e4c5e102802d24f14ba69748808a62b42cc32f53138bfe125a751c6171d461f1a988c7e50c7d4c3e209930da38e49e2985c71704dd4c1e2a08ec6a30711248c153058c460be2981c4e524654c0602c81c8a5ff35041f752fd8042072297dc6810a654be62f78654a5ef10ac20992a2a5eb0dbc95f52f3893611f2978c25f043522fe30788bea1630ad4858826e8d971b2c31c45ad8a8216dc2d652ef834215a2976c57101d644c2975d13720794ba63f390e8a5cf098495152e5869e0fba971c7ad25c31f9487452df8932126c5c852dd865e33ba96dc56704351e263c4847ca5b3188c33652afa55e146c2918d18a5af16bc29d8ec6a597185c70052b3a47a18fa957cd170a3e38a2950c2a31b95352e0728d4a8ecf0ffc3b351c1843e4702711c4a91c453c5e30f8f168e27060c3894d9981ca366294dc0e5255d47de07291f6a39705fc8e54d3981c234e21d6c0e5075933f610f8cfc839b03940e6519f8b5e4aca271c08709c5464e01e80928d170174345510f89ae443a8b8c5af23254036309919e9d2b135474a47fb81d21fea3fcc3ff0ff10c4e1fd83128fe708ac3f947f180661fc27d4c17f254133de341900c99df16bc7d44ced83024a6a670c2c3217d1f8607691708d5703cc35547d381b21f823e8c0ef0fa5018e03187d099bb0204322808519de423c676808319c249b466e92fb19ee18042fc92caa59319e4964410f82fe043a96ac67d2029468633a91a0a5a70a7c7fb50a78ce6429a967c571000d4b3620c823f01a94b2e2b8858710954b2616891cca58f08d40f24df3805200740e44d479be6000c0088d468d8318b436052c5833e078a961c01106c51a660718007800e1a62960c419030a199c28952bf8c5a11642838496a57b141c71b52bb8cee19b2959c3311f514ac6198832f137d33c65f68331178913160198cf0821f043c26244e381da138a957c38b0a4610a2956c5670342071a954c98100ce2842953c4530999201606f83f910094a962a7802ea19f185c86752a38d0617922bec57d082d31d60d38c7499e303646784f3982fa0a1c0848deb21de11648e5862d092d3cbe79781ed1e71356e1708d5b05b54a8620884c70a254a7e084913ca53b0aec753512d82020a0c8965299857219e417f5293870a0f6401f80df07ea0c248f18751235a1d1c3ba8333093a108a948d1ad06c54a3e02683a300e94a362d98558a347186429c91a30c754a2e29c922da45a18ea8ecc57123b14a2635a86eb03794a1e26b844908e94a0e3f291f589ae112494150cfa19e1972898c19923e93dee0888ec283af44c40eb45299ef614a2942c1c30ad14a0e3c08474a4fb19d432a46ed8dda06f293bc173031d49c61f0905b24df235c1aa526b858248ca79cc1eb1e711a2e041819d0d1549a601d80db0125499e36686d6883f00ec06d841ea4cb181c24252538fd618fa928c2bb243d) (q (ReplayFast.packedGroup 6 0x388aa6ec15502c9536e15d94dd0c221a2406884131d260254369445d8c6a1174135860ca8eb40ec017811b0905483e3c2920f168150c6a7594db28613b1691194749b2b3ecc7628f751e263ffc7a18e711ff204dc073851f1b2904a61558129054553c63318fb91816139460f5475973e0cac5fa53e1a4462f325dacbb50c7e2e7c6098bf5179a1e546134bb58fca1fb43c087ab176a4a1c5ba8bab27c22f825dacbff176a51d429254ef85823f6aa76c0a507d53fee5708ffaa85f50bc56a542ba8562c3c5958499168150aea15849f09362c1aa75cb9f17ea126461354db893e126c5c54ae1a77e536c403872f15c240e456a54dba652536c30e8af895c31cbc3c0928720722b82a6dc2c10cbd4efe16090faa5071cbc3c09283250e40e456b5283a0722b8a907d4ed29b53feea7594ed29de43143f28781250e447454e4b3996ae2d445968b392506436a7eecfdb1f660ba47894fb585820aba72fcf631e6e397a7a2c26d195d1da690787689de30a8c5a78aa7137a2cac4998115277d39ce02b81228ed339cc7ee8f771de23ed47a280e31e6e06643b443ad9e8a39cc7bb8fef1ff600dc79b83aca9df447454d54ed966e13945a054eb8f0a4ba4a6d8b40a9d31c9c40454e7820a041c30654e589be383aa71c45b064d330613782c119815386a379328a9bf074484a54dd8bb2084aa6dcb1d166e2cac3ca8b0ea9b3488c61354d785823ee27d0cfdd1de20ab47d054d58936488aa69c61916a153464fe81d1183d46ee06a809b2375533e23084cca5d34ba490e531ba6362f5aa66c09b042d532e15d809b04be085a9e8c96709422e029d9d3b327a111b630b93c108da4b8aa64cb0f094224ca1dbc3eb1bba0edc83b54c7949a12aca62d0b51221530ea61849f094623faa61ca3f0956240aa60d4c1093e128c49f54c196e212ac4ac5237a46e09baa5fcdad092d463e29d918e8b5707d42d540078702001a2d5c3a90b5552f629d85a6a9774a1431c54b989ae137c55e54b789b23802171c23705c552d616182eaa9670ca48d154ab866252aaa58c4fd2341387633e8e1ca95f202499443218cee0c825eacbd509ae13645d44bd597aa137c5d954ad89c24beaa55c32f16c9529e19894a6a953140433754a7865e2d6a717c6771c5e19a2a52c6830601528e0888482a9431c843f79234a15b0cec856549f8d064274182549da932120aa48d49114d5526e26c8bbaa933044485752a59c2e156a2a6c54d2549525e3bd86e68d97185c3655253a4a6156aa4ac4db13b9524e70b8ceea09316bc824549194ee11249178a26a71b4e340d2548f8c3e1f22a46c5af1521522e2728964a91312a431f5487a4aa108aa42c49b09b64acaa41c7430d61520633a866aa4a71ed4929547f8cea473299fd33f28d548be30d922ea8fb16bc53951138b5e299a824c6392092444a882d10508f5342668487aea7474e8c5f0547b814605aaa3cc1b9131951de26d84d517ad51d62108b80a7b7340c9ed8ec28f4b1e94293547389b64f32a38cce128df42cc137546d8b6e28d2a35c53b0b5151a60dc9462a8cf0a74320546589b613545e854639c2e444aa30d0bd1e3f3c7c138545f83a215d2a2ec14302c90f6e1d583daa833188ca0c4a59a6ee29628cfd07b233d42de00f8029216d516e0b2816728b3013c0915457894e2dcaa2ac0d10889514e2da84e1271151460c48904a89f16d415e90a6a80b104464f4ea3a80a3a8aa26c3a906520fa287ed0fd0ea142de09181648f2b0cac2108499216e4a1a3c1c7950f064a1a887c05302d1411e08a90d7221d14a62108528897f0eac82384bf0bd613842d385b52711512e20883c2a8931384292544782960592a22c115221d50f6a1e92caa887128c9d053a589c219b25d0d43b25c51e169d28ba08edb11241d584990656108423a83db0eda1e12a20c32b250d1ea63d48638a87f293c2d88a66979f007c016835497432f3c26e84d517412f3e5d184d9179d47d68fa943d94e616c4528543b94fa16c4529543989ca28baa19d433284950de24d849f094624eaa1ad08f092d4b9605192e4a86712742508b88a8632f842528b74a85f2bac24c8ab6a85b186c13e4bfd89b6135c5fe542b964612945815429959a127c557542789b6135c597542592de250424c895aa5e7136c979542389aa2f52a10c43b07d54a1630b861b0c322bea80dc02d004215249425019993e3c76208841327113c6678c90190a463c7278cc51d0a363c6278dcf1b202e147c80d541f8112021c0b4541d9e36406c7be8e7f02e636529a2d34507d9506e26c8a52a83319cc7c754178c2249f2a0ac34b28270c5c1e15411952616c452e540f89521294a06d0b5128514a62538528a81712a425290b5127d502654885b114b5501e08f816aa807111ca015405a1d24b8c3f1904109624eb28fdd329058647eaa01d0c9090950060d181c28983052c26053ffa3462a2a9fec317078d4e263399388a7f7185c30d8afea7f3044424353f789ba13545d853f5a23e234a9f9c4dd09aa2eba9f8c1b9131d4fbe2a08c2aa7db4fb426c84d517794fb65fe84dd17654fae319854f0c194fa660284d518314f9e0dc8996a7cb019c09f53e38d0614ca9f0c4210a494f7e9ef8b1709b22cba9efc4d509ba2c529ebcbb709b22fda139d0a10f6609cc9eb855ea7bb412431c4bc78c2e) (ReplayFast.packedGroup 6 0x146c4c78a7b29be2872777c2dd1a663bba7aec2c12085073687a8e0f03991af6155902f1f3e39c47d98f431fea4004115803703de169435e4d33a0023f6c1608d32839b014c87a81cd05560594817812320d6539c31a82dc839b04b40e64319949629fc24c8a68856b49ac69941cd89c20b7415181830606034c20a81e5039a50aca18926b05822a447ef8fd70b4a3e6a0d4c475000e31d42b3856300a6021c7e68f09018a030c06385e51bae192c18c833f056a51d4289802921de059423f8f5d03ca06a480643ada98e2a5218ccfcd018a030c17080c700a63c2487a8355212600b418c81e11f2a132c877816528b604447e7943120060a8c1d68ae10a3648ec53f4fcf9ab607327cad0f509c20c0c1e88e0f205d0f466ca83d11a6649ac5488ed38b6e2a32699d46d146d0f468678a9114b62a346998a7f2812150430e83d1231936565408a95151e504494193ae88eb001c63a85670ac6014c30885d50bae351c0538ebf067a14d420b85b51f2a034c068841905c2025432a815f02c2133c7e783291b2a079431a81ab088e3b4c23a8fd1825a40ba23acfd10c2e433c31c90430fca1e0423a82c1146111d6a3984e508ea297a7e8ca91151a29fc53485410c3a51cc8a84fcf882e3f3c6ca4fbb824a0a8a7cac4170ba6033c1218245012a19540af81610606365602990f5010e365401791ed1ebb4c4c0d84eef952a2a4c54785412921365609782a3024e40bc7778fff02ee36526a3c0c5018e174a63ac5670ac6001c0298201018a08fc05383e71d7e179432886810402034c6eb85670c220804062823d047e087406980cf040631d46a34ddb85560a8c09a82771bb6196c7a58e7f1f763c6c071941c9bb73d747e88e9d1f2a40cc0758dda9da72a54549922d151d351e02980a707ce00a487a9031117a43bca2d813528ba0eb40e6943115c2351c28d8ed31cbe263a818c0950a26116424981aea05f530c5da502b94fe139453a4e5fa9d6397a003c567000d400e31a8355062a125a7fdc26b005d3fbe20584449f9f090c0f04fc9a1ce02527d7c40b17993e8e7d1893709522daa7d1c4a3093624ea7adcf9f1fea3ecc7f68f7523824002779cef31f460ab47ef4f4788320c0c06785d29c1f056c6ccc1491ab704b41514d338cba198c30e82c1169d202e2d88b9a87a3202c3d5904109ba14941e887f4963f2c7ca698b56995717a423a41fd9876383c5cf4007814a001c7838317282a0f1c2088453099a056c2414007857643d4308800703fa3a9c20dc2ab03b10ad622984d102b6235a0fec1fd000e0aec87a86110556076469941fd8576084c15a833f000e014ca6d80870c22158c20d81fd28e9106e15d809b014a106c2ee8d41088a0254068840b1ab5106e15d82130bca3d6c3258205035a3fcc04d90f5010e403422882dd05523f24761815b195612540e6841b075a0354570816d07ee53d47bc8f471cea3edc78a81e9027a3662655cec30222138424781cd1f2632ac91d8b40995749ac1608aeb183e32ac4fe4f939f260b047d78aa7858e2a9a7d7d2e9281612942db8b0a9f273f642918f0a9eb7081432581ad1fe6029487a900d08a20b741548fc90c2a124c7ad849508a2120c08882a9075a3e4c5768c2729e621a27c9d40f0a3a2e7c9548e389eb73f7458f4c25894e26021d6cf771fde3e4c80142b5800e014c05294db057643d43088355005a2cf410982b5040a3a9c11e8094856b014c0528355005a026c15d8213184a07d4102864b0bba033c069823d00a602941aa8319062a424c19480a505760eb415a815b06062f368c38132856b05940a590ef0556132c27082b5285642945da42b59fba0ad21d6c0a505762f340ad84d10f0a0eb25e6cbcd02c93c4e7ba8f4303d639c2775d26b176b50cca12945717bd07367fc8ff51eea3f6c7f68e7120023bbc117857102ea07321d6d431176a13848c382a91ff23fd4789851f0759309610985e51aca0812003c2bb000e084c87a8611167b177c1e4865496732cfc2db8b3c800f014c052800701a6081401690b506a92c7e5ab8b1f16862d5426e85b11c012a961608661227e0aca003d0b5000d0eb66128bbf07562ffa003cff3041207d402980a529b6026c15d832921ea18441aa9093005a0c5418c8205019e087411e80951d4e111459c80070996124c1d68cae8ed3433c91982c70d4b2a942db8aa2856b0ad45a98b41169e2c749d684dd0b621a9215ac2b521d10eb6096826c800f43bc28983ad28561da409682a31ff62b8432d84051e7a001c7ea4769a8563d6a1d6c135075a1da409682a31a8e3bac32d8ef29a8f2b841fb808102ee4bb47bc8ff11cea3edc02e837f01c6351a570cffd0cb63f623b4c12d15c20a8c32d84051e7a3f547ec80079f5e3dac0038e66875b04b415183ad200616fc3b44f938ae20eb27add0351eb63f3c817902b1f263a6c81883ff000f15c40f48006967302940fa8b3909a22f360a58bcc9c1f16c42109188979b50c45e68e0ea507136c26e8baa9c1f30945f08bbf0b6253925e6d28318762fd45e685b109b6383a941c63f056b1f9439782b4967350c459c812d2505001e0718006a5071e14a1892830fca52ec9a98c3b173e2fd45e68c270edb16c43b654f58cb64bb40408eeaa5db196c79e8fd51fb23ebc9768f6aa9e70afc5a154eb83de07a47274e238582)))) (q (q (ReplayFast.packedGroup 6 0x7fc22c94312856191478890f50c2201440e19275034618d416e82a3052a19542ea85df0ed2350405380c7078638e42688e0f17691da631a8459010e02748e190ca852b11640af8161099a05242708eea83ff02fc3228f110352001c2c4861103fe01440e192750ed2027469983b9052a177c1338655046e057c22c81a30c6a0a8c835429580a2070c93a8d6d08b20a526edc2450ba50a560cf8645010e068c266815f02aa195406a85d5048e0a548654d6d8c8a130c6a3c493034534ce22c8d468ed301440e180a7018e0f0c22c86450346124c26541ff800e16240d480bf1e22021c2b486070a9607fc69980a3005e055c266903109c20404097812703c61da47784d478c8a13441f4815f1a8134ce2fd86071a660b169c784ca815f3f741558ddb026a02bc1628f4b1e365072699c4e107a113b620a837483ff080c0438d95013a028c017815703fe099c11b8fbb20d507fe51d812f1d8904a644c83c30822125a05fc1ff09da3c440d480070b1218446a380510386067c0149275013a43d46b685d70bc21d641f1842b02520b747e880510386067c0149275030243bc15e81b324be02fc16e91c1050e3ffc1fe8f5a817f02fc769901a825317842eb80510386067c93a90f5010e091c04a80d51a8205840948d329adb0fa444c927920ee034c068841304ce0b8487785e50ca235b4a2d4ecb8c3e3b2a6a3c1b31e312c0615f8b0083ff13b40288f110352001c2c490f51e12029c06280c3018e03bc7cf8d4703fe0dd428985e50ca2440c0e1802921de42dc89f8d6d826a04b41518fa11de635b4570513fa8623652873d42b07a23c2ea1c8a3089db3c2c00385691e2216248738759085613b47e94fbb9f760aaa873c5fb0c0e439a785c0070b1206a478885690bf6181c78580070b1206a478885690bf6181c89f91ab0bba46328d5c5e50ca246aa8e0c1850a26034c17051ab8bf6181c8d5837509da125a8d5c0c701a2029c00e804f21de05927e9c5fb0c0e125a785c0ef063e099a6b6c3f70cb63c2c7e98f6b1faa399c0748d6ca31b44fc2f280f11fde1d6424b513f882e44fc20c8496a27f174c06791aaa1cf0fa444c9077092d433e16082eca0373c64821946f29e13c66a18925d0c7e2a52788c1a9000e406a71cd0e924d61f94270872f099a052c1608f190dde50a2352d0e91dde1f94270872f099a052c71c86ef0d4938e688e8a128ecb0eec1f441fd9e2238e20d4c0070b1243d430882bb014a06a40fe86811d4e18043228569078e082c1078475189a025461f85e51886317416e9169043e1d642d2827713de31240ce87650fe507f60fe854b035202840528087219e125401750cf83fa159405281a903fa0f1c2a585fb0c0e0aec2c490f50c22433c59e8212a19f081418fc0cf01a6144c1ba849683fb001c2b481bf036606a405081fd063e50c27fdc4e124d50c7e043826f0e421fbc8748bb5024e00ba0fec0070ad2082c10781bf0352028404d80a5057616240438611063e07f432286550baa3fea24ac46102ae1254a2584d09ff7191422c860d092a18d428290ca83fb028405281b303fa3fec043802f206304bc8734ec585ba0a8c7ee41fd8f0a023c0fe431f800e15a40df81a901420c7a24ac4cb099a0f0c0ab907e863f021c085802e83530aec00386110a9206a475386030d0214d4298913509220c9a0d4c1a90a92001c2b485890c220c7c04382bb014a026c105820f1d8a1b9418e845b08ea179432584950c193b1622d81b3064e3b1432283bd0caa18342ea90ce9d8b50aca188c9f0822125c8c3861523be50bc379c26f0de63b2a18fc1a90a92001c2b4820f0366026c05282bb0b12023c3089031063a0c7c37284750bca192c3068ec5091e132a873c2dd054653ba818c611000e16242a485690366082c10781a901360aec04390310c8a117c32a860d064e17541de90cf8c6a432e16e92c5048e035481ac509206705542664d6d8ae235b2818c08f0576029476241a98a92001c2b481b3005600b405282bb0b121844305826d035222648189187098e04b4a2d50319132327c2089186a0074d7c64f41a985761814753802d005609b430580a5011e0c9c0d48491099506a6762943104de1c843f790e903513b163c281fd1ff63b14923814b02ca0444911826f198242bc38f859f0f0e2fc423b8c0e9ff7497c9074ec59eba09bc38b9041058253c20fed4d927c23b1491181fc9feb2aac557849b156d001e2c480069fbf18cc63a860c954f0b045534fd7806a01aa3b3c5a50ecd3cde34085348a5313742944e5f858e0aba721ce5f1c863cdc7954fcf85822ce27e4d47727453e7e06280c305c106a60968bb4800f43d40038053035203bc05383e504ce08d41e48233046e08e406980cf067a0d2c0e686110ac6159c2ef865502be058429a83e50606133c02990f5010e3f2401781b104d20a8c7cf8d33829234ca7e4c12f05463e7c0938d33a05e34ca7cfca95152629ac53b9351151d3e6e521849b147d06a600381a91e0e0f947e680c728290ad615a90ce9ddf49ac3b44cf58702261a63ac2691ff511d62ea8fc90ca906a600381cd08ea1794328868103511af609790cb201907360298cf4835311d40038c750ace158c87a86110aa606a41f38ebf0bca192c35e81cd117a04b416e82a31dde50aca18831921d249ac3f18ae10e46) (q (ReplayFast.packedGroup 6 0x2efa0fec08d0f2902be003863f0fca1fb486887810f261eac05781fd07a21a941f5841d14d62a0426d944911791a963ea863f0fca43443c08793015e07f41e8872f000e1a92402c645205d1a965358a3b04e2045408889111f4238dc096814b144e11d615f82b087a3001c1e883ed065242da1e8c00707523c640a58f4a83fb0f447fd86a5117a1a941e880af0faa16240fe800711320ee423a83ef0bae10ec31f87e50e5e20148af84591c6e461c0a5815505ba4b1406a824703ea3be2402cfd30ad111d605786a50b1222649b7915f07a21f540fe80070c220d3c1f085630ace11d432885e50b6a4efa23ac645079611d481782b505ba0a8c7858ae105820ad431f87ef0e820bb487d82eb1d5e3f540b98225007a017c4024f0b85ba0a8c1608f3c8d4b0f4405787d50b12001c35283ed065218fc3f190410fca1e0415a8f0b14e234cca6b4f0ba50e13945304a1385820ac2352c1fd000e4dbc93c80d126be19448dc43d18faa16241e886a5117a138415a46a58faa162415a84e10b1222643ea83d10c7e1f9422c8e370296461c39786ef14250f462c482e19e160ad20a9cc4302a602520ffca2d09b628c2057c7d50b1202bc0ff8f5b07a102be3ea81ff0b1207f4003936f1ffe4d7c32880af282205ac08890af25062a02057d44b0826034c06882e10d4a49ac8188f15080e41ac06985690a9641fc0f0816b009202ba818d03106a942de535928714ed424e0d9826ea0d706cc911503180ae05aa815c0c10196099a58fc6110bc2177c32a8645265e327c19e83ee83fb162458f800703fa40aa707c2971b2b04b415541fd8faa3c6c9b7932f24f202340fe8b1f1dde092400386110bc218fc1f792e50fca1fbc2b1856721a21d041758e0f1b2a40bc9634d95a4f202346ca8fa91e3343240b14d959e2a00bc0d88269057e289a0fecd950c8a07f458f4d959e322c7e58f87d51e363ffc2c481ff1b2a49ac7adc4e1117907f678c87d5000e18442c485d90bc20fac1f792e526de158c3d08a3b113202347ad81fd205f31d459c4f1582ae533a777c23304012ce622c919c83fb3bbc15192c715c207f428f8b39223a2a7a0fec1fd1e1a3c54781857116153c663ea8f1b000e3c64815c5e107d5406e32a925b02cd3f4618184ce963f1f542c48b1f1fa207fa7ffd36f07853c6e0698f1a9fa30f4427086a58d4a11642659357230d1a9622c86a483ff1e140ff4e0fa18a1fbc3a09226974350c47078ba083ff16240ff4fbb83a22cca7d0cfa902c53e56061945483ff44fc87382c103fd3e0606791469eb73e7c7c04f4b94d637bc53b4f1b818e099a78cd36f24f13af60a98c428fab1a0c15c80070c223af432a87d504c2456c1804f118342080a3eac2b902ce05ac2ea87d49de7497431c4ef182f604240994eeb818a034c22285e49da705f48774ec582f643ba6f0c0291bc13af634182b9000e184432a86010ad238e60b3816b01121754081914300ae02543cac317005d1c06270923283ff1c043ca81fe9c1f126ca1f92e28fa30a1c1804795a4661394a1e47699bb609148f2471b803e00b49b647018e1a29fa345c9df03a22f6a1e2c1eb0d8903ee130821a800f001c34182b921ea184407d86550c0219141e285691d7e014c9e780950d160ae41798c4302a6084c11e91448d1733dc3e880a6878b001c3418611057203ec32a90f503b20f14380860302b6159c24243c58d06184415c865524ea30fc04186450d7e025411483a9226a4f3c6368c51079602941a5805f07ea4dbc622806306f205e41e2825681f7001c07d868a83ff296c53a8a69205607fa386d43b25951a2e34182b921ea184432a860103b215a4783809505e6310c345870198d20592345cf07012a335484980a502a5094e2d281fa81f7159c0038683057243d430880fb02b619540ec825302023e2a129c2b928b903ee00390f524ea014434182b905ce184432a8645188a076461f870100861c6c0e180a504c24f3c6218095189a087c8b5830b13de05948f08cd504a603ec345870c8e370ae40b285d5805a00a432290ef19aa034405fd32f0129001e0038d03017d11d62ea85d908ea19549af932e8a1350a42528ff483ff1e5452541a98e3609ba05fc0bf000e06a434081ff0a6a10e42c4829509c214243b49411152a36669d9931b0f5a1f9431d85e9178e18648288c368ed3001c0d480bf0d0207fc87a853502520a5428484e10b12013c21c876928122f546cc8e0f29922caa707c6490fea1d0482090cf05821984857861d027225e23b4c1a9017e07fc14a84e125d216d491982bd0d02162404385350862110c2f08129003e080c27f80d5048e078c09694c28a131a04308864509ea3a9c0af8535087204a40108051078615a430384d0852b1a0429841ff817e06a400385890c2207fc2b485370c021524753815f052a14243b48e0f28122f5471c8ebd0fea410416086610c3a2a3275ecbd5163a2cdc5878b4f16560cac30e844922a138e63408d6c9c1f1a0415a8d6d89c214c2699ca730b6e29c23b4c43907d241dc97d45098ed24bec83b83e90a111da621c8509952a50449d992b2852b181c75e41ff817e1a040d480510a6a04a621c8f08817f02fc0ff84590c8a3c440d480070b120a542b485fb0a961da409484cb194e14247ca4769810e028c0178127205d0a562c481a9017e) (ReplayFast.packedGroup 6 0x4a0e83b9434917b141c45e46f38c3e1bca34cc2210d3141be30f906f217d496e617920f8b662f22693c05b1a4d47e62c18dd6a3ef00d407e80e102a2177403544018802478a2dcc0f5030a16e28fac08b047603528ecc3fb061e0d8a8e0c0fd02de05428dcc51d02e634e234ac0350d2946ae184837b233b11c4199519385a20a9a8a3c171228d464615e93a4a31b038c036518389ba16cc70050b3a16609c28b5cce123f2433a8b0c4030332324a8a3c0e1031a47bc035514582961bba8a1d32929d2425289fd0d128061df288ec2bf04f9441e30c90fb8c76439e3f290cba1a24852864d2650ad137769cf8ddca16f0fd48fb507f814a0fb2835c5af297940c62d7946aa05f190ca0b4ffb8b5e4642271c18509c5037606e91929fab19f42984d0d81b634327a5c6731e953f4e314867d28cd324e2b88c9323b13f3e1c3803900d53ebe02590c29f43097c12c80d49f2713643eb4f4b8c4619a412292d89e8f012403a4f1f8bb619ba78cc05706a9389e2e58e269e170ee426545018a020be2762c2d505a60352757cf1f219d3a8e27290be9d27026c9784d99809a01e2612c05300ae058a5e6c087011a0fb25abc089011a134258fc2c10351223607680a6863f0c7c58a84df1641205e26b84df1129205626b93aa8fab2c2c2db8b0c8f7b1ef425284a910291ef640b84ab111917768ae86a88a130ae40b542b58fca47d4a1f40af8a1250ba003c0af05761f5400385dd163e0d2c1f78b5708761ef41d981d905760d2c15a445788a6115c8774bc7a2c23a4a5abd40705552c7e057800705762c7c3de81bf0bba41740e08b3da076120258fc0af05761774003833f0c22159c96d821b0caa1e8432283c707911e0e0b5816702063e2a2eec007015e1e0c59e81bf0576184458f8217040a033c2ee80af000e159c59e4b1f800e02bc58f8b3c8f07001c05782bb0f06086c0d9821703ea4cd48584783815e0aec0038783163e1ef23efc2c10fbd2c065808b56967b0aec308821b0f7a177c71c86548bbb0fbc2ee901a963f02bc00382bb0c2231942ef8b3d163e034480d4ba18c2e20160d991de8e37152c38d47eba4ba43123dec219043615a412d854b04091e0e05782bb000e1e0c01685670e191e0e05782bb000e0d5400f81c10e1b086410d825b04091a9608f853102c6043c24145758f06460a057c589015d032e160931504dd02be0578a950faa15d4057c0cb0d0238643ea80cb0d02001c30880af0e1a4e14352845311ae057426846a58d4a02bca088ec3022209c485787210fde18ec5e3861909b23032057c7d50d4a032c34080af270a1d8ca088d6d1b311a9606586811c321a92386cea71c72180c24046a581961a0417086a48e0313cc71b46a581961a043ea87eb0582174e3808530863f135c26c8b12819702bc06585d328620d2c18f8487184e2e7c08f8c248ba7032c00385d306960fb49a483ee8ba71f5400380af01960c642e983ad8696340a065c0af01960eb4a18431fa81e2a02065c7d5015e001c065831f1166174c18c431f8faa15d406587d5015e001c2e990ff08a6235c19f8351023e0c7c71e84d109c21c340ae86a48e1b152ca3a46a591ae047c155861121fe19146a092e92466201415e8f931f9d0c7e1a8833f08a643fc322944b0ac60c7c26645d3a85643a43f2872f0d490c7e35e8ef081971f5405780cb1a061ef2065c7d5015e2e8438687bd0c9a1944751856308a242d4761811b06a20cfc3ea8567179a3b1475785e50d12174c065831f048651d42ff81b09d5f3e5422280c11d5d3b167c0902b1d5f1af40994bcd81a23c6c75785e50afa3d1c5e64eaf81a2418c7d74ea382ba3b0a5d0c7d5015e001c3de816706a20cfc044947500523b123dec785174215d215ac61125fd02be2c480af0d021f5400382b508720fac9b98ddd09e64bea15ac0af056a504434087d5270a2a543b18a5d151e29dc30c94b6856b1f542ba87d5015e1a049c287bd000e43143f2872f056a138471e86a50fd728d45178a37145616c475147bd8f7a1f5400387eb0c2e18e43f2872f0d4a28b4514832b14551ef63ea8575015e1f540038681270a1d8c30b86390fca1e0439787bd0d4b48ec3528a129a67047c46b4bbd88720fba3f5ca6914b60cac52547bd945a4a1c517475d8d020b862798530815f16243ea82e1015e001c3ae87bd152a504452e87eb15011d7617080af06520d2c3ae47eb89ba4aca3aeca9514ba2a044cc8a4d0c7e10843f5875d0722019ca6242e18b1202bc3ea800705c20d2c3dec3ed07de02349b7840708764d1422984851cf6046c308802f0a9615a440285e10bae3c4486542e18faa0b842ba470da6de0f1a170c7bd015e1f541708453090a048408d90ff056a138471e936f005e152c835856885c31c3417047bd8faa15d405783290faa2ef46998e3d09c249ac3de4d338f7a1c3615a82c121f634cc272941b0e191ef63de90c4977b1f5486280af067e0ca41e3944b08a613340a587bd218a1f943978a128f7b1fac3ae87bc8cc716d4270866295c304842434a3183ea0aba3deca2b1452261451884210722019c85a88fc815f02bc54a80af0faa16242baca39132e2a3454882c10c3a15042db865f100e202440690d10f7a1d0413793650ae91e563ca8bdf09ba2ea23cac4db09be2ef2352c14b220d0f469418be109be))) (q (ReplayFast.packedGroup 6 0x31c40298fcd005e0cdc837943098e3342c6ae8dfd18c637a4070838303d64b3a4f3c1090c9e14c467d84f31da51dbe096834487bf16cc1ef876f0ac1196627383450d56183c088814905460b9c08b81350c22194c32786130cb20c046388cfb015e268c572837713cd33ee32786530c1e0a8c180812b10ba14c427dc4fb213931c630886530c1e126424d89ab15e6279e0b581b90ea6083c0e24753989633e48a38d308cb304443078611057a196424d89ab15e62d440dc814b23d11966088814910ba193c32c85350a6212447688dfe8d1707b4967465988ca18443078613015e2b94575928b0b222b9a273c34502221aac0a485ef0ca6183c30985f518e2139c3458753025a0a8c42e8ad5024e04ac24b84e10cb20af49198d0115ad1966309899f0c222b3c0dc860f15aa17bc329864f06021964335943315ad1d4e1a281110d56052463884e70d161d4c2fa85ef092e1384307861313ce18445f381b90256049c13b885d0546194c67d82bd20de2fd4680d1cb28b933ee2fa85ef092e1384307861304ee194c32783010cb219ac5fa945720dd1966308841904723e8432c81c51a7e20962918cf88ea70d1408886ab04ee183c0a482a30c3618ec3f287e321a21c8c13f82bd04de4aa4227c6110c26113c4c5468b8be617bc329864f0c1e184c2fa88a117be04ac096849705462b3430d9061050209fc0e7868b057a4c7418084191f422982273cc71068a04443558149026a1844329864f0c1e184c1af8491025604b4151885d09ce2f7c5ec8acd0c361d4c1b9906104fe0af484f475397b61a2c29c857705021a8c3e044e78c22183c3098e2108124db46238d190732016c2ce85d7213a46842c18d1d1a0250c467d8405045e038c3a984e703da1a9c4128760a6db388420486110ca6193c30786130a3a0e64057859d213a46841809431057a41ba6ffc1830c2217cc2f786530c9e183c2ce8dff0bc2175c2c3828904820c041514c71868a0444355864f0a62060c29a81490c2217cc329860f025a1244151885d1da216742f085d706024c741208dfe98cb4db403546ab868a1aac238941f074605146de46ab868a5324a3b86ab18e20d142918145284a371a355c34529921aac0a28d2c8d573194308804b039206840e28c610d56533a632c611009607240d081c50ca643d46328216a99f0d1409a8377074605146de8dc71b7e148c1fa84ad23c645543c554c9828a3412355c653073a1aac87a8216a8ef193c29a9425874a507e088865321ea05aa227c1b914c50d16227834498e318443098bd90372277a227c13b02720444329844f02d525761558d04889f053c6234345889e183ca0f861312b611c41a294250c2225d447b81b90b2225e429c89579c2e15721a2c60f0c2225d447b81b90c9e524432985f10c9e183ca3b834518e20a9c84e85350a620c041668dfe868b18443098dbd1a5a07146f98059039200b41ad834506b1113ea64844f0c2623ac0dc895d12ae477e30c91de92bb184c4758591126e12944a991a928662572227c49f2992533c227943311cd533ea648ed108ca4a2c2c89448a993044430886530c262554232846f093e126c49e8969235225dc87487e50f26532427084f312c2511c25e54c98bde193c2fa8497073214b2227c6131f4646a44a14019861a113c00c528b8c324a2a89cd1390ab1531e35992689c434abc689851d0a463882a62c3e506b552f606f91d907a636a2a5dc53920f152de1ca8dbca94b03947e7543f804e50faa48c4ff0a6151de32784fb086214b29dbc5af276d0b7e32782dea8df183c6c08d5d1bda37a46fe85a50ae230d2a36c50f05f151ae30786130631519e5c192df16d9517e308861319e5515e307861315aa0b1c5fa545597b612a44ab54498936128c4b5541f8222194ca0f543f8c22184c00d808d07d60d6aa1ec5b3231150e608a8978a86b0d4c63151ab808646aaa19c1b924bd50be310945ea6d70afc81c82eb03ea4daa261c61320ad0c8e19184c324f13bfe77f8e90851b18342c381ab051950a672583831ea5363600f8d8c851b090414681dea83b06e4952541b86961202a0bc62d0a2219b2638cc7105555056326821302a5064628f8190a823067c6ea540f8c26501e3228654a7c34e246b490a6a43b139490e488d808e22329e7c0bf062e0252684c4d7089214ec198928d075634229dfcec300ae12029d7c103020e13329d5c43907d12d46329816495472d441638aa2a59f100c96753a582e203a436353a3847e08129cfc62103a24472860d039057e43029c7c6791d8a19b2649c37b061206742018c92a51306e450f403d807a4a2406e536f806e4dba9c2c03700d51c463718710a6e7009c1ab51d18822131c8e8536f83de01a29b6c6ad0f1e12b29b2c03300d54d4e203941283970164017833f03954cd604180811d3d3d16016802b1e891d363a686baa0bf19f429a4c858306417a11dc0e91909069e0d3823b03bd20060248122802f30545f1849b1855004600880171001346e1bf8d1aa6370c5ca25531580ba0a02989c24303c94a968ef85e725494bfe07192d100d94bc61f98424839701640e55013a0261982976c64511454b6620883c0920f4b64483849b12054b6e5348a7f093a243a96cc4a909462982954c2b704c252921a2c4351c56460490d80a505760d1410d81a1005d) (q (ReplayFast.packedGroup 6 0x36da345c90725b5086633a9416834f039c66b4127a84a372a002c12704c200149ee812d27e1049e1318261079e069c0a28cc504c2098c1e781a7028a049a0d3c60f0556069a092c3f50a460dfc214409180420dd2002c2610c1e00146ca82a2800b0244092861304c20014a2c81a7a8ae049e0508dca800b34140708005012208246bd819b00b604d42f085d91b8e374c1fc81270d4e4e147e783770702069c6de41278456020c905876103f605b40b985a5024e373c2088dc2834f4e946df409184c2024464a81a718fe028465441a782861a2a048c1a70fe2086407281a70ca6001401b860f04c204d4155868b01221ad48d68cb900da07ac6aa85d91fc6160c6e9856b1b7e0fe41b442198c1e098410c8135055617846e34219834e1fc436d41a78ca600140d982190c22183c1bb85e10bb216742b587d3194a389437b8d67034e0a246e346f781b200dc0f586f723b51f4e307861106ee16742ec800504c203941c583810fe61f4c64181350556372a641c60f0c22167495c8d6b0b06381a3e9c38b070e0ddc30886130d521acc3e983cb06a637d23f9c56b0d1632c464e81350b06322c0f592b921d6476a3b3c05906b51b6e2f08ca48d17183c1558c94884b183c9954207879a38442d28773230a0ec2002c25b04c2001407080d919f2492c64140058c22183c2f08767000a0ddc2ec859d040e083c69a8d3f274a1a2a103c2071a7e0e2c6a1420786ee081c9b68df107de36046fe8381045637a4932858326ae1ac46ae8ded2416067412940058ece178409286110c26096c13080051a7e37c4689924b040e0164a348ca52112481c6e440058ece049413080050db6109468594771931109610390890c22183c309826100b20d6c1e58425190641d46e444258c2201640e4819f040e049413094690c22184c844835b0796194c307826102ce1fc46478c8b084a1dd48f98c950bb2341c1518cb1193a09dc3f944258ff6109465683f102fe049a36dcc871b161fc2002c7670c22184c1078d3500a6001418b94c4800b1d9c1078d3504123494041826119f2362c02d86110c2617d469d83f325e201ac00280351976056c0528cd909a20ab41a9816f1a623b4465086db0d8e054411584b71a924b046a24ca187e63282978c3f30d5e32863bd929b1a851d9e2f0825b04c20ca401c945f0ece083c69f83871b1601ac65c86af0eea32847088d3a994309841078d8b1a7e1dec3fd8d450822328490d8c9e9943131c6508cd89b17183ca4d4ca182de01ac35686e30476350a3b3c26104b61784a2f80390652049432983ef0ece32946438387040e51a4844806b0d5e1dec3fd8cad1b1610647088ca10782131c0b34e11879a4bc26c5ccb107f2512c21283cd19411d9e09286110c1e0984a648377070e0df42ce85d91a7e3894701856b040e362c11593570ece3842a64c0390c1e51dc69f820d0d6a32e4035949b826a4caaa3bc7f128d3184c09a81371f16515aa2fc0390c1e33e4689924b070e320c10686b5197201ac83ac13512b91d9e18583d70ecd05663088613003e0562093c6110ca6098c7158d5f010e41d2092c10104c2183c09282ab024e372a092c12704c20494950c60f2541049e13080a1024e515e30782ab198936de0728db6a84b02846624cbf9ad6028465f541f814233329fbcc73014231029f8c60f0546316a93bc6e324ed495692a84249fc73fcc7f18218a7bb183c1558c5aa11300b40109088a74b014ca2f536d8c22184c1a98059259f0fac945c31706b1499620e83ef193237a49ab87d307a637b2489c2c11225498e2898f3901a9489607a8f46a39716cc51e519783123aba8a3c0f3213f013403b506181e601ea7e8c5af10a5227e00d80250392224a44bc34b1799225644f889709aa225244fc4d909ba22ba449c08701160d8240bc817113e13644494fcd868e340a79cc645019a032404680891fa13916912826e9c430aec3864dffa4f64e926d5c1b91c8934de44c875907d509b6016802b04d9347615c902e9a2b0d2c9328ebe9a0316bca344cfba32e3fea638c2191abe086a5fdd3dd1ff52d46323941c8d3b190c34e49e7877213d4265485da7ee526c5fd476f8a0e34523a9c64f0a691b161988ffa8d57498c3e9468b870234da32cc5b32549141607280e31b55139e0cc826e868b34fc2f08d28832b12441d340a189ce11c41a281110d56052409a86110ca6183c30981170ede0a8c42e865905ce05ac5a889e70a0a0654787809b01421a2c24886c5062a0d6a362c6111a6a37e46858c63041e07240b98d9f033e1b140f68d5c8d1718442f786530c9e17d424b87531a6a342c6318de924ea083c0e480e11b020c046cf819f0706087c6b08d5d0d1637f23a9c2e70c22194c309835b06a600b41bb81c90ea60bcc79c8212832b184430981c5189633e469a80e1039a014c69f8d070a4634dc0ca86e3216d14165a8817b0212194c0b5885d0c1e052415185ef0c9e17d4638830119f6340424b909d0a0a43ba680c4911a0133ee2f785f51f4243bc28284cb081e125a638c1b302f6183c15185ef0ca6193c2fa82f318e2125c680821319f63e346f54d018c2233b424d8e21073251aa67dc6531d263d841094ceda7e229e2638c2f3057a06cc0bd810910ba17cc2fb86530c1e184c270849123963ce410982e519da031410e82450362) (ReplayFast.packedGroup 6 0x506ea0d86071d7d545e0a58cb4a17342e417642b383ea0aca85dc2bf217611d29f2c4a727c9545608a90d6a26f44dc81f4f8d8c5a0c547c68374a6e7006c9b9519185824922293c7a70e7a062485e91910a4d32d665a82eca94352841385513893e273aa88c087042943b6328840921d94926176924921d1543e2d7941caa1b01642b38d06a1bf036486f50d7a1ae48c2a85d0411f7151ce5ec85af17b93b2608a8ec8845b2c9c2db8b28845308b41148f5ea48f42cc86a4d0b8366491a641c4051a1531fe63f8c829f1b143c7c64e8b82de3a2a9d4c5b3275147de0b791f6a27700e489d412581d2049224ac02909293a4e15c8e92a42f0fec90b4dc9879a3722a36c6850a614bc634192f09a1f0fd468752db8a2a4b6a689c0f31a25518e8ad8ebca6cb03649b2474584c21d12a1fc62d28d94cd603f9334a77f11449df53eb810e50fa890c17b224111b62d7846c897f136425f533f8b5e518a7c7c67b1f1d467e2d9919e892b007424a4e398c9a38e2912c65105c12ce63228b3881f70adc07d50c38a2a51ca814c5af267d1db626b876ca03f09a49f5501d87261b927f5c05521853a2e06d818e9d07051c9124e8180a60c5c1f283569c1305f47b0465b898e41da11fc23f1c1117160bc865b0b892ed67408bb507060dfc1bd8e829d033fac7408389070a3a2a740d01d07163a027f5d029203d0d961b28feaaa13048408d854caa0f09040f25163862a458a77fc4dd0662126c77f43d5893611243fb88150f320f5425d5505a502086aa81c4dd2a0316cc3d654ff8a4a12ec20e83a907d153f628392bf26ae38f2a7dd12d18f953e6393827ca9ef188485554f58b8e4b22a79c2bd255153c60d093a285f3142c17c54ef84c24a0407d54eb85721a0ca074d1fa4f6347aa72c2bb11451e3615c878c86bb0aec1ae4df783ba06c225ec685057237dc42f4477889211dc25e94478222511aa6dc78304354ea626f93a8a9b30dbc3188451092d510624f9440a9a714e4a1754cf8c263a9a718c6811c61476e16b91cca053476c8144e9b856e1a0c74d51a3a3460ca49c387e5227e1f8aa64c5af146d53160b981710d95526e2a78204a903165c003520d8106483217bc26d05ed51de08094bea8d316bc52446298c520a7433d8640a8bf04444c38595148a06e413a871d0f6a48ac52454579ebe0ab47b554558482079aa25c53915b144b62288ec30902015c1ab802b06360c5c18a84970306050c89e8133225a025480654498652340a85cd0b904f950de30d923ea84b1bec0f95423837206923a6c03f06661d34049539785824b2c86286cb0fde14649cb53a5895243129cbc741219d4dbe26d93809f8f0a7480a4f89a13a1a0c83a4f579f8e3d5c0f48f88a6db0cc491b5353827208ea958c1391af147de09b91f69f0b3b1410c8e268b9f173c33443ff87fe3e127e5d2b11f96275299bc057266e0d627e5cfcb25620cac4e352b1a5623f2a3c6c29905fd02c6256878b0f1a45543708363017602c40c74d239a4619b2588c2bf058e2c428f7c3990dc913ae1fe851d09d50f561e683d50e9d44ee1c491b923de3892840c139047644ec6bc469581fa1a52027c167009e05922d4c5a921020aba995c5b30b6230c2978c2b7281d4ae631694808f4b13943d244f989f240ca925c1b9257209d20e3c029003a071a5fcc04b00f12eb60c28c7895bb16cc2d78bb095b30cc494648afa5b6492c30c8bf918f24b6c4f592db0c322fe499592f10c364b6c56c924b05b20b5c4578add0c2a16cc5368bad0cea51b471590a9049d4cae96d861917f25074978c58917ed4b6e9258add0e154b0615d8164a573447c2ae5265837227d256ecadd2497185c30c8c0d1822162430b8c070c2e34044fa4add8b8e2b726e8c3ef07d60c5c93c4add8c322fe430c861b15ba13f46e882d9116a18547175207880e0f8c64f51f3a892515242fc68510bd3a6e13082fc9cff3a6c74e865b1cfd476e5da83871d19449e0a582ad09a20ea48934e978dde0b1c0a58e970d9546fe19493a6a1d70ca40d98ceea1130cec2424bfd97fa508c5ef45fb8c1217ec14b4267a422099a49ac3e527f9244e48982c7126941d615c8300a0d30f8c784802126b5339e0748ce69f0b0c2c7c244ef8a3e13ba69dc039070e34ea7f1c6671bb5361e02d8d869f9f0e0469d4db38716146c6d98d3a9f4706ac0f04d1f87ea0de468f457d862a15f23abc1731f7d00463ab801106d53cd63bd8d248db7146c36d4d8b82e6362a75ac1ed23193a6621183cb20ce12bc2754e2581c204f403542538456094a687c3791a1d38460a2807a9be3038c9b74dc987e60ec618583b09b2b0fd43ba91ad23c5362e1fb90689b0303cc06a4d7b82e2088c3b04d5d995e3cd269dc0e500d93496075842886d3100c1b44d13a72e01da685c22b237d0c8e208832299b30f849a94cb19d6a0ac22bec3950af9329615d809b02d5093e33a80d51c4e093c17c4bb5976a3a141c09024976b0de41be8e9892a72ed47d19437095612944a94ca1887a14ba64ec5b314b932662d98900991f128c2548bd899170b044f44afb85822d22551caa3057e2bea641caf5057e2d2a63fc2c1058e2a82580c2c1154524d649a89128b0b16149894935857e24d2489c91312452a9e5538b008fe740f457a47d3858e2a7a37bca951502126c53546db87ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13945b58aac90d3174c3418869021e0a9c25e48698ba621a45888aa896b307d43a24b11858e52ea554c3d517262dd434189cf0a6a10e45b381b90b664db2434c3d51572546455845d387aa2c4455485d31d860444434493da16a24f2583c4a928192c1608894a08ba72aa430d83d5162240f42e98b5916d250ac5838f170c72138427287e5160a1cbc5b5d1a51c6d2da69238b6b20ca48cc270851d09ca42ec5b4814b1c6d491e832849b16db50cc4e24b5996da2d6483245d387aa2c44554903d0d02174a81ec61b07aa2e4c5ba924728622e2c81e84db0fca380439785b3056229345b3814b2aab0aecaa9c0a502cd491e34092470b6638645b35247a48e0b845c0524789ae50da897c4a3225d2aa61ea8ab915622a5c5549247155e388ca54d0b51229491e55c8aa9152e1a0476181110a6213849234aa9952e554c34094a90b66386455454a98d020b84a5492e2aaa73fd455793970b5e2ad2aa2c2c72082479c85f84e12a8a0ac2902c4e5240955468b590bb09c255160a592a6aa731a1483a55318d0a0c12a8cd43313352aae55584a3122912f687284bd28d952eeaa29232a9532aac26b8aac962352a45888a96a9530afc1608ab8a94f06bc10150a984ca42a2a4cc675196b184c82943d5996a19d41ea86130c86414aa29cc790b39468e29c8619234545ce3218675098532d68b98cb50cea0f5432184c311fd38363168e0c996b46a4a2983d50cea190c2618cb4a90b2abc26a8aac996b18b45148a43031213545208507257a32d433654538c860f5433a84c328a651a4522545387aa4e7ea4c8ec2a06306e44e647398f5e1ce4818534b8a1e035243cc2d110f23b122e7c62d0a1e173a8c9d07523260c12988ced3282e43ba985ced320e94c1e1948486a5bf2d8426c8b7aa57f09c495dc1111e1d4a5e3d68526996b052c15e8cb4a34f290c26a8a40a2e742d41ea46a585764a5a087c6a51c26047c24385350a62014c1f3810f2a71459e33c85030602099433c91669f0b50fc7c25167a13a389ca54514fa23e54a2888c2bd25710f561ea8507117a468477fc899257d3a4645e9357257d2d8e2d985af16c538be31792bb05b238ba27bd11109ee116431684f91c5d342617581f504924602659d0070bd238025c3c4df06623bfc2f385e9229e4a325aed3a91d212216251931087ab22141ea86430f930ae4451473b837214e49c9930a87ab22141ea860f0cea190c82b8a3e87ab221430783d50cea190c82b8b5d148a290426b84490cea28a4521858f208e291c47f873b1f8e285239dc539057e18849c991670f921c5c39d85af0e62485413782eb05da069c1574b5d8872417a49bc2bd0561221649b8885147d24de44291a9126d2d6696f8b82926f2914a348a4b290a290a442c3d50fef19d432190570bde00143bfc35d230218560d08555840a4e8c11e866a89830aec052907f02d20ea426044bf8fb2155494343d58c8619d41ea860f20a612fc5ad8b5916be2d8c4df85af09ae508a25fc3d50c2a2da45b68b710fee2c0c1d585b309b219d44428fc7126e1dfc27e8b6b03121f743fa930719661f0c3c882ad097d22165818aab0fae1c9c9cf89c08fef163c5b7477f8efe4e2230ac3d50c2a1fdc9c08b7c8fef0cc42d984df28a652ec2c78b948c2b2de42248615234213848288b8e8c2b2de422484df171a2e3c2a086152a324e2230ac3ab0b62469a1eac3d516b22d6c26b8b5f110a2d942ce85c7234231e415e818516c616bc3fa91e716ba186c1578aa903ea28f416b943f057638aca6680d48977455c10b43d587aa2de45b494a709be4edc5be43d589b245cc2d983d516e22dcc1d587f70f324f2c5b791a109c212ec2f4923e87ab18548d084e10b6634248d084e109b22e6c1ea94b1170d185633a86148eff16d49a5461588920cc42d984d92aa214ec6848ffb2a6213843da85b50cd218543bf5551a9762e52a98c3ab2a6145ce26c8b6d172211245c785b120a213848d08b8d0c3245caa29c33107563424a299530aa9f126c95953818662137c9db5311a7524c425aed3810e162d72a55cb7329562e42aa6c50726794a661689298a2c30af4157433b86761202184c30922c1552e2d98f92aa931a1415c8304aa8f1a0c261512f822a44baaa2c4e128d9477608891dcaa8707a4627447789b6139423b5541829611d2a9fd1650d4e3ad2a9ec3f506c554ee2578150aa7305947e28162aa6f16c491f4eff8b663bfa9bdc5b30a724dea312c6250c8154d60f78e58a21f015c88743df865a0f7a3c4c6470f1154ce16c82189f0b3e1476292b8aa633fec447c88f20d554be0248076aa5b0aec1094fb18b4a3ec2a95c64f0ca60c128b4d169017d50f6329816a8e5b0b6c99082e48097012ca958077018a440c0cf872c9d4301fc0428ea08eaf147c3ab51af89be0cc4a1e4313a35e0c4aa95c04b033e165c0e455238c8a1834230c46108be00ba32dd26d042d089e18b865a83f70fe4214405180a207220cec19d044e07ea2eed1c10bba548a966c413078533fe04592cc8eaf0fcc074875719fd54a629c81b90ab9549e3098654aa4b127c24d8a429bb306046ec8f80866f0cdc3b25523806a038409b8068aa43020c10f91b0aa3f268c4d5849b133d54760bf841121e200ac997551b950e16cc52d548da91a2a1a9fac1b927ea4852a8cc4e120a1) (q (ReplayFast.packedGroup 6 0x28aa24ac495026740c4099534ba66225da34dc61b0c721f948689331125d11d6a1b861b0c721f8c39187e50f8a1cbc86887b11ff611d491546938fca43447bd8270896b242415f90bd14f111d60228e050a76186c13881b7245e4c5418680ff0d261a6c25a84748a2314449a54bfb8b5e2fea374c6e903792dd61ea8b74a09316c450b4bfba09214ec5fd956d83660ca42d5556b89ba50da5c3c49b170d07ee07581fa991b036464644ef87ee13ba68dc0e91a3506460748190aad31a1429a42f588fe0bd232dc64d0cb51256015849497270f545c945038cee140a750c0811d41422622a9088aa4b193438654ff89aa53fa996c4db2659395e26d8e56a2db016c8b6420787e6081a9c6c5af271953ee31394fa8f4b13543d24db3809a51d234ac0e51b6513ae0b984ea827704ec34a4d7b81ce35ea673c17319cd13be0b984ee9a370fd468d419182e6064234cc1ed0d310c667cd8318a33f137c8cf45d38c6e174a2d5c6a50b5641fa7cdcf9b2a4a129453053d7a7ae128c24f8924a7af24a42558b0290bb21747fd93f327ad559e3c292b2928b0cbc1968944aacb225495955638a764f04233877caac32fa426d8c1aaabf2b3c26d8ae4aabb29e426d8a6288b700ac1b8845aaab751945ec44c186521302aacc11f2581013e061804e93a7274c4ef84dd13a13c562798f14a2a71a148a9491d923a126c25489189e3f3c7c180555788161034396555184424bfa60bc61b0c322bba580d363182d2a8e5808aa2aa8b0a9ca4fc2b9287e3e14061949eaa8319d4a0b8e2725714ee69dc8ba509b22f42945d28b159d546659d84db1649459e81885071a452b363339166923b24742518acca06b2aa481a8bb6aa2b2fa4251897698432fbc24d8c20991f2b9c24d8ad092d3323c4b454efa16a52ee318836f08a251dc76152118c224842a5acac909be2b5aa4ed49d157e137c56654a995d2136c569549d89ba136c55d4f15a0623c54099445b88b652faa42c0c50186031c1728f888b8b10142e25467943e16bc51153d9a9924f645a3540d80aa00baa05d11314c52d865c284dd16c140be8d48006949340bc0034a3d947a16c452453cd89b22de29dfcf7b25d53e9626e8fa49c472a845728af51c46247a9c5c7170e464252565cacb09b22aea9bfc61b225d4db6558849f159d4a66255849f12a94a2e26b8adaa48f137c26c8a5ea187430c9e684d714d942ee16b85cd28fd151e19f8546a0a71a148294bb9a1762ee426f8bda9d2f54544e142f5820e39ca177c2ef05e9151e2a383511d2d474e0c28512a30718dc003516b887610ac06a45038c5e0b64281866ca2d31a0408751238b620eac9bf5105888e528a85dc4db09ba2e9a4b4c96909362552832c33928e9411630b9182a07b10f4190503589be2f62027c2b902aa013c053886ea063116481a49d389b6137c4e94ff5856e53ba7c0c6130c8a114c3064f178792518a74bc61320763f7a217c42f0882035270cd2271675336e9958bc2971f0b5c06a4b69829e0d825b1cb6916c62e3a66bc6072a12120a028c21300a2085a5c5d169017e448c0ec4b6d800a3e025b5d19b03b12da65b185b116bd1ea630b84d509ca1ea25acd3bf06ae340a588d0450a692c1e85184192591279e14c929889eb0a6425e43bd89ea132c4f393e3077a4d6a554c4dd09b62e9249ec2cf01a921a699493c9296913e621c835d29da486c02c928a8317062c34185d317222adc1ea8b9f058e187c15c84f9171221a45cd85af240a503c5bf486996e6136c525826107aa2e7c163886923020d740fa81b319b521a65c8860396ca16cc81881a489f3062c34185d307aa2e4430184f910d224e608782a689f3292c32292a9253a17d427c82e5047a1d140d9933f173521a62e98b7316fe24e443486cb295524e62e983d503160ae4088816514964aa47698deb1be61d12434c4d708924414138418b8ba621a45c483d5173e2c3c55b8b91127a2dcc49c85af03162dfcaa88189216a25020c5c2c71d461394403916b23fe51c4397818b0372335c81c4939858e187c902893916fe1374aa88b650a3247fca38824903660d74525493d89b624e42d78b9a92730b1c30f92050fea474c5bf91e709c2550471b48698ba61a041ea8b9f05ba2adc5c882c70c3e24e4434893d16e6043c1528dbb0986292a49cc5b3127124f626f89398d962d92434cd6d23a512fe22484be90bf101488c46cb8d023862301c2b92a92217c67b8eb9030a05f49f18e3110de013c78445d38ba60ae434183d510d21b2c5548b0716222d64254893d1272384c30195269273502c2d782c70952185c90288ff25e224e25accb6d17052c4655784a929512c1e5838b8a95532aa486287e320822c441638b6916da3a8caa282c7218a1f9439787eb055e06cc5ac8a4096232c449788a1496232abc86287e32082185c556948509ca48743d485b516222852554c3d517262ae45c58b9d0c3616bc29d86390fca1f64223949d149a13549788b808d9721a43658aa916d6519c5b69433093627025b5c8690d962aa45b490c50fc641041638b6d1d462dac3f2872f08b23a5a5b5d43313852da678b84e1058e43143f190410fca1cbc5c18ea316d62de2588c41d25cd2aa61ea8b9328624e2c0dc89ce8d9721a42e986cb057a4aa450a46cb87aa2ae47fa90c50fca1cbc55786cb09c2) (ReplayFast.packedGroup 6 0x18dc78a446f8b6255aa186c61b0c761f94868891926c650dc186827108de2f6248cc49b25de50dc1868aa88033287400c41b7857a234200cc0ad216a0064515861b0c7206dc48c87e480330aec00c891b8c6e21a248cc7ad26de137c58b41b796462c4c2d884dd247d03fe4498e2b2612035200cc9170c360064a8c95371631006630d86390fca1ec4915853b0b5e156402287c51c0a1f8c3918e0127be12bc97581b7245e4c54ab180ff0031245e85a80ac922b556ca3284d717ed225687f889491f716c426f9436896339b473a85a51cb511b626f8a52886714ec89c42a58576029499640ad815a0a9421989210956128c55a8ad31a7a340ca5d8ac51f9a0ca457b935915e110ce15280ad0c3610cc498863b0fc641047d989592982126c4b6903d12fe33842708ca0886702b425484a309560a947d98b711da22f72152c0ad054a12c44cf846d123e246424f8915123a40f4491843325c6246424f8915123a18dc2d888fb155e245a219c4d709be246c48b84f3086614ba236c4b1054a02b44cf8919093e245448e903d08da248a4cfc2a50962267c1d689170b620eb448b8ec3022242bc26c95751235267e15284b1123e25562288ec3152e1202258c0ad0952128c25582a50c6e255450b891d1556267c25885b114322aec557c43d1c4512c681e8ad725c612c42c68ad0896343a43f190410fca1f142db937d275a410c1d484b10ec64d524cfc2a5015a247481e8ad7159e16bc9718acf16a2267a50bc0ad054a12ac2548a17155e3f3476191a91572044491d4aaf9f9a2aba50bc0ad054a12ac2548a171d8604446818329235233ec91d8af4953f235c4598a9782220ca467d4a1795ca2abc2d794bb1a0652cc5734955952e2a6c54f903d29de340c9428329068e4f0455042a5942e3ecc152861b015a354c31d87e32082241c4aa94c3207a244499485b70b1a242a4aac0ad054a3ecc50b890712aa530c484903d08da24424aac0ad1f66285c18689549aa7285c15288fc942f244c05684a31f660a94516430d8c3618ec3f290d104e248243f18723262a0c32152c2a5125b186c31d87ef0e821f9439790d11f490c36020863b0fca1f1429d8e05278206dc3ec80ff061a354c6bc4925a76650da489c61b142e18ea152c637054a02b47ee892512524f5c24d892d207a0b744898db91b764a72492c637054a186c492861322e64a7416e89131b75249649684a5124a3f3468193c3125d3f7630d80ad094612a47d993d7164640f4596863b058e41b27d9c61b23ba3b0a4f2c611253902b605689e5144602b44f289a90c7e1f948688637242a3c5457849e5815a27944988a1d8c3618e450bc7e30e460afc13f49e593ca285c30d86390fc61c8c3f290d1015a27ee4ca82bf1f65279631b8f150c3618e43f290d1142e4cc40568637055227ec5f2921513c927ee30d86390fca434495f82bb0fc61c8c8b9956f13f63ecc90a82c3186127ee50789fb140641144eb4a17815a285c51b4765867a1d9250bc0ad0c6e285c78a8b46942f02b44dd89a38c36439c31c48e383ea397a056c0ad134623ec05689a311c618dc7ee8f15123d268e4d180ad1ff218fc3f290d1143a16c450b900106961624a01922d1441287650e9001aae6286250ecff908d64acc31f87e50fc616245108a1d0c32150426e913f0696285a7fcc63f0fca1ec44c192892456287a711c2bb266629224d1c6371e2a268a6e6c2bb293a292421a9332934702b431b82a9134637347ee9573159d373631b82a9015a268c15d91732ade3f7471149a38c7e1f943e287b1134a16bc29d92531ff606cc19487ad0b56267426e8dcd13453f7629d85af0372494a7d9c61b04de1a7c0f4942c9dd7475c8cd816a88d718dc67a40ad8c6e02b42358cf58b2e40ba24ad2c726261792235d36b092a4d2c0568637055216247758597000e3d0c2358fb31eea4b1c0f282411fb911ae31b82a9015a162430d86390fc61c8c3f290d1132615049c9827108d633d488e446b9fce11ac4c54cf58cea36647c68e711fda15c480085d719ea3fe2775c0ad28363baa882c1210236398a775c0ad0b2e18dc52486510b124d2c1548f43220a3ecc7ba92c703ca4c4c77551058c3618e43f290d10fc6264c2a09393220a09c2888c2490bb2444417544958c3618e43f290d12126186c31c87e521a202b431b82a90b1212542cb80071e864ddc7d98f7529630794989824125714dde4d8933111c912569a580ad283628ac959849527bd4dae0d99208a69718dc78a80ac9f6707ac0f48e7120c23eca78ac2bb10d3165c52444b583da554223ac3710b3902b69df8475015a186c31c87ef0e821f8c82087e50e5e434431b8fa5096a1a0478a843910d24dac9a58be8a6d752c481e859c9e2b186c9bb8e011e2a4ee27d2c26f03661a6a23ac61b0c721f943d88ffb0a7616bc05692b308ea119c3ec469b85764daa056c61b0c721f943d895770c6e0aa4056869b164a541458c85b11f49541622882bb1a7a029473d807903b2130c2ef95049f4b18dc15480ad0c3618e43f287b12aee0aecab78fa5167502b630d86390fca1ec4abb87c50b5e14ec9158ffb03660ca42d580ac9b9b4a846e6929c815b3fec194853b0b5e186c68180ad13622d744d7557794664ef49155575a0624502ab9c115242555c626d8a1caadf3734a674a2b8b62))) (q (ReplayFast.packedGroup 6 0x352731c6350c1a0a1c04a4e618d02501a645cc8b1361396e2b1900c9caf3fcc7214e55893e4a1a729c617247e392e4c885b3131138be4c784db131536ee6dd92b29c4729f42d78a789c03175c5da41b19cc606c4a914dcd9cc6548a6ddd3cb23e5154601280270aa119be4b283ab12991036206840b0cdd354e7978e5503d23982699c64324f934565e08c05075630ba39cc7392455293e26e84db149d26d64db89af136a2e1c4d84ceba6c2496a650c5e5193b10d42ce45558c8606bc2aa4ac595e22b4c5748b871589323e198937a98a30b4c16a842f25cd2fee07b844495af2b5ca554afb95f630ca43fc2412a81079e0f3945510fd07e60fc91250cd52dc676990ef02fe19ba5aac50d20652d0e01b8fce967f18644b84aed993a2a223e9caed05821f4a58dd361241d0c9e305832691c750dc4714b178fba3c1480387b523152bb65a182bf15d9202630f865f29f2202256fd1cb14892b5e56b8adf17cd2b9e895883a95bf0cac1978bc095af0cb41978ba88b4f41ac9f785a695a34a1431d4acb97b20cac5db4ac1865a0cbc5274abf865a0cbc5d1496d8c8a02549e7896c896312c48be4a97952e0dd255dc37d1ea52abe0b788030d852aae84794bf00564a0a27dc4ff09f5288e5558a2306fa0e1c8074aaba01239dc1c090049553530c53484a1121d2a5e06891408a97152c2b44a539d8a3c7a511ce7906f239f2496c92d1445189633f862492433f844904a359caa0dec7294a239fda49347384a219442399472681ed1e7528867b495351e6528767268f5907023d5250bcf9103d60e1c7a849fb80ae0d62034c22100d1267e06d914a92ff0b4c12744b192fe07b4258497f9f2e3ec47db495992b23962034c0e303da095495a806892db0fbc64f49599f060df47c349559c92392c1bc8e46911f223c915419381c2064a498c389070633ac0f78f4c924b3144622837918910d961b289251fca39ba496c92d1cde0dfc735492d8706490a193c609064d24864908fe6924b48041bc8e689247034c8f249219ce20df47f645598fba1ed419785590bd6401a3aeceff117913f627e8e2e8e03191490f46bd9cc61af234ec7b10f8a3feca26906a844f10e41db8e30815f3cc42a68fde815b07bc8b64019815a1a7400c80af14460aec05284391c622ef40b3822729d902b60578019015a2b1438084d909be2b7c6998ad28e0302bc00c869d0c6e1c0467a8af08e0302bc00c8ac50d3a16cc05791a927f648fa34ec0af00321a745628ae9015a42d4a548019015e02b485a8ad314464aec9b4469d803202bc57480ad216a2b4c24d8637170e2bc434e8ab5000e0cac33a858915ee436c3f28781250e23ec56f469d815a42d400c80af15d22b4c5c3859715e10c36279876308b20c32057c0af08d61a7234ac3f70d291a7634e80af003202b43ae91a915ea43a43f2872f216a4a2c3808c7f23491d7605786cb003202bc34e89550eba245ea5c8aca90ff090c335469d803202bc43f86cb0d3a245c971923f0fba179c3da903d15ae2b2456c8af4922f1a74971923f25661f742f3936d0f6a46a456b8ad9159121fe00c80af0d961a749cf40af92420064056863710fe42d42cb80ae90ff245c00c887f1242249449186371b99249631f87e521a202b408f90931a29248648b8019015a248485a8923aae22862490c9170c8e21fc00c80ad0c6e248485a955f283a547a490d0b50c7e1f943e287b10c8e557c29d9253123b55b47fd4917922e247449080190c6e286443485970ca2001c2c488fb14424d4450d49218576246c48ec917003218dc48e88e30b5e508ca8f491d922e21fc00c863f0fca1eb42d79467159e4aec86c487f803202b4490887f0032245c491891d0b62006491f86190b12323a491c01910fe18dc9598f15209121fe00c80ad10fe248685a949c923b2aec24d8abe91c74e74567487f80321a7431b89170fae1f9c31d92b30c3202bc2c88c8e8d3b16bc2d88ac08033006434e861b0c761f9486887e30e4627ec51b44bf8f0212fa23dc5eb08f51a7649680190576186c0568637216a2ca443f86cb0d3a3b4458d8b47161a127c5ae487f803202b485a8b2910fe0aec30d8b3f093618e43f2872f123a2c6c05287f71cae2d542248b352062470c71588e32301247630d80190c6e02b485a8b29167e126c15d8b5d10d22d1a48cd231250e04442604913a1ea393a00cc9130031201630d863b075b1f9486892be854b14ec9e0956d2455006600c8805075a0a9431b859710d2001c328858911f628b451a9351145d23ee3169166900b0a949ec80190c3602b485a86cb0c7648fc3f195192ac628b2152c6371e2a0064056861b216a1b2c402863b0fca23ec59d8b31164a112415248fb8f8a1ec431b8bfb1ff646fca154805857644a430d9031238638ac402835c8033006434088fb015a186c31b90b51da246a4298800709c213cc52c89190c761f8c8208ce11249246685a891891f7248448e8019122e1a0430d863b0fc641043f287b10fce3b448d4853109c213cc670892311f62f0c8b88b6692472f5c9778f9317551a76308869d1da2001a48ec91d12430aec31b8a491da2006248ec019122e4d9c48cc6810a6213cc18f943688df16c458c430da6ae4c7a00cc30d003202b485a846f14c223ec529446f893611bc527430d815a42d400c8135061a) (q (ReplayFast.packedGroup 6 0x4904016927906b217841f445d38b0e178431c44778bf24be21e2c2b907be18dc5c3868302ae0ef408e855321ca521423b8eb905ca09042c8916f1f360f1419b94331346289a19bc999066e4b821e2c135038a0b9c2358abf1a2e0f14a62899888ef0ae408e868320ea3e2421585c90b2245bc2e991c30c7211dc920802d06b22ed223bc47726e118e68478d0707d111de2fc8095081e161a1dec2b9054e0bfc18281811d71055e1ef8683170e439415c86370aa6314431c83bd08d6372c341846b0572047409a81c521ca5214173847720ea4b1c0ab816d29ba326c1e246398aa62b2c711849b222511de341892305e6376c6504157838a1a0c87290751f123bbc9638156877b4a1431c87e50f620ef40dc833682af055c2ce43bda4560ef219bc7930f0226644c6898b08ee263a0abc42b0d0641541dc84d108d60cdc0ab85f70d213146a42868305720a9c17f8305124609746714acb8aa64a147d58aca823b0474a3d43c59a8635ac68b8c73006e0f1227ac4f51c0d2e1e36583de959300b497e4ac584e2511c158461598d24a7c0b243df8c6e154c34183df009e1bdc839826120ea0b4c16a86150c561994628859c8c2b0984341824f0c2a532a1efc6830c6e154c1ef804f0dee37cc13092f120ea3b4c67b9559054d0f7e3418cab04c2013c83a81b3057a0f7c5c385530c2e43a43f287e30f621c8c915827f15890f7e65582610d0641d402781b30aa60ae489492571fea3b44047809b159210742e9925f0e321f941ef4ac9a5ce35849f143dfa46a2b24a5a83de9957154c37bc1c5009d12fe31d87e50c6e48fc53586f7097e29da16fc2df0c752efe1978e5496bb16cc19885e7a47e179c83c4b3f865a48da58dc5531cb52c1e2a98b1a959b190ca4c454f8a9e37da22ac68321510cee22a833a8b8b08c42e24a5381d2362a103c30b040d24e62e58f88926f0ce46d944f586fa37d2218c9392a910b860b581031da5043e3169320809f043c17082d125520ad408782e1160e53d433c82d10f1a10c402784f5126e54cc7c4493794b2238ea0e882089eb0ad452c8a7927e64acc91f84a9167d013e15c804f1f1243fc8a642e1856a043c33c863705c209848388e9320ea0b541698e27049e3144315859c85c310c415a810f09ea3a4417044f5821e13d415a843114b2171c60b8e91126d13d621882b5021e13d447182e1a1ca18dca4f82a7216a1e1452c82e114b2507249bca7927e648fa471c2b50c6e043c21884f521ca2964a4f82a7216a1e14385c8e3256513d608786790edd110e9ba93208863043c38590e505722b3487282b90cf24f8c2218a52877b477c54542e1a86e260a087c2b51ca6043c17083bd0862276ca878bca88634caca0e89ff141e13748578e7d276d0ef65e193d526564e7a170c10f1ca62e1c729810f07a20ad45e18c1b17d24cacaa742dfa7821f943f18329227d043e34282df056a0ef4087863708610b7e1708e53077a0b7c4ed89e9141e1b143db87871956544c5ae42df85c20ef415a863703721a14130874501f632ac21892a921ea3cc411e887105ca0b7c94e42e18d0a394c15a8bc3265613d49cf84d905c2301a27ace53056a2f0c9958be909be24dca1b84f515e92e1e1e88bbf170e508c4ed4b879e5e27a45c389fe977f16cc4ed8bbf175606e4a6a4f2f8b665072738c4df2a0139be6398daf03de350a729c3bd0e8a07d487487e50e5e458495444318d0a0adc1308cab19ee4aa415382cd059e03fc2ce85c9086217923d4d21d27061ea26ffc3ab189932ae872843d25524bec7498d6125cd0ef615a83bd1bfe2bb4a0e899896bb137c1988cab16b937fe1de8e531ce20ad47378f2f1bfe263a797c2b514b243a43f287b1037245e42b08e7d82224c1a737ce6f1ce350cc4c44e6fa1d21f943d88e6f1da2261c8c789949cdf43a43f281b91ef645e2729d0e90fca0ef415a94331c9639ba1dec2b5077a2a2249bcbe912ee54549d043bd856a394c5318a5914aa0ef47388a78877b43a43f2872f21a21f9c15c8a59109229547c9827114de0444229804f02ca0ef40a589371f1139be4c4898b09be1eb272dc331065a2dd2729ca5509be29649714dff89ba394a64ccdff06c52b2e5658ced0372126c4c54acb8ac2234c61090e90fca45e42388a64957f35ac6d781e91a8528aea4b87fa92372d4481a48b399da09ba3decabf15951d7621f807101f11c6e13691c68bf710f4ab4454799322422292c1b9132511ae15c940686a3184432290ff08a622cc80f8546856b16242cb91830c8619d4928846b056a0d442b490c91e3e044444a8ae7215d0d467379183056a11ac32185fb06a21ef4782435186a20cfc8c1846b1cde149463a86431cb517ee85a82b48a4b2b9c73e42b588d6246c8c18e6f2176184431b871b1e5e254c3ae82b50ad2078415586070c1215242fd8643287e15e48c384e10cce149215ac63712a60ca415a475d8eba460a292c7850cea18fcab387ed0fde50ec51587ab0e82149488890cc9e5f04b473742b58c7e0ad4ab34a2b945628da6a9cf2f1aa63922798c2b905320c1278fc607220a1212782c12f1dff0d4419f86bc979f2f3c2a54e7da1fe55926fbc2691bed39e614c95309cef0a9c0ec4e7189ba4b8a737c01912370ae448d4e6d8c6e5202529c43114a539a6079821a8d571aac86f4e6582fe) (ReplayFast.packedGroup 6 0x2a341ee82b710d10f766158c3508620f741d48cab151a524c194907f19e10f762188c2b186a16bc54682b704c213fc3b587c71bf641ac0fa85b5042e4b9c047859d086a10f45e28cf116820f7227fd0a1141510c661a8c2b09fe2a3434182610862307c54692f1181616bc27f8af911aa2b3461c4a0ba42a282a46ac61f058e481223dc78708f513fe34184ff05320ae46f3830489ff1a0c79082710e3e1e1c7918bed12f20ae427f8c1f09b6511460590af280e184478b44ff89fe396c60544ff9e423c8c5f6897911aa435c250946d09fe2e5c58882cd1c753c8e7918c2b186a34045054f238c262a348438fcd000d3c8608894391c913c5e61585af186939d62d88c349c933b0c5f64e3f857203ec92b8ff49c7754e46f3c261151936a60708d708f1304543c491989b2316541ea4cfb806a36da66cc4c725b1335ea41809298bb020c6c84ab99572317471f837f1c8131761c083831e512ae67908e3b07163c8a3b4cffd1cea0e047f844b9a4ae070a1e4d3e7150d077ea458980819f0084016896d0972033c0ef809507923204a0a8cd71591077e4f7864d0c8a18042fc86430c960084015802d0752423c0fe8c6d124a481c2f085d728c631742c386bf0ae20c0455140cf8c8a190c325926d03c63d2492081df187e15ac35f809518864d7c067824301060ea4801917518ba1794636843900be144c2e28c58897300844b686450c8600ac0168cd70316163c0f189ef0ed22ac44cd8ab515722acc2d785b70c3a31742ec92b7188643c40f486c3118e223c25c8aac8ed300844b6802d03c627bc3b48b8d139234045ca47698c8607444e589cf0b6e0b1c6f387690d7d25b632190f500ee031c07a910b12d9335e326859514912dae30f827d29d242fa54bc2c328c1287622886271a06120c19f8a9728ed149e26d8115093a44cc29349378366013a42fc2c729ed08ae16090fb2322429482192330d3e039c0b9822b10bd24b650e942907160dfc72448e38b2a5202468cb9f05822c3a367c68308d518ce0e081bf005d15fe1638a248a9f26f41608a108a9b23442839404878b017c04283fb23610dae11081e9249d0a460808caf1fd5040e0b58167020620020eed3bd1465054e1d18d9880e7174c3198072815f0164029870c8117161c2ef926d00a101ce7618d0302a6193430985d308fe407c039808b023e18dc15c82ab0aa60aec0e2811b024216449b9835719ae02bc18a81dd0bae15fc2ec892d1c86261a0eec2910b0d054e681847f0c26174c08f86370aa6022c0a982ab03ba407c0398121065204442c88d4106ae0c544968b63283a33ec4e54073823e04840398079018224da0eec59116d5054e0278ac90b222d62045c6130116191422994eb21fe39ec00c81531fbe0eec8564153811643fca75801908a639ec097854c8117022c66b905d0576238a045c5530ad611440ee815306d642b41e2808b20e61a9447143c59cf6184c7ef85d286d74d240ee4153886a39ec21d807708560f2c2eb85e118ba310c0a983a919b244d493c917518da31143678307080600fc6d4836a82a7025478b80a502a507762288e7b0aa63cbc2e983c50c2600b480f81dd0a9e49e484785c98b92161a2a7c09529da44940e2854e9e5f021c04683ea91c73f4447146998ae21a6256acad509b62baa785c5af276e4d3c3ee832903661f0c2d54ed38686001a75cc4d922453a468a792149cfb0b7404a4e7786de18c4a3b4e6f9cde12a425189de9cdf23ac24d88ee9cb713cca364d478916351a3fec3f3079a1ff272ad20320bd35960628d649ca708dc8534e23aa0e4c4c8534df78bb64f82025c0730096440414b4ddb8576536a6d9cb7309be2d926c5c60f0c8619cc82b4d07a2d60faa671c32929fd2ef65c984e516f10d3e8b583ee867b0cf41a78c74823b0aec8b480a5087204749678bbc995706e45054ca197e2136c6114575a43653b419483a90ae9326e64d89df09ae27aa64dc4d52929323e0dc934e98a306e44ca4c2791d20cc44754b8b8372238231cc3490c712e1e090910f09090d26090834909090bfe61384db17e90b3e15c82cf05fd2d0660f84dd17892b8626f8c8e869b0ceca3a834d15c12cf659584db1681293e15c811c88db293c2368a6096273d347a7838112a92b2e54084db14d510dea138436957f178c1f54a2781ea0fba4e9c2d922d5246e48d89d293470cbc1968b1290f3006c013835917991a4604595108c73419459e45d382ae0062285d0d10e5e2b1225fcf8b02d510de59084d516450f7e21b90dc878b0ceca3a43bd8a163c2a19bd34121dd055e19b815707be18dc69e90b505720ef48728683290a549c03a8e76877b0484a3d4337959a055e0ab867907be0ae431b83bd060a0a9c19b83c5097e21e404e814302d512fe8e19120878b0ae433c945d06090ef60ab833704ca50fc43c433782ae19e415c830108ee1764335415787be055c052886f04c24aa46f5918082af055c341909882af2e1c3419055078a18e415e81852066055c2da9043144e3f2430d84be82af0f141ef868320aa18e40c290330572034431b8b8702ae0ef408e8553038a4394a4285911f3601dc19b85d31e9200b493c8b8b06b219541f485e11cdd174e15c868308ee04742e98a208c730ae41ef8683078a034431b8157077a047483a90310bb211dc2a985910ba6)))) (q (q (ReplayFast.packedGroup 6 0xd0c06b846d0d4e1abc3ce877b1d3111b67818033068614621efc1091ee60fdc1a1846d0eea1dcc65c8749230a1acc1ef8f6301de03cc7528f031c9e00cc28cce251ee90f7e0848f73044a087c7bc85191d4a08341ef451981da393c7bc834302123dcc2be8f6d00720f3469d830b1b920cd40f7873888db0d0c0848f7301ae108c1e98ea501de34947b1436782123dcc7bb83f706ce3a9407684371c9e3c0c0848f730686035c236848d827a3dd2236c05b0eea1dc465c8ce7000601aa21bc34302123dcc06b842886cf0d9c78143df8afa3db21b3cf7702e601fc0848f7307ee0d0c06b83df0ec20b243b884af08460f2c1e9836687bf0d0c084805b1c9e0e74297888a868704247b980c71aaa355c1bb8f75070a0dfc7b68f6f062a0f7c1a1848d0af10f7e0848f7307a33dd41bf83b989223dba1a1c1091ee63dd41c28f6d0716393c026837f1ede0c540608c751e06148c0638dd70b0215f4079852f06860bec7b586710fa50d9e8338f708687030c06280c118ea1cb217fc57d1edd042608485d71ef104267ba80d701ea03c47528f0302123db4727803307121bd471242fd898e4482084c0f71ec6089407a8e4f00b603c4752803300fe3c0c06b8d551aae0bf47b784031eea0e0c71286a70d5245546bd87610d663dac0b9816f1eee3b6417f810901ea03041a187130c6a0a3c6a38d5c86870424060849309160d8c1838fea85ff0d9c79542fd892203d47278f031eea04f407b8f63044a016c0788ea500fe035c7bb851d080a05cc6b8425f9e06393c09b91411d75096633986232712363c33541f78ee24a6a0d8c2f916aa3e22067c0cf03622ff41e88a8d12d224520d8c2ff07a20d0c0d88259210e279c96485f503ee2d3a12cc2ff03620d0c1e880a51e720f7c2fa864f05fa0a646ed81f7814a0ae412f82592aa61e0c0aa81f7077231c217ec0a505720b3c17e91c31f410bf68ac82fc87bf1b3c0d842ff85fe06c41e88a8d019e2ff40ab891485ff0d0c1e881b105fe421c33c908d0bea17bc1de8b551f421dfa17fc1b107a22a3406783df2ac2055c17f43df819e06c41ef81571942191c1a183d108da033c0d8815715aa1bbc0a5843688db14ec39887330f661f0c48e922a886f0d0c1e881b10572554a1efc3d1151a557c067834307a22a3440283de87a3430c32280cf0b5206c47178b5124225572067c0cf036219fc30782b9172d033e1a181b1117e02941e8809504c23a6c2cd92f70536033c99743d184c2456a1a1c1b108da1e1432294e50f2a0d0c1e887e521a224dc137434382ae527481a936b056906c621b81b106860f4428c87e487a31e143ca863b21d218fc30c83d11772246e09692f512a505a60b481f526711466868879504de06cc15a891a868706c421b80190f2906c621b851903620d0c59e4519886e06c428c80a5151a0aec8948a6703660d7400289690c8a2afa4b4c64712d12afe55f83b9206238aa533c647254925a6a0e8c9a85670aec87482c10fca1fbc39787412aa60acc1754519951a0f7c4b48518856709240a582b3230125a6546858d025a25a22c6d2bb24251466546951903fe557a1efcbe709b630621a1c2bb10d21fdc17f41ff857e25e20d8c46d086e07fc28c955d0b52430c0d883430b1a0f7c5e68b4114ce0064916844716aa0ef43b2d0bb01a906c621b85a9003207fc3178437218611b42d485192aba0c6491181b30b122d0430886450cea42ec0fc8a67245a111c5ab8b551f4645ac3b292e518ea04bc0d845198b52191ca0e8e2e83ff10dc2d481ff15960b0430b8bc5208643a492487e30a32299c53085b716822fb4ab1955c97db16340034bc5886e16a493581fe8b5329a426d8a7e83830b04323861d0b6e15047dc85a9100e1cbc3ec8a13088e449a0dfc1bf038237325a7c35d29e2460221bc60f0cf62d3c5cb94e50c8619147e48437058225e43c24b97a80e430a5a7c6470576163c2ca8e2f16824fd4aae4b4194f6136c5324a6794fa136c5334b1185aa505a230d1ed08c12abe557870683ef53b40fb84ca95f300645a982bf15f92a362ca8f1494174c5c878476b814a03ea218c53b1e150f765468a0b0a2a0f745a78a8d08622be415f897916822f1473a89e488632a343b58c390fee30d45e285b1151a0aec3b58c3907ba2d3c21890bb168206940d989e5057a51fc2e5953301fd27963248737034a06cc82c82af049207d4a9649799e1e0444138871721a2479c39e8d09055d1dae4bc826f0e42434439e876b13ca307a4bcca8d07ba2d3c1608979055e1cdc397873d0ed6282e2188c1e92f306cc4bc824903ea54b4546497987ba2d3c16082eb0e820f745a782c105d61f7c39e81b321a21cbc13882af022207d44bc8649151a1a9473a8bc492f307d40d989790d4a2a324bccbc509be39223b5c3dd169e0b0432b90bd12f242d45f684db0c922a3415d876b178a16cca408c2a93cb10c45464869858202943b5873d21a21cbc138932705611dae91382492aa60d740a58d0a89ff43d46ff443188621a042eb853488631a0421885e5083a10f421c8b97178a13fc61585b3065a48dc0d982bb0436023c8d7918917da1364a078c0a89ff13fc34084310bca10f400344ff8c861a0421885e5087a27942ce443187ba10c45a78c3905820924913873d21a21cbc15d8ac488630014321929c87bb) (q (ReplayFast.packedGroup 6 0x3c0c1bb8a2b237100f67ba8071007a3ddc78183cf2276393a01ec329001201c41e7819480474e2c138400980123db47ba814d1c9e0e240118109212e254c096818a8047042484b8f750632425c15d8a488013008c7b78f75007a393c08283cb020e3dcc78183f50706346c3ba91ad19720d8c0048e24820f025c1f383e11d4a042c7b8410580463dbc1c18109012e01c478c83171ee2042c8ec8ea50eaa056c3718f031db246e40b78f7704763fbc7b9403d80ae01c403b40238212015c18a8cf3007a0094011858923a900f601e810900ae33cc2b18107020a015c679831506aa35546ab94e72686189c769403d8212015c679831506aa043476c8071005e01dc546950d0afa3de47ba81970aa600f40388d551aae099c119811f846e515a01ece4f1e560f2c04b8f631c8637c401e86af1d4a1dec1f38ca31ee504367ba810900ae33cc18a835502b62a3469b858b0631042604b81091ee63dd4086813f0322047c49d419182123dcc09c8f74829b01c4a97413f80e20e141c58f6d1c9e015c03b410d86ee3dd40848f7308c6025c0388451021a3dbc7098d03251e393c85b878f095a04e62918f02821b0e5468141099a060e7c0848071203a3dbc7ba8057012e35546ab8f951aca45fc7b88d411f8a3a9408580771c9d04260388d551aae0f2c084833b021a3dbc2048d0307ce0d0402b847f06963a9484195270576353c03b80971c9e178472186aa821b340c7ba809707ce0f847528f71021a05040a6410d9c9e042e1c1830f07f63d949b241098ca2042204bc0971e0504266aa8d571a81035e06f92550125030e368813e81730f643a64097891a393c0388f7502720f3c75d407181723a940778f6300e23ddc78181091ee6147c1fb8343012e3cd4373409781723a940778f6301da01c47bb8f0302e604247b9851f012e035c0618191031e0ba409a8f6b051e097a04fc3d9290e0832038c1091ee601c47b6809f0216393ca5286a722aa343c1dc410b877201c47b680ed1d4a00fc0848f7307b2343c3a886b306cd027e09a80711eda025c0848f7309223dbc1fa810b1b5a3dd414792931ed6027c752407182123dcc03883f907ea0bfc7bc40719eea08fc0388e4f021a04f4781407182123dcc781852301da3a94079804d012e17fc305834302123dcc0608d551aae0a3c0858491297e3dbc03881411d7600eca5e8f71062e07f47d781ad042a442c1908a42821b08fc04b81091ee6030c7278f03051e12447b790b70dc608ec0b78ed9239e043211fcf031ed608fc72780f3009a0bec7ba823f1c9e03cc7b182e9044605c404f8ea500fe025c1a181091ee6030c0608523052204d409c8ebb092245047b78c7500be0c1c64c429180fe267c43a88670eba204211fc171013e3a941a181091ee600cc7ba852303ef389435686e31a71027e1a181091ee6035c07680ef1c9e3d8c78182e902e23dd404f800303ed027e291813d2556389204bc1091ee6025c05c8ea5013e3db411f8d551aae0fe41fa83f31ef23dbc7b88489091e0f948de423f9eea08fc7278f03027a04247b985231b6e027c7b6823f1c9e025c0608d551aae00d401b8ebb1e56124c245829083ef016c6bd81f6813f3dd411f8e4f01723a94781813d012e124404f40b99e0608fc72780331eea025c1a181091ee6148c712813d0d521ab435986e31d163b641b48f6d066a0f2c1e980b886d308fc7278f7500660d0c71286a90d6604241068f72847f08fc7b78491012d08fe0768ea51eea025c0848f73047e3db41b483cb07a64c6c7b8436982123dcc1fa8f031eea0d0c68d87750ee646b43598d8506cf03b4752833581ae024a11fcf0301da3a940848f7307b2365468d40dd9db202e68e88f70813f03b47278f6f0686035c01c806b0d4e04247b991551a1d025e04b81091ee63ddc28f8f02812f3ddc05c8f6f013e3a9406e81091ee60fdc1a184370eea1dcc8d686b3012e47647b8409782123dcc06b809707960f6496683171ed903767bc8f0300be0d0c0848f7301ba1fec3ba8771047e1e742e084ee847f0d0c8d6836881bb3c0c03f81091ee60d0c529409f81723dbc02f8f77068604247b980ef1ec63c0c04f8f71010a03747bc822514a503767b8830f1e0603bc7b180ed1c9e017c0848f731eee0d0c2da823f01ba3db211fc3f700721ff41e68d4b0eea1dcc3ab81ef0e92461410f83350e72372206ecf71061e3c0c0b980ef1ec6017c0848f7307ee0d0c06b80dd1ebe4a44a9040dd80a63dc407780ed02123dcc06e823f04164ab211fce4f1c862d0c79540dd861e04247b983f706863d9204fc0ef1ec604247b983f70686035c04f86a70d5e45543bd80dd084607ec18383cb259a3de204fc1091ee60fdc1a180d7013e10a206ec34302123dcc1fb8362813f3c0c02f81091ee60fdc1a187750ee246b404f92c319cd027e0778f63018e089410f8f791ebe027c1e1802d2745027e0778f63043e3d7c1128f7901da393c084809f1ee502e60848f731eee0fdc1b383df1ee20c7405c8ea501da03bc7278f63044a087c21b8f791ebe1dd49668cb9013f027c1f2823f1eda390c69d40b99eee04247b983f701721aec3bd843681733ddc1b383df1ee20c7406080b91c9e03cc7b18f03044a087c7bc8f5f259a0f2c84780dd24d23cac75d93af0342503205cc3df1ee202e40848f7307ee) (ReplayFast.packedGroup 6 0x38401f86a70d5232e43a1874706660f5c75280871ac23de462e87f902de12bc8908ed88163002475d8f75011e3db42388f7700763dc404b807101623de42718d611d4a02241eb841f01fa3b62058c009011e3ddc0c280710126102c7b080b1204635a2058c03b1ee23d7c2d28f6d00123aec0388d551aae3d8c1d28c611e56066c7938cfd0e123a9431e83ff079600f4222408f8126023c7bb8f7501620e0c1dc40b180123aec01a8f7701263dd471286a90d6602c46468ea4817317847b140b18d4e482c65c80e100b60614038840b1ec23d7c15e803b010e35846b48f7922fa3d8c62e8f2702de47a2049cf7500123aec04b8f730a46024c67d8e4e812700547528f751ee6148c0748f7700763dc40048ebb07a202e47b780931eda0f3405880d681270e8c04940d7879a46aa049c015012502e603880871ac23de40c2803b1ee2105405c80d51ec2087411b8f5f1ec607ec3bc82070f463db42e18315072e1c1205cc03b00e2138c0c28f6122f9024e87a8ea4807b4a74446403b801200ec752803d008e03640498f6d07ca0e5c05c409381b20c7420780931db2035c7bb817700123aec07e803b1d4a3dd404b8d790d920efc0a884af07820f8c7b990811e05036606b8f771eea3dbc0048ebb01263b6407e803b1d4a025c084811f1ed900f606b8f770752393c01e80e11e05035e06c8f6d1e06002475d8f7501263b6407e80971af21b340b790811ee6060c06b40d98076047c752409381260bf47bb40b18e921dd468d409381623dcc7ba80970a363c0c0b980e9031e1b9c3bd80d91eda024c3fd40d981d2146c04b8173031e1b9c3bd83850ff502c601d8ea501b23ddc1f184071eea3c0c1e1851d00123aec04b8307062e0c747b68f6f08e20dec05840d987c6131c0bf8cd9005643ba01dcf0300763ddc06c82fd1db10366781803b1eee002475d80151eea03f40b7818301ae1b34958810d1eda1b7c82d915d2a75035e370810680770ea406c80091d7600ec7ba809700e2355406d81730a3a1bfc00a818f079604e43708f6d235a10047b7839b01ad036672780d90079035e2079067088a4894730406b9b063a9201ecf751ee2002475d8e4f006a025c01e86db1ee500f67ba80091d76393c01a809700e2101c06b803d088a0ddc03586a722aa0e7c0388f751eda10048f78f6e807b002475d8035012e0f2c1f183e11d4a3db41c4803c81af393c06b85151eea002475d8035012e3db41c4847118c9037e0048ebb006a025c20384091ee23e747b740d79c9e035c79580970bc2175c7b18e431ef2038c11292d11be1035e1cf800900b2159c21c835326e6363481d848281730c5c937906681270dfc0858f6e802b3dcc06f80091d7600ec04b8f7501263db41c28471041a02e435a80151e7d024e7ba8f7301be002475d803b00e2049418a813b1ee20f4c1f9809301ae1aec1bb838b0ef6393c213804d22de146c2768f768277049418a8f751ee6002475d803b012e042c09d8f770a360fdc06b8db70796393c833804d072e49ba09dc491024b3dd47b980091d7600ec7b7837f07ea035c1e98f71062e3c0c1fa80091d7600ec1bf80d707a63dc41e580df012e148c09287770dc6063c74581731db233647bb411f80123b0c004811f00a60f9418b859706b5047e7618f0682170ddc44c800902161624761835282170ddc03883e1213e042a086c0091d7603f404b8f75021a35e472781391ed9041e038917f080e041c7b18d5f023d041e0048ebb01fa05bc36b8151095e01c48bf813b1ef2025c073818f1eea416c7b680091d7603f404b8d790a3a1b247bb91550922041c7b7413b812e08e41228f6309d23daa09cc317009a0e84938410d80123aec0b793531ee603848dc813b1eee3db4248905b1ede12bc1c191f68213100487e8d78820b0f2c1e9835500a63a9204cd4a5252a1ff201fc0391c49002601f8ea5001205846aa8d571d4d023e87b8e4e807f002428a803f1eda04147278f03011e3dcc08480d9012e4d9404c86ad24ee3dda047c08f1db2057478181051c9e00fc7b6805700123dd404b810d02723dbc1c187f082730e4c96a8a4922c5043601980d91aaa355c1e580930a561adc7bb86e32371023e78181051c9e00cc06c803f1eda015c04780090a2a025c0a58e8b02ce1b8436f865119721acc9b28093079614d47ba83831ede418c2c4916282173dcc727810987163dd2082c071079d02ee7bc82251ec500fe01f80db1e0500fe7ba8071007e041476c80090a2a025c1c493650d5a1b8c7458f02807f00240388d551aae057478180bb1ede0dec01f83d91ee60f3c727913b0a563dda01fc03f012e01c401e8105879e393a05dcf03007e002428a809701760f2c04986b70dc6063c0b9810481773c0c044803f0012145404b80710212024c35886b70e861b8c0c780bb02e605c47bb8f6b082a47147048d611ee245f41d8410987ae4d5c7b8403da6ca03646e04009807a00241bb809702123a941d287f11c9d042601e8d551aae20ba083c40323c504162488f7681bb087406a403d9ee63dd409c8071079e393c7b98f03020a3ddc01e8f6d00120ddc04c81071d490266074809700664d9435486ad0d661b8c04980991d160f2c06e41079c9e04147bb8f751ee6025c0ad8ed902de08ec3718491216e3dba082cf751ee6002403883cf1c9e))) (q (ReplayFast.packedGroup 6 0x261a0cdc6570336001c04b419b939a43a43f287c50f62185c4c389cb032f16bc1524195806e54fc1b5411984de1df40d98537023106364718097832a025c558818d16120ae414d819719ee071469788a2831b06345c982c1148a25e45b189e4812f2e4c1638097161206b438b826f0366066c392872f055e07d43a28a448337066c5c941ad84ee1c8c0d8419b835a065204bc195012e2e4c403880d21a21cbc3a0826f2072066c9134097972633842708fd51706025c5de41b1832a2e4c55881ad938e217c2c78b8c832f06cc14d89c70b1e291413080fb0e8a43d472b419597262e4492f81b3032a2c24522826106ba013a0cacb931722185c31d87ef0e82497c0d990a5032e489a0c6cb93031a2c2416081951722185c92f90a50d3e066e0d9819783ea0924a968a44832b29145c9818d16120b044bc82bb16be4bb49e6418d948a0adc0c688a30c8a2de426c8b5f0323029471f418d948a2e445c986170c76497c91d87e5036604443978071009d05eea688aea82ef16240bb859515d60f744fe81d12552188415e827d0e4a43440bd90931d2505ee8388f8511c505de2cb8637056e29220b4c2bd29ed024e3c08793012505462d887ac829b114431c413fa3ae01ec6cc8a268277184c32282ee82730f240d24125837227ca08fc1b911ed046675f82b4821b172c713850d271d042e7f68f0d1cd63fa409e81068213165467a41078cde25f2082d0610ed2292a07ec8b5113613640d240e98a9215a2070c6351c1d037e2c7849481bb4a244c140dba7322a2206cc3c91a59035e5c589088177223408140b9a17654cc8b540b1a17619d42f289d32399029e95190a708aa10ac762409983a2002204bc58f08b2189c2cd82c48127112448c408f8fd643140d987e50e5e01c615d80a502d21a9201fc071007e2f62038c9df0372033c9a78bdc80d70a6c67b4043a06e4b1c109403b80762c8c5ee8bdf019e010c5f092e3214a011e2cf8f5c8087011c5ee803b16462f7c450804328e616c45d190bb0b1219d4a3f8bdb057a0b6430c869f22d64f1a021cbdf019e48fc30c8bdb0b12010a023c03b16462f7c06785b51eba2f84023923f0c32171c5ed40479eba2f843178bdd14c251cc30885890cea2f6c30c922d0c76111c3f287ef0aaa43443a082bb222209bc0d9821280872f64a0e89de807f2a34530403b97be2984067803d17c24b8c01d8a60807b0b44954403b951a51ca00ac9c5093a2702009c67920aa2d541de8bcd057211dc84e81b1277625fa004c0091e05002e20c8fe28013025c0058173007a3dcc074851f031e1b84021800b007a3dcc00a8ea5007e3db403880470796014c053801309c200ec7b88009062a041471e91212581011e01e800b1ee6147c074803b1ee20ff40b98097084e525c0c74043807a3dcc7b7804306fe3dd2021c03b1ee20c3c8d6803d2a7a3dca01fc013007a0054752800b1ee6147c01d8f71012e02644894013801600f47b9851f01d200ec7b883fd00123aec1bb80131eda010c18583cd08461dd43a4919d1ee9004e01f8f6f06ee00f40058f730a3e05cc0048ebb072e3dd40098e4e807f0ddc01e800b1ee605cc01d8f71012e0c3c7ba953d0eaa1b8c11d403d80763dc40238f6d0016002475d8f75011e3b6401e84af224100f60238f6d00163dd40048ebb08e2147404b80930f1600f41bb84ac807b3dd4049878b00123aec01d8f710016011c7b6808507fa05cc035803f1c9e11c428e830b012e01c46aa8d5709d612b43cf837b230a3dbc1d783cb07ae00f2049c03b1ee2002c3ce84ea807b1b9401e8ea4811f03f425b92b124ce4702035c5e10bae02ea023d0f71c9e011c76c808902f63dd4070805b00763dc400583fd02e6021404b80710a3a037c06e8da8808f393c07080091d76016c01d8f7100160ff40b98085012e12dc2ee91c10db20efc38a86dd031a092c05c4013806a07da005cf7700763dc400583fb0771002e7bb800b1ef201c40478f6b002601ac0238229030633fa035cf7700be0ee2009c0e901ce004a023c00b1ef2023c7b58f7502e200ec7b880850ec21b7404b84e90476004e7b185db1ee5002e0058ea500123aec06d808f1ed608c40b88f7700763dc404284911ede017c93986b31a19002e0058f6d1eee01c46aa8d5700260ddc1e88f73081607341f380468027023c7b5823102e23dd401d8f71010a002475d80131c9e016c01a80e1222e3892009c00b1eda023c7b582311eea3ddc0388d551aae12447b7805f00263dcc20581cd07ce0e84023c2bb0a561112009c17100763dc404280971ae9002e0478f6b046205c47ba803b1ee202140048ebb012e0ca4238803f1c9e004c005805f1ede01ac752804701260f347b984870736221a049c03b1ee20c2c0048ebb0086025c199874b0d1a0462035c3d7083d004e01d8f71010a3dd40478f6b02e208c401f8e4f00123aec00980471d4a036c1eb94c724e5011e1bb90f4802700ec7b880851eea023c7b58171046200fc727801301d2036c0358f72802700ec7b8808502e208c401f8e4f0616002475d84710086025c8d892731bca1b343a491c90dba0ccc1e583d71d4a011c2748d791ec6004c7de82531ebd00fe02d838901c2445c01f408f9eea3ddc01d8f7100123aec03881850126102c7b08f5f011e3db40218471061602c4727805b0712) (q (ReplayFast.packedGroup 6 0x18bc096812f227a175c33a86430c2219a4245860d12421594721801483870bec07880f70cea18bc32186110c16182413585690bae1dbc5b89003064e3fac0b140218cea16242cb943f06ea00b40108f8d0a9215a40e182bb0c86487a122c0fd05f6027407e90bb2a6645ac17d943f0c2243742b1833d1672374207ec0fd048a1fdc429424581fa134c12288970772218490981111e1e210a1dcc0fd048a162444b8597010e00941dc803f114a222430c84a51de620fc0d98e208773112491687f7109909162ca8643264a215a07ec4d3018250fc2cb8445048a16542c483b901fa2204462889d112214a40968818877342ec012858903c2165404692c920e2176487082b5118a22ec46d889d112220c41d584211ead091657382bb20b903f612282b5036648fc30c80fc876333146638654875f18c422d43a1a336040c1d0872a8207053c08143a1829e48e422b81668737447c91443978b162872029c35900a6086a048c07b00f2031c04842818c421c8c140429f8cfe183c3e4846b20aa3fdc86385f905720a7c555861501290e4e7758c5486fb27bc05ec0bd12d90da66f98f8a86cf256451a838907063dfa1aac355205a409c1be8e9c86ab0d5481083831d0d0d561bd83891d1d0d2e0848b6286872c049b185b317750d062298efb1d02134211cc2391ca50cee2289476866b1764853823704b10ccea3882c323fe07a45b5432182a6466c2434319865e1e22185c115215d0c1e99f8ae885ff3c741e142fba87e54cc3b242ef8c220aec33a940680c70a2c031867d0aa6163c48581c1038a2e2c8d489111caa187443888a305de24b42f08439120253ec1a9832d1c8e24c47a842ef9216154c44c90ed0ec6375c48293ab1a06151c4818449118d018e177867d0aa653ec33e8439067638c409f84e10986018ca7642ef8c1e154c15d929d05de10e4052921b266e05aa177c2bb0aa60a2c4a283531dd63112172c1b904ea492c23d871e85170a2c49f42d9a0b20694324824903661cdc5188212858b165404b428b8516025c68081c085171654145429183720702145c94105160a441ea809712860a962d792e285232a3447f428b8516042400380cf22e623fa145c941012e2d440e04267894e128401f41c1838223e412f8d8b11c1070612f829104ce23c4152828b11d2163c47a88f3058a23bc26a88ed038253ac47242c58b6e10e4718869d09c24ed2145c25f0cf60a94148826709b223b432288d70986044406b828a854b23d414888eb04ce23c412f860f019e19f426b88ed0c8a415c06b933e84bf23dc148864704ce23c447a853b254a06cc06b825f11f2185c87493c10fca1f8c19487c5227e16ac613425f84ce23c4148864711ee4a9406b88f504be2a7c12f8643052223b426a82bb11de19dca93425f852223ac06784d704bd0a4613388f1052223a42d982a505b20b1447b8e6f23524b8c47c42d984ce23c414888e90b660b1447b92e311f245cc06b8658858b166c13388f1052223a400a832d05890a961338291054a19ec2cd94fb052223a413388f1054a166c00a85b30ab223aa162d3b711e90a9647b829104ce23c447485b3259623e40d280d70c8619d426188eb184e32ca145c275223e099c47885b30ac2234c196828a85370b044bc429184ce23c447a85af0522035c0d2429184ce23c421888f4851723cc2c9801484cf2a34470425f89ee23b2103c645141507f626c820681a303440fe425389ae0a2a122c895019d08fe18e840f265e1ffa11dc64d0baa12e492c8a8d039108c60e78a16815b00dc05642298b5e10ca106ca8d09f103fe15d80fe840f16c41ed41fd81a6555a0fbc377155106b6060948482770a7c25e4015802a07dc4734015835a26b409d801502320a7464481fc83ef06b44d68015023207dc70e81fc83ef06b44d68015138a07dc0fec2c1139d07de0d689ad0276046431388230c8619cc1ea852713823c1468141ad8276431c08c413b823204ec4d6867f1336005415e8823035a273c85381b1a82e24e20d6c2c7002904ee4cd82bf002b046400a88e725a626b485a89c10b2a163c04b89c915c226fc4bc8986802b06c44e28119002a04ec4e084510906431c08894611359005609a8119002a07dc99e89cf036227144cd8ef120de38dc0d641f7826a04ec4e084511a22120a09dc1b103fa271200ac99b036204ec4e08015022a07dc2838e9683ef13844e790b3217d04ee10381f7026a06c44e281190c4e340c2288483022251dca30831509da26b42c4862507aa04ec8e9420783ee0614069850f05c907f608a9461135a046433f82b90c1e411ca0389c283ef04d40d881190c4e122c24894770906270400a8ec8836304640d889ad05724b4c77581f702324b540d889ad25a607ee15c86148363046470e89cf0362239c7e98fd51336138483741b183620aec4c341b1823204d472a81b103ef1afc45141cd822a3aba0d8c2e702324b5409a8287054106b627289c2823306c40d98119137e272c2d889cd035a06920d8c1191396273415a83d5012e273c29d861721d24f043f287e3065244fc7e541ad8cb2025c26e81091389066e0848096823304644e2819b139e04241ea41198a2a27340d881ad0b120d2c4e486190c761f943f190d1280604620d6c9c5012e174c0d684a9025a239a0d8c9cd138a270424d81ad8b1a) (ReplayFast.packedGroup 6 0x3f0a14bc08101060a1c76e407d80fa429c142823f04d60a5c31186430c1e5534166930f04da41da166d54d214e188c321860f0106020476e8283261d01f6142823f04d60a5c99a8f1d0c46190c307807d030a141c80c930d20ee02745c7826c852f19cc31181f8850b19cc311823f03f209ac1428f1d052e131c0bf8336852f01fc041933d1e9605f416d8245848a4a7c754426b847e19cc3118081010a020c13581f91dc509ae11f826b050b19cc321860f02be1952135c6730c46021403f808303f23ab2122c07f01060a74754415d82ba08fe0e494e4840f4c5c99d90ee8393200c66e415d8cfa021403f808302ba337440e8c911b1244d4a8e853282bb06bc451815d1faa13847e980810106387441b8859106a187c552415d901e072441e92250cfa3b0c681816102ba14d482d8ea0835f0a7c46c81af1196381471a87cc835f04240d741c38102020c85841af810a02040d7829f1172070c454879b1bdd070e14f8207035e070c14f88b9010202143cd8e94840f2b3446f41c9822a3ada0e1c29f118506be0d782b90cfe183ca0341af8c8a236471987330f86381490888ca83570ae433c8700829b21cc44184f710ed04ce0398a7a824348544ed411b86520cc46818a5e82174e5c28b90d481fb184c4a98dca81db0b3449e402f805e0aec0b284510576012c85a802f170e03b4085811101fa45cc01586132a8e533c154801902360b745538fdb1cce0e2c6a08fd882370a2c5878b9f17122a5c55b40ed80ea03b40b3410ba16a00ac22886450bf22aac688809481fb42d48b9804b0056114430986271d860a7ca3b94e50c0a0b7411f8094805f3b0c08d90b5009600ac07e802f04c63d1c15081d9052d00be761815b0576086c090811b011203dc017821701fa00ac792810b0cf6012c5248ac88217130c103809481fb4bc43418261261502be15d943f01f9012e057804b2a8d03de93f821a815f0aec02594cf0b3602bc6818347216a00ac228848322e6044400c8b4912ea2bcc60c8a97186502be2cd8d3d08a203dc085848302222c1c057410b91ae42d4015811b026503de015801881172bcc60c8c0511aa30ca025d0b50056190c69e86451a064ff404a89230bf211442418e771bae0cea015c451011603dc85a802b1a7a340c19c810b0c8a0f1c04a80590c6a04bc19e8287009500ae13583650056042e309863501ee11440d1826b27a60722015d0b501ee042c0a680f7216a11441358bf903b200aca088285279e1212015c0f7216a1144085808b04d606ac0158bf9005a180431a82bb0b0e17649d18dd5042e12147408326835711449e986010c26053405f932f1cc609120a6c6010c6a031c7d681d905121722085c45106e2120422880f727a609ac1ab8451216a18d415d8483025e0e8419e40f7a16a09ac045863508a2184c085814d22e603da0a6c025010e1544a92860c81ef042c07b8d03067211441a48ec3023605340e186350c2600bc0d78ff303560aac5b481d8835f114407b83491a060ce4761811b005e053469e86350c260ee48c3813106da4d5c1b581af1c5654b21dcc0f71a7a340c98d845106920ce4761811b005e05340e1808b0c6a184c098836b035e18d470792612a590dae19e80951f3e0f3a0a6c61306d618d407b808b08a2042c135900d0aa205340d7874486d718d422884830902046c74983cf0679042e07b8d3d0116114430994d9025e042c3008645090650147318095064e44041e7410b81ee1144309901f029a09ac44f40f781ee070c13b82bb08a2042c242836b0772086c3d0841a877309dc1b591d708350dae17382610426086c93691d713de21c4621836b044245248f0908a82170aec0858213052f0aec2ef952682170ee4045900d0af61144309901f0386320431a810b052d0ee613583658386167207bc2bb21c609ac045863508a2184c0978d0300ae03dc19e8caf06ae00bc0d786a4867b1914193831725050c9e0ec913d01290a3e5898955070e2aea135cfcd0576070c524424583b2440403b41c39a06022ca72864b0c02191463e81c3014a38e20e1c4510c264ff473141bf84e21c7485787b510b9022e0458d0282174aa415540afa7da42ba045c6050576228c057826904d6042c043802f0c0a3bfc19c83150c1218d415d861309861674369808a821709a415d870d0ace09a415d870d039202be13482bb015d04162d989e481fb38ac10d40f7a3ae39a403a4021848a50fc07b9413117a03dca9990bb287e159c07f80f7048a159c15a824501ee165407e86430c22158c22e8eff28124fb419480210cea165c317931114fe292c6128c970c16461c2708a69093220543a78421176503de2ca80fd020a04bc010943f048a06fc2cb812d17f242ec2c481c301ee54cc0858326837f18bc308854d1ffe327c14781be864f03f42cb8365036609142c48643117a0c9c19e8633147a0ee40678dba8773114424281210d790cf62a494e2864f0d949f681a510162d92085c2871f120aaa082d0bb01fa16240e180f700420914a99943f0cea165c15a85690b2a181c2a483c3064e22f407f8f1f230e199c2f28d81025a04bc89e8953020a00241b2810b1fce3c4c1848f42864f18bca1f85690c12165485d8589038654cc7c48e0e83870784881854a81ef03dc2eb947e81ef03f412280210b2e070c17d80f701ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6491184a90b2e04b44b0411b83f22b74a0e811b22e6033c91f92b3039222ba0fcd2db0c761f94868826f0366006456e811b0c5e42ec28188930a0246ea0efc1df07aa34f43fb8ed1019e29b452f849b256651f453741df8b2e2a3452041c9893645cc4ee411b94e629440e4811b0bcd072629d84dd248e22bc16f41a18fde4e1a0aec15d0392304a0aeca7702ba301c0d0859717010576932815d24122f5c0158ae2834306844fa81c9182618fc3f290d103be485460341df83920ddc00341db83a2432c0dc94248393165460389f503721654603826f0e3a1ed49158c108387062408a81af0da24f920d7c115226506860d081c31826127c0d741c383421654603815d035f42d45eb41a186ee259c9e884ab094e2f5c6098bff053e4b54150802b14ed05764fa815d0372304c0d08ed129aa2ffa0d0cb81093e488a0aec59b17020cbc4fa92150e3a1ed42c79529181904de18e83250b0d047e09b84c4820f0a242c240a9982a27dc0e88ae48127102c7324083986613dc60c407d821233aa008c093129a01f44b7897d015225d429d811f130200444b2810703be13742d887f51d8e41443c885e91d2a0ab490240118022020c49992f1121d024e08f80930022020c499868300fa25bc4be85af0a7653ac82a896509aa1f5c139890f03661daa08fc08312662b34008c90f151a25d4041893304c2047c3dc8721002205360fa90932a5900464ba811f0f5e479c041893300220ea40a68107267241320a6c261057202941ae83ed01ee4c0208fc0831266098400883a912b625f4362894d014a0d7487583ec8023047c0fa890f12b625f412f8a8d12ea37ec0dc87c70f6633bc96e80111281047e0418933121e047c0d98744823f243c546897d12ea16bc03e80d3819e069205bc5b3034901f6041893300fa02d621c956880fb042403e408392fa02a44ba808312ca02d44b784d5121e10c403e40b5921e0aec041868108ee02d44a68439014a53b46ee850110d2260205ac97d015225d429d85af121e020c4b28f930f6600bc56c895a81533c54487408381062604054897505de243a054c083130213dc4b780a9129a13742d9811f034902a60418981015245cc48740a9815225f2059c77d22a2413c38b855704dd02a6041898109ee033c2d786490e421cdc0d282710366243c038c11100e1020e160890f010625e44a640838cae020c2d9809391c625d2041c90f010a137c041861312b5021616089e4810713744b782bb1cc102061308b4f25cd01fe04985750f4e397203ec94d12ea25f403f807d12b501fe017890e80fb047c8cf401186520cc49d3894c8007000c03e814d05ce00640088e050f8e1f9c3d990e90c7e3fec1948d0300fe46a445584a3025a206a03fc0850106033c96b401180fa01fc42888c1002206bc31f401180fa053417380190936004203fc07d1d821f9487491a911b9004601588a68007004400188e311910046001807d00221f1c3f390e90c76233c30c8206802301f40018011109601fc0ae88ce80ff01f431b8bec8023021404185ad119e2a3442c400f82120082001c1af00fa053417380190c7618fc30c884b2352000c31b92f5025a246c1a89346800701f40a682e7003202040418003001e44841448edc801f01f431d8619224201f40a682e7003209dc00780b50102021403f80831d3e3b8c76b8935211e481c0ed8edf1dc23b9468f86f88007448493681a100fa053417380190c761864425827700220804a4d8003211e4c6498e4003801e000c05a8081010a3a8476a8edb0412076c77486f103d21ba2008c07d029a0b9c00c863b0c32212c05480b7016602d4040808501a60b5c11985d10ce2072476a8ee91db607a400884911ded068603e863b0c32212c0e181a124da3c448ab93a30416034c8908ea10393423c991931c838719d403e863b0c32212c3218081010a01fc04185cf2242337c74f8ee3042243e493c414d838607e403e814d040608fc03e81af21d207e40a688cf29ea072211fc1b900fa06bc874814d106600f440f41f9835e07e403e42078b12212a101c157035e218c30d863b00f907e62c481c9a70e212a0aec1af21d105360ae810910f61a0428a807d0102021443e8e05106e1f1c3e581c909861f9c3cc886d21d237bc0a6415d90ee05740d7cec10fc9057603e815d0c7e204c24d90b510d90576a44807d80fa215403e8e330e661f0c54688cb1c0a236203ec1af02ba01f20afc115152d01f6101815f03f201f411f80810106081c14e88591df21cbc39e90cf108a062440742078102021403f8dc51d620914776415f80fa07e410382dd1cfa0204042807f04d6219415f82b11dea3acc399815f0f8619ec90f88cf1c0a2372135c07d03f2081c16e8e7d0102021403f82c11dea0914759420781020214441887710b60b1c37787350e6e1e644068e95217e3d6c43941f983f2080e11f883683f3081c0fc84e10102020c1358aa483f307e410181c9048b057c451420383f2080c103807d00fe020c1428eab048a0b72142c23f058220da103c07d047e2162101c1f9047e183c40e82070992189ca5341f9847e07e4100820301a600b47e141f98102020c773823f108a02040419335047e41a40fc8ee484d718742c7884a83f3147c767407d847e183c32186230ce609ac78e828500fa4cf40fc82970e36) (q (ReplayFast.packedGroup 6 0x4161ea8a4b06622c3c468810512f22d92082c3d511a22c3c04b8a4b041a2dfc26c81048663292c1308681012e08345bf833900fa2d9426c83308673292c5a791f0866f003c003420d949608345b286450576292419b80970b660cc619881a4866f2d946d984dd299e2e22106c33703162e6c04b85af11220aec8e1802b20620294715821b041a06cc0694337800e2a341ea433183720462193c09b17ce362c5314263801e0342127c5d3019e1c2a04dc09b01a106fe24f81be83f30aec89480fe839311bc5a341b18576533412740ffa1760aec07f409b825a026a0aac5af021f3144137409b82661f9404d810f001e033c3d6940b288624242d7890c821f42ec15d905d01ff0beca1f953304c607e204dc0d102661f9408790bb0a0618b428081090c860aec07f929d2252001406a925701364a02087c4f709fa445440b8ae70f5903e62a285430dda09aa068c0190027347433c8b1101a21bdc00981c90572426c04e91b681a318b407c810f064e013c0aa81b101a1043e33c840d021e41d2068c2d301a2455ca658ec4864f004caaa91b51e1d03e6954815501f2031c71392e685c3083c02742d185720b844374155857244a207ccfa11d8a026c07c82b90cf20c1431b8155028e05aa0d8cacd13ce4b2416882b90cf245340d84053a762014a136cec3253106ae33c866b08aa3b120aac2b90cf2464a087c89f1f41004e28380130296457c19840138c5a004c33c866d264205548af810e82ab104c653410f857a3b1465281111961004e27b81ab2146055c0098a5908b2132c872833102aa468460b810f2366104c49c8a79078619949b7826d1f022b3c06794368027428c0d58459077a0ae487286790026519c23b94a1271e044404e816a8027428c0ab81ab08b2132c1dd83bd0572439427b86790c8632d423b80cf271e02742848013247e0c9c4fd43318cf2133422184cf0bfa117c209866d0786426c7624327a5ea305a192c13315a10c8647190710c860984341830d22e63e142cb932520ea532c6409157179d0a5e8b980e8845b4ca4670840505861d0439086a305d60bb4137909501ce05cc14b40659c8a07ca010c325164a16540108019165500861168065064a0084592422d945a0c9c5958b2d1742019401f8b2d045a13945908645064e2cac1928b25264a0ad2116c32716562cb4190822d25d10c9e2ca8b25064b2ca42d78065019e0c8459389b120f64d720e5d25d026501964d88065165604245928321220e2c9a032c1cb02122c944d88321064a3f4c5938a9b03a206e4310853910d60c740ed90cb165a019437d87250f7607c4855942f044a0b2c2df823e864b28b42cd8e55125226c4581806702122c941908b270c1e06e4193832506620dec70b95288663312494e4325821222641988ac9062a0c92198c75909da14ba193cc5525390c969d589a31c8d0c862c48b25064a163c59581330fca4344190826e864b162459285d30b1e2caa190c1b913610c7629c862121961c943dd90ab289e50ba0e5c59b160506060c094168347042433a802111f503a668e8109004200642ca88570346072c19f80e8839718b42288109004216242cb943f06ea3b0c85a94768347114431686430c22068c6f0831d0396121218ec0550c865002186c2d30b9a1b02177d23d02650b7e69e86f6837f129401f413382661b2c177831d037e43a416f8133021218fc186807327660c845b38b9d27022dd2190c49f17562fcc58d93b6863b06fc09981090c7e43a404b84ab025a25da177c59105bf06fc0998ed10c76186431f90e91732127c5f7802b151d06fe8d48133826606fc015863f0c7618648748a81094a29342c88a8e837f18fc31d861921d218dca188591184104ce31f863b0c32008409980cf037e00fc24f83d50b22305460e8c8f13f106fe06780210c7e18ec30c90e90c6e126c2528b750b22005c4f18c8f17d504ce010863f08a200ac09984a509520f5469e90b51a06120c2a38329022253f40df41338056008431d8619026629e2001c0031afd08ae001822a815b000c05642db8006171216bc0031b0d0b56001916c8593000c16442cd8006349a14bc00322610a16001868684af000c12b427380061b1a135c0030d2d097e001868e848b000c88c423f800645ea119c003223508667188d6123e1010e9628042842328bca288a6c807b084432b8d8b04322634a3c8553038a00f41bb8c89053a241403383191c9a0c8452f42198cae00f4644829d120a129c8d48a6c8423195c6c5898d28f2154c0e282110a7200f42c78e231436432c31081db03a21eec2bb83831e6508462c78d8b14e108265d691a0840f0b54954420382fa05fc99e4201830208620fcc0ff013612ea0efc4451fde4c120b4d21513b9046e14f8f8e807b057401e811b07aa166c2c88c0f180a0f744f985af27e9046e2cb8d9116fd00f631b811b02d2077c2c48b7b0c32290408c93870fc61c8c01e8aad03a253cc13e41df8236165c0b441c9a1ca3e120b4c3d502d2072441388b12a1e22da0b4c9e702ae27b456d92350fc61c8c5378591255205a460041c98cf2072416881b12591072631b95448237077c08d83d516b60ad408481b316ee13740d285b116f9046e81e811b039206cc15a8baf17ee4fcc60185b1247e18642c88c00839309bc39087ef039222bc31d41c98236) (ReplayFast.packedGroup 6 0x714564813d814a1d9a095c38b002a000c2f786130bea125c09e8d97024e52dc0808f8b007204ac696413d8006193c329860f05561f44153412f80060e2c32785e50bde183c30985f51b6204f46e78497054e02840838277025e334c6b78f8b032a351209ec38b002a164409e8dcf026a000c6d8864f02860a646698495006a01a46b7413d8c1e356c6e740178006183c17380171b62373c15182871a320ba46f1401785ce193c296860f0a3605ec3ba877719721b8c0c6838b002a164400b8135027a257200bc38b0c2600fc06786110c1e01bc9c294a51fae09d417287211832068400b418d98b64f740a18c47188205cc9a9417b8a360fdc30886130852109c1bb838b070a0f2ca1a4171813648240ea832521a6139a098c13102e2312c0f68d2082e307bcaa141318006315c69481eb1aa1037600186110ca6067c06e412b83de4632091c00318ae0e246cf4105802a184c0df946a81e702846614045808a36d2072cc6318ce312c1848c4e808b000c6cf8da31a520c246a84005800a318c0228c4a81bb01440e2409780b2000c30886530c2607145648da506b60f9c07b4005807200dc69a400381ba000c2f980e501e6025c00280dd026204b400186110c9e183c309837306de124400a82610a6207142f0909d12a620849f582311ad503ce002812d0006193c307861301e60dbc24890610a62254c63940f381ba000c2f980e58bb24c7206ec0050512037409a80970c1e039425e80fc81cb164400140dd800a073c04b82490c22183c09680dd0022070437e813281bb098406b40d98c22183c0e280d8800b025c00185f3000a097413290e51f0a16442ec85e101e6037498e837301ca035206ec09705e6005430881c50006184c9208d130b06007c0168359051e288c06e82c701b503ce0018591002a025c3088005038a183c3098d2d0792055c531849f1b95025e04b800516da183c15186110c26071469683c903ba037404d82e301b60b0c6dc409796da17bc2fb860f012e08dc11a8e0e812f001478d902b1b0204b430881c50c1e025a05dc613120d000e00180f3000a194c30985e10f420f3c09381450daa0fbc05d40e58ca6183c0958131054e3762001c1050006183c0028611038a025e21293dd0556035c682813d1b95000e002860f04ca000c00988571f09000e30781050c2200140e2800300220f246258cf9027a350a001c005012e183c30881c504921bdc1e58123189634841a28d2d00b617642ce80e505e635241bb8cf91a6208bc0014123800a184406d844f020a001430880d70c2e44ba001c17100050416308860f0b3a18440028105038a04b487282651f0a025c124860f1da2048c1e48d21068a350c412817a824717642f08ed10c2200140e281350c26055c09181e103ca063467641e58c22348467c85230151078630886131ace02a40c6c49b14c5048e30881c51c3e372c6a18d6b18e638b407283f905e603740f580db006e08bc16a82cb1bbd04160968097000a09242f0810480af015c6794119989e319c2b88c7a820b18443078613038a0a8c9f880091b8e34b41e480dd006e07ac0ee92a101361a548ff80da812f08d40f281e1003e00a41448613024e04b4091406b814a19141134015820a0a7c162809700d62c2c160806b161606345b78015020a04645598fd305160454658814b025e291c15d945a823301ac5858097002a04147ea84e10231063600a809700d60b0452382bb12f206341a582d8831b01ac08280150cfa130c4bc864525bd025e0358105058a36445cc4015831a01ac0828015058a431c5854015866e063403581050b2a19ec1ea80971f8e005490a828b21a2062439e90cf0b1e2e6219bc06b020a163c5c2407f89ca01fa198c4e506990636082858f03190b162c78104831b0634017806b148d06360358ab3067a025c19b8b9916de063400a422d8f5a1924403822c831b01ac0dc938d17290466199801480d70b1408c83310ad6041415d818d0b2a025c00a806b06a21f54a11886916c50d4608c818d00d604142ca8097002a0b1430e83310372323c0658b0c80d701ac082418d82320aec2b58015008606340e8837d114604120c6c33706622ad4647818c858b04141628337173a0cc42d787dd0f6a4d7400a434d8892404a08cc1050b2a0cdc198809702320054526861d020a508c0dc8adf28be0d2450a8351069a032a1a8c1b90fbe29321a6c5b5020a19ec12491f114860b040828fc7069a0a2c8bc873d21790d360828fc7051604547618a3e869306e437943478e4e3b2a19fc7251d95046608c8a28867b165408243379b220412198c1050b2a025c00a864727e9066e26f830a82330a7c082c105066204640cd85530ba604cc3f287ad0d962d8a08cc105066e046404b433782120cc61988097066e041404b80d1000d0cc608285d302661f9c19e83310fae51a419dc33b0ba50cc60678553067e469ca758330867f033c082802b0ba50cf608285d302661f942a98b630f5a033c03991a316c104665a8811886770eb4099425782e2095a19cc44909ca338c9434331812e0f540828839149a28a4106c6170455062e1608ac4820b292c0828a8d031504160828a8d149504161068b7f012e04145c484d50c06292c10683d5173e041415d8b8916fe22440528869161e1a0c1308f3101ee0a2c823834d16e5))) (q (ReplayFast.packedGroup 6 0x5c001864f0bca10642da80250c22194c3078613013649e456493190262084c5028a0d0792223a002c01705fa0014029803300ae0e9a002c053006600a40028025026200b400b808900ae0ddc00184410126175c10e92ff008900a60298029005a00941bb80030c22194c93a92810062015402884b5197d00ce0298029073e18443098037004a04c4194802903ea014c2c880170006193c309839f0bca16d420c803301361a22016c029004a07d40298591002e000c308864f0c2600b4194839f0bca16d420c8689013600cc0988037959249d41f58766806718443078a0d20522812016c0530c1e015c012859118d60ddc00b861318c600b409880e518f610642eb868907d231bc04d83cd13b100b602b8c670006315c308865324ea30f49408d7d07ae015435a8c410e9246ac6394029802e014c02b80250b220ddc00180290b6a002c0168c5718ce313c6358c5f00be08841fd80330bae00e46378c63013e0f3412b8c468067005c27080030ca6312c109805a805b00b4019803680a3000c0798dae8067022400b80530882024c10e843502b210f4012837700061844329860f0c26025c028813100664bfc4c7898b132e126c6d74037805a194c0298591002e00a400585b509c2000c01c8213006e016c6944037806601b402c4033806a00cc01b8c8702b632ea036c2210006194c10980250262014c282859106ee005c270860f0c2601b4353916500b605c44cb4059804a04c402983771ab2088c690803725fd00e632980030c22184c02c8ac9038a04f4940402d80a6015c1d385d70053005c0bf808900a6015c012859106ee000c327860f0c2617941cf84410126091c014809b23b60b4ca3793f1054600e46cb84b5001100a602980030c9e179421e8017081600941bb8513095e00a4050802d1aee364c6a680bb88061a62016c0530006193c2f2839f004a00b46f68da71c3638546b181ed1925028602b8e07283e31a46df402d8006193c2f28053073e00941bb830f23b21d4493d91850d5e1fe46da8dfd1ae600e475a4029804a015c6338c6b18a631ec08c85a50769009602b805306ee005c050840b088210f40148c67004a0324016817f01263ea48fa8513048631ac62984af18f60c4c8ec402d80a6028421a80dd26b600b42c880bb03c5037601280570052319c0018c5700a6028421e801708160ddc2f88c6b06060fec187816d030a0d8c62f8c47235a088c07383c4819317c4044808d01920c0a014c029004b02ec02980a1088217bc32781810b22079c012887f085d00a605d8053014210d421e8441002e102c02b8377000617bc329864f0c1e17d40c19263048216440f18043003e00a478494bf026a41d43f882a319290366308860f154e174c63f40bb8006194c02985911fe6037410980a1087a04b41448dcb01760362050c053002e138400186530c9e17942c881870b6a12547f9821300b60a24696405b8c22183c30983c90136016a034c2a31b71016e97480da80af124400b4053802e12440348053002a015c1c1838b00b610e4701406980a6005402b8383002e0284309860f12a6124466681431b7d015e0298057020e0284620814318b5015e02980150006193c2f28c6f06fe0e14633857d18c5014e639801709220054308861300ae014a02dc0150c22184c029c35300a5015e00a80531c0e18443098879002a0e041e580170006387c6d7843907c20f9c0718e15195200cc02b8c85095e335c90b40578bae005c20585ef035602e495040178bde17d400b849680a713d41c483831bd1005e32785310246005c07580fd00a6175c02b812b0812016c308860f08e9016e00a860f0c260dd42b5858300b60e244a980a10286332a02dc0e300b6183c6fa8d6b1c5a00e416d8ddf050e0a9c151813505ce01a2029c0fd01d6005c00186110ca6184c1a983e720c60c544fd93b100a605240828ca919a2047c68b412381fa005407580170006184432986131b5e0e0c0918da306a60c5421c8053020905262c18130825738a407e801501d6005c308861307120e0c6fc8e0b06a60f9c204950d23f20f2c21c8cad026204aa07ec5ef0bea125c1cc801680af005c02b83990319015e00a80eb0c22193c30786131b9614c41c4838301fa36f46df8057029104ae13386aa81d7005c0758c73020f000c329860f0c260284620810128b23e2c10d868b03ee10f400a40eb98b6050c9fb401781d6005c63940eb802e000c32785e50bde17d428280eb1c3e04ac001860f002a06341ca8daf1c52372c6fa83f7054e041c01c82871ad605e46ef418d8bde17d424b417b83da0b5a0bcc179044607b4166412f800635640f68d9a81d7005c70f8003025a141400b812f254203aca95412f8006193c2f280170bde17d4095c3871bea15f424b40eb9c520fdc09a8143255e334421492951fad027e00180ea802f000c04f801701d714140758c56813f027c0508cce813f0404309812b1ce6027a095c1431b8d027e00186110ca6183c3098f8b28b2371c69f83ef04360aac02783c8802f193c296860f0c26005c63b83f70a3605ec3bb86e3031a02846208101025639cc4a9945918c60ddc04f8c3c8257000c0a1952a802f005c1c5812f0a3605ec3ba877719721b8c0958135294a4e149b28fd7032a064c0a18cb6832705cc0c941958c22184c6de8d2d192a) (q (ReplayFast.packedGroup 6 0x2cc40198023004200c44d94023805200b400b8b31007a05740118a9d00920054012841d20be2cbc33d82c705ba12642c780df13663eec7be4033805a005c5988017005a26cc00b802d1256012400a806700462a7401481db0b1e2cca012c02d002e2cc44d9803312560094024801500ce00b400b8021065e12841c8875b0f623fec59a40338092005400b802d136600a40118a9d00620084197858f16660744a9482810f5d00c60118017005a2a740148e130b1e111c39d8b32804b0094016c29f0051008e014829f0046009600b802f145d008e01480171366012400a80231256008425080250065008e3148028802f00b400b8029004600f40ae94790de500b60148023007a057400b82c304ee0b9ca7282dd0b3602f435f40178052005c3148017004642d44d081b9005a2af448b80b6805b00a4011803d02ba0b044bc8a1a8047005c85a8053005a2fdc5e8803100460b0c32b827705ce00a44f68a6f0576166c2c780151802010c24c81d105ba3df2016c031004600a47ea84e1066627b2011c15d005216545378d8b0051005e0288017005200e40228055005e008c0168069007e166c00a89eb04ce0092016c02d15b501a602a802f00d2005c0c4805103722c7a034c017031201440e689dc80b30b0c0d44057894e005202ac04505ce08445368039002e00a4537859b002a51e40e284a71e01011601c8045002e00a4537859b002a51e40e2898d00ce395472684a114be4f6c53940458092005400b8045005a00a415d802f11460e4c2508bd31a022772022c02905ce3e6201cca8d0052011433e80170aa600b40288a1b00aa297c01c933080ab00a42cc8396808b005c2a9802d00a2015450d8a6d008a3dec54b40558aa60144018802f004500c6016803100510146014815d007a00b41739418802f241415d801700a221a44a34051920a0f2c4b1802f00a1005e00b802880a3251c0148051002f057401e801680a3254426f85b10109008e0118051067e4344397826f0366015434d890480ab0d1c39f4051858600a454b90bd022a1cf4868859502d22f42011c2c3115a00fc4af9331022a1c5c868802320821cf49948ce105d60bb41178173080a039c16440459436297c482815f14d900b60148595005200b47e98a6f12c2300c022829b175e16c40178bd127720c2a016c05100a600b401489ed0cf629bc0178fc717a2070c4b0402d805a00a2029c595005101465368a8d17ed01262cd8029805201240ae809b22e60a5c02b40298092014400c805300520aec02481330fca1cbc868805104de09c40d981111e1e0ad40c58b3080a700a415d8059009204cc3f287c50f62185c0cb8053026a016402481330fca1ec47fd83290a761cbc86887e30c2e44fc0c5805480a701642d780530092185c09987e50f8a1ec4014819700a20bbc034831f22d24f7a034c0490052016e15d81330fca1cbc868818a80a700a415d804902661f9439790d100a2062c495402980a228bc02c804902661f8c820865723223d7486a85b714e2014c28e939717da00a2029c04914da04240298a6e80b301640288a2f0092016c02c8617108208aa02dc657290229bc02cc04902661fbc3a087e50e5e434402c9227049205347da405980a22cd202bca730092014400c81330fca1ec45378ffb0652434404d93f904e101560288049125600844428b1480a3012402880570ad601542a98059193a020202cc05100ae14e4024801302ba185c0278add2095015e024805102ae04cc3f287b100ae013c0d9922b18122ec40398e7117a5015e02b804900a2055c09987e50f8a1ec4009815d0c2e065ca1989f080af0124028805582ae014e09987e50f6251e49158a7280a3012400994810092004c0ae82b914de43a43f292a9009b0af42854049809a301409280491766013460285b3034a012453a802f17a901365468a748093012432b804d29023012026c0030aa6013415c86830caa11dc53a80a5010209848ad843508562d3c32d8095017e04dc2ce404d80922cdc160897914e901260ae87f714e901168d4815c80731c5c8208d6d19c100de1978014806b1fbc3a087e50e5e433c91381a71f6900ce2ca8b308063165456d402d8b360052014c647054a29ba012c1b90631005e2ca896080171f3c139805d04f5001607381730489000e002800301ea0e9400290f500ee0124a1e40038016000c32785e48017002c30980050ca6040c0a280048017005c00580050c26009409381011001009600283a31b7a372c1d28dc70ca6193c3098d050a4600fc23881410761002e2eb8dc7004a36fc0058dca804b371c00a802506f236f2012c0050c22184c026835306b20c5c87a83ea802f175c3a9400b800a15f41ce8dbd00130e1400a400580520014329860f00160024143945d054d00260018c5b1b2e014c014802506ee02846e980bb0011002e00b802900a616440054029805200942fb860f005a0384034402d800600a46cd80251ab2088462f80e3025e014c1bb86110c260b9c12a870f19723ad4674806f006a34c409a8369199100a632980030c9e0c0401680170a0e4ae42eb802900a60014012805706ee000c2fb860f01c24fc415185051b8e365c67280091b7e370c1f9822302ea05ea016c5ef004a17dc307802d1c1e000c329864f060100b632980030c9e0c0406c40298752) (ReplayFast.packedGroup 6 0x1f943d8922b036602d40274033806601ca054c4cb002d020e50990d50296138425992a7002d01ce06490d10ba604cc3f1808300e6037405485af152609bc90a8034815301cc06480830f5a033c2e981330fc6037486887b1015202f41388a9314d611cc7fd40a98192174c09987e3010601cc06e87b1087a10e400a8ac11ff602a206ed4c9147628dc01087ad0c2e558a039c073010603243d880e528920372072c5530b5e4f64549884f0419020e2e981330fce03243d8809b010643fc00b80e52a9620ea072c087004e4d141948ffb10a5020e2e98083019243440aa80e481d70274a1040e5813601cc3d880dd06524eec17d40df810a114c77d8b5502c20d3a06ecffb27fd020e2e981330fce032486885530c6e296406e95031f26005c041827081bb154c52c809b00e6468c52b40a9a1a2154c1379215006a2bb405491a300e62a3a054caed01521eb2064c7e50266174a05ec2c1295a48ca054ca5d09be29aa045c01702661f9c7c982ef2772135c5a889d080c3165470e80bd14f216542c780bd1c3a00fc6448267065e018414e8e9112d5018670e803f065e432c37d808b038a0ddc33980a91c4607c40f98f2d049201841c18f8d1aa502f624c8595064e163c70e82670ce6240c7e38a65063a2862054c0a9060e074405e408b99da126404540bd94f61264532408b83720c9a041c4f7022229fc04d80d102663bec3f283290f6229e47fd8a7c80fb0cac00a404d80920ae432586430c8a005c026826106ba084c03e8f3106020c144918deb23a6327c0b281470fb501f602682b904c2086c0a7804d05720984109926d0c960b9c62181d913de01741109149155e0c048f091fd052608ca026c2b900fa192c02681350c8a190c02482b905ce3cc4180892322120b448e980a50416327c0418707155e310c4f78c59189a478490c805d1f7e09e2041c04d0572192c1808f31060a44346d0404d809a13c4322864b05720c040a782d0809b076432282b905ce0c840fd86bf012a423c041804d002a022c9038e811249022e04182b901ee37540b54083857201f6107823b02cd01361d48c6d00be1914621822322ea013464f940507e20c4411f404d8c8a34f40529181267612fa024c2612a72020c024829f009a55248729569081610fc03e40838092098414f804d2a72552487293e3087e10b403ec0ed054d012602682b91dd6012413086152a7101260ec8048809b1a1415c813b22d23b44190819100fa2b5c00982991cf20b3c170804c80fb0c84768916903220d4c0368e3f21ea3112037c08300fa2d240378a868107022c04180e4811701f45a4803327d2523409c4083825a03246198af3058e187c60c807d169200cc85a801701162f9c1988ea3100e1cbc15785a1185d01f6064807d18660374543407d81920b9c57d8083002e01f405e84d901e62f0203ec0c905ce2bec03e8a8681b3005c15e86751c19032606f8083002e03ac0088c19208e2f9c06c80eb1832020c00b93e9019103960088083002e306482380e481d742d45f38083002e112433a862d235230640758bc1185e33ac68a876d20a24e5400a84e10f86164433485b50b4d03ae3fb8a86810700cc07580fd1782020c57d8a87017a00bc26f8be6810703f45e080eb20621164466865709ee141c95e8083029613745438101215e0af40888671194a389a07ec0eb08b203f427b8507257a052c0db8101817a32c4a5180ce81fb00cc5a48afb01e725e454340eba91a00cc5a486450576020433a8c3300da037205ec7f50c92479c3908ac505762a1a01cc683007101be17380bd15e60ae403792a918660af430f850b0e4a09fa05ecb490d0a2a1c05e81911a2a1a140c8804919ee098471f82992006053c62640e5805e2f9a06fc64300da2a1a06ec2c1057600bc067829b19d60b6206cc02f291903264ba9047273e2f9a05fc64500d901f64bc807c817b0aec04040bb8682058a050cbb5074e0052038c26f04e206cc038400380061c6a04fc00305ed025e001846a8127000c730408980061552042c0031a650206001940680ef000c829406f8006421a036c003253901a60018ea680ab000c146405380063d12028c00320ad0136001901a8093000c84240458006178a01ec0031a8100e6001865480633674459402d800618d4141860c804b075c135401380260062011c0e70489004e00a8023004a00c40ab8013005a2bd44bb937f17d100b60ab89090c2e055c94c8033002e1a8456792eb0222055c56782b9002600b43f2872f228a0592019c0030d9d00c60128157002a00c4255826d160a247a018c023277e055c50f402da18a1fca012d0b50006009452782b90046055c00a86830caa25b4531849f18a900a657a80db2411009637b8023804a055c009801500462bd460d903f0fca434495f80150026306c252861b009e06cc7794023804a055c31b8029005a0a9c9a3802f218a1f8c820801506a63f9c01187bc805b005401290b5037e000c00a8025218a1f8c82087e50f0200a40ab8683004611ac5db803f2882005a014c0a50052293c7fa40298c6e0a9c67b4025804a43a43f28191056e00a4088816b05c20134a9c4029a47600960ab8013000630c48728685056e0984730929d2552005c0d682d11246086464f84ff1785008e00182b90d0609843d49407002f00a42ca802d002e)))) (q (q (ReplayFast.packedGroup 6 0x31e416982a30482162415d81c51c86013a037cc790412171c33a8643010e163c3f0806f016217948b583e3007a0b4c120823d054600a425882bb009d01be0438c79234208dc0778510809b416405240358372011a014c035005e0044037802911c60392014c06f0052026c008804d05763c5443480ea812702fc00b406f806a024c008804d0052026c1608979016a137c4f24013802601ba07dc0130afd03de00983dc81e7004c1e440ed8026153a075c01319d50396009948c81c3004ca8d40dd80262a9a06cc01327d90346009889c8193004c46240c780262ea205ec013158d02ee0098a5a816b004c5e440a580262c7204dc01316a5024e0098bf0811f004c508408b802629a2041c01314fd02060098a3880e7004c54a40718026215a035c01317e901a60098a2480b7004c4ec404f8026265a026c0131875011e00989bc8077004c4d54029807200d2008c01311b6004407f8a908023004c01d8af900222a3454840118026004401d8b5315221fdc67589e48023004c5488013005200ec5a98c230022137457e81ff179100ee009803511b618b413092a9040e0c344bf81b122ae3a4a01ac013152100ce15c80848053004c548864300d9004600980291846004426a80d88053004c46d84fc8023004c61180110026236c01480ff0063004c007948c8053004c4f28a908023004c06784d5216a005c00892bd0312545a00ccd3d0b39004e01a88e3005200cc02486f700660ae401480490032004c3408035087201a471884e1076e028c0189233057a54e43c680951dde4244a8e8c3f055a1b0a018c031151100ce0098029006a00cc036806b006200d40148013003200cc15d81330fca1cbc868803b19b6062c0e4403b806200d400b81330fc641043f2872f0fce1eb47c9808b1632020c5e14033806204cc3f190410d022a2401d8d6d21a900660188033006a00a4322806d00320ae454484af002604cc3f787410fc6410428a80310076489c7ae90cf21aa092c126840502e6211c164403b806228ca00cc0930051004e01480130bf60062014c029057600d40188047002604cc3f290d10e5e00ec60d826f036601c4027818b167500ee0238013016a011c00981330fc641043f28029006a00c4026804f0076016a026c047002600a415d80350c6e029435280fb0e1a49b45e3826901c1011e01480350062011c02680731a7a0294787843501f60fbc0888019065204cc3f2878125e62c941598be880e701340238029006a013c00c81330fc6410401d87e50062016e02d8b4702a22c6202dc1330fca00c43d6805b19b500ee0188647007501360238029006a00c460d90e90fca1f8c3f7872f20821d04039804f009a2cec04180ce80e700c4052835d01f6092470c404d806a00c460d8617068648fa023c029016a006401cc04d0d060142014c0350072033c014801902661f9402387ac805300e406780350dee1a0c04b8017005204cc17787e50fda502c86887810f261eac13788b301b6126c19c4029806200d4127946700524824163930319d900e601c801305be006201cc031006a04cc3f287e30fce434482088b300e61bdc34182b91a7a53ac01c801520aa005c2528d9d04e22a2454281110f5248742428eef228e167c61f407382661f9486888b30fc6410401a80731a7a00542528081008f4f6409987e50e5e00c45448a85008e3ed2040c031006a02045a581dd24bd02060189397151101ce0188a590f5a00ee26e93d502162c6201ac09b01a204cc3f290d1006a098c8b991a9116500d604d9173006a026c01d8d3d002a0344018913702224224040808f018e01cc93c408f8062212417d4081909203ac17d4073813634f409987e50e5e18dc03982bd28a501ce158814b017500ee06881330fca00c452c87ad09ba295201ac0e9013500ce0198515006200ec039809b019e2784503849b21b2044401a808f132100d601d803100e6026c503803313c2126c3f581b30a2a033c96590c513aa013c2d88035136d01ce018803b006601cc503808113aa13749cf91731c95020601d8031006634f400a84a50b1a2642039c03b0d2600cc01893a5216a23c201dc03b0c6e0a5ca40403b813639b2019c03b006201cc04080bd136e00c401982bb132100ce0188a0302661f9c01989d50b621f5c7c984df002e278432294ce80671a040188439010a00cc50340bd806202040398049132102060848073931e00c454689f680770064039898f021200ea039c019006201240bb89f68077004c8a986f6806300ec01780308077174c05a80bd02661f943c080dd002a00ec00b8bbf0042026c018807305761cbc86887e72a96062c5d5403b81ba01cc09987e521a2154c01d92151f9500ee31b803100e60aec04980c90076037400a81bf010219142a981330fca1c641a980150bbe00f42ce821b1f8240943f084211d0a07bc4e840c9806201cc15d809301ba00540df81330fca1ec48b893a90136032206eced10136033c03980dd25c650744f48b5d13b5037603981330fca434404d85af01ba16cc09040dd817a04cc3f290d100e6154c1379433006a26d2064cbcb2866275a05ec073009e02d60d981ca80e70cec018403382661fbc3a0922727923d72018c03100e6055c09987e521a2043a018c033002e01cc0ab81330fca16bc86887e70aa600c403981570266) (q (ReplayFast.packedGroup 6 0xb432181c502a621c42c7807c805b01a4016867b2a4d00b62288ec300d2340c328816118fa00b4a84831b0b3601a4015829f00de3b0c088863508a253ec0018d37150a01f424b827509c21c5c8208a89275a2a0a03eca8501b607745418271058216dca85871680df01bc034802b0a7214ec2c78a8a80df01bc0348d0306520a7c76181110056000c85a924b038226144c79197133101be034863525aa1b2c2cd912c80d33b0c01581111a060ca4014801301e64652024c07d04a61e5c0fe4045882201ba00ec1110572059402485090d0a01140349539003a00f4ab4401d82fe0424878881d2a3a00740e394150252138c2f24069a1ca13ea022c11105720594024850925f604a4834801d00d2011466a809480d34bec0888509009204a400e906905720594a9c817d00d2025a04ec0fb00e5026e0dc8012813300bc079409780b602a200ac38f002902361c6801481130de400a408786fe0052033c06700290216250801481070dec00a407189320052037c4af193d01a625790ee802f133400b406189e6005a02dc459002d0156322801680a719341c9401b8212006a026c003290100ee34091f080670c9c5f440318c8639f200dced10239006607180ac8023000c47140078006001a007c3a50cf603d470890148007003c01d80030022166c00c85950cea29647e3813e802300ec0018019001e188c2ca80110cea190c52c801b017215445e68fc70c82408c17a802c803700ec0078595003229642cd80110cea006c7c6889907d1006e007803b0b2a000c0e2859b002a188c01991a90cea24b46768641053a035c0c48ab88033000c0078595002246a433a86430032006c01f84c319da22cc38e87b514f2234c53d401b801e190ca728033003242ec007859b002a188c2ca80110cea00c41938fc7009a20ac0e085290312129c94b801b13a9013600786750b2a3f1c019859b002a01346cc805301ae062425380671c81014e00786750032165401883271f8e166c0268d9900223e340e28015034a24b426e84d5002e43fc05c8a54809b003c00c85950062340c1934031a35200c40dc9423246e51240674031801e00cc00c90bb0b36005431180110cea262c4108fc7038206242538529252e262400dc4d50172005c09f80df1f1a2ae200cc00f0b2a07e401991a908c6033c00786230b2a19d400d80190a4e3f1c06b4019a352118c069400f802246a407b80030076003c00985390032118c067809b000600ec0184019809a000c01d800f00220064045404d800600ec00780e10176000c01d800f002203dc8d480130a7203cc469934d0f721374023c721116500ee54682bb225203fc00140338cea190c028803b0066020201dcd8b0006431c2ca8a330006165486381dd00764f649cd403b8b2a0044013c9b9168a34045a6401b99da0692001c01b0c46046c00d859b002a01540138003002e188c2ca80110cea190c80a8e230076080469180471b160514890804d00a630941ac404d8b2a071402691a9019e00441b38e0106aa262c4c98991131e11242b6856f093202ca02ac0270036188c2288e131f1d011e04f84ec8077009c19a801a804f0a7c00d40038036009c45e86230c86000c17f4027803616540238085004e10ec00d86751bee00ec47d404d80c2288201dc623021a029a013c675012e00ec00d8595038a00447118f2f004e01341018b5508c2309405183ee809b006c2ca8675009a190c31180470bca173479782f901aa348c86e809d00a6341c191811b1c2627ec910404d9e5e006c31182f9047217640d5825880771fdc01d80478b36006a01dc03b2352009c00d862305f2077c7ca8bfb1aca03040d8403ba2e6006c31180110c86011c2cd803b013e105a01dc01b0b2a00ec56482ff1179011e00d867525ce179412d82588077006c2ca8353004e0d8487a80a0804f006c311867508b2022200dc0110cea006c98995070fd1006e01387f70035009e027801101ee01a404c80330545006e00880f70036016c05e802701320a8c01c80ba804f0044a58401b80362a348d4808300362a34074859701160054014876d002e006c0d18675012d006e00985b3003603cc02681b9007200ec02382bf13c9006e00985b300224e6c07b40118b12006c2c7801301e64cfc008401b807201bc33a85c700361624013858f009a17948d091a90b223fbc07880c100260824008934f036602ba026d1a90cea190c26180ce804f009c2c78070804f1644026801b0b8e01bc63c91a1235219d401385e51aca16e2013c58f01e601bc07081c5003631e48d085c7002a004c3158643004e390c2bd858309160152026c58f18f20a1c1514027967e016a00dc5910b8e19d43b7943f003616242c7801300de46a406c8c79002a092415e82091c56427407080f320fa0cb4026401b802a01bc8d4801b004e023406080cd088a134c00b858f0b12032401480d100260d5c2108fa680df19d4321805100dd021687f887880df31e4043823700de171c33a808505e23c6c9bc876f1ba1021e0378c790412171c8d486750c861794215843b0b1e16247b08013005216bc29d80872a4e085c067809b81e64d32043c6750b8e163c2c482090bca021c8b590730d2201c2043c6750b8e163c10485e5085631e421d8f6100521624009806f0b22021c1d982151a02013a043c58f2176) (ReplayFast.packedGroup 6 0x9431085390f76201c2b9932906be00ac114808a8057028c2238ecd092d009686587bb29a5008e01b8539000600b40dc8956803f0004a4794ae802b00dc23c801508f9006601a8084802f0154058400b84e21c5c3918eca801306640124005807200240008005140230a400080810586002c030859f2182330415781e90e621c9c84a400b86660cfc270861f0e5e284c72f814b0966168c00b84470fb10016004861f0002002c4168075058628242de85bb0009002e0008009003216bc04e800b001100660008657242a06e438e87170f6a41048f38d010ab602bc29f90bf1906397a005c2c3000248540dc83330e2e01649e284050e4605cc11280e7001634042e1400980020024007c03915dd00260008039134e340457b4001806a00442db8001001226a4578800715a600dc7484009806a021c2db856b001e006400f8009002226540e280671b562a1200fc5b7001e0b0403540198b6e003c00e890c801f021c2db801d01420064007801f014e014200fc6bf00a1003e0438019001e1afc058400f803216dc00f8067001e073c00880670b6e0b0403281b9013d007e160808a8033007403c807b029e2fe4830801f018a081410a400f803215c40078e588033021c2da800f1cfe1244746400f800e02141608020801300746cc920301220022006c5b327e900062df85c10c3a000400682c3004601740e88004801b0004006873b0b6e022a006c077000216dc007857105021ebc38b800d2896005429c85532a52157400c846504e1003e29c861d001e15dc3e086a3058e09f2007c0150a7207440e98035006e0174225844d0aa6255c0dd828504be1a9c381800f251a067400c846504e21c5c8f38e5e803311f408880ad1e1e025a007c7b70f721d7c39082712662119400740158c8e11a4233839b04e1003e0468f67002900360038035006e0082000c2770b6e16fc2e0856b0cae16d400081d100c604d400682c30666537c01587250e4e05cc868872f0e7e09bc17581b50492093400c801100be025405085e5001e394415d804280bf211c90682ae801b004404f40018002004404c40018b821874161805f0002003405593150de61c9c0de873f0dd647ac175405f858616fc2e0861d000b3b2c3518727101a1cfc33082ed000a0baa011c53905861874015827d16d605cc39287290e4e43443df873f242a15dc175805f00450076052801c810f0a1c00e4083860e2b9203bc007004100260049011202e022480540098012403c041900880130024043900480c7028403b80a8807b000c0164027807a009a018c03d0061004e03180128163539400940af807a2a8a056c03d03b902a680a8012814f00f492240a5853a004a051c6270025028633d8012813f00f45a3409d807a2d3204dc03d1531026601e89b6804300f40104097807a26ba04ac03d05b9024e01e8926811f00f4497408b807a26ea040c03d168901f601e8aa080ef00f41504075807a26e2039c03d146501be01e88fc80d700f451b4069807a2d2a030c7f50e460b0ca7b822c80af004c02a859529ca298a027c03500e1013601a8056805b013c009802d13fe136c2ca859b140e01c401b8069102a2c5c02a94e501b500b6009859b0022281c365802d13d242d402681c0805b004c36589db141e417c7ea841d09c200b403040698b5e283a026c9db009a013e00389e8809b16cc0cd404b802616544f04049991600f614f80128073163c009400f801e004a01ac59b002500a608a81af0185007684b8013800e007400980cf0072012a00ec013021200e40e280f3003a00a465e80768053004c15c8109007200a40e280f32ad23b447418871007900a60018013007200a4a4081c4805300a40098039009100a601a80cf0052069201ac0350026042404d8d2f00ed00d60098039009d004e0098035019e012e014804a806b00a401a8013019e000c15d81a505b203b4546809a802700d400980688077135c0308e30802700d401480130e2e1c8486890410e7a1ae432484d700aa01b402682c1244e092405d8e310cc600ea026c00300e5004e08480130006485404780350052042400992150a2a09c408a806b0c92135c02a806d009901ae3a08737219e489c5098fb501ce05bc10f82510e22063a026c6b90d9602ea01ac021009a00d426b805500da020201ac04d0052192439081090069013601480cf0c921c840268035802600d413740698116000c03582c100520a6c4f280c7019e1364049404b834a012600880f2808f07444044029809a004c2d78028805f001c067402d87560122015c61f2171001e0178007038a42d401580690d0600b47619491228100b6016802b054e00b40348039000e012c0798efd000e00b401c80f3002600a49a7922b0a42011c3dc4069805600b415480070006037416e80991e79012e034806f005a001c025802b08a200bc85a8e7b000610ec03a807d1d120aa406e82dd01e63cf203ec0030bc2027475e86be80d300b40038d0306523b0c088804b16b201a4009802b216a0ebc138839b01ed01be85a802d00560a9c7a0802f005a001c0794069800e00b401780e0800f012c01680068097165c016804b01e600b400984511a06120c1948111232a00a2016c02b0c4e42d408d402b8056165401580070b2e00ae015806f10923b0c0348d03025a00ac037829f0222))) (q (q (ReplayFast.packedGroup 5 0x3cdc21c8ac2801700049a78af68013007400089a7105a002c30f91fb265253848a18993022e044c1108807002e0024224853d0fb1001e0038ba68043001c5f5401f800e299200dc00717c5006600389e2802b001c5f7400f8002003a006c039004e000600380a1001a005400080210022006400e8003011e01a408a861d00a2001c0108055013e112413885411a5500662b5800d002a0004008801f00fa074401a80a10576010c1be8050800300440008019003a005414a801700da006c02280308003006400e801f002a0034011861d0002009400380a1002e2b3c57284e50cba201c3c98253075200c40284023801a008c0018c1a8047001c0068033009e001c00680330032007400a8003002e2bd486b8111000e18840198449019e30c42a091770bda454466d879909810066003801f001a000c0088023003200ec0198c1b0312127401580288077001c30e8001007600fc0c4804d0f4a015a01dc001035e201ca6b40198046004400a800d000e005c036803500a600640198be505363ae45d240238022000c00a800d12ee25cc00b8eb90536252200fc015001a008c01e8011003e269400e81c100320454016d0d7002d007e00888290132000499494e1100e434413880410226005c07c8449003d005600a800d0022000c5444015801a00540088990802b004401d802d0002187400a92890195005601d800d002a007416080010c3a197c40381af121100ee008800d00e500b6006800103a2450c0088072804b0b0c0234023800e00340254015800e00340088a62801b001c00a8021001a18740008023000e009400a800d0002187432b89d10b6600b49c8801709b20124879402d800e0084000861d01950096003800d0002187400a802105364e4406540238372032a006c015001a008c001800714d5003600a800d004900ae01a8066804b001c00189e8801b001c001800d1755008e00387f7005a34045f94015804a000c0118111022a007400a891115c23c3c4a740158056000430e8023003a009408a80150372032c037402b804a044478780010c3a008c00e8025022a00540dc826f01961c7404987b52895008e0018015004600ac6808afe80572b8401580010c3a00540dc80230196026a015c0010c3a00540dc80230a72154c05190cb0f76201c2b9865d06be138424b86cb00b613940414025802a00d429c80372495005601281c1022a00640158647006a00dc91487b70f0e0052015c025038200d408a8037010a11f2012c023003a00d401b8ae1133a00949db89a8804b001c01d80ce804700d401b802300020094310853900561ec43ec8ffb0892005c4ca402b8002) (ReplayFast.packedGroup 2 0x1fc4a5400b801200dc0008085022a002c00b827108fa1c7438f86470f6a1e1c23c85eb0a4a157a005c115010a435a004c005000225c40428115005a0004541400580020014616803d1a0230da002c01d001a000400280091402003c8fd94e103d2450a004c01d000a0034000800903720d24005802f09be)) (q (ReplayFast.packedGroup 1 0x3400080050006005400d8019003e001c6478020800f005c00084d90536001a002c00300020014004800b12f60a44009890b005e25ac00b80b700e2) (ReplayFast.packedGroup 0 0x1a80110072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41220 : (runProg 6 (evenMask 217) (s41220,get4 s41220 0) p41220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h110 h116 h117 h118 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R (R Z7765 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5178 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6632,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1365 u11 11) u25 25) u28 28),(R Z5297 u22 22),(R (R (R Z1365 u11 11) u25 25) u28 28),(R (R (R Z1365 u11 11) u25 25) u28 28)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6040,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6856,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4773 u22 22),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1656 u80 80),Z5508,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2435,(R Z6306 u80 80),Z2435,Z2435⟩,⟨Z3519,(R (R Z7407 u80 80) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4903,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1825,Z5686,Z1825,Z1825⟩,⟨(R u116 Z2647 116),Z6462,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3708,Z7606,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u22 22) u84 84),Z7802,(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z5217 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5846,Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6678,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4564,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5437,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2257,Z6078,Z2257,Z2257⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z484 78),(R Z4809 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1701 65),Z5609,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2469,Z6350,Z2469,Z2469⟩,⟨Z3570,(R Z7469 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R Z5094 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z5709,Z1857,Z1857⟩,⟨Z2726,Z6504,Z2726,Z2726⟩,⟨Z3754,(R Z7649 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4221 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z5250 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2075 120),Z5958,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3120 u108 108),(R (R Z6789 u80 80) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4659 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2320 u61 61),Z6124,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,Z7122,Z3385,Z3385⟩⟩,⟨⟨(R u75 Z574 75),Z4847,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1749,Z5636,Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7526 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z909,(R Z5128 u84 84),Z909,Z909⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨Z2843,(R Z6544 u28 28),Z2843,Z2843⟩,⟨Z3792,(R Z7708 u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨(R u120 Z1223 120),(R Z5270 u22 22),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6832,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4751 u22 22) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1603 u93 93),Z5486,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3471,Z7336,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z695 78),Z4877,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R (R Z2586 u52 52) u58 58),Z6424,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3661,Z7572,Z3661,Z3661⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5151 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1951,Z5773,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6588 u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3854,(R Z7741 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7771,(R u1 Z7 1)⟩,⟨Z1105,(R (R Z5183 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z5828 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R Z6640 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4476,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u75 Z1375 75),(R Z5302 u22 22),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 Z2226 107),Z6048,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4778 u22 22),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u1 Z1663 1),Z5592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),(R Z6316 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3525,(R Z7438 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z777,(R (R Z5062 u22 22) u84 84),Z777,Z777⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6472,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3715,Z7618,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4165 u84 84),(R Z7823 u108 108),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5235 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z5853 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6690 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4583,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1445 u84 84),Z5443,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2261,(R Z6086 u108 108),Z2261,Z2261⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z525 75),Z4828,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨(R Z2480 u64 64),Z6358,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3577,(R (R Z7479 u80 80) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5098 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z6512,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3760,Z7667,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4232 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z5254 u22 22) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5972 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6799,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4679 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨Z3412,(R Z7141 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4853,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1753,Z5641,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7533,Z3635,Z3635⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5133 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5748 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2857 120),(R Z6552 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3806,(R Z7719 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z162,Z4424,Z162,Z162⟩,⟨(R u121 Z1276 121),(R Z5275 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2143,Z6004,Z2143,Z2143⟩,⟨Z3258,(R Z6840 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z343 7),(R Z4757 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,(R Z5490 u117 117),Z1614,Z1614⟩,⟨Z2417,Z6260,Z2417,Z2417⟩,⟨Z3489,Z7347,Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4883,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1790 u43 43),Z5664,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2611 u118 118),Z6432,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z7584 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z971,(R Z5156 u84 84),Z971,Z971⟩,⟨(R (R Z1971 u110 110) u118 118),Z5778,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z6602,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,(R Z7748 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3997,(R Z7778 u108 108),(R u1 Z14 1)⟩,⟨Z1119,(R Z5192 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5834 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6654,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4508,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u75 Z1381 75),(R (R Z5308 u22 22) u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6056,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3322,Z6869,Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4783 u22 22),Z440,Z440⟩,⟨(R u1 Z1677 1),Z5597,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2446 107),(R Z6328 u80 80),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3548,(R (R Z7448 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5067 u22 22) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1844 u52 52),Z5696,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6484,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,(R Z7623 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),(R Z7843 u108 108),Z35⟩,⟨(R u7 Z1149 7),(R Z5240 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),(R Z5859 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6708,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4628,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5448,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2297,Z6098,Z2297,Z2297⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4834 u117 117),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1729,Z5626,Z1729,Z1729⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6366,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z5117 u84 84),Z859,Z859⟩,⟨Z1894,(R Z5728 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6522,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7691 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4239 u22 22) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5260 u22 22),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5980,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3203 126),Z6809,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4695 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1586,Z5468,Z1586,Z1586⟩,⟨(R Z2346 u110 110),(R Z6154 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3433,(R Z7301 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z621 u14 14),Z4860,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1758,Z5646,Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6406,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7542 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z926,(R Z5138 u84 84),Z926,Z926⟩,⟨Z1927,Z5762,Z1927,Z1927⟩,⟨Z2869,(R Z6560 u28 28),Z2869,Z2869⟩,⟨Z3824,(R Z7729 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z185,Z4437,Z185,Z185⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5287 u22 22),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2151,Z6012,Z2151,Z2151⟩,⟨Z3263,(R (R Z6844 u28 28) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u71 Z364 71),(R Z4762 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1634,(R Z5495 u117 117),Z1634,Z1634⟩,⟨(R Z2427 u43 43),Z6276,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,(R Z7359 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4889,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R Z5668 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z6440,Z2632,Z2632⟩,⟨Z3689,(R Z7591 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5168 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R Z5784 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6610,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3866,(R Z7753 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4044,Z7788,(R u1 Z18 1)⟩,⟨(R Z1127 u118 118),(R Z5212 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z5841,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6664,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4535,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1426,Z5432,Z1426,Z1426⟩,⟨Z2253,Z6070,Z2253,Z2253⟩,⟨Z3326,(R Z6874 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u14 14),Z4803,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1694 65),Z5602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,(R Z6338 u80 80),Z2458,Z2458⟩,⟨Z3564,(R Z7456 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5072 u22 22) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1850 116),Z5701,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2706 116),(R Z6496 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3739,Z7637,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4205 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z5245 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2070 120),Z5868,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6783 u28 28) u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4643,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5453,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2313,(R Z6112 u80 80),Z2313,Z2313⟩,⟨Z3378,(R Z7076 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z559,Z4841,Z559,Z559⟩,⟨Z1740,Z5631,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6376,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩,⟨⟨(R u26 Z879 26),(R Z5122 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1899,Z5733,Z1899,Z1899⟩,⟨Z2837,(R Z6534 u28 28),Z2837,Z2837⟩,⟨Z3783,Z7699,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R (R Z5264 u22 22) u117 117),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5988,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3228,(R Z6814 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z335 7),(R Z4715 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1598,Z5481,Z1598,Z1598⟩,⟨(R u62 Z2356 62),Z6238,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),(R Z4864 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R (R Z2581 u52 52) u58 58),Z6414,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3651,(R Z7557 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z942,(R Z5146 u84 84),Z942,Z942⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6576,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3835,(R Z7736 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4444,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1359,(R Z5292 u22 22),Z1359,Z1359⟩,⟨(R Z2160 u58 58),Z6020,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3294 126),Z6849,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4767 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1643,Z5501,Z1643,Z1643⟩,⟨Z2431,(R Z6294 u80 80),Z2431,Z2431⟩,⟨Z3506,Z7383,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),Z4896,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z5681,Z1819,Z1819⟩,⟨(R u116 Z2642 116),Z6452,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3694,(R Z7596 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u29 Z1041 29),(R Z5173 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6618,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3875,(R (R Z7759 u28 28) u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5824 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6634,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4467,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u75 Z1370 75),(R Z5298 u22 22),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6042 u80 80),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6858,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4774 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1657 u80 80),Z5588,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2437,(R Z6308 u80 80),Z2437,Z2437⟩,⟨Z3521,(R (R Z7413 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5058 u22 22) u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1827,Z5687,Z1827,Z1827⟩,⟨(R u116 Z2649 116),Z6464,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,(R Z7608 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4144 u84 84),Z7803,(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z5218 u22 22) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5848 u117 117),Z2052,Z2052⟩,⟨(R u121 Z3045 121),Z6680,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4571,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5438,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2258,Z6080,Z2258,Z2258⟩,⟨Z3339,(R Z6940 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z490 u90 90),Z4812,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1703 65),Z5610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6352,Z2472,Z2472⟩,⟨Z3572,(R (R Z7470 u80 80) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5095 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1860 116),Z5710,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2732,Z6506,Z2732,Z2732⟩,⟨Z3756,(R Z7651 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5251 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2076 120),Z5960,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1560,Z5459,Z1560,Z1560⟩,⟨Z2332,Z6126,Z2332,Z2332⟩,⟨Z3386,(R Z7131 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u75 Z575 75),Z4848,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1750,Z5637,Z1750,Z1750⟩,⟨(R u57 Z2521 57),(R Z6386 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R (R Z7527 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5130 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5742,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6546 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3801,Z7712,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z157,Z4347,Z157,Z157⟩,⟨(R u120 Z1224 120),(R Z5271 u22 22),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),Z6833,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4753 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1604,Z5487,Z1604,Z1604⟩,⟨Z2403,Z6252,Z2403,Z2403⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4879 u117 117),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1787 u43 43),(R Z5659 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2589 116),Z6426,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5152 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1954,Z5774,Z1954,Z1954⟩,⟨(R u120 Z2924 120),Z6590,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3858,(R Z7742 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7772 u108 108),(R u1 Z9 1)⟩,⟨Z1108,(R Z5185 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5830,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6642,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4485,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u75 Z1377 75),(R (R Z5303 u22 22) u117 117),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6050,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3319,Z6864,Z3319,Z3319⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4779 u22 22),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u1 Z1666 1),Z5593,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,(R Z6318 u80 80),Z2441,Z2441⟩,⟨Z3545,(R (R Z7444 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z778,(R (R Z5063 u22 22) u84 84),Z778,Z778⟩,⟨Z1836,Z5692,Z1836,Z1836⟩,⟨(R u116 Z2694 116),Z6474,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3725,(R Z7619 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u84 84),(R Z7827 u108 108),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5236 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),Z5855,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3055 121),(R Z6692 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4587,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5444,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2262,(R Z6088 u108 108),Z2262,Z2262⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4830,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1723,Z5615,Z1723,Z1723⟩,⟨Z2488,Z6360,Z2488,Z2488⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R Z5100 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5716,Z1879,Z1879⟩,⟨(R Z2744 u61 61),Z6514,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3762,Z7673,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4235 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R Z5256 u22 22),Z1187,Z1187⟩,⟨(R u57 Z2091 57),Z5974,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),Z6801,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1572,Z5465,Z1572,Z1572⟩,⟨(R Z2342 u110 110),Z6138,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨Z1755,Z5642,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7535 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5134 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z5749 u117 117),Z1924,Z1924⟩,⟨(R u120 Z2859 120),(R (R Z6554 u28 28) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3808,Z7720,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z163,Z4429,Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5276 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨Z3259,(R Z6841 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z344 7),(R Z4758 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6264,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3491,(R Z7353 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4884,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1791 u43 43),Z5665,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R Z6434 u108 108),Z2613,Z2613⟩,⟨Z3674,(R Z7588 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z973,(R Z5165 u84 84),Z973,Z973⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5779 u117 117),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6604,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3862,(R Z7749 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3999,Z7782,(R u1 Z15 1)⟩,⟨(R Z1124 u118 118),(R Z5209 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z5837,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6656,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4516,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u75 Z1384 75),(R (R Z5309 u22 22) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6060,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3323,(R Z6870 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z450 26),Z4800,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1678 1),Z5598,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2451,(R Z6330 u80 80),Z2451,Z2451⟩,⟨Z3550,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z783,(R (R Z5068 u22 22) u84 84),Z783,Z783⟩,⟨Z1845,Z5697,Z1845,Z1845⟩,⟨(R u116 Z2700 116),Z6490,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3735,(R Z7627 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4187 u84 84),(R Z7845 u108 108),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z5241 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨(R u121 Z3059 121),Z6725,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4631,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5449,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2299,Z6100,Z2299,Z2299⟩,⟨Z3373,Z7003,Z3373,Z3373⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4836,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1734,Z5627,Z1734,Z1734⟩,⟨(R (R Z2504 u80 80) u110 110),Z6368,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3594,(R Z7497 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨(R u62 Z2789 62),Z6524,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3778,(R (R Z7693 u28 28) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4240 u22 22) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z5261 u22 22),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z6810,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4703,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1588,(R Z5469 u117 117),Z1588,Z1588⟩,⟨Z2347,Z6158,Z2347,Z2347⟩,⟨Z3441,(R Z7310 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z626 78),Z4861,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1759,(R Z5648 u117 117),Z1759,Z1759⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3645,Z7547,Z3645,Z3645⟩⟩,⟨⟨Z932,(R Z5141 u84 84),Z932,Z932⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R Z2877 u117 117),(R Z6566 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3825,(R Z7733 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4439,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5288 u22 22) u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2154,(R Z6014 u108 108),Z2154,Z2154⟩,⟨(R u126 Z3291 126),(R Z6845 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4763 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1637,Z5497,Z1637,Z1637⟩,⟨(R u107 Z2428 107),(R Z6280 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R Z7361 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),Z5670,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2634 u52 52),Z6446,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3690,(R Z7592 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5170 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5785 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6612,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3868,(R Z7754 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4047,(R Z7791 u108 108),(R u65 Z20 65)⟩,⟨(R Z1128 u118 118),(R Z5214 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2024,Z5842,Z2024,Z2024⟩,⟨(R u57 Z3022 57),Z6670,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4536,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨Z2254,Z6072,Z2254,Z2254⟩,⟨Z3327,(R Z6878 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z473 78),Z4805,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1695 65),(R Z5604 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R Z6340 u80 80),Z2459,Z2459⟩,⟨Z3566,(R (R Z7457 u80 80) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R Z5090 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,(R Z5703 u117 117),Z1851,Z1851⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6498,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3741,(R Z7643 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5246 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2072 120),(R Z5871 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6786 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5454,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2316 u61 61),Z6114,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z561,Z4842,Z561,Z561⟩,⟨Z1743,Z5632,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6378,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7518 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5123 u84 84) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1902,(R Z5734 u117 117),Z1902,Z1902⟩,⟨Z2839,(R Z6536 u28 28),Z2839,Z2839⟩,⟨Z3786,(R Z7701 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5266 u22 22),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,(R Z6819 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z336 7),(R Z4716 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1600 u93 93),Z5482,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2360 62),Z6240,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,Z7326,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z683 78),Z4866,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1763,Z5655,Z1763,Z1763⟩,⟨(R (R Z2582 u52 52) u58 58),Z6416,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3653,(R Z7561 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z943,(R Z5147 u84 84),Z943,Z943⟩,⟨Z1945,Z5769,Z1945,Z1945⟩,⟨(R u120 Z2914 120),Z6580,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3837,(R (R Z7737 u28 28) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4447,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R (R Z1362 u11 11) u25 25) u28 28),(R Z5293 u22 22),(R (R (R Z1362 u11 11) u25 25) u28 28),(R (R (R Z1362 u11 11) u25 25) u28 28)⟩,⟨(R Z2161 u58 58),Z6026,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6850,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z387,(R Z4769 u22 22),Z387,Z387⟩,⟨(R Z1653 u80 80),Z5502,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2432 107),(R Z6298 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3509,(R Z7384 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4897,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1820,Z5682,Z1820,Z1820⟩,⟨(R u116 Z2643 116),(R Z6454 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,Z7599,Z3696,Z3696⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5174 u84 84) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1990 7),(R Z5819 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6620,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3876,(R Z7760 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7769,(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5181 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6636,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R (R Z5299 u22 22) u117 117),Z1372,Z1372⟩,⟨(R Z2187 u110 110),(R Z6044 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3306 126),(R Z6859 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4776 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1658 u80 80),Z5590,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2438 107),(R (R Z6310 u28 28) u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,(R Z7417 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5060 u22 22) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3712,Z7612,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4151 u84 84),(R Z7808 u108 108),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z5220 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z5849 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),Z6686,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4572,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1443 u90 90),(R Z5439 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2259,Z6082,Z2259,Z2259⟩,⟨Z3341,(R Z6961 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u75 Z522 75),Z4826,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1704 65),Z5611,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),Z6354,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,(R Z7474 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1863 116),Z5711,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2735,Z6508,Z2735,Z2735⟩,⟨Z3758,Z7654,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4227 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R Z5252 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z5968,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6797,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4668,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1562,(R Z5460 u117 117),Z1562,Z1562⟩,⟨Z2334,(R Z6130 u28 28),Z2334,Z2334⟩,⟨Z3388,(R (R Z7133 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u75 Z580 75),Z4849,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1751,Z5638,Z1751,Z1751⟩,⟨(R u57 Z2522 57),Z6390,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,(R Z7528 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5131 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5745,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2850 u56 56),(R Z6548 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3803,(R Z7714 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z160,Z4367,Z160,Z160⟩,⟨(R u120 Z1228 120),(R Z5272 u22 22),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2140,Z6000,Z2140,Z2140⟩,⟨Z3255,(R Z6835 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z341 7),(R Z4755 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1605 u93 93),Z5488,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,⟨Z3473,Z7338,Z3473,Z3473⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4881,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u116 Z2590 116),Z6428,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5153 u84 84) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1957,(R Z5775 u117 117),Z1957,Z1957⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6592,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3859,(R Z7743 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,Z7776,(R u1 Z10 1)⟩,⟨Z1113,(R (R Z5188 u84 84) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z5831,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6644,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4488,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R Z5305 u22 22),Z1378,Z1378⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6052,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3320,(R Z6865 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4780 u22 22) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1668 1),(R Z5594 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2443,(R Z6320 u80 80),Z2443,Z2443⟩,⟨Z3546,(R (R Z7446 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5065 u22 22) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1839 u52 52),Z5693,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2695 116),Z6476,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3727,Z7620,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4169 u84 84),(R Z7829 u108 108),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5237 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z5856,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6698 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4621,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1461 29),Z5446,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2264 u43 43),Z6090,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4831,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1724,Z5616,Z1724,Z1724⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6362 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z5115 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5725,Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z6516,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3763,(R Z7674 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4236 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,(R Z5257 u22 22),Z1199,Z1199⟩,⟨(R u57 Z2093 57),Z5976,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3199 126),(R Z6802 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨(R Z2344 u110 110),Z6142,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3415,(R Z7159 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u29 Z615 29),Z4857,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1756,(R Z5643 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6402,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z7539,Z3641,Z3641⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5136 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z5752,Z1925,Z1925⟩,⟨(R u120 Z2860 120),(R (R Z6556 u28 28) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3809,Z7722,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z164,Z4431,Z164,Z164⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5285 u22 22),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2147,Z6008,Z2147,Z2147⟩,⟨Z3260,(R Z6842 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u71 Z361 71),(R Z4760 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6268,Z2425,Z2425⟩,⟨Z3495,(R Z7356 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z705,(R Z4885 u117 117),Z705,Z705⟩,⟨(R u107 Z1796 107),Z5666,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2626,(R Z6436 u108 108),Z2626,Z2626⟩,⟨Z3675,(R Z7589 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z976,(R Z5166 u84 84),Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),Z5781,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6606,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨Z3863,(R (R Z7750 u28 28) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R Z7783 u108 108),(R u1 Z16 1)⟩,⟨(R Z1125 u118 118),(R Z5210 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z5838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6658 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u22 22),Z4524,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u75 Z1386 75),(R Z5312 u22 22),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z6062 u28 28),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨(R u26 Z456 26),Z4801,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1689 65),Z5600,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6332 u80 80),Z2454,Z2454⟩,⟨Z3551,(R (R Z7452 u28 28) u80 80),Z3551,Z3551⟩⟩,⟨⟨(R Z784 u14 14),(R (R (R Z5069 u22 22) u84 84) u117 117),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u116 Z1847 116),(R Z5698 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6492,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3737,(R Z7629 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4195 u22 22),(R Z7850 u108 108),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),(R Z5242 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),(R Z5864 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6742,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4632,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5450 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2302,Z6108,Z2302,Z2302⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨Z546,Z4837,Z546,Z546⟩,⟨Z1735,(R Z5628 u117 117),Z1735,Z1735⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6370,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3595,Z7506,Z3595,Z3595⟩⟩,⟨⟨(R u26 Z866 26),(R Z5120 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨Z2825,Z6530,Z2825,Z2825⟩,⟨Z3780,(R Z7694 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4247 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u56 56),(R Z5262 u22 22),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6811,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4704,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1589,Z5471,Z1589,Z1589⟩,⟨(R u62 Z2351 62),Z6168,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z629 78),Z4862,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1760,(R Z5649 u117 117),Z1760,Z1760⟩,⟨Z2566,(R Z6410 u28 28),Z2566,Z2566⟩,⟨Z3647,(R Z7548 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z938,(R Z5142 u84 84),Z938,Z938⟩,⟨Z1930,Z5766,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3830,(R Z7734 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4441,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5290 u22 22),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2157 u58 58),(R Z6016 u108 108),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6847 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4764 u84 84) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1639,Z5498,Z1639,Z1639⟩,⟨Z2429,Z6284,Z2429,Z2429⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u67 67),Z5671,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2635 u52 52),Z6448,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3691,(R (R Z7593 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z1023,(R Z5171 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z6614 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3873,(R (R Z7755 u28 28) u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4121 u22 22) u84 84),Z7798,(R u65 Z21 65)⟩,⟨Z1129,(R Z5215 u22 22),Z1129,Z1129⟩,⟨Z2030,(R Z5843 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6672,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z288 78),Z4548,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1430,Z5435,Z1430,Z1430⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨Z3328,(R Z6880 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z477 78),Z4806,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z6346 u80 80),Z2461,Z2461⟩,⟨Z3568,(R Z7458 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z5091 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1854 116),(R Z5704 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6500,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3750,(R Z7646 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4215 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),(R Z5247 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2073 120),Z5954,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6787 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4648,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R Z2318 u61 61),Z6116,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨Z564,Z4843,Z564,Z564⟩,⟨Z1744,Z5633,Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z6380,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R Z7522 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z887 u22 22),(R Z5125 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1908,Z5736,Z1908,Z1908⟩,⟨Z2840,(R Z6538 u28 28),Z2840,Z2840⟩,⟨Z3787,Z7705,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4324,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5267 u22 22),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5992 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6823,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4719 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1601 u93 93),Z5483,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 Z2362 62),Z6244,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7333 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z684 78),Z4867,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1764,Z5656,Z1764,Z1764⟩,⟨(R (R Z2584 u52 52) u58 58),Z6418,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,(R Z7563 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z958,(R Z5149 u84 84),Z958,Z958⟩,⟨Z1949,(R Z5770 u117 117),Z1949,Z1949⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6584,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3839,(R Z7738 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z194,(R Z4455 u117 117),Z194,Z194⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5294 u22 22) u117 117),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2162 u58 58),Z6028,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3302 126),Z6851,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4771 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1654,(R Z5504 u117 117),Z1654,Z1654⟩,⟨(R u107 Z2433 107),(R Z6300 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3512,(R (R Z7401 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R Z4899 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5683 u117 117),Z1822,Z1822⟩,⟨(R u116 Z2645 116),(R Z6456 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3703,(R Z7601 u108 108),Z3703,Z3703⟩⟩,⟨⟨Z1050,(R Z5176 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6626,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3877,(R Z7762 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7770,(R u1 Z6 1)⟩,⟨Z1103,(R Z5182 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5827,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6638 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4473,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u75 Z1373 75),(R Z5301 u22 22),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6046,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3317,Z6862,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4777 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z5591,Z1659,Z1659⟩,⟨(R u107 Z2439 107),(R (R Z6312 u28 28) u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3524,(R Z7428 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z775,(R (R Z5061 u22 22) u84 84),Z775,Z775⟩,⟨Z1831,(R Z5689 u117 117),Z1831,Z1831⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3713,(R Z7614 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4160 u84 84),(R Z7814 u108 108),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z5221 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),Z5852,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6688,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z296,(R Z4575 u117 117),Z296,Z296⟩,⟨(R (R Z1444 u84 84) u90 90),Z5441,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2260,Z6084,Z2260,Z2260⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4827,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1706,Z5612,Z1706,Z1706⟩,⟨(R Z2477 u64 64),Z6356,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,(R (R Z7475 u80 80) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z5097 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),Z5712,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2740 u61 61),Z6510,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3759,Z7661,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4229 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,(R Z5253 u22 22),Z1177,Z1177⟩,⟨Z2083,(R Z5970 u80 80),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z6798,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1566 29),Z5462,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2336,(R Z6132 u28 28),Z2336,Z2336⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩,⟨⟨Z586,Z4851,Z586,Z586⟩,⟨Z1752,(R Z5639 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7530 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),(R Z5132 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),Z5746,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 Z2856 120),(R Z6550 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3805,Z7718,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z161,Z4421,Z161,Z161⟩,⟨(R Z1229 u84 84),(R (R Z5273 u22 22) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2141,Z6002,Z2141,Z2141⟩,⟨Z3257,(R Z6839 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z342 7),(R Z4756 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨Z2411,(R Z6256 u28 28),Z2411,Z2411⟩,⟨Z3475,Z7340,Z3475,Z3475⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4882,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1789 u43 43),Z5662,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2602 116),Z6430,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3668,Z7582,Z3668,Z3668⟩⟩,⟨⟨(R Z969 u67 67),(R Z5155 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1963,Z5777,Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,(R (R Z7744 u28 28) u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u22 22),Z7777,(R u1 Z13 1)⟩,⟨Z1114,(R (R Z5189 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z5833 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4495,Z247,Z247⟩,⟨(R u75 Z1379 75),(R Z5306 u22 22),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 Z2232 107),Z6054,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2444 107),(R Z6324 u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,(R (R Z7447 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5066 u22 22) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1842 u52 52),(R Z5694 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6480 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3729,Z7622,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4171 u84 84),(R Z7837 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),(R Z5239 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),(R Z5858 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),(R Z6700 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4624,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5447,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4832,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6364 u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),(R Z5116 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z6518 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7688 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4237 u22 22) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u22 22),(R Z5258 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2105 u43 43),Z5978,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3200 126),(R Z6808 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R Z2345 u110 110),Z6150,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,(R Z7295 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u29 Z618 29),Z4858,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1757,Z5645,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7541,Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z5137 u84 84),Z917,Z917⟩,⟨Z1926,Z5761,Z1926,Z1926⟩,⟨Z2868,(R Z6558 u28 28),Z2868,Z2868⟩,⟨Z3823,(R Z7727 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z166,Z4432,Z166,Z166⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5286 u22 22),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,Z6010,Z2149,Z2149⟩,⟨Z3261,(R Z6843 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z363 71),(R Z4761 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1633,Z5494,Z1633,Z1633⟩,⟨(R Z2426 u43 43),Z6272,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3498,(R (R Z7358 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4887,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),Z5667,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2631,Z6438,Z2631,Z2631⟩,⟨Z3677,(R Z7590 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z982,(R Z5167 u84 84),Z982,Z982⟩,⟨(R (R Z1976 u110 110) u118 118),Z5782,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2949 121),Z6608,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3864,(R Z7751 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,(R Z7787 u108 108),(R u1 Z17 1)⟩,⟨(R Z1126 u118 118),(R Z5211 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5839 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6660 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4528,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1389,Z5431,Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),Z6068,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z460 26),Z4802,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,(R (R Z6334 u80 80) u108 108),Z2455,Z2455⟩,⟨Z3563,(R Z7455 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R Z5071 u22 22) u84 84),Z811,Z811⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6494 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3738,(R Z7633 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4203 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R (R Z5243 u22 22) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z5865 u117 117),Z2069,Z2069⟩,⟨Z3071,Z6773,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z310 7),(R Z4636 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u126 Z1541 126),Z5452,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z6110 u80 80),Z2310,Z2310⟩,⟨Z3376,Z7062,Z3376,Z3376⟩⟩,⟨⟨Z557,Z4839,Z557,Z557⟩,⟨Z1739,Z5630,Z1739,Z1739⟩,⟨Z2507,Z6374,Z2507,Z2507⟩,⟨Z3596,(R Z7512 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u26 Z873 26),(R Z5121 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1898,Z5732,Z1898,Z1898⟩,⟨Z2836,Z6532,Z2836,Z2836⟩,⟨Z3782,(R Z7696 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4248 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5263 u22 22),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R u121 Z2119 121),Z5986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,Z6812,Z3211,Z3211⟩⟩,⟨⟨Z334,Z4707,Z334,Z334⟩,⟨Z1597,Z5472,Z1597,Z1597⟩,⟨(R u62 Z2354 62),(R Z6236 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z632 78),Z4863,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨Z2579,(R Z6412 u28 28),Z2579,Z2579⟩,⟨Z3649,Z7552,Z3649,Z3649⟩⟩,⟨⟨Z940,(R (R Z5144 u84 84) u117 117),Z940,Z940⟩,⟨Z1931,Z5767,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6572,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3833,(R Z7735 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4443,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1341,(R Z5291 u22 22),Z1341,Z1341⟩,⟨(R Z2159 u58 58),Z6018,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3293 126),Z6848,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4766 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1641,(R Z5499 u117 117),Z1641,Z1641⟩,⟨Z2430,Z6292,Z2430,Z2430⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z4893,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R Z2637 u52 52),Z6450,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3692,(R Z7594 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u29 Z1038 29),(R Z5172 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6616 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3874,(R Z7758 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u22 22) u84 84),(R Z7799 u108 108),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5216 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨(R u57 Z3031 57),(R Z6674 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z289,Z4560,Z289,Z289⟩,⟨Z1439,Z5436,Z1439,Z1439⟩,⟨Z2256,Z6076,Z2256,Z2256⟩,⟨Z3333,Z6920,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z479 78),Z4807,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1700 65),Z5607,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z6348 u80 80),Z2463,Z2463⟩,⟨Z3569,(R Z7462 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R Z5092 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1856 116),Z5707,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2723,Z6502,Z2723,Z2723⟩,⟨Z3752,(R (R Z7648 u28 28) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4216 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R Z5248 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z5956,Z2074,Z2074⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6788 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2319 u61 61),Z6118,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z4845 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1746,(R Z5634 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z6382,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,(R Z7525 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z5127 u84 84),Z897,Z897⟩,⟨(R Z1918 u117 117),Z5737,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2842,(R Z6542 u28 28),Z2842,Z2842⟩,⟨Z3789,Z7706,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R Z5269 u22 22),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6829 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4731,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1602 u93 93),(R Z5484 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u62 Z2365 62),Z6246,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,Z7335,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z686 78),Z4876,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R Z2585 u58 58),Z6420,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3658,(R Z7568 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5150 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1950,Z5772,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6586 u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3840,(R Z7740 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1364 u11 11) u25 25) u28 28),(R Z5296 u22 22),(R (R (R Z1364 u11 11) u25 25) u28 28),(R (R (R Z1364 u11 11) u25 25) u28 28)⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨(R u126 Z3303 126),(R Z6852 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4772 u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1655 u80 80),(R Z5505 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2434 107),(R Z6304 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z7405 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R Z4900 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z5685,Z1823,Z1823⟩,⟨(R u116 Z2646 116),Z6460,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3706,Z7605,Z3706,Z3706⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5177 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z5822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3878,(R (R Z7763 u28 28) u108 108),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41220 ok41220)
