import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7114244107) (lf 57349) (lf 57349)) (node (lf 15436529831) (lf 8486529194683838267446) (lf 15436529831) (lf 15436529831)) (node (lf 1835208) (lf 1103469879971020826) (lf 1835208) (lf 1835208)) (node (lf 1126034063100707004) (lf 122058139942934) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 94568470126724) (lf 8412670146501176623132) (lf 94568470126724) (lf 94568470126724)) (node (lf 417811) (lf 8486511185782886891584) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1103512761596231716) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 122058140106794) (lf 3211559) (lf 3211559))) (node (node (lf 14564139157) (lf 116561655005256) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 136347495776342) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820260036) (lf 1103500668712976446) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408215)) (node (node (lf 1826971) (lf 9150539918246993887276) (lf 1826971) (lf 1826971)) (node (lf 1026937276696404100) (lf 1103475376589717516) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15973843120) (lf 972852293282758664) (lf 15973843120) (lf 15973843120)) (lf 10469212171))) (node (node (node (lf 106663500726404) (lf 109961632350236) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131661) (lf 900822185827434554) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 1130514567479771162) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 101165405372442) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 9150593952646429409308) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680279) (lf 981894675970048072) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029609626) (lf 134705073930278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522861) (lf 122058542874686) (lf 3522861) (lf 3522861))) (node (node (lf 10404368996933625331722) (lf 15033172054) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 138003609075782) (lf 135805189808295) (lf 135805189808295)) (lf 3490145)) (node (node (lf 1581217) (lf 9150611975841031946284) (lf 1581217) (lf 1581217)) (node (lf 48933166964805) (lf 1130485979774369812) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 666609717644263436) (lf 2023603) (lf 2023603)) (lf 14227767307))) (node (node (node (lf 10000375941) (lf 6863008536317934354460) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1008908578226700346) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587207) (lf 1103486373048336416) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 972878685588357156) (lf 3162383) (lf 3162383))) (node (node (lf 14295408787) (lf 11543593004) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 981901273039814740) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556769312) (lf 138003608846378) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359035) (lf 130854232637544) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 15435907174) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1130496974085505032) (lf 1597507) (lf 1597507)) (node (lf 59930564976683) (lf 138003205652568) (lf 59930564976683) (lf 59930564976683)) (lf 3506539)) (node (node (lf 15235063971) (lf 8043645207327418089526) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 1130514567077117972) (lf 119310502125705) (lf 119310502125705)) (node (lf 974951) (lf 7969732107153134878732) (lf 974951) (lf 974951)) (lf 1116987273641295883))) (node (node (node (lf 1188989885118226438) (lf 7379562406379015110684) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449468971) (lf 8265096213702441074752) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 1130496975964553252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 101166210678822) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 12482953274) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 9150611997831264501844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 999917877686108228) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 7379562415175108132908) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778593349) (lf 134699302060040) (lf 6778593349) (lf 6778593349)) (node (lf 892973) (lf 738665112659066888) (lf 892973) (lf 892973)) (lf 3539321)) (node (node (lf 125355869642914) (lf 8486457137089800208438) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663170) (lf 1130496975025029142) (lf 1663170) (lf 1663170)) (node (lf 136905708437720) (lf 7231817312605183361044) (lf 136905708437720) (lf 136905708437720)) (lf 105558888153099)))) (node (node (node (node (lf 286731) (lf 119853881704459) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 9150620988537844842550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 1103473178505953306) (lf 5704933443) (lf 5704933443)) (node (lf 25636552766) (lf 972859989864153110) (lf 25636552766) (lf 25636552766))) (node (node (lf 9961593105863934033926) (lf 981870486714236956) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550856883) (lf 1026926275271098432) (lf 12550856883) (lf 12550856883)) (node (lf 190221619118106) (lf 1103478676869480486) (lf 190221619118106) (lf 190221619118106)) (node (lf 3326247) (lf 999903582289903658) (lf 3326247) (lf 3326247))) (node (node (lf 14564139145) (lf 125357748158536) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244527) (lf 1026940568922259546) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820014244) (lf 138001460822078) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277145)) (node (node (lf 999903581619568790) (lf 94565114232876) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98530627489893313900199942) (lf 138001058463756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091)) (lf 954848888546885643))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 9150485882748046737466) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531270608053633044) (lf 138003608715290) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 1035913683316555804) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1117002666804428872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 1103512761730449446) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 122058945527876) (lf 3260721) (lf 3260721))) (node (node (lf 12550643867) (lf 16643981398) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047604256) (lf 1103463281693196296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108012517094375590) (lf 1130534361642156102) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424613)) (node (node (lf 123708011454621) (lf 7379535399074901999670) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 1130491477332590612) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795)) (lf 15301640203))) (node (node (node (lf 13221666949) (lf 8043600157037493141532) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 9150620990736868098106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419557713788998) (lf 1130512368859136032) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293455) (lf 999910178957115428) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 109963377180726) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 116555346788436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305049) (lf 1130534359763107882) (lf 15101305049) (lf 15101305049)) (node (lf 3506491) (lf 7969885257028256448574) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635340) (lf 7822239236948668891180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1103486371437723656) (lf 13356277955) (lf 13356277955)) (node (lf 58830516477995) (lf 138004683014254) (lf 58830516477995) (lf 58830516477995)) (lf 3482023)) (node (node (lf 12013887651) (lf 864791191127326774) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 134700107366420) (lf 14564270217) (lf 14564270217)) (node (lf 7986798647) (lf 999892585160196108) (lf 7986798647) (lf 7986798647)) (lf 1008906378532012043))) (node (node (node (lf 221195) (lf 8486367050803601473564) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495457864) (lf 138001058660388) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3440925) (lf 855775195645329446) (lf 3440925) (lf 3440925))) (node (node (lf 14563860629) (lf 126456320278586) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276699) (lf 1008926169741606998) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 999917877820325958) (lf 3457353) (lf 3457353))) (node (node (lf 6936696433977169445004) (lf 8486367059599694495788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853827) (lf 1103463281961631756) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 972878683709308936) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 1368103) (lf 1008906378532274230) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 138001058545686) (lf 7315480645) (lf 7315480645)) (node (lf 2056411) (lf 7010483405318030360596) (lf 2056411) (lf 2056411)) (lf 105560230330379)))) (node (node (node (node (lf 548899) (lf 1117015860944044043) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 864793388808405050) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 1130500273828397082) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1116978477548617756) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1116998268758081600) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 1103486373450989606) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260715) (lf 101166881767472) (lf 3260715) (lf 3260715))) (node (node (lf 972878684649324680) (lf 14227783764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576148527) (lf 1117012562409242714) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 1103500669115629636) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 53330676293649) (lf 8486484153190006341676) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 1130514566540247052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669)) (lf 1026906483658555403))) (node (node (node (lf 4630618117) (lf 136349911810076) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 9150539925943575281722) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237829) (lf 1130493677161185312) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 7453367399271520305184) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 981894677043822664) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 138001058709546) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 108864000032838) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 1130488177992351752) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 138003609108554) (lf 57731273498697) (lf 57731273498697)) (lf 3408231)) (node (node (lf 2885984291) (lf 8264979114614571089974) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1103475377126588436) (lf 57729259970569) (lf 57729259970569)) (node (lf 2040053) (lf 693631315408535564) (lf 2040053) (lf 2040053)) (lf 16643981323))) (node (node (node (lf 188423) (lf 9150404801462079504412) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 8043681241621995257920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 134705073881120) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 7453250308979743342630) (lf 3211543) (lf 3211543))) (node (node (lf 1252030384766599174) (lf 123157516910646) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 136902151184567) (lf 8486484175180238897236) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7969903271426765963326) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 8486322023603420708908) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1103490769484300296) (lf 13624729795) (lf 13624729795)) (node (lf 13355929156955920744490) (lf 5682227753418909384712) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506547)) (node (node (lf 6778298403) (lf 8265042165009354391606) (lf 6778298403) (lf 6778298403)) (node (lf 7181295691) (lf 1130488178931875862) (lf 7181295691) (lf 7181295691)) (node (lf 16577781943) (lf 101164465848332) (lf 16577781943) (lf 16577781943)) (lf 954865381221548043))) (node (node (node (lf 1946263557) (lf 900805693153017884) (lf 1946263557) (lf 1946263557)) (node (lf 11215908654132681342992) (lf 105560230510656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 1103490771363348516) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 891803992664358950) (lf 3178785) (lf 3178785))) (node (node (lf 12416376969) (lf 116561118134336) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 1117012562409111638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971941) (lf 16443179112) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490125) (lf 1071965570348154950) (lf 3490125) (lf 3490125))) (node (node (lf 8117414155484147122316) (lf 900814489246040108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 1103466580496564236) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960495) (lf 855758702970912776) (lf 7449960495) (lf 7449960495)) (lf 3506557)) (node (node (lf 10847144907794593103878) (lf 8265123229802647207990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182526178574404) (lf 1103490770423824406) (lf 182526178574404) (lf 182526178574404)) (node (lf 2056413) (lf 7231862348601457147924) (lf 2056413) (lf 2056413)) (lf 1008916274136809483)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 8486367067296275890234) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7010528444612839030810) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 981870487788011548) (lf 1543675923) (lf 1543675923)) (node (lf 20669939732) (lf 8412670170690432434248) (lf 20669939732) (lf 20669939732)) (node (lf 122610245001371) (lf 1103492970520854566) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 882809992917844030) (lf 3391789) (lf 3391789))) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575611) (lf 1035951066711900256) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 1297089473536073744) (lf 1008900881645305900) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 126457260597442) (lf 134699570495500) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219)) (lf 12214255627))) (node (node (node (lf 9463472261) (lf 8412490002516081475612) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 8412697184591615311930) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1130496975696117792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 828755800930730020) (lf 3195149) (lf 3195149))) (node (node (lf 5704491029) (lf 119858310889516) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 9150593976835685220424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1130512369530224682) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 122060287705176) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118368) (lf 1130493675550572552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621353597059760200) (lf 1130534361910591562) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359083)) (node (node (lf 6644129827) (lf 9150422830154240180278) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125765) (lf 1103486372243030036) (lf 119310502125765) (lf 119310502125765)) (node (lf 991351) (lf 7305631306099873546252) (lf 991351) (lf 991351)) (lf 94563771711499))) (node (node (node (lf 1188959098322862084) (lf 8043618171436002656284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 900825485704495168) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1130534359092019232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 136351656640566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 1008922871877861460) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 138003608895536) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 122058542219326) (lf 3506497) (lf 3506497))) (node (node (lf 103914386186389) (lf 7379535393577343860780) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 1103500665089097736) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 7305586267904576503816) (lf 893035) (lf 893035)) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 9150485880549023481910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1130493676490096662) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693419988264484952) (lf 891789699013197836) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 102261695397895))) (node (node (node (lf 94568470126724) (lf 9150485866255372320796) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466419) (lf 8486484164185122619456) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1103500666968145956) (lf 15101272265) (lf 15101272265)) (node (lf 3178789) (lf 122056931606566) (lf 3178789) (lf 3178789))) (node (node (lf 12416458901) (lf 125357211287616) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 1035953265466703958) (lf 12685107373) (lf 12685107373)) (node (lf 13134568226422340206628) (lf 1130511271360757822) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424597) (lf 1071975465952804952) (lf 3424597) (lf 3424597))) (node (node (lf 1564833) (lf 8043735273822407524396) (lf 1564833) (lf 1564833)) (node (lf 954873085387358340) (lf 1103472078054785036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958118) (lf 882780300735184904) (lf 1958118) (lf 1958118)) (lf 3408255)) (node (node (lf 127005875298467) (lf 9150566945342316298294) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 134705073799190) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 7453367392674450538516) (lf 2007229) (lf 2007229)) (lf 116555346771979))))) (node (node (node (node (node (lf 155653) (lf 136347495612427) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 1026920777712959542) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 7986864191) (lf 999903580947726358) (lf 7986864191) (lf 7986864191))) (node (node (lf 139271) (lf 8486457122796149047324) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 1008911876761583680) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 1130534359360454692) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 101166479114282) (lf 3227943) (lf 3227943))) (node (node (lf 12416458889) (lf 13422477384) (lf 12416458889) (lf 12416458889)) (node (lf 864795044787617948) (lf 8412724223781565628506) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099008066820260004) (lf 1130522266477199422) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424599)) (node (node (lf 1564823) (lf 981879282807259180) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 1071931485487693832) (lf 974947) (lf 974947)) (lf 837755296490422283))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8265042167208377647162) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1103500666297057306) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7453340374375221149722) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 8486529180390187106332) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1008916274136924232) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 138003608813606) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178801) (lf 104465953521726) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426366930954) (lf 15301640278) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356162593) (lf 1117018059967381604) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 134703462809670) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3514795)) (node (node (lf 1843361) (lf 1035922479409578028) (lf 1843361) (lf 1843361)) (node (lf 57729259987013) (lf 1103466581033435156) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 8781316788803793485836) (lf 2056419) (lf 2056419)) (lf 704523))) (node (node (node (lf 11074117765) (lf 7084369465202851627036) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 8486529196882861523002) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106587159) (lf 1130507970812559392) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 7969876235535350530084) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1008922871206690900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321437) (lf 134701583761450) (lf 15101321437) (lf 15101321437)) (node (lf 3391803) (lf 7305793463174249873470) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 136354877866086) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1130500272620437512) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 1103512765085892696) (lf 61030076801099) (lf 61030076801099)) (lf 3211631)) (node (node (lf 11476983971) (lf 8265006136212335362102) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1103500665894404116) (lf 14564270277) (lf 14564270277)) (node (lf 974935) (lf 999889286625263628) (lf 974935) (lf 974935)) (lf 837769590141796363))) (node (node (node (lf 13490004101) (lf 864776896133988380) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 8412670166292385923136) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1103478676735262756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 1071957877524906022) (lf 3293467) (lf 3293467))) (node (node (lf 10805764245) (lf 119859250413626) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814563866) (lf 1035944469642133588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 972885278631592004) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682637) (lf 7822284272944942678060) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 137997836943368) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941733) (lf 828753600028393480) (lf 1941733) (lf 1941733)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 954863183674900534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1786059) (lf 1103478675795738646) (lf 1786059) (lf 1786059)) (node (lf 136905708437688) (lf 7305604288900155785236) (lf 136905708437688) (lf 136905708437688)) (lf 981890277923356683)))) (node (node (node (node (lf 548875) (lf 1117012562409111563) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1116992771199942710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 1130494776270176282) (lf 5704933395) (lf 5704933395)) (node (lf 25636487230) (lf 828750302701420570) (lf 25636487230) (lf 25636487230))) (node (node (lf 1140957193) (lf 1008892084881113116) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 9150611986836148224064) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 909820590197129258) (lf 3162411) (lf 3162411))) (node (node (lf 828750302433935496) (lf 126457259802696) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362592315) (lf 9150612001129799385178) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (lf 3342681)) (node (node (lf 1318945) (lf 1116987273641639980) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059)) (lf 85767678558219))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 954865381355978810) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531272257522401300) (lf 134700510019610) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 972878685319921696) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 1116978477548781596) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8265123239698251857992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 107764488405060) (lf 3309873) (lf 3309873))) (node (node (lf 14698127515) (lf 123159932829786) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 1103464381204840456) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720617126) (lf 1103500669518282826) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457381)) (node (node (lf 15101075617) (lf 7822257256844736544822) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 1103472078591655956) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763)) (lf 15435874311))) (node (node (node (lf 13221798021) (lf 8412535038512355262492) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 1116994970223198266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788950) (lf 1103492970118201376) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 972867686445547556) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1117009263874195540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 1103486374122078256) (lf 15101304993) (lf 15101304993)) (node (lf 3522875) (lf 999907981678657598) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 819749695953223724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1130507969201946632) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535475786) (lf 134706147213416) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359091)) (node (node (lf 15235113123) (lf 9150449851752004452406) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 137998642249748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986667575) (lf 828759097855049740) (lf 7986667575) (lf 7986667575)) (lf 1026920777309929483))) (node (node (node (lf 352267) (lf 864776897476165660) (lf 352267) (lf 352267)) (node (lf 35737416605713) (lf 981890277923536960) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622493385) (lf 1103486373316771876) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 8781505954281794551846) (lf 3473693) (lf 3473693))) (node (node (lf 10805764233) (lf 12483117114) (lf 10805764233) (lf 10805764233)) (node (lf 105015911211163) (lf 1026940568519524438) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 134704671424600) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 972886378143219782) (lf 3195211) (lf 3195211))) (node (node (lf 8117288054694580748428) (lf 864785693569187884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571876035) (lf 1130484879725854732) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960551) (lf 7231979435594699227144) (lf 7449960551) (lf 7449960551)) (lf 3416479)) (node (node (lf 56628540137507) (lf 1026920777310191670) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730061) (lf 1103486372377247766) (lf 5033730061) (lf 5033730061)) (node (lf 2056379) (lf 7231844334202947633172) (lf 2056379) (lf 2056379)) (lf 1116998268757737479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351439925259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 8043645209526441345082) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698586323) (lf 134702523695130) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 7969714100451206758426) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 8265123215508996046876) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 954873077937373256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 1130507971215212582) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309867) (lf 7969849220534656024624) (lf 3309867) (lf 3309867))) (node (node (lf 972878685320429704) (lf 119860995244116) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4228341815) (lf 8486529217773582450784) (lf 4228341815) (lf 4228341815)) (node (lf 61029808365607) (lf 134705074176068) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)) (node (node (lf 1297071879269613584) (lf 981879283881033772) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 127007083520195) (lf 1103500665357533196) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056437) (lf 828743704692031500) (lf 2056437) (lf 2056437)) (lf 85769020735499))) (node (node (node (lf 2483200005) (lf 7379472334386467536924) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 1026922976333447226) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1103473178908606496) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 891800694129475616) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9150566955237920948296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008927827197329564) (lf 1130507971483648042) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473717) (lf 1071965575314260038) (lf 3473717) (lf 3473717))) (node (node (lf 12550627475) (lf 125359358771296) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171377) (lf 1103469878763061256) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 134703731245130) (lf 66527500755017) (lf 66527500755017)) (lf 3539303)) (node (node (lf 2886000675) (lf 8412553067204515938358) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1130496974890811412) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007269) (lf 828750301761896460) (lf 2007269) (lf 2007269)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 7084387479601361141788) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 8265042170506912530496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603593) (lf 138003608764448) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 1252047976952643590) (lf 125356540198966) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16711622839) (lf 981901274113589332) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 999917877283455038) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638235) (lf 819749697295401004) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1130512367248523272) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 5903588682303826657288) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619)) (node (node (lf 3020201989) (lf 8412616117599299239990) (lf 3020201989) (lf 3020201989)) (node (lf 6107521091) (lf 1103469879702585366) (lf 6107521091) (lf 6107521091)) (node (lf 136356019617974) (lf 7453340366678639755276) (lf 136356019617974) (lf 136356019617974)) (lf 102260353220619))) (node (node (node (lf 3020136461) (lf 8265042150715703230492) (lf 3020136461) (lf 3020136461)) (node (lf 1369129474381430800) (lf 1116998268757917760) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14564368585) (lf 1130512369127571492) (lf 14564368585) (lf 14564368585)) (node (lf 3211553) (lf 909818391173873702) (lf 3211553) (lf 3211553))) (node (node (lf 14563860617) (lf 12885606464) (lf 14563860617) (lf 14563860617)) (node (lf 9224218816401005428890) (lf 1026943867054456918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 16845832296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539277) (lf 999917878088761418) (lf 3539277) (lf 3539277))) (node (node (lf 8117414157133615890572) (lf 8412616112101741101100) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927759) (lf 8781505937789120135176) (lf 7449927759) (lf 7449927759)) (lf 3539325)) (node (node (lf 10847144912192639614982) (lf 8412697182392592056374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 182526178574348) (lf 1130512368188047382) (lf 182526178574348) (lf 182526178574348)) (node (lf 2056381) (lf 828753600833699860) (lf 2056381) (lf 2056381)) (lf 116554004594699)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (node (lf 12483649698) (lf 864793390150582330) (lf 12483649698) (lf 12483649698)) (node (lf 14698569875) (lf 1103489671180615706) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 9150566931048665137180) (lf 1812111379) (lf 1812111379)) (node (lf 169328146415636) (lf 8486457146985404858440) (lf 169328146415636) (lf 169328146415636)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 891817192172601406) (lf 3440941) (lf 3440941))) (node (node (lf 50029725442067) (lf 14227947604) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575607) (lf 9150621011627589025888) (lf 12953575607) (lf 12953575607)) (node (lf 127008828350631) (lf 1130514570432561222) (lf 127008828350631) (lf 127008828350631)) (lf 3375457)) (node (node (lf 1319069) (lf 9150593961442522431532) (lf 1319069) (lf 1319069)) (node (lf 15436677319) (lf 1103512759985618956) (lf 15436677319) (lf 15436677319)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)) (lf 12482723851))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 8486484160886587736122) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 1130500274231050272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 5704425477) (lf 123156845821996) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669479) (lf 1026930673317609544) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623114840) (lf 1103492970789290026) (lf 23623114840) (lf 23623114840)) (node (lf 3408183) (lf 118759604682840) (lf 3408183) (lf 3408183))) (node (node (lf 981886983818403986) (lf 126459138850916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 869299194305052832) (lf 1103473177297993736) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1621361843598311496) (lf 134705074339928) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3391851)) (node (node (lf 11208532131) (lf 7379562420672666271798) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 1130507970007253012) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 7969714092754625363980) (lf 8121147495) (lf 8121147495)) (lf 1035922479140667399))) (node (node (node (lf 9740205138888510980100) (lf 8486340029205837201436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 9150485886046581620800) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1103473179177041956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395))) (node (node (lf 1237139) (lf 105565599039546) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 9150593983432754987092) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 138000521297968) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 1071961172301643838) (lf 3522881) (lf 3522881))) (node (node (lf 121506572230805) (lf 8486340038001930223660) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 1130522262853320712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 675614717875765256) (lf 7315742765) (lf 7315742765)) (lf 3449251)) (node (node (lf 125905692565667) (lf 8043735279319965663286) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1103473178237517846) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307161192) (lf 999910177346502668) (lf 206716307161192) (lf 206716307161192)) (lf 102261695397899))) (node (node (node (lf 10470137988) (lf 954848888681562140) (lf 10470137988) (lf 10470137988)) (node (lf 450611) (lf 981890278997311552) (lf 450611) (lf 450611)) (node (lf 16711950553) (lf 134705073913892) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 1071978768245833766) (lf 3195173) (lf 3195173))) (node (node (lf 14563942549) (lf 126456722931776) (lf 14563942549) (lf 14563942549)) (node (lf 12685107357) (lf 125351439925334) (lf 12685107357) (lf 12685107357)) (node (lf 13134568224772871192612) (lf 1103490773108179006) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490133) (lf 130856782774376) (lf 3490133) (lf 3490133))) (node (node (lf 1826977) (lf 8265096202707324796972) (lf 1826977) (lf 1826977)) (node (lf 1026930679425286276) (lf 1130493675819008012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 7969885227341442498568) (lf 1958125) (lf 1958125)) (lf 3441023)) (node (node (lf 12215181474) (lf 8412724203990356328502) (lf 12215181474) (lf 12215181474)) (node (lf 7449731147) (lf 138003608682518) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 828753600967917590) (lf 1941725) (lf 1941725)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 286725) (lf 1008926169741606923) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 9150611981338590085174) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1103472078994309146) (lf 5839167571) (lf 5839167571)) (node (lf 25636552814) (lf 855766399552307222) (lf 25636552814) (lf 25636552814))) (node (node (lf 385041) (lf 954848890023739420) (lf 385041) (lf 385041)) (node (lf 3691405347) (lf 9150593972437638709312) (lf 3691405347) (lf 3691405347)) (node (lf 190221619183690) (lf 1103475378334548006) (lf 190221619183690) (lf 190221619183690)) (node (lf 3260711) (lf 7453340383171314171946) (lf 3260711) (lf 3260711))) (node (node (lf 14563942537) (lf 119860189937736) (lf 14563942537) (lf 14563942537)) (node (lf 1564735) (lf 1008926170412744794) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 134705074126910) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490135)) (node (node (lf 1826967) (lf 1008900880974135340) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 1130500272888872972) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931)) (lf 864776894657298443))) (node (node (node (lf 872488965) (lf 10469687324) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 8412616119798322495546) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1130522264061280282) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 7969885237237047148570) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 1026906484061798428) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 1026930672914841672) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956382669815962) (lf 134701315325990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211569) (lf 1071961177267748926) (lf 3211569) (lf 3211569))) (node (node (lf 10404369013426299748362) (lf 15435874390) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175926223028272) (lf 1103458883646619656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 138001997692998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461)) (node (node (lf 12953329821) (lf 1116987273641803820) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 1130488178797658132) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 828747003226963980) (lf 2056403) (lf 2056403)) (lf 15033171979))) (node (node (node (lf 13221601413) (lf 7379517370382741323804) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1026922976736215098) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1103489671583268896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 882795693897973796) (lf 3244303) (lf 3244303))) (node (node (lf 14295474325) (lf 102266795671606) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 1026937269984608340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321433) (lf 138000118644778) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 7969876249829001691198) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 16643981418) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 134702523547656) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 16443490408) (lf 61030076801067) (lf 61030076801067)) (lf 3285391)) (node (node (lf 12013854883) (lf 8412580088802280210486) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 134705073782804) (lf 13490495625) (lf 13490495625)) (node (lf 974903) (lf 828753600296828940) (lf 974903) (lf 974903)) (lf 864791188308672523))) (node (node (node (lf 13422895236) (lf 8043645193033766928412) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 8486457142587358347328) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297584173128) (lf 1130500274499485732) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3375389) (lf 7305766428382346068006) (lf 3375389) (lf 3375389))) (node (node (lf 10134659209) (lf 123157785346106) (lf 10134659209) (lf 10134659209)) (node (lf 1414162721943142426) (lf 9150621005030519259220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 134703463465030) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 909835983359918150) (lf 3293511) (lf 3293511))) (node (node (lf 103914386137229) (lf 8043645201829859950636) (lf 103914386137229) (lf 103914386137229)) (node (lf 6778691653) (lf 1103512759717183496) (lf 6778691653) (lf 6778691653)) (node (lf 1941677) (lf 747672311913824264) (lf 1941677) (lf 1941677)) (lf 3219847)) (node (node (lf 125355399856260) (lf 9150539923744552026166) (lf 125355399856260) (lf 125355399856260)) (node (lf 14631395522) (lf 1130500273559961622) (lf 14631395522) (lf 14631395522)) (node (lf 1121531563521802424) (lf 7969687075554907602964) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1008911876090232843)))) (node (node (node (node (lf 286739) (lf 1026943867054456843) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 7379562422871689527354) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1103475377529241626) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 1026906483659030556) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1035933474525855808) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 134702523793446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179))) (node (node (lf 972865490509791368) (lf 13422641224) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592311) (lf 1035947768177016922) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)) (node (node (lf 35736342732817) (lf 8265123224305089069100) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821732469624815622) (lf 1103489670241091596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987)) (lf 981870486713761803))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 8412670162993851039802) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530437) (lf 1130534358689366042) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 101165808025632) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 8412697192288196706376) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 1130500274902138922) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 909835988728627270) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 125358956118106) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 1130485978969063432) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 1130522267282505802) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533)) (node (node (lf 1335331) (lf 837769592020877366) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1103473178103300116) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691)) (lf 15435874315))) (node (node (node (lf 7231862348606289805445) (lf 8486322014807327686684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 7822320312737077985344) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 1130514567882424352) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 122056797388836) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 12214517814) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8265123246295321624660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 1130507971886301232) (lf 15101272225) (lf 15101272225)) (node (lf 3244351) (lf 891817186803892286) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305586188) (lf 8043600165833586163756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164705535475754) (lf 138004682096744) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 7822320307239519846454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 855785093665898508) (lf 16712130791) (lf 16712130791)) (lf 864793387331960843))) (node (node (node (lf 614411) (lf 9150449837458353291292) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 1008911876090413120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 1130507971080994852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7453376409769309945894) (lf 3490077) (lf 3490077))) (node (node (lf 12416458903) (lf 136351925076026) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150620029098) (lf 1035947767908483158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139264549) (lf 16443490488) (lf 57731139264549) (lf 57731139264549)) (node (lf 3440973) (lf 122059079090246) (lf 3440973) (lf 3440973))) (node (node (lf 8117414157133615939732) (lf 9150449846254446313516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 1103464381473275916) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 7305766411889671651336) (lf 61030076833871) (lf 61030076833871)) (lf 3441021)) (node (node (lf 56628540203047) (lf 100062672371766) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315480589) (lf 1130507970141470742) (lf 7315480589) (lf 7315480589)) (node (lf 3113068) (lf 7305631310497920057364) (lf 3113068) (lf 3113068)) (lf 1116998268757737483)))) (node (node (node (node (lf 1204357) (lf 1117018059967332363) (lf 1204357) (lf 1204357)) (node (lf 11544125602) (lf 8265006138411358617658) (lf 11544125602) (lf 11544125602)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 8412697168098940895260) (lf 3288604689) (lf 3288604689)) (node (lf 3422855189) (lf 8043735289215570313288) (lf 3422855189) (lf 3422855189)) (node (lf 121510733373595) (lf 1103490771497566246) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 891809490222497840) (lf 3326251) (lf 3326251))) (node (node (lf 972878685320413320) (lf 123159530176596) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11732417495893935570990) (lf 1026943867457142880) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029808136231) (lf 138003609059396) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 1297089471455658000) (lf 9150566939844758159404) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13423403202) (lf 134705073717260) (lf 13423403202) (lf 13423403202)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267)) (lf 1116978477548142603))) (node (node (node (lf 4630683653) (lf 7822194192156302082076) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 102261695627322) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1130494776672829472) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 972865487422292000) (lf 3326217) (lf 3326217))) (node (node (lf 1946329107) (lf 116559775957036) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091735) (lf 8412724213885960978504) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 1103489672254357546) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 972888582535184458) (lf 3506485) (lf 3506485))) (node (node (lf 14698111123) (lf 126458870415456) (lf 14698111123) (lf 14698111123)) (node (lf 106115288670369) (lf 1130491476527284232) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 138002266128458) (lf 66527500738633) (lf 66527500738633)) (lf 3309929)) (node (node (lf 6644097059) (lf 8486340043499488362550) (lf 6644097059) (lf 6644097059)) (node (lf 12101532535098123534404) (lf 1103478675661520916) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2007253) (lf 7010483400919983849484) (lf 2007253) (lf 2007253)) (lf 837764092583575563))) (node (node (node (lf 581639) (lf 7379535384781250838556) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8412616123096857378880) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 134700912672800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044238822162438) (lf 126456051843126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 9150566961834990714964) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 1103500667773452336) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 972881980096708670) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682651) (lf 9150404810258172526636) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 1103492968507588616) (lf 15235342531) (lf 15235342531)) (node (lf 1941613) (lf 5682263782215928414216) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 6778363941) (lf 8486403093894271664182) (lf 6778363941) (lf 6778363941)) (node (lf 7181262915) (lf 1130491477466808342) (lf 7181262915) (lf 7181262915)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929)) (lf 981886979388424203))) (node (node (node (lf 80999653353768227677749252) (lf 8412616103305648078876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 8265123235300205346880) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 1103492970386636836) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 8781559997477323096102) (lf 3244321) (lf 3244321))) (node (node (lf 14564139159) (lf 119859653066816) (lf 14564139159) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 123152416637014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162274341) (lf 134706147819630) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 1071967769371410506) (lf 3375445) (lf 3375445))) (node (node (lf 1319067) (lf 900814490588217388) (lf 1319067) (lf 1319067)) (node (lf 125908377182341) (lf 1103469879031496716) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927727) (lf 7305793433487435923464) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 10847144912193109417990) (lf 8486484158687564480566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495254454881517580) (lf 1130514567211335702) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2007277) (lf 122058139926548) (lf 2007277) (lf 2007277)) (lf 981901273039798283)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150449853951027707962) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 1130511268944838682) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 909828290133966874) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 20669825044) (lf 954873079279550536) (lf 20669825044) (lf 20669825044)) (node (lf 9224371956933029675210) (lf 1103500667102363686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457325) (lf 909831590682116158) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1117015860944126048) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (lf 3408225)) (node (node (lf 12953329821) (lf 8486529189186280128556) (lf 12953329821) (lf 12953329821)) (node (lf 15436669122) (lf 1130534357749841932) (lf 15436669122) (lf 15436669122)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651)) (lf 12885426187))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 981886980462428218) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 134702523744288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 855785095276511268) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 125355869110316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 9150611991234194735176) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556769312) (lf 1130514568553513002) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424567) (lf 1071975470918910040) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 15301689444) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 1130494775062216712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030211084363) (lf 138003609223256) (lf 61030211084363) (lf 61030211084363)) (lf 3441003)) (node (node (lf 11476967587) (lf 7822284278442500816950) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1103489670777962516) (lf 14564270279) (lf 14564270279)) (node (lf 8121147479) (lf 828752500785184780) (lf 8121147479) (lf 8121147479)) (lf 94565113888775))) (node (node (node (lf 9740205138888510980100) (lf 837755299711893532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 954868679890862144) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 12282159251) (lf 109963645616186) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 8486529211176512684116) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 1130534360165761072) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 837764095804915756) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 134705073684488) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 5903651732698609958920) (lf 893029) (lf 893029)) (lf 3473785)) (node (node (lf 125905692565637) (lf 8265096208204882935862) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161176) (lf 828747003763834900) (lf 206716307161176) (lf 206716307161176)) (lf 1116994970222805003))) (node (node (node (lf 11543879812) (lf 8043735265026314502172) (lf 11543879812) (lf 11543879812)) (node (lf 483379) (lf 9150566950839874437184) (lf 483379) (lf 483379)) (node (lf 16711885001) (lf 138003608797220) (lf 16711885001) (lf 16711885001)) (node (lf 3309861) (lf 828759099868315690) (lf 3309861) (lf 3309861))) (node (node (lf 12416360585) (lf 12885770304) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 1117018059967332438) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 1130512370872401982) (lf 125909316706469) (lf 125909316706469)) (lf 3539285)) (node (node (lf 1269911) (lf 8412670155297269645356) (lf 1269911) (lf 1269911)) (node (lf 8412670170696942895236) (lf 1103473177566429196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958065) (lf 891787499989942280) (lf 1958065) (lf 1958065)) (lf 3506559)) (node (node (lf 15436406946) (lf 8486511180285328752694) (lf 15436406946) (lf 15436406946)) (node (lf 7449731143) (lf 134700241584150) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 7453250300183650320406) (lf 1941693) (lf 1941693)) (lf 119852807929867))))) (node (node (node (node (node (lf 548869) (lf 1026940568519524363) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1035927976967716918) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 891795196571336726) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 3959840787) (lf 8486529200181396406336) (lf 3959840787) (lf 3959840787)) (node (lf 190221619183642) (lf 1130496976098770982) (lf 190221619183642) (lf 190221619183642)) (node (lf 3309863) (lf 7969849217236121141290) (lf 3309863) (lf 3309863))) (node (node (lf 14564139169) (lf 123158724870216) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 138003609010238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 1827007) (lf 1026915279752052780) (lf 1827007) (lf 1827007)) (node (lf 56630687899719) (lf 134702523580428) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899)) (lf 900805692213133323))) (node (node (node (lf 1409359877) (lf 119857237147676) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 900822187169611834) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531272257522515988) (lf 134705073831962) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 891797395594592282) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 9150611967044938924060) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 109958277021768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 137999850209318) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 972885284000301124) (lf 3244337) (lf 3244337))) (node (node (lf 10537361555) (lf 868438) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 1130480481410842632) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071983720075411622) (lf 1103512763877933126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391845)) (node (node (lf 15100813469) (lf 7084387493895012302902) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 1103469879568367636) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371)) (lf 15301640199))) (node (node (node (lf 11074183301) (lf 7822239228152575868956) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1035930175990972474) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 1130511269347491872) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 891802893152731172) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 105565330604086) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1035944469373567060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 1103512761998884906) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 882809987549134910) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305635348) (lf 7379517379178834346028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 16846143592) (lf 61030076604459) (lf 61030076604459)) (lf 3342703)) (node (node (lf 15235080355) (lf 8486367065097252634678) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 138003608666132) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798679) (lf 828755799320117260) (lf 7986798679) (lf 7986798679)) (lf 981884780365135883))) (node (node (node (lf 106507) (lf 8412580074508629049372) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 954868681233039424) (lf 7449600047) (lf 7449600047)) (node (lf 12691792317210438565960) (lf 134702523777060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3391773) (lf 7969849215037097885734) (lf 3391773) (lf 3391773))) (node (node (lf 12416376981) (lf 125356808634426) (lf 12416376981) (lf 12416376981)) (node (lf 105016045559963) (lf 1117009263874359380) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007363) (lf 138001998348358) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 8781560015069509140550) (lf 3342663) (lf 3342663))) (node (node (lf 121506572181645) (lf 8412580083304722071596) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 1130534357481406472) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676909) (lf 855785093397463048) (lf 15906676909) (lf 15906676909)) (lf 3375485)) (node (node (lf 125355869642884) (lf 981884780365398070) (lf 125355869642884) (lf 125355869642884)) (node (lf 14631395522) (lf 134702523662358) (lf 14631395522) (lf 14631395522)) (node (lf 136905573990584) (lf 828750302298767380) (lf 136905573990584) (lf 136905573990584)) (lf 1026926274868150283)))) (node (node (node (node (lf 548883) (lf 123152416636939) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 7822284280641524072506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 1130496975293464602) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 7231844337501482516506) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 85769021210652) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150620994035402981440) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 138001058676774) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244331) (lf 972878686393663536) (lf 3244331) (lf 3244331))) (node (node (lf 972878685320429716) (lf 136352864600136) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362592303) (lf 9150621008329054142554) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616103) (lf 1130514570298343492) (lf 61029942616103) (lf 61029942616103)) (lf 3391835)) (node (node (lf 53330676293661) (lf 8412697176895033917484) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1130512367516958732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008892084880637963))) (node (node (node (lf 2483134469) (lf 10469851164) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 954865382698156090) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 1103472079396962336) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 855771897110446112) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8486484168583169130568) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 134702523826218) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 972886383511928902) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 14630600794) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 1103466580228128776) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 134705074225226) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 2617548835) (lf 8043618185729653817398) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1130494775867523092) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056518695862450) (lf 7969687071156861091852) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 868363))) (node (node (node (lf 73735) (lf 819740901202378780) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 900825484362317888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 1103500666699710496) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 828755801064947750) (lf 3162391) (lf 3162391))) (node (node (lf 47832446984211) (lf 119858981978166) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 8412697198885266473044) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714764448) (lf 1103489672657010736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277119) (lf 8781541996272953114686) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397525) (lf 8264961094718503436332) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130511267736879112) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535279146) (lf 5460866824533992112136) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3424627)) (node (node (lf 1351717) (lf 900819986804178998) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1103466581167652886) (lf 6107553867) (lf 6107553867)) (node (lf 16712130743) (lf 972878683977744396) (lf 16712130743) (lf 16712130743)) (lf 900822184887795723))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 1026926274868330560) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272277) (lf 1103489671851704356) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 999907980068044838) (lf 3522845) (lf 3522845))) (node (node (lf 14563942551) (lf 109964048269376) (lf 14563942551) (lf 14563942551)) (node (lf 9224227824150620029082) (lf 119853881704534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 16846143672) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457357) (lf 1071978770393317446) (lf 3457357) (lf 3457357))) (node (node (lf 8117414157133615939724) (lf 7822320301741961707564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 1130485979237498892) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960527) (lf 7969849198544423469064) (lf 7449960527) (lf 7449960527)) (lf 3473789)) (node (node (lf 10846928735012479320070) (lf 1116992771199778870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7315431437) (lf 1103489670912180246) (lf 7315431437) (lf 7315431437)) (node (lf 2056429) (lf 7969714097152671875092) (lf 2056429) (lf 2056429)) (lf 981894675969933323)))) (node (node (node (node (lf 1335429) (lf 136347495776267) (lf 1335429) (lf 1335429)) (node (lf 12483657899) (lf 8412580091001303466042) (lf 12483657899) (lf 12483657899)) (node (lf 14295916691) (lf 1103486372645683226) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 828755800259641370) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 8486484144393913319452) (lf 1204243) (lf 1204243)) (node (lf 20669939748) (lf 8265096218100487585864) (lf 20669939748) (lf 20669939748)) (node (lf 122610245066955) (lf 1130512369261789222) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 972874283515314224) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 9150612004428334268512) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214755541699262988326) (lf 134703328591940) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539291)) (node (node (lf 10625756967207516209168) (lf 8412724198492798189612) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 126457260597442) (lf 138003608600588) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251)) (lf 11543085067))) (node (node (node (lf 4630814725) (lf 774704903586414620) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 1116994970223034426) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 1103475377931894816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 5704425491) (lf 11543429164) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 1008916274808094792) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034212570) (lf 1103490771766001706) (lf 15034212570) (lf 15034212570)) (node (lf 3522869) (lf 111063023288394) (lf 3522869) (lf 3522869))) (node (node (lf 14698373275) (lf 15033253984) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118384) (lf 1103472077786349576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282196222757368004680) (lf 1103512764146368586) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342697)) (node (node (lf 3422904355) (lf 837769593363054646) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 134702523645972) (lf 13490512069) (lf 13490512069)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543)) (lf 864785690750451723))) (node (node (node (lf 1122313) (lf 837755298369716252) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 8486403099391829803072) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 137999447556128) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 1252047979033059334) (lf 12214681654) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 136352328261814) (lf 8412724220483030745172) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 134705074012208) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 8781623061066245931070) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 7084387488397454164012) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1130514566271811592) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 5903624711100845686792) (lf 7315742821) (lf 7315742821)) (lf 3408249)) (node (node (lf 6778298373) (lf 900819988146356278) (lf 6778298373) (lf 6778298373)) (node (lf 7181393995) (lf 1103472078725873686) (lf 7181393995) (lf 7181393995)) (node (lf 66528440295513) (lf 7969885229540465754124) (lf 66528440295513) (lf 66528440295513)) (lf 1026922976333217803))) (node (node (node (lf 95118293049477) (lf 900805694495195164) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352044) (lf 8412697187890150195264) (lf 12886352044) (lf 12886352044)) (node (lf 136904298930377) (lf 1130514568150859812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 972868785957175334) (lf 3277089) (lf 3277089))) (node (node (lf 10805747849) (lf 123158187999296) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 1117015860944044118) (lf 12953559227) (lf 12953559227)) (node (lf 13134568226422340206660) (lf 1103489673596534846) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391829) (lf 122060287049816) (lf 3391829) (lf 3391829))) (node (node (lf 1319063) (lf 954857684774584364) (lf 1319063) (lf 1319063)) (node (lf 1026937276696404162) (lf 1130491476795719692) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13503516619794991923246) (lf 7969876220142187741192) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 981884781439172662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182526178525196) (lf 1103500666028621846) (lf 182526178525196) (lf 182526178525196)) (node (lf 2007261) (lf 855765300040679444) (lf 2007261) (lf 2007261)) (lf 1026937269984591883)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 7822320309438543102010) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1130512368456482842) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 972878684917268506) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 1008892085552283676) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 9150539933640156676168) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130522264866586662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 972881985465417790) (lf 3506477) (lf 3506477))) (node (node (lf 10404224881745549475850) (lf 14630469718) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105565935583414) (lf 1035953265735155812) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407143297191) (lf 134705074192454) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 15100813469) (lf 1026915280154820652) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 1103464382010146836) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 999880490532110348) (lf 2023635) (lf 2023635)) (lf 13422362631))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 9150566947541339553850) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 138001058627616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 882806693040783396) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 126455380754476) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1117002666804592712) (lf 105015642841255) (lf 105015642841255)) (node (lf 23623114784) (lf 1103500667370799146) (lf 23623114784) (lf 23623114784)) (node (lf 3522871) (lf 14899675240) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 136354743648356) (lf 18143888236565) (lf 18143888236565)) (node (lf 869298094524989600) (lf 1103475376321282056) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030211084331) (lf 134704670769240) (lf 61030211084331) (lf 61030211084331)) (lf 3457387)) (node (node (lf 12013838499) (lf 864791189785149494) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1130512368053829652) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 7231862344203410636812) (lf 8121147447) (lf 8121147447)) (lf 94565113888779))) (node (node (node (lf 1188989884648439812) (lf 9150422815860589019164) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228243499) (lf 8043735284817523802176) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1103475378200330276) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 122058140074022) (lf 3244315) (lf 3244315))) (node (node (lf 1499287) (lf 116560715481146) (lf 1499287) (lf 1499287)) (node (lf 1414164371814629418) (lf 1026937270387376212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024035) (lf 134702926594110) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 891820485338775620) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230797) (lf 9150422824656682041388) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704851525) (lf 138003608567816) (lf 5704851525) (lf 5704851525)) (node (lf 7315693613) (lf 7231862342004387381256) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 94569074278532) (lf 8412670160794827784246) (lf 94569074278532) (lf 94569074278532)) (node (lf 14631395522) (lf 1103475377260806166) (lf 14631395522) (lf 14631395522)) (node (lf 206716307046488) (lf 7010456383720266088468) (lf 206716307046488) (lf 206716307046488)) (lf 954868679756480523))) (node (node (node (lf 11544002701) (lf 8265096193911231774748) (lf 11544002701) (lf 11544002701)) (node (lf 417827) (lf 8412724209487914467392) (lf 417827) (lf 417827)) (node (lf 1117015867454554312) (lf 134701181108260) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 855785095679164458) (lf 3162407) (lf 3162407))) (node (node (lf 14563844233) (lf 136352327729216) (lf 14563844233) (lf 14563844233)) (node (lf 12953559197) (lf 1117019159478976598) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 1130514569895690302) (lf 130307497435301) (lf 130307497435301)) (lf 3359063)) (node (node (lf 1564827) (lf 954857686116761644) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 1130494775330652172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941681) (lf 999917873659576328) (lf 1941681) (lf 1941681)) (lf 3539327)) (node (node (lf 126456052375714) (lf 1008906379203444790) (lf 126456052375714) (lf 126456052375714)) (node (lf 1843401) (lf 1130534358420930582) (lf 1843401) (lf 1843401)) (node (lf 1810621) (lf 972878684648833046) (lf 1810621) (lf 1810621)) (lf 123151745466379))))))
set_option maxRecDepth 524288 in
private def p32705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177420687570e1e121a312c6250df5418e38f84bca0c317ac197831ea0bf41743bac7750ea941762dc85daa0b7060468350598ef21c3e3b5870ea0ab15a429250518ad216025f4c5eb20aa23ac5f488fd0616062c19390510da92fa682a8be920b230641988c14a0b305d482a4be997d203342f588eb0b4e166c182831311ae0b3c16347598eb61d625f4d05517d203b482a817517a141562f588eb0be64154182830b062623f446b82cf06712fa65f4817d1829415e38287230ef941562f588eb124e170c30487790ed61b0c81c46f78ed61bda828c76b0d864142829c27d053141462f5903911d5413e1f38cfea097086c6595049864217ac8259048a09b17ac50d904b86260c2c4e45049861a26da823c5c30c11411613e8296a08733fc1fd8d0aa0830ec4015805ca07f40b45e8503d8bd217ac0528157027540ee141831305c140e613e82e08eeb1ddc3ba8f8ea067303c2a38c209fef40cc7fb503784aa095c643503580a22d046628cb907560182819c1790be617c4817817f030e40cc0b680c50202133c45a88c31176117c69e5033903240cc7d38b9718520504629503380fe2e968198ba516d604fc5b94ba5828a05045d250339752300c0a18b76a06302545bb502f8bd60b54169831ea03f09f480f502d81a2027404c8ba4a057082c814c0891f861a32345c7630d15409e2f48cbd1e9a32e2812c1b30a2a07da811c67520431d4c3174ff38bd20fec1fe8c9b1e9a325a06cc05101123fcc06c501f852e3ddc17046c18eee1b0280ec50f0a2a349280dc09501262cd280cc297202f3e342ed50158bde1602357c6af052d404e64d85151a3518e63b286389f573eac1374f218b1e17b4790874aa02318a4304500f8c523e3a806c04300f1402e035805303663fe410586818d0240263b2868ca00f014c7fc4fef8be617c407580e502d9192e2f985f1007200ec0b8462187f60ff468d461f8dce0224310864a8c1f19fc343860f0c3e18ac3728feea00b1914044461781121904322860f0c2e18ac3708fef9fde0172801c7530dc1400634387190dc93ffe7f8826e9ffb014c02a8c969ff706b410d4ff9836607c27f2c5e907c53f762f483fb07fa334c7a68cd09fb73d3469046138d7e3f6c3098ff696f7016400180d08c273f2c7da85e9056605e40fd8187003e06b40dd83e71fba33640288cc11a62184c10f822116f53f6e7ed81bb1fc93fde0c38cee9feb1d4c3294ff38ca61d4c3224ff18c3e1aaa7f7c00707153fb62a38bf49fd701a40358c0e9fd3010c0ef4fe78ec6193a7d4c0510052024402c80891f5218aa7edcfdb1fcb061c7f08cee9fc70f8c6264fe1856607ea7efc7450cc1184e130806b07f6151c105868d0c26190c044809518a53f760c3818317f53f6e2f985ef1fb2092c00b807c9fb317ac7ebc1c304353f562f5832f1fa70acc18f461b8d0a186c32a80d09fa30c8414f831e9f6f3edc33f4fcf8ec619fa7e6c7650cb93f2e2f985ef0bd6093c7e4c2531f8f06f410d4fc58ec61b7a7e1c7650c853f060c980891f5219c27dfc32f04ed3ef632a87450d093eee06880591f73193c7dbc7630c55193633987650c993ed62f582169f67187c343473b8ed61cea7d8c6870112187c32441e183c2005c0f34faf836607ba7d6c26d1f5702243518fa98ec619025e6c13d027e05045e68b9d1f4f010403c4fa59a523d3469c4fa3837607ea7d0cf130bb13e7e00c8f9d803e077a7cdc03f1e5d3e662e08f978c0e18a63ba86290ecf1d9c2f64f178b723c5a35fc1871a91189e31386be9eef3ddc36041c7838a071c2d74f958b620b542f14f9388ea16c416a85e48bc316c423885e08c4b18943af4f918b6a18027c7c5b90c113e363ab8f8b8ed61aba7c4c26906493e1e2e785b105a6178a7c2c5c7070e1122358c5ed097e1ac43b44f838b9e16c416885e4838307040104f81831e051c2da84bd0166113c21c4f7f8b8a182235cc7770d713df623e8f6c9ef712ec37b86b18ed61c72311c6b1064e188c36b4f798eea3dde3bb86ac9eeb0a6479ec5ed1e7a1ac23a7c74f0b1d3dce33486f98eb61be27b8c7150e461b227b7c6f50e1b1ddc3864f6d8b6217827b5c6230d7a0aa27b4c4490dea1bfe3bb86fe9ecf17ac17782f1051e08527b2c75b0d613d8e17f86009ec317647afc4bb0e3f1d643ad871e9ebb16cc28085fb086d3d6e2e2830d054d3d662298f57880a10927aac015003a0de27a9c1bf037a3d1a7a8cf471e9f06f410a4f4d86a20f9a000c0050002095c0f88f4b84de3d2633f87630d450bce2f582f905e53d1e2f582f29e8b0bf43004f438dc63d063a286549e7f17b43948f3d8eb61db20e0c1bf038216ba79dc5e10b9a0e722f3c5b10bcd3ce626586009e6f130c3004f358bd628d21efc34b07bd3cce1db8f3186920e5a797c3c500c93cb61df83969e570efc1ca4f298bda0c943b4876b0da93c9e18086009e4b0f5c2ac84851e4717b43868f218eee1d9a78fc7570e4f1dac3934f1d845a3c6e2f6869d0e921dba78cc3d709153c5e2ed8f158c0e3c4e3aa8f118eee1dd2787c5a90b3e07ec2944f0d8b7e177220bc415082e0082785c5dd1e13161c14b4f0785060c1c16f4f05881a12121dac45707693c0e781845908b6294a781ca4f08c629b2780ceff139e118c4f44eff88b2116c4e84efd88b223da1dac3870769) (ReplayFast.packedGroup 6 0x2ebc3668fa721b6321c12f838585ba0c52188c18b019a18340c480790122013c1c28c0b192601a404e82a50542323c8698b7f062204f409f8baf1f4e087486d8c8704be0b747f9900d18ba040401481b1193e0824347868d0ea61d9431786530ce6016c069845703313fce3068c0b1926321c12f821d00d2013c64582990d6e1b743bf8fad1fe6181286dc21d009e429c11c8c8b18ba0964014826d00b2435681086a68623434c5bf860d181601e404885eb03262dec33b831105ba1d1464386a9042e429c10e826d1915434e3068c0b00d201e404885eb0282064c5bd867705ba1d14643863d042e0874012807496f70274034903d023d0e160c5860d0122013c2f985f1054630648258069013a2dec09e816d02de434c0c98041067619d433b90a70ea61d1465986150c5e194c323825d01a6022486a805b00260e7c1c28341072a33f286ac02920ea31b25bdc2a321a901e62f5832100f20a7c18f8b7b0546434c86acd030c1a062c06681890bd2436c25b84b921a9436e011802500f62e2a86ac60d18320244027805b0c5e1d4c33a90d70329412e2f581ad0366412a681c18b019a18340c485e9073e435467c83af1a06131425b50d58c1a306404e818b019a0624048804f21aa034c32787630ce2435c0ca90d98972100286bc13f02822eec30d8b8aa1ab17a425b84c51a0611148418cfca1a718342f5829f063e0a8c60c809d031603340c48091009e17a409e90d5032a19d43a9862f0ca6434c069839f096e13146818445075e33f48418cf8a1ab062c30685eb053e0c7c06681890bd241e2869c0912167013c030503d8bd219743b28673206f41e40ca4b7b864217ac03c829f063e0c34649461b808201ea03cc32101220334306804f0c3607dc6058069212e193c32a87630e8a18ac3238b7b011201e462e8c838052016203cc091009e0164011802516fe403403c8c8b047240da5d4c02519052dee2f485a70b46166c7f98cab194615e40c382cd192626bc82483d919363d3429441f78122183434881f718222dec60390a1181e09745d44b7b8122183402781af17522dec1328719185a1a1c85941f78d2240f4048804f212e193c3b1862b03ee2e1401280588d23024412b8ba883ef013c84b86550e8a1a1432787630c5602440fb8ba900b2099400280290d2242ce0f9850b0af1320e0a080748d2333248508c8283ef013c84b86550e8a1a44342864700d202440d9825d011207dc28582770af208741058209216615b416e81871a15319663281b304ba02240fb8fdd0a1642e62bc8cdc8c37186c2f985f1031618340b7903d809e40f484b864f0ec618ac32a87450d0a02440278ba900b2095c12e8265000a00a463281f3214e142c2bc8cc8a07b02443068ba904ae097460890a7181d186e306813d0122033402785e9181601a404e90970caa194c3a287530c8e197c08f81210c360f8c64d461b80d2169c2cd8ca3030e0b34649904906120f64044460d8302186c3068ca28dbf097c12a8ccc8c1b3f64306906702ea06040bf804f0bd217ac6838c5319820244035825f0dbe022432086450ec61d4c31b86710ca642e406883210646025c001809919b204ec5e38277027a40f410e8075172d1b7e0c090d11fca34c2306d0670c3605d40c0817f009e17a414f8ca31a0e314c7ec8091198201ac12f8fa318fa00a40d88fa900b218ac3b186df0c1a43446988f4d07ce348400f83410696080c0098d150a16033c1d2838ca1a30fe41fd8d211a92433e28f8578a19b151c6985041809e4102865c267199143267ec85ef0b02147c65c8cd1189233f412f8093218f0c8c1394c619f52318285dc3a5071542de28581fc8c3706040be861b17f53fee2f58faf03de3fec5f0461b82ea015c30d90b70122406c61d50b7a17642dc862c26317513eee2f58faf03de3fec61c4ba9809e2dec38c868703de00340028fba8c3742ec0c0804f0bd642dc131861b16f61c643438faf03de3fec6604b7b809e18cc32b8b7a8c3742dc13190bb02ea013c048808b16ee40f48538ba91872026430d8fae935f17a42f5830b135d430e1f18d30a18331347a68c48a173013c2f485eb01a2064c04b90b8a17742ec83350bf811219043b186a304e542f62be8bfea0cf05f483350bb854642da85cc13d027542de0bf905aa16b33341518be4a16709740d9806b0c8e1a1404481f70a1615b42bc8d48a1633fd432f4fc7a092286a7e1c01301123f0c30846938e321a4a632c5eb18ca3f1c65650af856a4182856d0ad185942860de90a0a15b0b7466450ab87ce334a854c1bd049d1b9e36886e6a14f17ac11a8216a05b17a42f5902d01a2025c09d50a5995a0b746664fd38bd63f4a851d07b065542862f582330431427e8118192a13b0acc19d4fe183763f8284dc2dd023d4266027808b00ea016c810863aa12f0274068509585ba0822849c40d090d42460358208a0d741ac04446af8ed61aba847c30b064942362d185930bde140a845c7790d871dac3615089809e02440c980d11fea19d2843c7450d21421622784cea1070d241ca50818d2641fe38c863ea0fb08fc13b500d847e403283dc7590dad41e625c84b6a0ef1a4c00987190c3941d611f807ca0e7176c838c5ed0eae1dac3b4506f802a00e4836c173027541ae3a28646a0d317cc07b80fd0671419e0c08bfaa0cb)) (q (ReplayFast.packedGroup 6 0x1e42bc851f0a16008c3068fd91fd617a462b8c490756185c1fc8fe28c2f013c30b46ab80464384629802321c205e468342a587f60a92352c0230d4a31640bd8d488d4b013c30680790046184c7ec856d0d4a3fac3558be50a8e0a9404486450ea61b84152804f0bd215ac366817b189a3d341f38c4906820d2c1c583a5188d1b3602785e91a623d341f38d2106820d2c36642a58bd22e22150c2a505423c82355cbe90d562f9661c8bd182f63302355c2dd0d552e2683f83fd02f62e224e0cf4d1a611aae2f588ea8d4b4384683462180f23f64659860d1fd6013c2f480290362004c10583410a8e413a011c5ef00461602138c6211a520fe469c40619a0e06145f640238c1a01e47ec8feb009e15e428f8271043a1a9412a822100c2061c6a380231fca18ac698876321a209b6320808880c309c43528221043a01e42bc851f0c1a3f647f5804f00c2008c692826d07f23f9469a40618d4a095403c8579031618347ec8feb009e18ac31787630ea6190435380892192431c1fc8fe519fd008e027806100b20eac011807d171d1a9603c85790a3e3f6402b8cc1030e06142b68cb317c2431c86a903484e301e42bc851f0c1a3f647f5804f1fca09c46608cb9197a061c1fc856d1f5509c603c8fd91fca15e428f860d1fd6013c12a86a5030e1aac1388323183e30841fc8fac8d4b01e42bc851f0c1a3f647f5804f1a4234c41fc8faa84e3095403c85f31fb23f942bc851f031618347f5804f0bd217ac19d86ab06460b747d682711426286c35386a507b21d4c3b28d351a3618bc34683ab0412001402e46ab80f215e428f804f1a1233f41d5826f0d56018438c863292af0c8c16e89568adb1b7c12c8cb284db3f646628255011219043b186a3218e09cc68483211fa633ca03cc26d194615b403c817704da013c2f589c118a602442be8cd90646438c0d681b3043633025d4c0930afa30ea4e0c079030609b4683456d80f2060c2b6863f8c7e09941338c928c7f32ac1318d0a8adb09b46a4856d00f2060c136860d0bd2328c6838c290c7e330416e89c107f60ff45c4cfdb1a61270631f8cc1036618346148069009e17a404486430c8a1d943a9868d0dc2083c2a38d311e9a0f9c690834106961454366d0bb1a2918fe3068c2900d2013c2f485eb0436007c0d681bd07ce31f4698802907f60cd4044850b0a2a190469087630c5643722b6c07902ee09b40488c5280f309b403c8bfa866b3ec40f8426d80f206145ee818717da05ec5ea85a70b360b341369049062218fc3068bd100d2098c048804f066a1a1c38c864901120f647f28bf4866b098c18681ee84db01e40c28bdd0c7e18345e88069030e2fb4131817b17aa02442d3859b059a013c2f4826d03e2142c2b6857917ca2ffc28a8bf31e9a2fd41fd80890c82190c3b187650c6e1a3419a8be105ba151c107456d8c7e18345e8806917aa02445f6804f0be609a419d904d21c62ffc2b690be8c7f17ac0d681b304362f82136c04f00f206140c38bed0c1a2f445ee817b17aa024413682630cfe1d8c351863f04e642d231fc18500f205ec5ea80910c1a2f440348bdd030e2fb4131804f0d0e1c6432480890d061d4c347863f066a2f840d982dd041e15bc85e43358c1a06145e8806902f62f5404885eb042e429c10e8ba916dd09b603482630bd217ac7fd86870cfe1a0c38c87630ea6192435186cd01120c5416e8be10436085c00f821d07ce09b45fa8be507f642f203cc5a70b36033403c89c12112437c18282cd1712439c7dd82a3019a0cd2860c2a3218941fe2f483fb07fa430219ac3050c1a17ac0c48cef19b20cd40fb907f134d439e03c89c12112437c15180cd0b4e166c18282cd1712098c02780931e923eec8738d489f773eec5c450e780d2098c2f590e719820b7446250e78bd217ac10d8217003e08741f38fad07f634c2872c21d042d3d262bc850b1e9207d25c4c60d171142fe132804f012642fa871c2570af2142c0f88f499e9209ca86fc07921a74384869508980f2422486f90e182f6061c62150df80f2422486950dd872e436e1cf805c8e9b1dac3a6858ea1a7341c0bc8c52a113270406685a70b360c1415182cd20c141fe0348263009e17ac16e811d1982086c10b90a7035a08745cb81ef0116009403a907f0d0d41862f58ff3861623127ddc2a304c6013c0bd90970caa1d143428fba990708741044c698ea6194c84b4b89985205ec60149c180f230d40bd8ca2935f0c344d64311861a26ba0fbc5e90bd627041898a1280f30c440c380791946061c0fb8b890cee1d143548cd90122095c1394b898122064c09e8b89030e18346148141172e31f4632c04300f52e262f581f7012218345d7862f0ea619d435381931712304412b826d043a087c10b8c0e971304f40c3813f028233645cb8bc704ae09b410e8fa683ef07dc14f864f830e418467741f78c1a1a443278c11182a0cbc0fb464f8d2202440278069013a425c844864f0caa04f40a087630e8a07dc31586470d0a2ebc632832f17112ebe0278c8297132e248068c68862301e4048860d009e0c445d786911fe63064666809d212e4224327813d02821d8c6818b8b0c56016c806802918d93fce1888baf0122431264fc27506752ebe188818b019a18340c480790122013c6058c93013a425c86990890ca62dfc09e813f0ea6) (ReplayFast.packedGroup 6 0xb7467e8d0b1e9a0f7467f46cd877a1002152c13d198206e415290d718850a962f485eb05ba2e3c5dd8a3c837331646858bcd05ba0874092800d0411046e08c860d00f23f647f5804f0bd2046c0bc817b1a0e2efc66089c10112190c3b2868d037234847a68d491a620b740dbc547036d06e603c8119023605ec0dc411b823201e42f486cd030e061408d8bbf17422f6429f8f4d219e410c16e8be516f60a925f2cbff07f62fd229fc185030e046430680791fb23fac624903d0a7d2f667ec8cb9219e15125dfcbbf04be098467e90cf1a152efe7ec8cb31972433c6144ba182361b340c281870232183403c8fd91fd6013c2f480890c861d9432e868d0a7e3d34867862f1742047c006809d041e3fb45ff4ba18d9a046c31786410ec619c40c385e905ba40dc621462f8c8a1d4c32986410ec619c40c380791fb232cc6238c388a7f2fcc65c8cfd013a426a08dc53f0d4a046c152c2a518b1046e03c8fd902321514043811b023a04f4011860d1fd6013c09f814117420fec7f28bc11722346c8068fa718ee087401481b104121a3c3a986150c5e004c02d8341073e0e525d0c3cf0c4128ee3a986148a8b409c1fd8cc88a7f1b340c2818700f23f6451d853f0a8330a47ed453f8d9a061c0c28a3b023a04f408c80230c1a01e47ec8feb009e17a404486410c8619143b187650ea618ac338868d0ca62f1c5c78f4d0a7e31646268547041a01cc10e807f16ed14fe08d811d027a06140c381190046183403c8fd91fd6013c2f4813f02822e846799097081a0a7c25b84b9033215045df853f0a8a151c1508cfe977f183403c8fd91fd6013c1079049000a340c02d4541853e342c31090490a9215041504ba197422dbc8068bd8971f04f4624813f02822efc5c7900d1f4e320c6394bc78c1a01e47ec8feb009e022432287530ca619043b18671004632cc61c8be118ae40346304a3b827a0464011860d00f23f647f590cf18922fcc65c8cfd0282097c5c7900d1f5231ca366c1190c1a01e47ec8feb009e17ac66089c1147606245e386bf04c2022432086450ec61d4c33886530d9a2fec7e88c528d9b183403c8fd91fd604644e0804f198228ec0c48bc70d7e098404486430eca1a342f4813d023a1b346904bc7804601e430681891faa04648678ce6947701e408c89c11fb233043068feb009e17a40c18d0705ba097c0448a3b0c861d9432e868d062a047c006820f1a4235245ddcf4d219927062f48d2121a2270251dc13d00f23f6408c8cc10306341c12f82dd0c1a3fac02785e90112190c3b2868d062a34846a486cd98a63d3409f81411a622f1c5cb85471f4e087410646218bd23e9218ac11900f206e68678d208233183403c8fd91fd6013c35286cd023230b46078d2504c2022208cc3150d4a01e47ec85e90bd6188408c81b9147a28ec0c38cb31a162f942a38cfe947717a431081190bd606e451e8fb10d4a0e0c30685a30b36062435f856b0a4628ea0dcc62102323ec418a81b91776061c8708b7b17d92eee3108fb10d9a1a9430680791fb23fac0278fbb177602227ddc1b90c423eea0dcc621023606e2310c3150c41046608c8fb1062a1b34352860d00f23f647f5804f1fa602245dd81871fb732cc1308d0a977701e47ec860d03122eec35f4fd3862a17a432087630ce23eec81b90e09f7719143a986530c821d8c3388fb1004601e4306804f0bd606247ea8c3f1f763f460c98fd1212d3eee5fd8fb1862a03340c1806097cb183403c8fd91fd61b3402783150d4a342c6598261011217a41f38be5069633e208cc315023206e4310c18b21a506e6310818703712eee1308cc08373188401181b900f1188609e83150d9a1a94011860d00f23f647f5804f1966342c6218261027e05040448bbb1716190c8068fa70eca31b410e86110d1a1882692c6cd0d4a01e430685e919b60f9c5f2834b18392f665f08b6f17b23e9c641c1b1190533ce02780d2976701ec5cb43158c1a01e47ec8feb0d9a013c3528c29011219143a986530c821d8c3388fe519b60c545e88c3918ae2ecc6238cc0976701e47ec813d027e186c5d943158d4a3f9466d860d00f23f647f586cd009e30a404486430eca1a3416e8cf30412087418a4cf38d4a01e41c181ad0b46166c29181fc862b1a947f28cdb05ba183403c8fd91fd61b340278c290112191c3a286cf0706008c2d1859b0a46080413b829f06420c5266dc0791fb21834668cbe9206630b21eec54707b9331616d8f20988f183403c8fd9181e013c6234c5780f23f6461c860d181e013c5c181411982311e0c28be1212e2dec18381929853097c8654be58c8a1d4c3708341003e013c1d290b707152e2614f81fa8d9b1a941c186ab9fca09c2352c57d004506e67ea8cee8047008c0dc8ccd030e33620dcc079004617a40dc8fdd19ba433c66883f907c6334a0dcc0791fb2008c656825f0c1a304416e8feb009e17a42f580890c861d9434686a519a23d3466990cf19ba151c51e81b7841e08343018483037206dc2b08f2087b7097c16e800f002204941ed820e8d4b183403c8fd91fd6008c656825f009e022432287530dc217a466d83ab0d4a0e2c1a0834721551a96285850d2171008e30680791fb23fac35285790a16147c3558259004605ec3668d211a8e185e1d586168d9b34842f483f92185008e35582590d4a))) (q (q (ReplayFast.packedGroup 6 0xc4469c85a30b3617ac16e89b70ad614944da43db87b60c562be802f0be617c42d385a30b3617ac2a282cd062a05ec31790a7043605bc00f860d000e17a459e8b2d166a2c9c1518141109e0f5c424462f862a05ec2d3859b0a8a0b342be802f0c5e0efc5d0865c8d57151c7e3465d8b4e166c166862f0be617c42f5816f0cba0b7435585472092217450d906917491aae2f58cab18b22e745ff82a30d4b0504420465d8bd217ac6648c8717062f8461c82a3028221244208603109d0c562d3859b0a8a0b342be802f0b4617ac18a821b003e30fc306c5251e590c5666082dd188e0c522a2c57d005e17ac0bb8185187e0efc7f78065002e00e410d83dd99820b742f58d4918a62e5c2a3814110b90c562f58bbb136d0c462f58cbd042e09d483088c6805f01a47fe860d04e218fc18a8cff19260a9467e904b068e01845f6809d0622151c659865d214231b401780130c221d943218089011a434a188c59b192618341528cfd0a2a001c5a585a30a5a17cc2f885eb0622291c08e8d07115233840bd80fd02d901860668060862b166c30685a30a5a169c2f58315193634e480986ab07b7061469843158c1a18fc2cd85a30a5a09c47fe80690be617c42d385eb18620b342a2817b18c20f6c10290a1214e085c10d816f043a06b418a83dd192e2f7461a86a518ba0d1c04e8141005e02340098a3b00e90f761518bf317aa2dbc28a808d06690c561ee8957062a325a4abd01d07bb17a42f589b513ea047442643db8b36168c29685eb12ae0f6c64b8c87194e0b742a383dc98c3166c2d1852d0be617c42f485eb19562ffc69482a31a9a14444da89f5215a0474853816f109915162d3859b18620b3430685449863061461846ab859a2fd415189b505ba0c2c65e86ab138d0f6e15183db05ba2f824abc5eb12ae188616e86208c5f001c5a082dd0c5d315e2068f248a8b311c2cd85a30a5a328c2f4854513ea40746a445458bd6120c6a4901d140e26d42a1853d05b70b6c2a24a3b947618ea624c841061a214a1edc5eb05462fcc5ff8ba907b518be00385eb167a2cb43178b66974300e40324957999217a42d1859b0bd632e42968ba1136a27d4503860385b6120c3018956988f328c1518bfa987f001c5af4c31800e2d7c5f2c0f119dd2f661eb81f6978f013c5e38088979b0fe48678cfc978f013c32287530ca62e240684bbf8646064a5ddc5471a912ea65d48bfe8dbf334c656854719b915b636f856d19592ea62a38be09743332428a8c8697233f14315431199260a942f485a30b3614b467e8515161907de18881f6971f0c8c0fb4b7b842e32ca5bbc13d00f5270616d89578a8614f479046eb84ba3eba355c275042d1a9664390a716fd19765c590a7196518be15186218a8e26da306c5a30b36008a0dbc68d036d036603480d8836f0b7412f8069036d15163018f2080bb151402e8cb88a8b0e0c1fc805d197914fe12c82631915036604e82a301b10f762868a4687b7145452343d18a863c8218ac50d194d0a9635f8d0a801f003c04441b99722093c0cec22112ad049610f8ff6823717ac10d801f00f317a41f3405d8b46166c7ec80238a5215e2007c64520420172003c60d000e024c0078c111fca15f466d400f9fca003c0bd8d310046003c0bd8079000e024c08c8d491fb233040bc8d0705ba05dc2d3859b0bd6151c690811b1a7a3cd40d081a3143629048248459058e0b4c525411b877a13342004023801e05ec00380931fca34c466c80791fb2001c045800f02f633040bc8d0705ba05dc5fd809d023602143068feb068e35245cb8547004631f4806819d20f9046e0038093001e05ec08cc57d19b1003e0038093012201e461d800f1faa30fa007c00701223f9462680791fb230e40078c590a8e17a42f58c4302320b741e98a3c8233001c048808b16ee3f9462680791fb230e40078c590a8e024c61d80850c1a3fac62182dd18a606145ea809d004630c40dd823f1fd1008e0278029036241dc107400f800e02445d4400780f218342f48119000e307c7a690cf19b5001e08c860d00f23f647f5804f0236001c0bb817902f62efc4e080890c861d9432e868d0dd6008c86785e900463d34660800f07b6027409282dd1a0d003e5ff800f1a15008e5f98cb919fa003e04e82dd0249001e08d81190c1a01e47ec8feb009e17a42f5800f030e06145df86a5000e14fc7a68023037219743b2864301122f9482182dd147a2dec2b78c5883730484091809d05ba2fb2011c0790232061c5df860d1fb23fac02785450c5e0222003c6a5001e061c08d81190bd217ac09e82a5000e1aac7a6904305ba28f42b783d10c41001e09e82a50d4a01e408c800f030e2efc0c2811b004618347ec8feb009e17a404486410c861d8c3b2862b0cba1a3437581b9062a3d341ed809d024a0b746218cff1a060f74003805a87b72fb45fa83db07b90c5667e82dd171d0a9635280790232003c0c38bbf030a3f642a28bc6801f01e47ec800f062a04645df86bf04c2008c7ea8cb0801f0c5403c80230232270408d860d1fb23fac0278089001e3f5435f8ba1054a17a47a6860d00f23f647f5804f0112190c3b286eb0c821d8c315811b17760f746744bbb809e0d0400390db07292e8608c8ce6854b01e47ec8cb0801f190c3b286eb0d1a19747f585e9054a048c090800f1982) (ReplayFast.packedGroup 6 0x19143a986e10af2142c684838b07463e6c67c40d98be6020c19d802f1fb2001c06c8b57189a06e469880390629036601780830be60cec06c8119032e0b741c282a501b20b741c28fd90be6164c2d185ef1e5e140431781bb03c90c4606e80b0854b3f6418a83da832f17cc19d8fd90ada32b46648c390646065c1df8ba1187217cc2f885e90bd605bc1888b82832f3f646568c390646330404a83fb1fd617a465c8055011219043b18671054a065c25b42a580aa33042f985f10bd205bc83c8544823300bc04185f3067603647ec856d1fd6433c08c82a505ba0c541c2c5e90bd600ec01c864b174a21641eb885c862b17a41c242a5995a30e402e8cb9012a015418a41198be60cec7ec85eb0312037c0fb8cc10232314c16e83230cb903667ec80070bd217ac5a08b430c7e2cd2041c02f1fb2001c2c985a30b3617bc2be8083169633fc65982a50a8e083467e85231a1207f4286801703763cbc636850319f213cc58f40838afa00bc7ec80070b26168c2cd85ef0bd6020c5ab8cbd1a720b741068d1b0a4634d40fe850d002e06ec7978c770a06343c2798a42810715f4041802f0bd2168c2cd80d9041a148c0fe8017070b0e1403243dd8a1a0b6e2228924841b0efc0dbc06500323caa06ccfd90a82001c2c985e90b4617bc2f58b6716820fec2a382dd147a06dc3b2874301b22d4c2bb8b630a1607f479981bb169e140459c84f3148903661fd80070aee14345b140839a0e34c40178fd91fd615f46148c3f01b209dc10e848319de0f740418d491982151c16e82db041a0a7c15c868f18d22fea241c3fb1a910f767ec8c291fd617ac6a48cc10a8e0b743ec9029041903667ec85f30be20ce406c816f07b903662d1859b0072019416783bf0a460802017c02f01b20f6660a800702062cc2017c0d91816014c610806d005e306429f8c110be60cec601809507b230b41fd831487b3025460c83231816014c5f4848307b22e3c14f8f48890701b404a8053062b022432087630d46431a06cc0d9062a03640179015199a310c04a8c9304ae014c0038b4b0bd6341c241819d18da06bc2bc850b03e219fc3b186a304de087410f8b7a890717a41c2c3ff096d067601e806481b303640bd819c85b717ac16e86aa8543120c790419d81b2001c3468b5e81b30674017853f00d217cc2d3859b0bd60cec06c8c9b19a634e46268053064602546988185059a2fd482682a3134e0b742b78cbd21ca3eb206cc5f3005e0cec0ce85a70b3617ac3018185059a036410b82a1186a31645ea82a320c20b6a150c21d0b4e166c16681f7090614fc03483850646025482683d90c42150c29e860d17ba0a8416d4621995618360298fac870b169c2cd82cd03ee120c6458cdd216a0b6c792904885b707dc24185eb05b6413206cc5a70b360b342f9833b0a7e17ac30680d9186a30e462c8bd50546188206cc1f7090601a42f58323012a41341ec8ba900a2022432387450d9e0e142a385430a7a321c15180d9134e170c66243859956332415183848c1b17ac36f90a51f8d180e017860319b10b6e2a1853d05b6269a0cbc4b900722ddc0cb4603805e06743018c3f18a6328c01c85f30676169c2cd8d490c1a01a404a80530a7e0fec04486450ea61b842f9833b06461a0c24183fb00a6168c2cd85eb0a5a34841a385150722286454685c31381180e2f9833b0be205bc62985e90bd60c8c6a48b970623050443288530c0621aa104c5f30bde17ac7e48216833b06742f5821b0622007c2d1859b0af208243214311805e06742f5821b035a005c2d1859b0af20c443438007167a2cd480d80530646438a188c01f000e168c2cd8b4304133cac294419d805e067464d820902f634c2104ccbd0366014c6698c4d06460254871419d8af2169c2d1859b0bd606740bb817b059a2f4416e8c3f0a5204141df8f6d0346311c69e89b91dfe26b20cec579005e17cc2d385a30b360cec1888185059a067410482dd0c9200e4343c5290d070efc0324649800e17ac59e8b43166a2cb419182a3134d08260c28848833b17cc017833b0b4e166c2bc8311030a0b340fb850b0a7e01a42f885ef0bd6093c0b7884905ba1a941048c35033a2dfa104c0531ff206cc02986870d061c643a986490d1e083c10483d9044240c404446a58b4e166c16685eb191630ec85a86a51709212629f8cad190e30e45f08053064602541518f4886230c4465141b9997a334c2f985ef0bd606e2420c17b0d1b040c677465d87ae286a321c17b187d18fe16e832314360f5c509462f849601f22a2c0690bd232b45c18c390282023c191819710d6219433b83d920d50c4602985f3005e0cec29f80690bd630fc66082dd19b20c446298323012a286c1ec80890c8e1d14367838517ca311a188c5f30676169c2cd83110a8a07da306cb8f0622151607882cc87b717cc2f785eb049e330466c8c53033a2e5a188c5f30b4e166c162833703ed00be2f5802f184215f466890a704362dcc00b8061800e2cc41f58f2f183900be00385a30b3617ac0178311169615f40308cb30436007c3064061862215f482182a50c7e324c8258cff000e2d2c017854700c20f6c87083bf1742014c0038b4b00d22e2c04680890c861d943468065041600f41118c6c87b7062418ac0071696040c67043118b4e166c2be831519360f6c1668bf50546)) (q (ReplayFast.packedGroup 6 0x522593ca3b0e21290e0c5833894771d642ee4a1389aa15424e0c4070915002602986e520063ecc802800903e126b603683fb04d9269e00a81de92af0d241dc839490cb011403d4859808e0792429c34707561dca31bc02d00a2023442481971fce18da424c14500e921062d981e48fb300ac04983b100b51dde25781728ee70e2c5c8805a8c7301d431c81948ee30a8c068476f808a01f23b6c4b10c011dae1aa83530b5d066615181991f7a07ba3b4c16300f51d961a783788ec71b4438884848eb7101c2424753835e2ebc7db81ee86670ccc300457f8afe18023a8c4010afe3ce23a7c04320e91d2e02583788c7318e433947498cfa0fc23a3d02303291d1613e82de8e87191433e83f4848f1b54192416582ca1802122c247048a180239fc16700f51ce600f837a8e6f16c430047359e9607c2395cf5303bd1ca630e86ac849b00e403d4249849a17f412447239e7e13ea390c34906f91c662f686bf064d0d3e1a7834d0b5d1c5602c870b9f7209c2384c6290c091c1632487038d4a12ea37dc3f10d0e1922342c40706be1092165c6410d0a3d0413842c38586168416546f1a0020e2a19ac0530669183e02a860e8107097c04146ef80d64252375c259218d1ba602a90248dc3019c84c46df8b623cea36ec25d20151b6e02381de80b3013c02c405f809e017a02dc04f00b5047e034811e83df014c0f7420b80d6082a090c06902410e3602a838c871701541c5407580ce01d21c4c05507110e3e02a838e824701a409141f380a607ca0f8c05303e107d602981f481a7014406940d580a2035206bc05101ad1b463ad874e8d9f1d6c38146bd8eb61af2365c75b0e51191e3b586468d331dac34c46678ed6199a30ac7530c2909b63b1826c8d7f1b7436d46b78dba1b2a355c6dd0d6d1a8636e86a08cdf1b7433746a58e461c82351c7230e291a7639187048d1b1c8c37d46878e461bc2336c7230cd919fe3a4873e8cfb1d24377467b8e921ba233bc7490e5518763bb861c8ce31ddc39c46618da21d1a32fc6d10e6d1976368870a8cb71c6439a46558e3219f2329c7450e11193e3a286768c231d94308464b8eca19ea2f6c7730bd919263b885ec8c8f1da42f646458ede17b2321c76d0bd9163e3a8858e8c3b1d2c2c740138c3a004a30cc6190025185630a80128c23184400943918122013c1c8464180a61baa138c09d01a30144068405d80ba09c231fd049209918be2e685e08a0716cc28142ef8bd60bba21cc5b50871127e2f4849e894317a425044a38bd2128a24ec5e9093914062d985008a1316cc28445058b661412283c5b30a0d10fe2da843e887716d421d44378b6a10da21ec5b50879178e2d885e28bcb16c42f242f58bd60bd2178c5eb05e10bb62f582ec894b17a42524061879a0182310c5cd1ed918361a88394800f001c5b34603800e2d6a2c9c00716ad15b60038b528a8b001c5a74541800e2d0a29fc0071681120e0038b3c87db001c59c43db800e2c9a1ecc00716950e4684f8058841f1d2434e416b85fa092a0b4c16b0bfe05a2041c06b05ba020c08f419980a60a8c84b4083841e421c3304061805e05fc030864f005d018601785a70b3601840c182c880c30a7c0178179060a17cc2f8818700c2020c85382a502de005c61f902f01fa2e944558bb307da403a041c29f00c200bc0bc85f30be20224041803901fa05b403d4083805e0cbc13b818702f209a418285f30be217bc0b78251007a03f45d2886b01062eca044c02f030e30fa030c089005e061c0bc90af023217cc2f88199214e0a940b78017187e03f48168ba50ca61d4c32f839100c22dca1c8c06d013a0f5c09041f78ec6196a0ccc02f030e33042a3857d0d7d02260178187215e2fea041c3ed1e5100be0448ce9005e020c04481170b4e166c0be82c717d217cc19b8bd919c1022604481030c850226017905b005e02240c08d308113020c0cc8fd90ada00bc0fb818121a2314c66c80950646014403685e90bd6022409d813d1f810226028806d0036025c0fd829f01a219543a286470112025466c41f7a0ce00ba0ccc02f20b600bc0be85a70b360b342f980830676001c2f885930b4a07dc5ab8c9b19a631345fa819901fa0a8c1918bc1021210e469689bd08463cbc68741f7805e020c0be85a70b360b342f9833b03ee045c1eb8be8832f02640684083805e05d40178083030233ba041c083005e066407e810900ca05f42c985a30b3617bc2be8f2f03020efc2808523032e2fec6a48d211a8e31f469e8d150a1a11142798af8870b00741bf4083810600ba18ac01d002a0f141be42a58bd6086a0f3c007168d06e60528020833300ec2f985f10bd217ac83741978be617c42f485eb03ca079c00d823f20d90466028805317b9020e003818116bd00be0178fd90106308466890cf183e0fe41a3811907b23f647f58c191806433c60f8055181e097c6088095011219143a986530dc219043b18671064617cc19d80071662169c2cd81b90376065c0fd81fd058e142c0cc80f307160e4422b8c24837330447ec8c0f0be617bc603824b043e22c20cbd0cf183e01540038b31037607ec07e80f1053e40fa08cc083005e3f642be8cd08107020c42086430105036600f837e810700bc7ec8feb0106036467f9015199a310c04a800716963f642b690cf179a33f402a83470112) (q (ReplayFast.packedGroup 6 0x429e2568438a14b17442708522a1432a6405c8874a13f02e4621509b90720d9441a5099932e0d944bd41e3837a078a84bc413093d425627480209f4316e47d08604a12320640ea882a870312bc1c04a61a122298422a8a84a123114422c8a68a11300641ca50878aba13da842c27b1e411a4e28a8692a103101c2124f138c0a3c4c2ee41f19f6607c283fc4c90c0141e60ef8506a0eb16d42d8847ea0df1bdc212506d883a16ba6d7c145027e36ba835c75920b941a62cf8f6ca0cf180c30046558caa076276ec36308a63b72830c3b11a192dee185905e8d3b16f4224869d16f5416e2be8526a0b30a8c348504f8e8e0162826c5631f6d412e35f8324a0931aac14e50438b7a17727c6c5db1f1a0a626bac3a7075a35d276fd0431dba0ecc76f5043875e0ec4775503f9dc634741d78d0c9dc70e941d583a91dc540f60d98334a06f143c659500784ba401a81ac2251f5535e66be83a11af140ce80b8dfc824b049429f406180c2164a818c13105120bba708c587053136e67c58dfc9b57138428149ad935a18aa295cf8b0539149e295859d0a4d35766ae8e11028636e26aec145027e36aa6abc5b3182935562dc86049aa70c2c7c746af8d5e1d5a6a8cd511aae353c0a08d549aa335446a981431ab935460a2813f1aa140b637b8cdc8ee700440028772a053062c0854ffb85f63fea813c5630a0140962028f84a03b0bf413a833ea02b173c16885e29df7159c3004eef9c1a0a5a776d0d504dd39ee18282cc9cdf31a473c8e6f0a1a39ea634cc691dda143c7774c698a22145477d471b897615a4634871aa0271824806c7030ef9402e1868f7f20030c947fec6bf0efd3fee255813102d93fe630084b106f13fbe17b833a9fdb12ac3004feb9a6a414a7f4c5670a113f8e27085289fbb10147c284bb0dfe1c6a696c5f91a59183e30781f09fb7086c10a82891fb30be41774fd5911a116444e4cb3835e1a4e13281f08cc712c421b463d838e07ea03ac2dd044201d408f8003001a32ca03ac6631fbe1a4c31e86ef000a01d2659c25519651a5624c8f4c8cc3070c10a457784161a5433085769fa70d641f04fd18c8a19fc2a54fc98cfe1c4a7e3c6710d5931ce17b8c729f8317ac17b86009f770e741e54d3d8b0a161c69e4fb789c214027d8c6870e59301e28185010096301a7d7c56100e60fde322867d07ed3e961b5837300410e1600a83849f330c341934f6b88de2fca7aec04501013d4e6b18e57074a39627a5c0b305353d263218f65052d179623a85e49e77172426d8f209b8f08946e34d498ab2352279cc5cd0bc53cd61a38fc2995732ac25e4f2f97f63162785c47b0bc93bfe2c7868d0849379e1eb8f049bbb379c6ee81411b253a162f686b72075394623584369c1b19dc3594dfd84f60a621e9c0b302e10f3e1e783d31f85307660e85ec9bd33cf48224ddf8eae3e2c8224dbb89aa13e26dac3d70a95353610383d71d0a37f41518e509a9313541038d4787ae154269ec4271a730a6469ac6ab0df934c620984a29a5b21041284d078cfe1532429c3f910a52ce659c854c9a07340c6834d258b7e3492681cd031bd2050c6da4d299ed61dea683cd071c19349615485dd0c4e1d82690c27d1ee9346e0d283389a2b069c0b746258c4a109a687c6d10ef5342e5bb86429a132fec2124d079bbe05146d34d03827e05046ca4cff828636ea67ec1c303f933e61d88cf389e62422677d0411f720342674c91706c22402115cf8b0c8e08ac14e4ce78ab615ac7cc4ce18ab6081c3b386c105bd07260e481cb0b5d337638e84bc99b706ec0fe4cd980fa0c0403d438f8a2a0e3a669c5c10c0d33461198ccd837a084a664c3270daa1b5c7c587591e15331626a84fa997341c4786465da0b2121a31ac65d0c6932ce110807521024242658c09d023d32b62038f2499571a943244ca78aca01f2651c11f2162034a64dc04b0041325e0d882232121324e2738c8b8ba216ba643c3fd0a1a0e2a641c54d060a08141764c7d8b06181263bcf650dad31ce18b828905d931b61898f0d1e261822634cf110c09318623d85e694870c145214c5d831612f262cc40508a2109a621c4051885314e8238c4d897a311e352877c9887114482384270df21dea61dc47b095e133a61cc4ad0c0130d625684369863199c38e4c2d8b521402614c70f171d30962098436983f11b45f94c1d8cde052a60ccbfb085530562b18600982316c41c0c3010aca18021bbc37700320e02605c045180f0d2c1bc4c039eda16742814bff84f61aac14b4bfb8d1a19225fac0b908552fce254841308712fb62ab8a1297cb1bdc39384f70b1210925f0c41308792f7618582e297b3156c2a7c7670ce2153a5eac45f0bb92f461b7843e979b09ec18682a89783191433f8550869b16a4281850100960d341bc4bbb8ce21a5a5d9c45516fe109a5d7c06900d62cf25d4c1a906712e9618282ee973b12ac5c54b978cda19225c7c71d09752e2e098849e970b0dbc7ae4b8384f20a625bfc68d16f71d7c2ee4b778df2109a5b9c5b90bb92dbe3ab85dc96cf1394271802096c7104c24e4b5f831642125adc2f90c012d5e2278b53818a10e25a7c0b902952d2e22a8b34968f1d9c13e86c105c92d0e83885d8968319f43894b3d84fa0b9259cc6710ecd284e036806b14252cd683885dc966301a40338b2d831e) (ReplayFast.packedGroup 6 0x1aac3ab8c1913c609ec2ed84f3052d432610283cd21cd008e39b8495224e008c5d94b7799ba0f345bb4cdd85f20bac13a916d0bd6337456f88a50172306450185c521922c8c39b84a7162a37f435a868d18b22bea864c0b91bfa1aac3b085dd08c2117c55d83ff1629008e8bb802299bb0be4175821119b9428622a888c98330be460c4cdd8ab209d41e686490d0e0fcc1f0806f229d306618b8bfb859e0cda011c5cd0046447a5eac06f04a5008e7e981fb00452ece2bc858096ef0d9444ec55d0df5153e871842885d708148bb916d05f217ac1e682eb2226153c8738885159215743b38f11113a113c57c8ae71eda303c2e789e295f3116c22c8a9d07fe2b6244ec5c3166a2b9c39b84a71dc62b622a7cadf158a2ddc2e1855915ba17b45e0854f0d5613442c5856922362b8459a829908b6116485083ff15ad0bae108820522da0be42f583cd05d61cdc2538495113a113c3108af921ce0d942ae8bb3113e11444474bb3889e02e45fd8f6d0bda173c3558dfd13d92be657c8b7715f6114458a4b778ab2432257ccb1308a22be244ec205113a439c5d99181111d227644e8a8915f62c544528405031e45c466e489d913a29bc4338a7f0ab202e4797489d840a22748b7888d0ef2170c3048c0f060a3f6c425489d817215645bb42eb840a45b41e682eb21ce22745ea88ab160202e41b2855d17f710148904bd5a2e6115423083ff154d2276873889d176702e41b2855d18312276455888f0b7a45ea175d16d079a2274253813705d522765d98205113a45cc8a38b1697672c8c57d8bb311492276102889d01722f545378a7f18b215645fd4bd5840a2f5444e42eb85d6440a5ead187162e441457e489d913a15645ea5187817234f48c2c5591669460e1b28f56a30310148bfc3650aba34228bec5b922f7157459a4c938bd60a2464951798ab2436a8bbc35107c1440e24f85ad1fb10bae1759102a2eb116456b517388be115457a90e715e545c637b8427084a02e48b78365114945be2ac8646a2db12ac0989102a2d709ec2068f20a2d30c344ed488b88aa222a8b3c289063a0bb28b2c5b316b5458e16b810aa2c309ec3574fd189aa155c7e8515f8a6624ea8aecb0508b22bba8adc11d10e9456629585dca2af16d45adc5eb16b545562e19010837310dc21c834b0371454e1a591528d8b1b1451dc5b91475454e23a8436a2a3118c22d8af4a29f443c129514d8b7a413a851d0a30bb9452e22c8ac4a2931154579514788a22bf28a2c58d052d450e2e2830d0c0d3dc67b889c0a1771d9c5e0870d217545061ac834b0a0144fe0e581bd0a0544f610d801f07cd2c9e2dc845f164e1d6a835d06b0ef544ee22a8461154d44e622a8af48e5309ec3948dfca26f3de4303513586ba1402899c45f166944c62ee912f8eae3e2c37b90e4a25b34d4213512b839e0d7428351298c4637f25bbcbc116ee190a893c3171fb5449622a888e96ef16245bb50b98b7242e439e4bd5a1ce191c5e088a70eae160c5ea4e118c8e190c3ab8f651c22176a891c18f029943be8778426a2432fec214511fa02a07ec293511d831e1ac288dc5cd0a45446622c8463152514ae2958756a22f063c4554f6f880e27047b78424a22b012c0f2511394ce439c5314bb3880a2eca888c55714fd443e00c81e4a21b1644300510b88be10aa38fc71f0bbd3dde59e8f7720891dd63ba85dc8aa7136c2b58552a2130d8c7ac51078d1a1d7c2ef510588a202e40c7902da05a31625d9c0b91765440e24f85970bd22d6a5d9c5bd1765440637e86ab1bf943fe0ee8506a1fb190c7b28dfca1f7191c3ab905ca1f3114458050f7859e0b0a80fc30b203d43d63ab85d8a1e71bdc39d84250b1215421e3c10f078e042a878c0b9085643be69a829ca1db063c0a34c318172063c2608c31028d43ae1de8526a1d302940654aa988ba117c2288aa8a1cf155c87050e5884e438e2c68298a1c313545e050df8172307286ec5b91669436e83885dea1af16f459a50c3831e430a86ac2d719d5425e2028f3aa09f116459a4ee3831e32aa76fc091209d01d612c807498db17146364639811a18e2696c5f51a59066613181989b5f155c6d74ca39dc63b7a61dc1a718750e3e1fe838e90930274651402d805a2122246c40d09191bbe12f86ee8dd7025437546e984c21ba2370c0250dc139462568e50998b12a484b4c218aae3312607c30d1efd065e0288196823701a40368c2100d6046c60750d38bd217ac09d801d07ce43460bf802e8e7f010439f423b84764342040c56521a20f8c1f08a1300320202868d0cb00f943361f183e108260d2c21e4b8b87c60f8400f835717160862865c0170429431628a860ea17716242454a138bfa17ec34fc1310d37127c2d68f468d2f17ec2aa806900da019c0358a13218a158c40981d5045e1a6c34b869f1eca1c34343848907ea20241ae83650ff2104c85d4a138aca158c2aa806700d61ea43cb8a130f5207543cb50c989b62f02863c0c5087943162b287bea18717b43378148a17f01b44008f05101142f60ea822ea17710f4059829ca1731d642ed50978262425a5ddc6450cfa0fca509c22f1776284a85bc289058942d62e18604a163006c00a81e4a15f16ac29450ad8126183a855cfb900b51dce1a1838c8c1f1dcc3074e13808e032a6d7c365198933fe6d78cff1c25))))) (q (q (q (ReplayFast.packedGroup 6 0x44b622984052259465e13d85c90c3946568a58ad69c1b383414e51938b563d428b0c5d10591452626881cf0a0544068808c589f133e242c0512588aa1184551511383aa3c368b08f0ca137198485b4fd3853a0a642c68587085213cc2ed4fb18172282c8a4911296ef16c47e04823889e2cd2379c2690b011a7e1fa8fb109f5124e039874288ef11dc7b6402396ee1a7c24988230046124c379897f00e60f342b08bba8de7124c01183cd0de5219e7e985228de7156489888b489272ddc34f80230de6124c41e886714c22292433c5610e4f07541b2872711561924321868d0d9613ec2c484d3084a22a422786208e4f1924321868d0d9613ec2c491250849124e0118a6100462ddc34f86f3079a1c9c2ac91770bd60f3484d86450cfe219c63982f7231a229c8a785b10e6e228c24984950b9a3d1c2d5863d8c7a14a2433c5590c8a19fc323877922ee0f348c68867114e453c2d888a307c217341ab83591926148c42585692285426e2ac83cd21361bea777ceef1b5d1c9e34f90a10e4d46460ea918f84f60a5a850c559231a428486e47278d3e20e42dc87270eae177422a88368e4f1c9c890518d86ca1564324864321ce1a1c36583f5044636ba34fc4ab05f61a7a379c02314c2008c379910501720f34898918a8e870d943a1518ba20a267c1b286490d1a10a42028988a09341242f646f38046298437950998c8a19fc8a74b83839e36aa379cb7700462e0a376c0b907ea1bb437986f90cde10a45a78403022e127a5c1c559017217b43559099231617fc24a8b831e8d462e8c5855900e6437c08b849f06ae0f828c5c0b90ab2191433f86490d1a17b435583cd223e26848a78cdd1339449e182900ea133156484c86490d0e0f34893518988aa117c579518783aa0a7284cc5b90ab202e484c916d8c921a342f686ab166a0a64230858d08520ffc1b28972a1331564324868d0bda1aac05c8a0b053242648a34a6187c2007c00c8a60a29f136c2b5854aa26701cc1fa513180e62eea893c07307e52ffe5ff85eca24342446d7511f86ca1bea885c2f705120c5c17751058aba15844cf507983aa36ba618c1ab099d2dde01183e1003e085257cc1d514cb15840398f1b045d29861ac834b20f10ca605c911280470be42f5916d00460ca439b84951e8e16ac14783e100320d2c03d82510a020792397c45910f51a6e0c7871886531a6c17c916d0046461c3978ae7110a299c2dc8a61166a17742ae876115be0ca42d98b7715b1298657c8ac88e5f45b434d872f110e15642dc8b3510f6116c22c886f07fe21fa397d16d0d360be4011918722ee0f343978a690ab217b41948adb16ee16442ca85b315c23f442b4856b0a462b92397d177079a1cbc2ac86470eae29845bb85910b2a16cc5318fd10ad215ac2918a6494c316e42ee8a6114b91cbe17c83cd0e5e2ddc2cc82ed060a15643248f290d0e09a4127806f07e50ca635586bf05f2063c194832b04f209a488f82968e5f0be43978279051215642f686bf0d560a5c0e7824b04d20c94195818f061a2772397c2f905da0c142ac900e8e5b1cb439786ab0d1a451c14d4b5f84d2092a58dc6ab113b15642f6469b804645b444e8b1b0d3622ac44f8b770b6644948a7469b85f21a6c58e80b92272444a58dc89d05f245b40119187079a2c6c40f82f91862129c5bb85990b660bb42ac83050c921914343867716be229c1b2912696bf17b435f90dd16be0c9a618c8a10b7215644458b3496370be4011869b1636227417c916d0046461c54280b9222629845364b1b85f2008c58d869b894e04dc34d4b1b913a0be48b68023230e0f3488580b9186215642f686450d5619fc14c829d0b16073c2a58dab0ad62c6a618c0b90b7244c422a8c3113d2156487e4c3185f20a2417982ed022e0c142ac90df22423ca244ed16d00464414417916d05f2461c44e8a91141702e488d489d831e227405c912914160a2487c82f3022e30c244ec2f91139441617c802322da461c8999104a30f09d48c0c24b22fb31941275105a20a20c2899c023226644142ac80b90c921a3462c8a72a2530c348944b2d831e156465543298cde1afc0c782f905e60bb408b8305165a0ca4890c06f04d2093a885c02322da0f348859121162a227c2ae836522e702e48b8c6491e7a0a6434691478b1a10a2890c2f90ab2451c8908b16a28f15648a3888b21b9451e2ac82f90bda02e4355829d0532073c13c825105e601bc08b90dea217008c8b682f9228e442c59188ab0aba02e41b286490d1a43e4215510b88be442c8a7d17d1149442e44e8a89017215741b286490d1a442a44ec45f1139451e011916d05f20f348828559228e448445351478ab20be48999121151544ce2ac82f9031e17b405c86bf0cde43b40a6811700de0bc4127830522654486324864506ca1a1c33b83f522423082882c45f0ab2437244ec89d04d2447c882513384d20ca2893cdaf07ea44860e7806f04a1447e0e7824aa1cb14bc86d4cdd8c42113c8724023804633745d982331fa6140a88dc45f222716e4898489d8172117c69e889ca20b02e469e9158a207418c2ee50c9803a0f82851c5b922653376270850118330d2c1f04b77894e2d6a44ec45f031e428a175c41b0272127a011c21105f217ac175827500460f345bb8cdd05d609d48648ae70b72157444e85ed0c8e) (ReplayFast.packedGroup 6 0x10146844aa995722aa488c91d8a24b473c1764ab9a3ba449455c51dd95862b6c22d8a96a3b70e542934ab99572114c57b51d99596115c54f51d7896203148eac76f02e1474e8e782eea3a32654849898aa39f0a3c14880208c9b098c3a940bd817a19340ca51cd8ece1c3478c51cb87ae0baa8e4c5b30bd60a3c27285aea2af12c48ab51c798523c128e2d0dd08c62a82669c4db0ad6320c66951c38ab215844d24409840a10228e0c4b1182b0bec2d985eb182946fe22c900d1aa946f625880c508e610fa8ddc561132546e62b0896aa36f0f5c84c51b584f20a5a8d9c5630e6d46c608b82ee885b167c2168f6ca00340043034d39862e34e28c9c501232614228d7c53321f546b61ca8528a357061c7b351a9a2860c348004551860a42da175c7670e1a191433f8489090a045c2c485850aa2404410282eaa033073c80c50b78b9e0a2417d90b6a2af11d48ab43d38c8619147b2820f053608bc03783d2a34f02cc0c5816ca34b1b54195414d831e2e5c0a6502d88a240b285bc2ed0cc242da84dcc73062e426a8d1c2250539008e01183e2a3431574324519d8aba2a228c5c0b3089e45b629585dea2af031421f515388ea453e16a85e6a26315945ad4023804612a42098137093d2a9e22c8463154d44a62af90cc837306e41f1482383aa208a0dcc023082612a40dc915307c142de16990b6a2430c34823511f80ca044a866c1d517fd430e0ea88c28a5b42e42d0852ca17308547a341b983720f8a7c0c53511dd33160ea88b89777163424d499d85e208145e048a7822e0bae18282f083730bac0118413095206e42da8fc10ac615942aa8cc5079a267441f88a703aa135432190e70936081413d8c7310a126761758023095206e42da8fc10aca230c01181b9095216d45dd8fc092a309ec411c64309373d94365829b224213ea175c1b9004616d42548fc10aca33144a888190b6a12a47e0856505d6104c66285550ac6126c26a85b903aa190c36584fb06ba208c21b449b8b7212a420985b5079a190c3228f650cfe453c451849b1f02212a4a8c1b9004616d42548fc10aca1554209849f022e0bac1e6908512a2126c89888ac92a316d47e08555210a191433f914f0bda19bc33e85630aca2674873820518e644c44a850858c863d942dc8f819bfa421459a499da2da2672545c4a9082610dc5f9834b00920dea530c5332172453a34fc0b31bf906e601184a90d3e06e24b3c56314c11a7e2b18a610ac6455a0dcca8b0aae008c662911f082612a44b381b9107e075432186cb18420d741b0843708e621e20dcc023082612a454584d50aae447c4b383cd037225b403981d50d3e0d741b0843708e6296a0dcc023082612a424f81b9151613542ab911f12ce0f347c0899b03aa01cc34f835d06c210dc2398ab89f03104c254849f022e3e02545c023198a447c20984a9093e259c4d0855b1516229c08b81b9162e01cc8614fd588b62bca706ce0d1841259e0118cc5223e104c254849f0372259c2ac86430d9612a42098fd521ba113c21b91a106ba116461081d5106d3f562ac8fd521b9259e88f83cd0046104c254849f022e15640dc90cd12ce190c365918b086e0d744588c2092cf259c32480730cda1a1c89450cd8ab2008c20984a9093e045c32186490d9619b4343919d219a462c8d0c4a9082610dc1ae8c21233f075445d50cda1da02cc866519d882612a424f8117079a46748b68996a33b104c254849f022e43b405984392317113c86e41b987c2007c00c846f037145b6039912987ea052c890c35d016610f288fc565004612a48ab4f818ab21924352866d1f0142862398438a10b02cc2278438a0ef063c7cc4fd18096011c21e4f0988b22b225d2cf8f022e2e926e1c30d1e5134e616790b699bb3c145654c9785120bd25b7c40d1595284e2af8646933f101457848b183aa22c2440c3651edd219e0af8250908f1354842894e8a5b07ec296483b8d563c2241cc56b0b82181241ac4071a111eee13d874d16dd1cf61b28be48e4f081412846ed831e44a2249c55d0c8d102608b82f08047008c1f140818b22165429140238812008c2b180810aca284c249888512fe01cc56f81d503c2370a249c0230aca284c20484930ac622041e68fd10dda15ac44146ed8ac622042b2883503aa15541e686431fa23d942b4918f10ce211a249c409004615541e691310aca22d2204c0230ac615942aa83cd1426102424988a50e4e20f2249c5630aca155437684930172462a376d131133d10261e68409231a1bb2396cd3908551bb601185630aca284c37684090aaa0f3432286430cfe3d948a788a30e5a229c2e685e305a6212c13d9091052d1cb61e690a08ddb10245dd80228dcb196c372440b81721cb461044098812008c2aa83cd223d10260118565142610242b185551072190c7b286490d1a02e42058cdd1341102e05c8fb10b7245b2204c5630d2e15942aa83cd2242102439e883a88130d942b285fb0aaa0b641e680b90dda01c41b28fd10c8a439c32485710ad619dc34687bb1b5e10a40e88c970812102c83b519b851231cc18b85cf05a2198416251218ac615942aa90991339432e00b81fa8e7b453c39e86cb22412eee0398bba893717442f5910b18e6126c86581c9192600825ddc555079a2eea8ccc30d2021284e2fd8b8b1425219e2e8917710cd)) (q (ReplayFast.packedGroup 6 0x297c2588a771e41297e13d86431e42297c53bc405159919762e1840d0cba1822536c55114da173c85b83050aae191433b9155130a07546d78c2115860d842f08aa294db154453c84d50aae29b453b89851572253a53bc5510aae29e40ea8a770ece2ffc3868de713d129de2ab8a7695730c348aa4a6d94ea29b44e185c322d529de86689f092c70c344f845518aa2055417d896314f229dc5848afb220a313253bc1550aa2466c4b18a792256156417d9207131e156c53b4a5f84f62e2c201849a92c705542a88a7912ca2ae48828ab923360bec323877914be258a626d19b0c8e1de44b183050ece1c3484981171ecd2ae617d85572396155c32286771572260c83c8ac09573244c1b28451157125962588964971709ec2e586d094f3154417d81311f2a16b418c82ee94ef404452fc305114d281e626860892cb3e4c2cf90a292c7411c7bf89ec92a311448c148a785aa346a2a6cc7d0a9915465c581550aa23c5417d88a712a20bec32391cb0ef22bec6079169208d254657585c320220c1418690b713e5229e54491cb14ed15460aa85511e2a0bec4b191cb0c8e1de460789270ece1c34323877905f6170c82388a71e0a424c30283050cc20a8408b8569216e134426982ef140e168429242a18ece1c3432387790b86411c84989510541258e17d8963239625aa4b1c2fb2396191c2f6876714e21de4355870d03aa411c8498305022e46d41774951860a045c13c82ee8aa3055478a8b8b12a215444c185c320220c1418690b71299154678a86470ef2303c4b18aef0aa227da4b1cf150c8a19dc323877920f2258c216c4b122ae10b48514963958215444ed495194f6259453581d509aa170c323864520221de433b867d060a20e46d790b714f2297c4b1862f12a1464e1768f47060a045c8088585090d229e84988a7208d15462a890468813191c204877918f9102632387670ef21c34338860b23c615341828408a2d30c1485b8a0289f70d7427d51498b861c22895c5c30b8a27aa1e9c1d507a5446660790f99ef2463a851c0c508ea10e284bc56b12d1419626a854c971704c417d8f950b5a3d1c8d584ab02622e2c2504f9582620bec8d58b9c958b45545624d078c8a13546834c7798ee0a6279fcfc90a9534c60ea8f4892c70d841f88c21079a07544b18965096204c4698495194a229344b089bb0956104c0ea89509e7707546414f158ab24412656c76b0739320e79f8dae9853140402581de95633c542ee49f58b7a41924bcc4510e0920d638684868e5711747bd8f5882ab470417d883512f20554098872b1f3a32b2395c5a11f29056e1af845d240505568e0883512f2320c0ad89f505f617ac0aa872a93eb0bec4fa81170e5527d64fa91f515a61d9c386920493eb27d48f9856112ea478c1af845d0e221be48404aaf8e1a478a4facab123761174382415b906a25e417d855913ea30a417d85eb02ab05f48d9815b02aa425a4fac55923823cec8e088350ab2320c17d811713ea2abc8e58912955f1564323871d0ece1c3478891eb107247bc557509788fa0b540874f9d88fa453a4fac5630b9a41344fa8daa9e7717b435582fb223232b413c8f75052e02cc0e785030a0a17ec8ea4d09808a05c24bcc83505f617ac4bc84ab236532b688c90b91ea2005c00f83790a092bb67d2850092f320d48e0856312f21734310904d1b5611f44fac04b069a47240ef497985f620d465691c11f0e15643238779239625e44fa827b15da29e484b8a6a95db0c348a190470ad62bb24fac83913e9339e281850119bb012c7ce837892f325e45688a5f22d2339a656c83523820bec7c3856319ba191c3248c290ef21a8c08b8cad23c629ec4fb912115dd33768dd91f5237247ec203827b0b8a303c3bc8f8b0e9a45248c74cad94ce303c4f1472ba232158c8c9850300961caa641d1e102520bec614d1190ac6479c2818279039e3d2260ac1bb0a5120d641a84ab18292c3e1af8f5893f30d748134835906a470c6148b0723822b544fc845115e127e64ca8b1105f6320c4fc899f04f6342479d835d209a2c3a641c7670ce217ac1448c83161e322c20191fd1a1130a66148cdd195a43e458e4cdd9852470c32486a30eb6192435284bb163930a68e091c30c921a8c57383d719b920d641a91bb1852428c22f91bb21b9428e8e091bb1852437422c8ac0985347045668b4b15d120d6904920b08be20d489590a2906b117c17d8289106a15548f381171852478a41ac289080e192441a868d0d460d7421380b323e2045c8f151f185f647c25a5c5bd1695482e656920aa41b158c6d54c8399ce15ac26d8c82a417478489c90dca41347048fa891b240f0f5c17d82eaa40b424c56452039ef64202895c555225547e62df91f8a4030d748ffc5630a1147f61ae904ca25716e489591fb8ac215644a9512b880e09ec2ee87571f161bdc3a682972102134489551f996fe42027efc11f1fbe18625c1c563170547de7af85dca3eb15842ac897ea3e73c8c8f1475b87ae1d6a8f8d1191ea242e428380170bf647b28f7c45d097547b603e8170a3d7101c78c51e9802e007c1bc51e7a2323d442814c8b8b66138464551e58bda1aac14b8587166946ee2ac91baa3c7101c24351e18ab215844cc51dda3ba24628efc55915b147762998900a3b309ec2df82a6a23316ac27290b89573) (q (ReplayFast.packedGroup 6 0xa862e684768397101c5b7415586ce113c150815503962c544cb855b09362c5c26c85ad04f23dd4059918915ae12c421c44d9854205540e58b15132e156c17d84d913ea2c0c78f8af289b30d9c15081550396126c58b918915ad0f467e48f1886cf0a840aa81cb162a265c2ad849b162e435c57941cb8542126c0aa81cb16460d9c22c8afa86cf055415081cb15f6055424d82a10396297c59141cb82aa0f442ac828904f216b40e582a11f2a0d9c2588b5709b214b42dc85dd081a1d5c3aa870f0e761d3478885431e090d9e150815507a216b47ca81cb05120d9c26c827909f614b420285b90bba2c9c3ab87550e761d3478885438a92150c2a6452d997227aa27dccb913bd13664c7855b197227ca1e8c1cb0542055417d83d113ea13642ad8987131e16e422c8ad089b30f444fa81cb0542055417d914d23962baa1e8c1cb0542055417d836707a243742ad897d130e263c20285b914750f460aa82a103960d9c17d813109560bbc18283d10ab625f44c38c43234e314a1e8c2fb02620bbc1828f95080612ac0aa82a103960d9c3248ac50d1a109c059816d031632aa1b3d1892295072e0aa82a1093626842ad82fb039616b47ca91cb1615072e150849b02aa26842ad81cb05f627d45858f1f15f90a861b382a107a226642af8289219a27fa1e8c2a10b5a0f442588b570a5a0f4425884d506ce0a8414482790b5a24ac411894f131a1eec206898487a336ec0e5836705420a24495855707a225ec4a7898d0b7e101c42343d18aae29dc86689dc86cf0a842d6836709622d5c15083d109b20a2413c8155220a17b4355829703aa2e9226cc36709620f4415085ad09362b3427d89a486cf0f44150828903960d9c22f8a6d13c643344bf436785420a240e583d10b7204f416c892b1546264c3df87bd12fe254c20387bb0bba135c26c87570dee1c3c840842723c60d9c05b8fde92ab103445b482389aa155c41143d192aa12c4495852d09aa155c150828904f216b41e888231322113c22c846317752556296855705420a2413c8955140a26424aac5571a6124ae62682a08a5b126c26a855705420a2429689551316172c626916b132914b615085ad039609e40ea84b1052e1acc33b8c2106ba431a150c2a1125626642af852d13ea2c1417d8f1f15e924ae29689f5054224ac62b89209e77139c84a4f1f881a19248aa86a3060a46c4243452d854214b449b4a778aae07543218f650d9629da296c2a1039614b46ddccc9039514b648a845512410bae82b844a85430bec17582a10a5a116478f89890b72157c6dd4f1f8542155c9034dbb83aa40443218649060a3d9435182ef052e045c69cc58d090d2eee25882fb12e246f406291d70872045c20191cc95a3103451d452d8a5a0bac0aa8ad0974b32e44a94b0d8abe13ea568caa31312297e88290d69477260c2ee4991a1ae32e44a549838eae1d543878f11174a121a48fc5b90ee914b62ab90dd05d50a8615082eb130616d425889f50a5a437422c891e93070a841758983177636ec63986611a7217444c88993161a157c8724991977616e452f8a3b1321297e2ab81d514be14bc6418ad09b772eec6dd8993222627da6ddcbbb1993155c86e4a3b8ad614bc7d0498385d60bec098898305dd279e8238a3b0ef5260e2558f950b2e14b489342a1930627d445c81d50abe260c4fa82eb0c861b2c86e845922ba47141508c2093070bac2dc89831776279c4c985571669279e4f38bbb88b2117c56049e78abe2cd24c1c2eb0b720bec09884ab05de0c144c18a0521ba155c4b589e709e2417a502c45908be25da4f3ccc9234e45624c1c55f201d0f461e889e7209e260a4f3caa308b243344f344fb83aa190c1e9c6cb1eca0a7414b80b30b1613ec21e42eb85d612040e584b109362b3417d86430ece1c348c9820507a6045c8e8848703aa100c2c48bba87a7191c3bc82fb05de0c148aa86091316161c1e942eb940a04c41754a058396126c56682fb05de27d4182915515e127d62098f948a5b15547e0440988b227d21e8c5bd0b7e279a175c49b12610a861ae91bc8397126c0aa82fb039626845708b230ab60a842d682790b560a3c1448a050b8a191c3bc852d1616101c17583d1081114b650285c516460bec09884ab094620e43028b210ad245dc29642a18396126c0aa8ae1164626842ad82fb0c8e1de46dd8b0b05d610242a182a115f936ee17d813105de0c148238afc98fb198469c4b8b84f6171436841cb89362b3417d8b8b039626944ca84d505d60a844c541cb8936251424d8acd1e76072a5c5cb8b189b16b47ca4b8b82620bec85c801705de0c1424d8acd0396190c37c84ab23da02cc1b28b41a02216142144acd8abe155c4d241cb89362b9c26a8a6d05f6072c56a82eb05422b2a0e5c49b05f604c40e54ab983aa44620e5c98103aa2b9c53686470ece2ffc3bc867113ca0a247a390b919a6081433081cb15ca41942e890549547157c0ea91e494f314bc49a47bb8b7e1eea53bcc2108460a72536c55f0aae25fa52fc5d91e3e36ea2c7c5cb04f6163a2a8cb4107e1126e0aa85511266154424d899903aa157c3218f65231e27fc57a90b7060a455224dca7909aa155c2a88a6d2336297c62b898513d207542e2827b07ae190c790918d08062b0c258849a94bf13542ab898d15d227c40ea85c304f6) (ReplayFast.packedGroup 6 0x419a558cc29033e158c8b249618ac609444b08502951f139471c4a6b804204b48e94a5f8436093a4b8c56304a2141c4b0c4e50435257605f831092b73d7c5b9494f884a4204202855915dd1ef610d82508a7f03140d3846f099e06040b4419f833e41344a7836d0ac636ac02584e10a7e30a40ef81bb089e1ef48d6494f9816067a2a0c30b226e41120cfc5b30ac6001c2c98c290a7e113c200894f12b6067c8328967118615044ae494f8b26067c2d985630802419429f8a5f1046470c47f830b202115062098bf302b2128a0cfc401129e415c2d985630b261004832819f0a823fe41858f8f0efe1afc1928269176508b6103822c8a832e945bd854092b726344ad85a51869067e0cf8960929f100429f8971129e156c87d91dd08aa2ac2423c84708aa1184527496980ca04324adc5a5024a10e45e680f903cd14fe2b1853f1b5641342008cdd20ae164c29f84e1209a158c6d58cdd06da012c0ef81bb0b6610048d685d10b6e41940e791db0ad230848e1896912b618a4535495b9522287453e820712b525a66f4895e92bb33845488a8f143a29f4103856b12b70f5c5ec419f833e23d41eb88fc8a8325744ad854112b125864b0896912d615062ac91ae8a7f10042c985630b6641946dd901a87b7150429f83da9b7710042c98dbb14c22e926ddc5b30ac641948288dbaa0d709f474b50658bd60bec4c65057818a3daa82ac21f064941462b090daa09f1584323501b918623fc670c8ed04fa33827fcc8eb11d223742ad91ae9fef158487d4ff38ac2190a73ec2050e89338647689450616338271cc5630a05371e73e8dc71c713eb60c382ee9d2f0c2c170419f91fa23ec0cf88ee893f0f842718c06825f04bc24f4c0b8ac6302a614c4af0801302e8268cdd1b552f3601f8064934f012c2804593800e158c17f8401095e06a40b7859302fe327a29fcfb51fee088429f45938b660bfc30085a3024a141c17f816f02e63f7c36d41bf8b5606fc6144483840e3dda1f6c01b134d0cc657883d71601058e2dc8b730eaa3c448288606824b05bc0b98fdf014a05fc024802f0696008208cc09901a5017613a8252800f001c17f805d0b66158c2f58bcc80bb001c2d9856305fe058c25886010bd2302c1f1802f1742017419881e680bb001c2d9856305fe12c430085a30a0e011474b80070b66158c17f84b10c022e842c9806d005e168c283836d07da36ac190832f0a82406c092821d0496081467e8183090604641cc825700ba3eb2605c00702c610040d48c0b1fe6001c2d9856305fe12c430085a30b3616941978fe1018a158c21e836d235a2eca7f9c0431d2f407403e4c0b8b66158c17f84b10c0217a44bbc3e3005d058e00382ff0ac6058c8ff804506f2007c3b782750436092a092c2170249058e00382ff1742158c2d98163095e26344bb85a30a0125de605876e82c7001c17f8ba10ac616cc0b181670c02079c0808aa90c05058e00382ff17423fcc0b18e9704ea25dc19d4ff385fe158c2d986010bd2079c1f1802f066205fc0b64fdf803e05fc7cac079005d3a5e021807c9c6b105c86346918d220b5a003ce35000d188e31182969c6b17ac2b185b305f62f364c684009047170c4114a618ac24372374c2c50d2303d41664681817e02c2309ce351b023a5c70486911ced15b62e28bcc800f3f7c021800700f906ce1858326833f156c5304007833e41345d085630b6608741808f95080226342d185e90a0e0f9411c823f0af2164c017853f0a82001c18f861304aa0e642a3829f090615b40d986e90d02082a6bdc3a31af53f7e0cf91fe9f9312ac20d812f1f430f84251499f8396267c56a4f958ac6138c0cf85009e2727344e8845f13b12e9678988b295af04a418e819b01be06220cfc0451742158c56b8dab080212bc3b7830103b6302c1b68021033e030c5d24c0b981616cc04482449f2717445ddcc530b5d29b65368bba9f0b0c2c4d44a4994923fcc4634f6794d20c2c5184f13918614cc45f4dbb9b763082629c28b18a52b5e56b876e9b7736ec5bd8f129e3f06140894f1392b615ac4ae4dbba12e25aa698c0dd0219314e146802095af2b5c11f8c4d8ac62eca558c929120614cc4924a49861a0c4c46d460b8b722ac2302c6050c161704524830b151d30862dc8f1296372c6c8224bbb943a0c4c4e54ba5824e05b25b7c37909c6140a171c30b0c12422c1714ad7808a2b5a5abca4b0ad62922593c42521021014574412b8256066c0b64ad78602158c2d985030b46138c7fc4ad1824e02fc0cd8168958b10347c24aa38962105c01080c308712a8606f810c952b066c0c449af861626ba535d14314d6181a53bc4611441283e18582de937b283c18989bc94db0c34535c30b1371297e5188a2908a628da52ec6bd0ef528ee257873693eb029c05485ae88ef16e423b49a5896210e40838172932f377c82e4995a1f2450a4c8cf110c15127e20d849e931b12bc300497da0d635524bbc18308fe04324b8c3ff125525be22d8988929f253c230845512e1253e4bb845b12dd24ae89d8a9d08b62b22423ca4d08b6297241ac83508c2115455048359582116c54a4295852a10a2411c5c115fd1ef62cf8b528a9b3c5486e4549880e1014535454388f63db2296c47b0c4113ee3bd914289b31aac8a2449b906a1d9a23bc5c30b8a27ba1b3cffd0c0d)))) (q (q (ReplayFast.packedGroup 6 0x45a613a821d2486015c02783af074a0ec469f8d2324120a7c92280f50202041c9208bc918aa02640cb86371e822e6411a823f198631fc8bb806b036245a46995245a4860ec46785243873e16542c885990bf209d42b2924316c248242be819d174248fc29182511a4633f41d08d3f021203cc16452438b6209d41d1924305ae339491f8b44a4870eb41d1839f0b2a16442cc85f90aca490c5a88d1d0afa04240ce8ba101e6148c1648cfd04a1490e1cf923f0afa490c592860d07d62d52921cb650b6608d411f8b3f166e13cc8bb8b550a8e24f2904c5b1241134b600f80191a59490659583b117f948fe1cf81b6a47b0424678523b8b6616d41bb523985e648de0bf82ec8997132c20052358346133a0dfc1bf03c126c6185830d13613e161868f84916322c447c422f8ac208ba919d0531445451e05c91471ee947362ac91cca4630edc2804fd381723f4a213c40508aa109a917c0b91ee937961eb90e699ff33fc6f24c2d86de30b4728446b895a11ac5e84e0f9c1e303a79fc3d70ab23cfc242522d8b9a3df2915c30b22a948a62d085ab0a4531de13e8c769e6b0fe479a4db3839e37a26aecd5d1b65489e2b18580a15f168485752259b1613cc6cb5223894e128a910c3132021487e0a08194a43b17342628f6ca4370bdc178452b8a56417290cc5650e6d485e010813923a543fe2b3837521fd485603d825086cf0c2c1b381b2816b0a0405a8298a42703bc163521182ee04420f9c1af03e5483e2d885b51551482e2df9017231d482616b8cf0a33f467c49952078b160a5a902c5b512292e465c89164a40706a42674721807e1c828fec19b03023bd28fcc5b10b6a2784504845f07fe27f28f8c5b123d624a4230845f12060ffc49051ef817220828f6c3bf174147ae2da8910a3cf111468f51e58ba20b32172c27d040e0b928a0d14107c12d7e1838f07064a08145af476d8b6a0c043b6435786ae125c1f34be597ca43d28f1c21105e51ce600b8738a3b7159c2814fad83023eb26acc04f1ab1475e13f82989ab3014402a8d5890b306ec42c51d58b6a17a42548600a3a316f47b042eb8b860bac30451cb88de10fa05ec0990179468e2fd85ff049d431625891a29f2b3e541a5802e9ffb117c8fc4f69809210da773cf57080a3da2705c31305060b7a6d2cee71c163692353c6a704dd3e66258843c9deb17e42fb816c9dcf05146d24ee59d36144472a4e7584c607d2739ca190626271a736c3fd2189383e7fe8f989bdf11b47b64db79b6e39cc77285151de936de6db8e6d0a1a39d26dbc5110a1e3b9a5b8cdb7180205145b84db7828604fc5ba4da99b52050c09f8db69b5336a40a28e0e9b6736cc6cc4de59b3a37940a08dee9bc737840a08dea9b6737b40a08de29b4b36cc09f8da49c17050c70551c98052016a354c64f0d51471610081fd0576071a8e0c09d01a52a2e54584a28c1f14443074467888a119a8ddc34707f20e2a8dcc02500b546c6256846f099e061408651af85060b82590c03d03ca077c589c5670a0118560e181fa80232c4c56e845f1641002e2878cb30d12197c29c400980120e2c0058011066905ae2b2816a881f3fd430a840f023146ae0498eed00b5469e02591ad234b07e40ef49e788b2279a883c40508aa441c2134d0f9a1e182289fc5e9227d468e20b8436a337068418d833c993f0bf464f51938aca3f027fcc4551ff1463628a850f1d6142b612b90ac9a5317146948f7ea2d715745915169868a00dc30c4823804e026c09f80910242208c02d516587f20d1c1c4515d876e420a8abc3c922971314200513f89561cda89dcd3518b144de1b785671f6d42ae0488197004e42aa895c55d0d6136e66dc87789ef33de482951059ffa06ca208c0990822112a881c13105f60bba349c3fd035e1a4a5a9c4b116a543e6182891ea1cb3c5459a50d7817237f2866c4b1018a4282811c5691841064e04881932046016a863c4731cb942de6fe90a38d5a425e7888f7ea12b0dbc813507988be440a001c00301a5419e8a18a5d1eb5415e13e861c8c4b18942ec505185060c1c153501b8aca09d42c04ff996e61d5c7afc6f71ead3c9e2e881250b560b32785c5631dd30dbc7db4e358962428a016c08d005904be255812e974b159c5d24c2589523092378c5cf05a63c2a1e7c06d079d1a4e28a86f10d2536ee8328154845736ec114c229045646926ddc6470c861b547b291a30655360627383949aff02e48294d7b80920de26bbc46f214d30c62378c3098ef31dc0d94ce1831e12f266ecca31aee35ec6c04c299dee3ba41d58d7e97b3167c2d080b09777138c1b6850080eb023c03a4b6f96de142252bca570ad629624b0c5ab0b3a0b1a411cfcd0c591dde2dc88228b2714742d7442985fe06a43bb419f880e10a2092c5d10a51001e4b08593209a0db4258819f0602001c2b185b3024a1002558c5d1082e2eea4b8c5592299164e0cf800706022ac42c9897103b625840ee84b11c6904964c685e9024a05e44d2c3e5005d164e2c9819f060225842b1800709620db45d28375082e00840618171015626940bf81fd0585164e2c9896105ae2f340f384b10b66158c793819e974b13940ed850296f744fc10d4961833e0c0400385630b6630a44b081a7131a05bc2f4817f12ed2586003819f060230a455889610ac616cc23f8aa9033a) (ReplayFast.packedGroup 6 0x2ee41c8c65120121bba08fc0590b6209d4076810705ae0a7c00d8235001e08745f88cbf17ee06c404c80d10ca240240ba817918461bbc680405980b202860bd8cec80b330f4048800f003608d465781b1005209a410e80590c5618b434581f70c960764326813d09e202cc0ab8c130dde0e4419286d51f16414c14c80a1023d13c602b811509e216cc2da83c306ed193643284f199c613cc67840d5981a2f7c61b80910e29006e8b485650bf2003c0e78251002216d413a821d003602cc06a864d0196012442086e1135a13c462a8141185606046a244f18b6616c42da84f319f224fc48b83ff223613c24d6cc450282306c0c08d1289e316cc902893309e613c48b948418b6616c42da8b8d173213cc67c8917127e20ac1ff8fb08c9b00a42d8813d0dc22dd4048805b0c5618c47f3864f032a2e1c25c82d70202039c14f8b9316da14dc06b40d581f2038c0bc85910b320b1c30a8be7170e337c646808b0546193200dd169043a006c5b486e101aa2e9c0bd8bc481ab0504012cba303022f1200dd1690aca17e400781cf04a2015c2fb85b104ea087400d82d7004a05cc06f8aa117ae17dc2fc8173053e15f48b4800f0052073c02b85950b2215941e183bd009a0354291805b248618ac9208fe702fe2dc49268ca91059009613a85b1004a0b5a1bfc44523e100962cc817502f23f647eb924080372e1c3708145028630f40ba8c12801f26b442082331a5a16cc2da837f135a006c0129169001e006c42089ad046634b41f0857d02f634bc1fd83eb1a31003e4d6801b001e00960bd8b94801f022c4d688410466013c0128b81171a15f4035802b001e2e6a012c9ad108208cc696801b07c200941f5817b1a2500960128067009e32ec2be8d37001f09840074bef8082032a5ebc5b523dd025e02285b30b6a025a4d6c23f1083006c0bd8c7a803709d400d8091011630bc83e8b7486ff012c1bf43858092032a04bc34b06fd006e13a801b012e30bc622907d04662dd469683e107d6312a04bc01b22d215f42ca859104ea087404b85250a460e141de89ad18de41f40dd8841171a011c3708145177926b6027802b17ae08d411f8c5f190209848bb8c75135a016a5ebc05717ae06ec7d18841008e2a825ebc21d16f21b840a08c050e17060463d43858b660e54306801f003207946378c75070a08d41f58b78870b32042d985b518be45dc63a854715760d9454e4097809e025c66d81fd19fa007c0d68c5f0afa3204130806b043a0f8463a854707f640aa06ccca91215025e2be91690036025c119827520fa34b42cc85f907c248e406c8d1717320fac69940d981b234645cd83eb1a6d036606c804f0a1e2df46428c99237209844d640d992822c6c47440978b6616d463f8c8118b631bc287893b06ca246200dd1690afa16cc2ca85910b6a0ddc1db8523003607f488a8c8118e2316c1328e6c803716cc2da801701b100462d985b104ea005485880111a4e028c052801b05ae03e405f829f012e2f5c6028c2f04e202447a0863122d246e403d8b78812f16cc2da8385002200a413a85b100360b5c14f8d27017e03e405280a3002a035404b8bee81ab0244045807b16e9025e13a85b100360b5c14f8d27014a028c00880970b6616d438583af239218ac7f3924f07fe14dc06a8bfd09e6245c8c4893ea49f16cc67c924e8e1709d42d8801b05ae0a7c6938101014a028c0088c2322d22fdc38591c8a49f0ebc8e4862b1fce49365fe8271185545d64808c6788be241a5f7cc1b0e2a2fba00dcd270146029460985b32162319c00d917523cf061c676517597ce16442cc82c719be07ec64681af0331349e00880570b6642c404b85990b62165c13a80db016205d408582d7053e349c5d58bd7185e009c06890d5812240de7a086311a9745a402d4d278b32165c06d80b104ea16c4008805702ea042c16b829f0302025c01491691a4e18ac02f4d279fce03445fc4d0d81a23d043188cf3a2d2017a652c5b121a92fc68f885378b6214dc9028455127114de2d885b508a2116448e437d98ce338c67a8ce5191a0d0c349401186fa09d40084315888a2fe216dc0fd016100de5f88d1d23ce47c2008c01500ca16cc00d85950b2216d42be83bf062a0ffc1e4852303fa036c0088d1717de34346888ca905b500462c885950a4616cc85880970b6216d401b8c7f17ae31e46388ca9088a00441b291ea806f16542c88523006e14dc9048d4b17fa348c652829f00a203441a181af0a2a3d043d686188a6f13cc29b8ca99952143c2888d26995332a42868c948a6f16cc49d437d84ea00542d990b1012e007400d85b5166e491c14f80dd165615f48b48b6116ca034432b8fb30cb60df41ff837f169a13cc29b81fd206e2cea29bcb610b6616542c885b50a16148c29b83bd16b246248ba91ea86fb00548b48b610b6642c459b801d0b6a0df46798b4ca49705ec5ae524988aa2a92923c5b105ae2d12922c0db016149062c88599247f037c16651efa3de24028b4c27522d248fc920839f0b2a16442cc85f90aca15f429192451a2e34341d383ab1a222d340848ba101e6490c1645245873e48ea921ccfd19b60942920c5b105ae48246728ce307563e6c5a2523fa47e45a41cf924121062d32920d241076645a41cf85b30b6a0ddc2008d11098a344a920d169073e16cc2da83771a2d)) (q (ReplayFast.packedGroup 6 0x83637285388417432c03241f384c215da0e6c2711b0d06c6035903c832f040c6c941919b3a04ae0848d92823f36240bd8d9e81e736946ee40eb94c60c2c51640a1814227141898a1681430c3418589b2812f39cc186830b136900e64e18313142900b617c9238803729a405c886c8023103479f400f801e004400d924b1665006e13a85b100360b5c00880a11879006e00885910b32006c081810901e2313c0c882cd030e314200dc011187a03ac0088c3d0b2216640bc82c68023003c13a8011053e491c00d803b01ca019407f8ca50b620b5c5f385950b2215f41df920919ea339429183dc803709d40078011053e491c2d882d7031617dc2fc821d176e006c0b98b87005a18ec801857d1f3645a49048cf519c62f5c1df8ce5006f0d0c643401b84ea004414f800f248e2e841ff8bf107923292008c0110036003c2ca859104ea15f401b80390a46080407982b9168900e6106811e806f45a4008801b001e16442cc8275006e0ef401c80970d06491c163810116522f5c8fe8b5c8073003c13a8039012f0ef484440398d06491c1598b44806f15f4008801b001e16542c885990bf215942918cdb248633f40fe8201002e06b401c82c7030e00dc1ff806516b900e6084810116562d446ac8b37167e2ca4019806b0132065c328861106860d1c5a6809716a900de159907507922d12008c01b031616542c88599002200e42be8037021e00ec34185230402479c16340378afa16542c880370256483c1df852301be0802095c27501be329201cc18b0256044a008c01b0316003c00885b30b6209d416b82b9056600e4595810d1692216459b81cd0b6a087411a8bef167e055c0d88391165d07360078b610afa2cdc0c58b590b6616542c885f90b62159492182510a4607cc1ff83b70a6e07345a641f38bee16642fc85b10b6a2aa42678fad1fad00e600d85950b2217e42b280390afa07cc921820d0a4507ce07e8f9b177a2f245e185b10b6608fc5d08bab07fe14dc0e6c4f323d6462457e403981fa16c413a801b05ae0acc15c821d03222fdc01c8d0100a202640cb8235047e194465f8c79201201ac0d8825f041600cc30883410afa0f846a185471a5506462ca85910bf215942be820d0a46490c5d083ff17e1036600c86828037003c10e801b1676036464e8c8d01fa03c45d68bdb23e218dc2228b7d23da325206cc1091919006e00d80d9025709d4007811f81be491a06cc18b003603cc01b80f101ab2fc467540378bee00960c284ce8037087400d80d5004a00dc0848be70c6e03fc0848bb6806f04245c3402581aa006c13a821d004a00da06bc44501ad00de2c88599194a00e407e82c8804b45a42be8591004a166413a80d9059a061c01b831523e103662c885950a52482406c8ca923f10356012801b001e16442cc8275043a491c5958b51164a0b2431b8b2902022d6422280d70cb21b9c2be9169071e2d92012c01b001e16442cc85b104ea009416b82cd01aa061c5ae40d58b2216542be83bf0a4a01660328019072d00e65c98bf70c6e2f0a012c00f0b22166413a821d0592491c5c38be70c6e2edc01d86828037003c2c8859904ea006c01282c923da491a012c599046a003c2c885b104ea0b5c166817f23da2cac59f82cb165d006e2be859522d2166411f8235039a003c13a801b1f3600941be401b803616442ca85290b622cdc59f8b6516a22d840d7806b07fa145406c800b11f6250c19a83ff032229e2012c0110bee16542fc8597007203f47cd802106b601ec09583e2803709741328cc6801f0354048805904ea16c416b8025056a0acc14f801b046a003c0148011043a45a48e4862b0c5a3f9c7e7864b023e07cc28581af0c820764661851109e632dc7998cb4823f16d45ed819704e22eb4604815717dd035602c82750b620b5c01282b3023e0a7c00d8235001e00a461b8c330c823f3c3158cf2804b047c13a85b100b20b5c14f800f0052035407a8101004a2e9c5e980991a190096326805901aa03d40128beb0122003c0d8821d22d24724315868b0dde2f3c0c08bf8804b003c32682750b62016416b80d50202087434784f100491a3e048800f04ea16c402c82d7053e00a481b81968c9b09d42d8805905ae035407a8101023e0a7c00d8235001e00a45ef8bb1186e43540cb40d5823e09d42d8805905ae0a7c00d8235001e00a402b80110b6a19343a9810d17de055c06a801b00ae16c413a8059023e003c11a82d70c9a1d4c08685b500222fbc0ab829f043a06c442080910d1d21066208bd307223002347c01b00ae16c413a8059023e003c11a82d70c9a1d4c08685b500222fbc0ab829f00521a3c5f58715182d1a3e00781b10036015c2d8827500b2047c08685b500222fbc0ab82d7053e08743478bf718460e461c882708d1f003c0d8801b00ae047c08685b500222fbc0ab8029043a21045e786ef0d1e40846a548418036015c08f810d0b6a00445f7813d001e00a476f800f04ea16c402c82d7053e00a425c8537206e035a3a9c29f01ce0ae45d38bb117722eb4048825f0ea5193608f82750b62016416b805701662a8208fc1a3023d13c60d8829f04e2194432b90091f661bbc326411f80b216c413a80ed020e03e416b829f003608d4007821d023e2f0c5d88b9f0a6e06c4278464d97720acc3208bac89e305d40bc8ba301ae) (q (ReplayFast.packedGroup 6 0x23e25d1cb6703ba1422576cba515d92e7e5cf867485c304741704843908631225cfcff52381210e1858842973b3d541c248438626210a5cdc0b11e752e666a9908b20d52e5618391ae9727063c0d9461f8b56187a5c6c5ab051a2bb2362c6c520d52e26473855711d519063208b729307260c6074b87a2222a0a5b6c0b916d92e0642e80b9145d2df67bc8d5296eb04fc0d9429b9a6a0a6a5b8c30b123d2db60c78c7685bf46bc16f91c11f7a401a132c5a10b4e16b41324b6b8a36128a5b4c40d08912d96189904696c70c4c7bf473d8182031c0104677895219da131c55d0e7904ae131812a845b156c1164b55835646c2372c4730dc90f062ca83c087b73f2c1ed4b45811646e20b5c27502d52cfe167919a80bb159402e4b3389522d8a597c5a30b36148c1df85e907fe12dc61f46059aaa1812535c2fb14d52ca62b287bc964b1574641453f895e14fa534c55f2179017617e805c94c714d48af4a2d85ee474a0dec1e103ca06f48d14a17876e10020e0c04703812856046921e93f3023c81a4037874600da1e0c59d0b56168c1e049c58192030c79d49bf86ca117c5f249b38a42094a4d6c47317a1263e20185a913f210923b6c5650ed9260e6238ce090b307f466d84e50a05214e826920d10833e8c3b9d15d0a4d1d4e2e190128e37418c82147158aca09d4290805c8ddf17347f18fa31b550f9e17f83e68dcf063c70746e5818e1a3e1b8843a8d171c6c80d4337830e0cda344c46f16a51a1608e849a8d0712bc9014677984a30645b1465f88c21a1232cc5b31df519462aa90648c9b12b4618464b8b6a30e2320d07b03650b9617e82e48c773e6c086423180e63c6c118463784a6092417c821a8c4b0fb4709461f832e0b222a5c31f1d3d0f461eb83d10a950e2e269838a8c2f16fc839459385061d3214ac6f7052a1d3227cc6450bda19dc355920709f115de6ef8b72871f01541c7455188b2410a29cc30b208d14860f081e50aca42a228fc4050b7a189228ec5ab051a0a2c7d2902685c33e3c3bc86c30e1e34e4170451b8276060424e44f180de08846e344958ed60e5220ecce9083a0d7c484441d86ca33a21f3c2cf1a350f960b7804102d905c6023804302e10f760368f3484bf0bf412f43c18ed60e621cec9af137d0e5e2b0855d131d0e4622f8b42871f00dc1fe861e86b30d641f2438d8aae341a1c5c365210d0df6180816c86af0bdc19c433785fe2ea2172c275066d09762ac83d70aa2379a0d8c25d0361050e13e855703aa0b9410390bd02860a6a1a8c0b91fd610aa1a0c36f087616a48134335881a260a130c2fb04c10b2e73b82a31c110aee22a918284e312c421c83c31f3109867d68b9c84bf15948ea41f58b5616741624191812a06420f9c2ff067507be03e81cd80320f820e3c1bb04e106662a381f2832f071c0fe419184b640120bbc49907cd04ae15181ee823f086c7ec821481b3146c29085ae81af14642c940879fb2198417a40298ba207e429240098122016a002c0091b2200146a780291b1a047c0958d9d010e19641308d8501b2035c6cc83bf05960aea06bc0291b1a035c12f81cc81b336840028d4f00523634288817701b23662095c0050669047e0028d4f03221a24043c6e7010e36840028d4f005236347cd8065023e00640bb411f800a353c3738087033a197c6d08d97244a0eb429c40879b4200146a780291b1a0e7c1e483bf078a36746cc8d970a221dcc222811f1b3d00266d080051a9e065c6c480291b1a095c04a812b073e0f241df83c51b3a36646cb85110686002404386891b3e1b9c0c2838d088a36120bbc50b0a223cb46cc412b9b4200146a78f9b00ca06746cb9225003247fc48483a31e56366208fc1851b0900166d080291b1a07d40488d8902ee05d40bc8d851b0e3654151811f0332195c7a080051f6618c4095850b1ce90aee2be8da284cb072410d41f59b3e00a46c68185030e36148608d94810f021c0148d8d0a2207d46cf8185030e36140e6c2a31b2904ae02f83b10756365c7998d98823f05dc0ba81cd1b0900a6130802902560992014c11f1b0a097c0144267878206da132c265032e2dac5b4810f055e0aec15a8197021e36746c28d99088a367c13282af0566060413381c31fb5099e0c08d871b2a099c6c7426583f618540e282651b1e36641308d851b2604246ce84451b3e061c0c08d951b0e099e17a82dd11c109860c28d9e810b0ef430640299b4202146d18d4f01222dac5b48261053e3e8c6c58029040207ec285851d0a3e071c6cc88531b360d5c6cf42619a9e02441308d8b00521c541334261810a368c6a7809104c236641d590b31b3e18ac0c08fe7039902166a78091010a099e6c381811b3d098628f8cda810b02146a7806904c2366428683fd0c2d09860c580cd022e062403480851a9e2dac5b48261003e06ec6c5839d0a423ea40e383fb06ae366a130c09d010a353c13083fb1b360df41a88d4f1f460a7c6778d97076e0e52130c09d00d22f1a042cd4f010a0984133825b1b1e36546c881c3030605fc6c28d8706820df66c5802917121c521a0cfa3063a334219ac12b1a9d0c5616085af069e02bc20b841c80b30efc02c42cb996606746c5425984b209b215ac76b1e5509c61a78c9a84cb005c341425f830e367a106c20d071508fe1f083e3003e125410d91310429) (ReplayFast.packedGroup 6 0x311c08940eb8ba20e5491480df058e174452883950a4616542d184d124520ddc5d382b901d6113c2648107021204045b987610d7e06245128a53141a21c42b28f8894a71654898813303c201fc0268f3a944b0e042a64871974e0c2c50940eb86ee48d425784a705be09a413b80eb106b107477040eb974e17544958973106a156443886470c863ca43ab8f650df20c2c5298205186203ac7e98a2494a715641eb8bc094a3149c6c08524949f14d44734641a1ba19045c44a4d8bea1604511c00f04ed284e5c490dc941b3c5483849d3a2de246a4ddc559123526a67b4843892e714d4230891681d703ac29a8a1e8383070421e495994de14d4527487588c614d47ea42318ac208c21abc31706ad21ce0fc812490ab030c615472788b2248a170cadd1416228a154c27b20310a0e0e78726817b23241548855089e21cc05e828312b20c4c22782e112e62ab2141ccbf144502f643980bd05062324154885511ba21d4227895992b225ce67c8bf30d5a1a7a4acc9050aba283243ac31319ea26ec556865d154921ce05e882090ab2dcc3aa8cf9144a332451342a991920aa446e89a90626124c36ec7791efd13b62ae85ec855323245b987551e220aa44ac85bf22f50aa605e828311920aa45b987571f16435c50f42a996e61d5c43a88550626182c2b4901b142620ca141c0bd04320aa427686dd123e25cc781844f0b7e274c1418e0f031e0b843048aab0ef22fcc7c580b324650a0e14185bf10e6279c82f86091a5214bc3bc8bbd0ef5274e43a86e715691b7627685bf0432247c4e986dd10c20b843048a510ef2330c7c5869e8dbb0a0c22785bf149a417c304852f0ef21dec36186bd1c160a9c8078a130aae1b72526c4ad10ea383c0c584cf03020b845568a2188262a2a4e9ca21144913b610c84ed13a528862ae9010939b11bc25684ce85530aa410c84ed1353492454c42df8bf61602154c219123d02f605e82ff05be0aa44e6844f018a26a24e6cb730eaa273467c88dc939b256c4e842a985be45d44e682a916e61d547888b65120525665b28aa4855302f416f89cd0b7e28945118a2112b20c141544959993e2562510ca23143e062c83c49cd85be02f44e98f1316e61d5c67e83051426251c64f818b0b72274483c89cc85bf14fc46488dd06260b7c276c55d201d0b7e54c924918d902f610c8b4b017a288452682df050616fc5298c6d089e2d4c20184ed20bd294e55a89e71549293629f80bc9443086405e853f12e7288c154c9e7144102f65a58219198e02f415442df94a6279c52742a985522a5c4f38a928553319c63640bd998e08645a582a9017a293442385bf0bba1d5c37b8cd0817b12e4141813d05be34a48058e0f16fa446404a81d701790b7e14185bf18da115482f86091a5214bc3bc877b0d861af416f9050855329541548b7d1732446480580b3022e089c1be897285530a0c8aa85ed1bd2191c7ba86bf0d6e0c1c1544cc79696289450f855d198e32e25a5c21913a633f429f855d139a2d2c4e74cfd93a2279c4e74cf98626425a67ac4a9082619342378181151513b668784ed2231283608e8e848d0706a40f94337866e1a0a4ddd15b155921c6438886e84333e144dd8f85062628320e4c1c9043133ce14481850302021c1664cbb82fa0b32642c76d02a92aee2ae8aba98eb09f47c64693868e1a4a4d4c4b1087210fc20a837b1352011465d49a998ea0dea4acc9a92226256229fc4b10a7e031423781a718b6133c0228181190921c643c845510e133be2de90729577156455d4ce98abe07545fe4cd18576293a131c26321e9242e297890a998f11545104abd953e0d9455e4cc3889e2fcc4234cbf88b2288265dc17502e532de1598614996b15743214cb38ab236d2657c0b9220132a61c0807c97c312a45f04ca59bde11b42cf90a699370bec8184c9987f242b264acedb1cd614447674307860e41547834c8582da33640b44c838602092a640c55920e5308e6118e028e37116438d4c779f7247024dfc55d137d31d60248d0898e3243c49f8531128531be2dd85bf11a918f62d585a10b4e16b431e4c698ad2265262dc4b1087d31560828bcd087d2e162ce859f08e22e12625c56308ea300a624c4730681281627281bb0a05261613e8f8b208a1d340e784d11c7125ee502898508aa25ea623c03b00c901d60a08074987b087c6de429b97ea02e414d4c3980ce01b46d64c378aba4552618c2f905d92c860dd8b2103f922061eb88809857105c21e4c239d9611147694c1b8e7a10ea16ec2dd1439304e2f485af0833106c20c437d834e12bc1be441988320082590cf9b037600f40f284e116412e6e2d48b9a981b115422f8920815302a464581e4870b384c1c285068bcb0b4c2e785e49813010c0f24c01870e35725a3c55d168d2ff605c904897ef106c058400184ae024c00091aa97e3024c77687d897cf377c2ec4be5906214bc4164bdf98d239e25edc8d111b22e8e22f88ca9647159c5d18ba51f492b362d085ab0a49268656689a10ab62c8a188c28d06212f5e180883097a31ab47888538979f04745ca4bc78ab2221232bc2d7021d0aa618382830b7e1aec36a82a705520c9c1928119012a095c32b4bbd8d861af416f82a6976f219431b46579ffe195a5d8cdb9181d2eb65d4810c97472e8c2804ba9803a00640654ba79f02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47dc48a42c38e061004043869d1646037400a80290ac614f471c81cf010e2e9416180b3131f16e48ac42c383fa0b0a381c401010e1a7459180dd003a00a428e85630b6614042d485a30b3a274c38180b1238a25ee0bf82cc8e07040407e8fba85870f1c0bc82c28d3b16e42ee8b350ebe1c0c8f04641940e190214dc29b0c051906167831b01be0b0a14dc58d080e101414d88888c072dfc212453d93a603745b340298802021c2b18fb70ba248341dd8a4f0052066c16d8fa5140a0edc7f142db817e34c2014c08708023c2c90681cf00520b6c32043bb87762c847f142db88be115443f8af50ab22ff2164c0fd187d00a604384010ac63edc28e85d10b6613841b98029174a304c1ef8f0b096e2bb406e8a4f241a0dac16482db184215a4852838308062dcc3ab86f7131e4374779853d0d3a2b2216dcf9321a60b6c30142c981ba0b2459086030baf27d40884029810e1004785920d0ac63edc1b984e10a3a077c50280290ad2037c2eb488ba3c2117c8fa487f911621fa303cb7321ba1d5c83791f48baf4794182860b0bae25ec303904f0ef1293e20080870ac63edc22783b920464292419c56110651d2e2b190270e96140a3b7c90308b2241a197c4630edd058e182832f02c529365dd85010b52139460d49d38b56274a512c5090a06284e1ba8b66940f158c42c49d38b3a22024e2c19d0221242e80e817905c9220642c82c88edf14cc49a471b8ede05ca38ac559236d0bae05c8d0a819b10141758c43140e02cc06690288de70da4551444b883212921bdc4a70c01021e2258087126624f42ac914d1245021e043852f1282155c1bd46e58dca29e433b91f68dcb24cc8fb868f88be245a33bc52f14f2117c48c45198afa05d419d44e783420ce2225c08707fe099a1f3c37b12464534499437b94f24534297892484cf298c4858a631211021e2e88087059e0dec1ff81ab0636037c59f83e712c20ae42be852308de099c1ca8ba902150dee043837b0afa2cfa1bdc08720363c54893808706f610021edca4f11b90dee16785d10342037c2254367923e437215acaa7156d09c620984a916d60294251418985fa1c5206cc45b1245021e043818701b103ae03083da81b303ac0c4808701b211cc0bc867707c6060c15a81f90a32433c15982710226043c20b8f9b06b61cf215ac08701d606240bf818308e60ad41388125215e3cec060868e856b03ac0c4808701b20c741ff8569060a0edc8de85b90c16181c1b387790c8e0ad48df88f3057f063c41242b58ab224da06ccb2f01be05e423985b50ba2036415f82b30226043c15a806301823cec29140d988e6149429385a909d2139c1db8c1a810f03ac0c4808708e60ffc25b8181082612a42518c191849021e075818901b2021a1b3c37b06ce3bf4479437b91c21c6c47240d988e619dc1f180df005e036479381f90a3209c420b86f3082109c6239806306e20f2a06cc393219e47942d686e518a5021e075818901be22040fc84730ba2021c91485230b52139c1bd82710dca306c39e85ff05be21940f28f3b173609dc0998b28810f03ac0c483ff01be22040fc8b2f08e616d41c983bf076e1cf40868c1b184a10fc0c58175080616b416f808704d203644e288f308b22a0c7928a74938b0cac36a86d30db2191c78886a51aa612fc2ac8a40910317442928acd0b520b3437280dd1e751bce1b4835a8d1f16a43478b9a84e316a44e28270882316d455841898312061c208444b92c2148c1df844a882303ac0c483ff123e174414f8cf3082106260c480eb149a0a7c1ff831d0821112e1de8112884f3d7c3bc418981d629341ff829f031210462dc84270822182c8df8a1321ba0c2c5c344278b7217743b086bf11e628942b48a1321ba423c2aa86f2831303ac0c483ff149a0a7c1448427026e021a213c087022e16e46108881082317743aa86ff0eae1bdc4e98427080a3d5c2088449089603447a180369103256c5748af315ea22045614a4d87fe247a506c5691842247e60686419222116448a418981d6062418283ff04cb099448f428d8aca1602132cc0d1376403a0c4c5d1031242bc91f418981d60ffc2dc9177141a16b42cc8289051a0a2c56682650ad215ec2be80df149a062424e85ff12e643920c4c5dd0ebe1a94872897306022cd409d8189031613043208b86949b30344dd86298c523552506c5d1247d03661c180d908062832512c8f30c160c2c4704a218bfa1602506ca0d0d3a23ca506c69d16e223821bdc4e906f521c60c084a2906b061c017437b8b52139c39e843881d71004075846f01d60dec4388a0d106a12b451085ad055e0b044d4817b223d28860c381f9095a16d40c08a2107c605ec017818501ae105439e863b087d21c62e891ad10e20492506c5d10a460e54438c415069230d21bdc4ad0b52139c4d4837b186920d6256923481d703ac2b4876b184103ae3b590f90ba203ac3b58871123d03ae075883492e7092c604824e906b175423f876b06ee20d2075c76b21f21dac075891f0ba221c667988708ed725cc20ec90308aa2402075c5d114a2037c07584e70a460d4c526841d057e0acc06c8a2504ce079a20ec5d109ce148c5288a4d0c1a0ddc017876b055e107475440eb8ba2294406f8ba701d60c141598a25089e2dcc3b086bf064a09a42c08565141928960d182b9821e) (ReplayFast.packedGroup 6 0x234c0ea80731b7907d665c80bd053607d20a1c6a1028602f4393c3ff22521c9c49946a19972050e0fa85ed0d6e1a843218f650052050a3b5cf470a67045c8e641439036234c0ea814314ca0a5c462820504f210c617b832fa46e3d1a14dc6430d960784014832f053611cc03f881b11a607540398dc0865f00a419490911b5e212a14dc029119507d601488d683831d9c3bc867119a503662b08559134502f605e829b08620364486855903ea12b40e041f581b21dbc65c41c18c8642147b285a9231e073c71c40bd817a1754419829b03ea159419784ad038210c2197c0bd065e14cc014894111aa16fc8c241f5817a1dac1d681f48ed702f43b585bf0a6602f44a088bf0ab62cd23b5c5330052235214dc76b053520ce0038266853702f48ee829b10420364486827b0ab248ba396c0b90e590a6e14d876b8baa001c218c0bd04cd0a6e05e91dd017a00a4299846111aa16fc2ee87571f16435c41640d98052232205ec431017a138414d8ba521fe105c2b38bbb062a10c405e802901b213848ed81cf0ed6275c4e88971139d1dae3b78f0c817b036421880290baa159414d80bd05f217ac32584008a9b09c45f944318baa10c400380d90e9648340e7904d06ba00a45ff854c8e9715842ac89748a9b251c7d788448a6b22043b3443181b21d2c48491291165036614d854d0aca10c425680d903832e945dd81c107d9036614d854d01b210c21edc3a71ad9036629a85b5095a44c441983db01b231b2218c54d0aca0a6c45b84e1174a2eec87f8431239e008420b873d10e910c62a688b712422e9414d84e121fe15945dd8021082e4834826885300520c7c7ca85690baa0b5c2b28bbb174a1cf43b586590862036c4e2476b8bfe10e4227876a90a700a442949218a9a274c22d8463124122de29a8833126616fc23191f68a9b1534826835d0baa001c4ac845b116e3ebc4124959a41a41340149023108121d609992448a9b0a6c2a689590a7e21d24acc5350a9a0eb445e8faf1055153629a854d117a24f42ad8cb88a9b14d441944cb80e602e4002429b8a9a48340e7829b0996256448044cb8052263a14dc54d099648340e7904d00520a6c23084551082211c63489ce8537153490681cf209a0d742dc829a931f3c3446546078d5e163430346af8d5e2dca3b5ca490c15132e3b5854d209a175400385630b660bf413a8865049e2dec89884cb0632327a4acc45b12211dae605854d8ed615344ac89d3131e20ca4e9c2fd0ea1256629a890113a600a429a88c90b7217743aa8f11181e14d44ac8a59080a13543dd49d38a9a00a42ea8535017a0be43a8498f974e2dcc3aa88819e22303a419c02911a51d462b2890b04ea058c0d0833a8e9700a4464853511a507e62708bbb0a0246b40fc80608e070c0432c42c7815e0b1a34ec043008e05ca2a4c4e11fc60d248d6449f8ac215644b5406186da018220ec4d1226910469188fe285833e6c08a41538a82237a088c56715d9021e15782c1022101862708375082100a601483ff0052021c2b18061095a2eec0e08153174a0fb620b83158e7a35da0e0c01506ea070451241538052175404380070ac601842568153062a0d748ff83ed03810c560fa88211f5e22ca0e0cbbb0b6614042d485a30b3a07020a9c56317761744826920d09c2469a030c02902a617540438007062a158c0308bb281bf2e945db850880c300a40a985d5010e001c18a85770ac62e940fe85b304d2037c0ee819d047a127c030875120fe0e6c20e8549173a2a822a4c0870a0216ac2ce8b6701c239ec3058b7319ba1d848258a5681bf00a40a982690baa021c003831523ba15dc2b18ba503fa14242818b6f06ba3e6c2d5859d09c60f8402480df03460b345508305030e05fc22784c909422dcc3ab87610dee1afc21283250a9115de167890a862b021c2b1834d174a16cc2e8904d241a13847aa8b9d00961d2c603834919263f8c10d8b210aee21948d1824f16d617cc18a8c8b055e068c0854577810e41341a4857d2149054e04385630aee054a0fac533117e3ebc4164153810e17540038c0b03ea0d7420e85b9166a181c0a991f5080a02e4301c8370ab6223a0fac0870baa001c605874b0c060e648ff81cf033a10740fa80f50d3907d60438c0b0e96180c27281fd030607d220ec41d0a66116c492469d99ba43744c791f5017220ca301c56309ca07f42ce85ab11020b347df8bb28aef007c00c81df16dd054e0a9875716e505467d28b670a0100a60148401010e05441b791bc82a305440e78029010e10043018b23003a3f2425b8ad7123e15dc4ad88e48c07247c2dc8155166a15dc204c561115d054e37b8647085647d20a8c087080200a42b1850906de247c2dc84090a0613942d4851d01ba02fc05885dd0ebe1a9409683c3078a0b6c0c5815302a2130459491e1166910262b18509151e3e92014c401010e158c01482c386de11cc5264029923e00a214dc5dd0eae3e2c8a286028053021c20080290d3a0b0c66d81cf0a3a2c8c38185b90bba1d54788835d01ba4564059840917b22fdc166829b060a411c488440986ba045c09a85b90536244448a90dd081214f62ac8ad28587021c200851d00521a74591870305860d7406e85630b66140c2d485a30b3a471416685630a0616a4591853d02fe02c229ec5b90bba1d5c37b80b30856)) (q (ReplayFast.packedGroup 6 0xd1e1cc8353086d0a46148887485e717ac642426784ce31c2152c5c316d10a6622c91d0851f00747e4428d80d230e2128c5f30bde0a94128409f813e103a138c05507b909961d5860e84b715641e8425984d213c2124c09504b1083643f845f0e5d07962b2864a838b0f8413841b1800241ca0ccc06713f105c632190730d96160c2de85bf09ee27aa0a1cc5d1ff5035e10282f2817f031405ecf9b16a9023e2068684809b2e8c34589dc801702cc5f04001828602f405f8565058602f41ff8001001500b61b791fe801705c41f34001817a050c05f8001060212c400585a52199002e2b28f90800300b405e80bf02861594774800105fa09d4147801700f60622000c02d017a050c285821d073e00a42ea82d705320c7c000857d1d4a013472a852700160efc8bb8e3d1ace3a7483e823307f6373473f808b0361013630a81fb1cfe007c0d683e11d3a0fec0cc400b9d4a1dcc72a8e9909e6002a000c029005a050c18f80bf0aca02f477482990baa0b5c285821d073e3a340268c651b9a023c00085ff144208dc2b48e7f04b6095422780d703ca06b40dd87351ca9035e1b88047087d00066328e8d0aca08748c085210c2a00f4000404d805200b40a1831f017e159405e82990baa0b5c746850b043a0e7c02685ff144215a412d844f01ae336431b82491b9a06b40e1808f1caa095c39a40d7802e0dc431b861b087d0136746821d2302094c30a824d0003000472a402d817a0ffc05f81430bd60134642802c809b0c640d08c9e805b050c05e80bf0052175416b81c50afa132c06b8393077a45741df8acd005a0a6c11a8211009a105c60d404d818e01320e2c2f90aca3ba48c08211041a079401e8047038908362b282530c3609340e2c473242204520b8c55d02c7156449e40db824e036c54a40d78c2a07ec0e2802c817f09940a18565017a00a40b18b23174a035c80d81a5017e327c2bc818302fe13840fd8bd90821035e05e814302c62c8c00e83e10052175416b80d70af2050c0b18ba5005202f41328b23003a0f841ff85d505ae035c0ff828d123e05c483e8ad082e30e7c8ff8f3307863abc75a8ebd1cba1a4c72040d78c0e2e942d983ff0aca0e7c014850b09c2413490692311f360f0c31e8f0f02e215f406b891f1d5e3ad46b48e8f193239720b8c0291081058e05e83ff04ca050c2b281711216069464f891f02c505c605e83ff02e20832146c28d028508362dc86e482e3175401482d7017a0ffc0a18265060205c4007857d165e15fc255891f041a3e8c8758acd0536152a106c3e30286142c2ea802905ae02f41ff839f0c160a6418f854b04b63a7471e83bd07860fec74d8e99068e13cc106460b89960ef42eec4b71d710a3e10d897284b70a643054171817a0ffc48f814304ca02f48118170800300046b3417187fe247c2b2830107fe00a42ea82d70cee177410e817105320c7c2a58e8d1ace3a941e1825b17e23a620b8c2df060205c429081e504720a3c0164171860205c40ba869c8cef0874014824b0c2a43ac293915d077e247c33b468f88be3c22345c45513d117761df8b210a4d112e2ac8b14826f04dc22544a1826e177425085ad1f59177609b84a285c30bf42b2917d02d50a6e119802c84cb16e40a180bd05362c8c17083ff04ca04cc182891f0ee904ce17c801d002a04cc8e94265817a0ffc13242e19646007400a8ba50aca0bf413a807b049e086c18c813314590a6e2dc8143017a17741ff891f05c21a2c14d45dd817a0ffc2ee46779d7a3a3c7538d6904b62fc22eec0bd0286177433b82650052175448f82d7141a132c36d83930e3620a4347817f030605e470f81131c560504031807b1b9d1c6e16c80290baa0b5c347830502fe060c0bc89e71c3e37fc71588f3031e2122347c68f03023ae236dc2650052050c05e83bd09951a8601184a08d1f1a3c5668fd88d1f18540fd80172249099614c82648cef02f40a185dd07fe247c3a845dd8052175417e82f907fe0b5c14c831f123e182c74f8b730ad21d8451086bf04d208f41e183251c7a3a6427988f88a5f166431e44cba452149c30a802c85c31c6c01484cb0bba1d5478886b905c214bc34788d285c30a6c26585d505c22f9419489188a9700a414c854a8c4b46248ca4143817a0ffc33b8143017a189422786db0d411c6e47c852f11f51b6e84a836f0682139436d91fe8d433c541f3468f861a450c28791d88cef247c312462993fa117c4f046258b7243748c28561118118762ac882e8c0f168c0f38f9b204d132e33b868f053729e44994143817a0ffc05e829b02863c2c26581551e2a0a6480744cb817a0a6c0a182ff096246f406281a50e350d9e2b185b31ec50a6e05e83ff017a0a6c826856306e648340ef8a050ee615a41b3888b0c510d9e14d920d209a073c1ae860685373c541b34299805229220facc151e1d050e05e81431e164134906835d1eba073c312802903ea0a6414d91f517fd0a6e14d8ff9106d0a6e13d90d70e5a115479e855913110a664a4894b08aa181a0fac02903ea463c3558f650532132c417855b0c850a668fa85ec83eb206c26588ca82873c5414d844f028607d42df8819117a2304321876704f613547b28299245e187405988b517e6255445c429b828632e40fac0291159050e01481430baa0b5c05e81f500fe1c9c0f080291036) (ReplayFast.packedGroup 6 0x31bc2ed875703b2118c0698299119907668b7890c81a74374064843f018e1874000920d18de176c3ab8f8b016a463c6fe803304f61d7c35287550d72087427584c10316327c18291d91a4a06bc0ec86791fce0a6406940c7818e000446885bf0bb61d5c8b78936887f031c21f8001241a185c231874b0a09185e906843f018e00048f08504887f00049068c6f0bb21d5c21f916f118110fe06380010ac210fa282d0730b7621ba21fd0db0c2e3c02063c02d095a032406382fd0ace19642d18502818f12b42378505179a0194063843e8a0b03242b185b3095a3f045aa80c701822d9c282835d12ce02cc237854d000216e463a88eb11c20974471486f8c2e27f423189d490ab0e7410c8387012d214e65d8fd8909f289c43b8a5917262ada424c74b06be47d2420cb43107b15848fa90810ab2264a41bc42523e920ce3a5846123e918ee0d19235030a18ea3ddcb67182513ce2798d708eeb20c403988c28ee705d4086476f9222246c6f389128c5318a486d47518ab245aa314c62920e51cbe397887b081a21f239ac981131611444cd425b823a103412d472f880e101444445c98b9227bc2e38a088b9317242e58afe8e4f01cc4c5471ba2722b62372cb01163a114457346db923e24e4494845112391b2e450888708a2224234fc36515b51a4e1348bd48d172b2c5728387153d1a161858a4a8cef160c55e465f9b52378c0024651869e41b2314c5bb0b7e18a201cc9b10071192e4b18a748c7b085419746139d860e9c762460f88a6221a305c3a31d3104d609a80b08c0f3b541d18ec88be73b6c76783ab1ae517be287850d1cc90d6e2cf859d06b5164e2f48fec873b0e7418989af1421160e1b0835f15c1152e4de830b061a26aa2a3ced11d0e151c76b437b8bd20dea290cd51075235721f4ccdd194635d41f444f79aba35441d28da9000a13dc0a08de089ef37ac1d28dec85973b54165861289e7356c1518d6489df12b47a2446b88d6143c2888eb288d739642868e6288233a8470082a31cbd103e1198f4e87d3328c6bc41f58b52167c0fa43e787ae24c21e8ceb31cc6144476043938bd212ac32c42c188260f9c1a584a281930b040a18555019205c44e48025109e000482e87571f161b0c3b086bf07f626dc2f586f7072617542b0895305f2192c16b89e301720ca42a7846107d20f444eb43fba0d62dd4829439382e2032450183078aba050a012c17101920b0400085d513da14fc4f18455220e177c05987570dee2c3c01289d6858305c406489ed13fe16f400084591ec10aee1ae83f682e315640a1c00121f503261fd80010b7e09ec7c680c9028620bc05c891a828709ec00085bf1f1a02cc0b8846b028503261fd80c90b7e000415d85db0eae1d847c586c30d7e0c1c0a181710b6619440d842bb87f603240008ff712d5098e279859282e305c41fd80c90b7e00042ed87571f161d8435f86c3060e23f20b8c3fb0192050c2df80010bb61d6413d8f8d01661d5c7c5918f039e05540b8875f0d4a06c42b08555133220f4505818f12fe0b043a58463072505c67f9896a8287032478a81b0819316fc00085db0eae3e2c1fd8143081e0fec064882e8287098c2df81430002176c3ab8f8b07f637f4059920b04f603242ea85b508de12b47b58d77087e100c1ae84110b7e00042ed87570d861d6415d81710e9a44c42778a45179e2c220b8c00102e10aee65a88a484c700041fd85bf0bb61d5c7c582630576103e86b891a87bb2e8412942bb87f603242df80010bb61d5c13182bb0ace482c0e786f7113e221422f84f7111d098e15d85670b7e050c00085db0eae3e2c1fd8dfd0166482c0e780c90582098c49b85bf0002176c3af86a5154e3382131c0010b7e176c3af86a5111e098c44f42c188e60dbc28385a908750aee1fd80c9028606c42df80010bb61d7c352855d114a2c5457d818f08b212f20a1c2bb0286159c06483fb10d616fc00085d504f63e3405980b914ce0b5c61682c085770fec2df80010bb61d7c3528a8314e2098e22c84ba82870fec544855d0361032613185bf0002176c3ab86c302860fec7c5869f06fa045c5ca8be90dee0c042ea81b109e215742aa8a450c960ffc09880c91576197c58441b18b7e06c20a1c2bb0ace0f742df82630002176c3ab83fb02862bd422a840e8287159c2df80010bb61d5c7c5869f0ec21afc3af86a50dee1b0c180845f2416073c5af852109ee28d40a18aee89ef101427b8f56857716fc13180010bb61d5c37b83dd07f60aec3aa8f110a96160a15dcaf505762c522c1c5bf000226fc8a68afa87bb16fc13180010bb61d5478883fb0b060f748908ac887bb17541ee458384c60fec2df80010bb61d5478890fb0a9715748908afa84c70fec2ea8a710a9613c41ff853f1512299c49585bf0002098a2a5c3fb00020a64541452188be101c7fe84f78f760d74279c4d10a0d13c61ff800689972c8c0034479943e116c515446b8baa104220ec87b11060e1c437441188d60b5c160440f84f6103a160c4ad08de10fc2088c550581104623781a302290fee00083fa881f1bdc2028f57083a1d321fdc5590c2d009625781a708f2009432b43e788263e82183d18f11820c1c47540c98aba2b7a061c0c901862d9a1eec4b1000e00b4591836f174a077442a43d19646432475b4393898226621c8c55b0721))) (q (q (ReplayFast.packedGroup 6 0x353440d473da02e0a7238dc943128a136c38d472f953e13dc44342db878e1402088c5670ba23edc6d584e107760b6c0884417882e0fb472840c386de030c280465f8cbe33fc1d08d5c882f159c27281db0a0d0fb62d490ff082d0b1e16385ae86db12b423783ed082e0db421b471b925224c400889448587158c16146f38ad6156c38446c58ba2413490685490096469235cca1301851a3e1eb8e488cf702e448e4679930202e441f445d88a2117448146598b8632ac52190108c831ddc304462985fe0c6c68d461788a6180a1abc289062e484c1ab42eb880a0baa213c4272169180e20285c71dfd176622e85c1070e3b9a1dac365076916ee09f9092848309040b1454f8de643122a6c68f0e3514f62cd910c8a3f12dc54a44eb803e443a243c4eb090d141676685151cd113d6269919689d704fc25e42a98b7e0aa40b144798cba04fc7074461948a117e3ab87611f161b0c35f83fa887f186c3de442181720a7427a854e881302cc6bb43b586c22a6a160c4a905810e4e5c285e0819b170c06640a9814e02a20fccee903f10e3e2e19220813f014404f40df8ace037a1bdc3a3071d0b8613a82e085170a2c5c64335a38a0b320b1c00121f61574012816321f50ca663e8c72862b290c25e41f3834a07ca15ac01703fd098e17f8592818f11e422a8a76809b0c041c94025a41a013415a80c716462a3c71c80250b3a16ac2d481fd01ba25ec4ae40c7856a00b48ff8263056a0dcc1ae804d000238e454785ab0b3a0c5423080c6862b16cc14787ba856b10840264263809a175427841c58ab20a92026c263038a013401680010b723204152d1510569098e204800120ba1d5c3aa8f110ec21afc3618f8b009a00b40e285b321f612b42b0855904c644c4152845b144e354c52c42a589d61412131c96f0e95071600085b90bb21d8435f875f0d4a1d5437f87570d863e2c026802d081210fc271832904c643ec1da855906ba213c29e84eb0a3e0e1c152845f038a2f82131c329087e138c27285ab062a102400085b90bb2013401682f904c60dec19a4263862a0be4194843f09c613942d58409000216e42ec804d005a0dd4131443f8ac6141c194835d081200042dc85d9009a00b421f90fb076b1d8435f875f0d4a1d7433d87570d863e2c2ac884f0a7a13ac28f83b514820fec44f453d8ab212ec541443f8ac6141c194804d06da0c5487f8025081200042dc85d9005a0a2417c92150422098e0108263066b436c3af86a50eaa1bfc2ac843f08be0cd44478ce115e9117e44c8ce11609098e25482628653013418a80010b7216cc256913121f60134000802d08120ca422f451f8ec21afc3ab86c31f1622a41fd8a4689d7223c1fd851e88bf17643aa86ff1e22156421f8d53146a291c5138ac5147910fe2828a8d14b22b1453d432988de10fa18ac0010b7217643af86a5009a38e418a832921b50dee39e8be0862b138c27285a906290ca625d91e084c704e416041b18ab22b22026c5b9000201342ed8757036243ec194826308b2477a194c45f08aa156457a41b18b720004204804d0bb61d7c35281b1168613ac2ac8ad919c22212131d16f159106c62dc80010bb61d5c37b8b43036248047ab41b18ab20764447404d8b720ca42b38409004a00042d982630bb61d54788804d036243ec30b8d5307fe211a0d8c5b90bb60a2417c837b0b7643ea026c26308aa16e400084090bb61d547888757009a06c487d8d530a3f156451a41b18a0a191a026c26308aa47fc194856705f201341348a8f03fa009414485b9081200042ed90fb0ec21afc2828325060a06c442945058ab229c2131c3290b72159c20480010c060be413190dd0a0a14f428f8617023a2f1a282c00121ba17643ab86f70a9a14141ae850709a217643aa81d90e5e415a131c26323fd147e5a184eb0d8a185a282c5050a3e187e2ac8b8084c70ca430182f90002102413183290c060be42dc800108122d0c2758b710c2f156451742638b720d742ec87570dee1b0c5a184251eae13ac201858d0a0a098c08b8e968c0747fc00080250b7217643ab85b30652159c1bd90dd0dee2a3c1ae854d10ca2ca414485bb8a7a0cd45638ac10e2a2b222a6d0811eae0764444450583b2215a275c55910d607645334329a3fe0d74275800108c20ca2275c3ff0002153428284ea8a9b20cc87d44eb8b7213ac19445059092436a194c5b90bb21d5c37b832889d720cc8394329a1f647d47ab83290c05030e2d480c31f3113062d485a30c3d118644590fa85cb0b3c172443f8a9a2fcc612834b038910862ea800688134834204438593ea0e12204c6410049098e60c92228363167471c40d38306042a063c5b90bbe1d5c37b8840809b219412940258baa01340d8804d004a034c131920d018e00048fd862884c70134131802501a748340694263809a098c2ea81b084c748342b1843f018e01340aa85bf0002176c31490330eae47d4204888b0dee20f41ae842104c510fe02684ab004a17a41b340c7809a031c17f8024836300b400340d38af2406a063c5630b6642344c6404d8286031c4dd81b108aa118406380d3139e0ffc02641d9817207620d8c0d3241a000490081b083b334f489785d8836306c43ab85d90b0e16ec396884c83631bdc5fa881a81a706c400085bf04f63e3405c861c818f00b400080c7241a) (ReplayFast.packedGroup 6 0x22c207bc0090082250a072c16f07ca329a071c4e10a02255c37740cb8b5213f421e40c18a9a1b92051c00119dd026e461894511da22dc241408b85ae00de4a18a6d006d02160048041a31a0f4201bcee51d4500c66fc8e31028a3752013c181118a0082004c009006238a2004c0371cbe452c1e1839f004e396c0208e5907f201b40048df31cae0f246b18e610302061470a8dfb027e055a024c871096d010626286cc804f00c47148041010a009a020c0311c5200de72f8e5d030a0102018c17b1cbd009e01380c11ac5009e0248e59001237cc013862b0c623f143278031027a05146e281cd00f500c604d8e571cc200dc731857d1ca600c4045409b869605dc72f4027812200246f980271cb225ac02d4049801237cc70a809b027e03046b180270122012433a867320423f3402d812101463d4a024c0c11ac602440048df3004e385409f844f079a065425c8401073e016c411862b238e3f9c8e080488183455c72f40a389020f7a020c18b0012113c0874031812a2efa004c0a31cb203041ca80a31cb2010407f803100120d4c61a8ba881830ffc00440a38062186c6e280ff1cba002425c80a31bf6111472f84c71c5203040c08e1481832e7c50a40a381fe397402080c11cad022e0bf8e548093397c0c28dfa8083457472c80ff1cba3e6c6b183a901fe3e6c6b1803110ca37148ae8e59009239745a2862b0c623f9c32786530082107c06580a3014a37ec70a84452381010607f8e5d001212e42338dfb01c6397c0c08e15142a38a2018cc8f191a00240188dc5008232a2018c1231c2a056407b8e2901ca358c0188e57001212bc647808b1cba10cc1e180fa8117022c09e84b922ba39641d487471689048e07b8e2901ca358c00484b9142a19d48108b4501fe258c72e40ff8012131472f40f78012131c72f40e58062395c07f83c501ca03dc4bd40fb9aae0dda018c031011602344b78d62806300240188e5d01fe04f425c8d63099a38a40ca8675204241047304031806237ec060c0c1085e385400484b9075e2d14318864f142a038c71440c187d6396c72f849907c500c601884451cb200241f58e5b07fe1832018c009027a030437180311cb20fac8bb8e5a818304f400484b91e82193c8e081951c2a053c714403186860e8401884b9191a0e248b28e5f07fa396c2638e631c52065431c86751fea15f48e08e531c2a088411f8e4e8013398400481611b8a03ec09e89751cae10041cf80b3024639641a180c11cba03fc6b18b450dc218ac10e8fc5190e398c2be81e31ca5030622785e701821b6a091cdc5027a0e7c1df8f4d1ac612045a2862b1cbe07dc34a8e1507de048c09082871ee905860b280fb818200245d483e0801303ec6e280c10012058407d8dc502cb0104653873f191a323c0b2416181462fba07dc97512c2395a004cdfb1cb625d472b80fb1cba0024020857a81f7014407d8e5e82af00ac02880910326410431581f704da061c72a8309030232c470a40fb88020ef472c83f912ea395c07f8d6300563984036839f02c218ac7e291bb08d6061c72a80fb1c5209244b840099bf610042278009088a397c72c83bf02f6044a004cdfb1cb625d472b8401073e00241df8e5922ca1b8c7a091c11c2a25dc0ab857a92ef25d472b83eb049a3712004cdfb1cb625d472b8401073e03046b1802b001205843158fe7238225fa0b0c05f1ac500264ba8e57005610041cf83eb1b8a05840ab8e291c2a31dc004497588020e7c1e183c5076e39746b18e59131237ec2228c191cb625d48b28dc50dc621947a0815712ed26260c28e5e92ff43a470a497b979a044a217c0e51ac503060608e57085e396c062861b0af70fac6e2442f8802431c060844f184a0f8a060cc19142e10cc21a842f009239840008e5b191a323c2f3897b0af618044a28cd907ce03040628dc516d62d6c3ba497b9cc2179c293846b0002250a4bbd1c11c2925d65c88b4492e315f472941e38442089472781e31c6d25be07b8e288a77142c000853a92d70eac7304963876639824b0c3eb1cb525765e58bc90c012566014905e8f77076c0ee87ba92ab114c81240eb805e03ac7f081e68e53101c05c87288d27063c35f866f06561a4c8914953895a472a460c5ed0d6e37a40e78f290e8a09a410288c0929725dc30040c38186001a34ecb390b163dd20c4c1a9095e0bfc02e869d0311252618688c8928f214405c89e49243403485a491b9ef63d5a471c381080123162d485ab016123062b28c829173120425b48b7a18624fa45ac0011e2d022600c80651fca022244fc1cf004920ee23a890086af17b441d907285a3173c16883571f05222e2e282a714ba3dfa442c4e10b9a3e8c8d64883a20a14e2210c6f71f1610843234881839e058a43fc001241521f623a862090f71afc35586b707f521d652d8ab310f228a408ec11d203d21be42f854110d91b2e0ee81db00410cd62ce85ab066a2582106c20d0d9506fe18181bf05e904d62b1914081c3038409a486b91fe0c2c47648579286243c4188c011251213e02a806d07f24012424c04b008a1ef20f1c849095e33342f582fb1aae078c0d3869c909b0e641f4484982aa3332423c365228d210618f802e907b03148e542658126095c132483382f23f62417d0690875096e46e8903121a208412d89048ebb20bc40e88271032)) (q (ReplayFast.packedGroup 6 0x24008847b005e166c2d0856308de0d34645859d0a06140406f8379069216dc22785b30b0213240208601128608f406c81cc807f158c017859d0a02004423783ff01be0de4281859b0b6600fc2c084c90c0208f47cf403f802211bc23d83ff0ac600bc2ce85030a023d5406f8379008603248f485b70b4200fc0d18569000e073c0ef8e13021605f40c18fd910de29b44328d028087068c023402f87fe158c008846f0086140406f91e906f201140174047a03a3e7a022c08900b900be00883ff0ac6010c022802f08de0d3423d803f011630fc2d985af055a0b5a017c01108de0ffc2b180430a020114603802f08f60d342d985af05ae0abc2a484c9002211ec2b1850308de0ffc28091e901be077c0e78d57047a16042b4871b04f2113c35740458ac6010c280801108de0ffc06f8f5523d2301c281847b007e068c2d98045005e001c709810b02fa077c0238d57048a08f411b80f300ea00045eb404789920042022c56300861404008846f0a0611ec1ff8f55007e068c2788e1301a5010e008846f07fe158c2d184e500862dbc02284af0e06077a022c4e109ca07f41ff80110b46010c01f80450346011c0be810b00ba16ac23d82d702fe1ba202ec46f0ac62dbc2d981df05fa41fa022c01108de158c1ff804316de13940d18101008a004408080e90b660ffc02184e107820d6402e84c1019101760088101016611bc2b183ff16de073c23d844f133e43bc56a8ae70d160f5c7564047802211bc2b183ff00862dbc2d185b30b561d9427083c109ca138c268834d08f600fc0d1804700420c4406489430b92017454f8ab310f21ca44ec405d98ca13dc397885111220d7c13d8616808f16ac2b18b6f09ca138c1a68021016203d4022d01d03bd010e27084e50b56004423d803f0346158c00a80450a12077402381fd09e20174087804305ee3d42021c10f034600fc008847b0b56139400a80450ac614240ee804709c207f402184f100ba045437484c90ac6139427081fd0a12073c1ff80110782168c23d803f0116068c2d98123066615f409d80f3104104ee27b883100022f7c0b0412386b2158c272821509c207f41e08581067a15a407a812309ee1d72091c4d104b5045601f81a3022a0cb406941158ac600442d185b320fd043e0d1803f002211ec2d584e5002a01142b1850903ba011c27081fd0b4613c402e82150b66043c181907e821f00fc0d182f5021e060c8b1405d82fa04ec085863d05ce0bdc3484045802211ec1ff8007002211ec270804b004a011427183ff08de35ec00a83c109ca16ac0d1811500ba085442b843102750456008847b09c2012c0128943008a138c1ff846f1af600541e084e50b56168c04581a30ac616cc2648601022a07f4374831d02760c0c0918bd6822b13841e084e50af2080c73740118ac6004406f859d1eda158c00880df01160ffc00c84e10732068c26784ad095e00fc08a802523fe0d744328d7b021a05f409181f6822b158c00880df07fe00642708399007e077402583e90e96050c48740df934e140a008c3ff0ac6022c0d184cf095a12bc2f8803f0b662dbc0088501022a158c00885010116068c26784ad07fe0de41a491e916de073c257807b228200fc31085e71eda1bc40fe82d5173a16840ef896902fa060c2bc8fd9023e059406f884302b217cc76a85471cce143c45441658432340c422911910c104561bc91e903be2e74086811502ca0b5c15e82b1069d037e2908cfe8023068c1ff803f0116133c25784ad0ac62dbc2ce84e309ca3db4270839909fa0fa448184d1228207f406f894315662afc1eb8db70ad200420b2c183193d037e00080df01d716f40008c80807f0ffc04581a30ac616cc075850323fe168c2d5859d007e27343b240eb87fe067206fc92b153a076443b40a98512214a045c0a907c6061c01781a302ca327c0c983ff01d6022a054c5b302ca0f8c0c3802f0702068c64f8185174a064c2b183ff0b0215e426284c301be41340ee819d02260b5c31d836d0152384a0c9c1650346064c0c38c9e832705941f18563030e00bc0df8579032616020dfc5630b66483482686210b9a0a8479c80e303ba152423682af0ec905960df921d02ca158c13b8bb2837f059413b83ff000e158c2d98581030e06042bc84c3241a252c7a781be82cb05941ff83e30346158c2d984c30b02061c0c284c5005e09220b2c181030e15e49068f4f243641341ae81cf02ca131431091c303c64114359894507ce1d220b2c165000225f20b2c22101d608fc136819307fe061c045c4c30b6615fc2b1818504ee08f417c91db174a48340b285a9066a07f404541938ac616cc26184c50afe064c601426d844216cc2b1823f07fe068c26284c3030a092619982b8847f0f8c41a40eb87fe0f8c012823f0e9e0674075423f804a158c2d9823f047a3cda11fc277004a06740d185630b66130c26283331e3d08862b4922683ef22ac448825d1135078e5258a3704ba28fa0e6c0291685064e11e827682cb0e64799816482ef1704800416586aa141a0b0c99710b5048e0918d5c82b305641d983a91d9905661ed8d7082af0c647f740759d4638847168e831d2201d46e8414f8b821bca07bc2d701ed048e4a18929070e243a090ce951ce2381c7198ecd20b235f2087c31d192d03fe45681d511a503ee848919f031e) (q (ReplayFast.packedGroup 6 0x1a4036840d091a1c4437c86cf08fa11d422487f1122a0e1c7ac91090f5a0d747db880c801701a4033800b0b62453c0df847d08ea1ffc3f889150d2e098c3c78b4f1ee62c3a0dfc1bf229e16c4150869716ee098c15d847d0f1607343c342bb895612a43c442a185ee453c227869723aa0a8416a87f30cb215643fc42a1a29e113c034806701722d3c33486f90856316423e8010837f0a84034806d00ce01ac0df88e5101e1e3c5d786c70d9219fc336855317da2d3c3d6880d122a18bc80a8164837f01b403581bf0fb6439c3eb90150f86171416a8f9d02ca242c3d686f30f6906fe8a7844f175e1b0c5c7400b8bd2002c3ca84ab102e06fc3ee8baf0d8e19fc5f68367102906fe005879509560bfc0aa813123261a842cc8fac801701a403382bb0f820af42f6864921be19bc34387fb029606fc00542bd8ac21f0215dc2ad04be1fea156c06900ce437c152c559102d06fe1ae806d037d0a862d882ff0d2e164a145c4ab0bd23042136c5eb1081096e8548252849300848e791e2848323fc418818f1271076684e833e837b171c2e588d4807b094c01e81bc8357061c19d41a783b2058a075c44f049203ac05181630c9a06ac0c3825b03b20bf40d382410675096e2d28f951869076600481e08147000487d82490012028c12d824901d614fc00480a3019212b42da85570ab629bc4c3888d2262036422f8a328147028c22d85bd0002176c2ac80eb049209b452c849f03b24672136c24901d612b42da855d001214fc4528f1522621182075c28b01d6157405140eb8516115413680eb15bd0a2e132826d8012092648f81c580020714059824902e20a2c440826c851702cc0008e110aba0b0c57d426d8b7a1cf2124c1c5016600041528e110aae092401281cf0a55071644081c5051600041368356838b113c0008025039e0d5c1a081c48517118c22c890318920a1e22c82658002058c0e7826506ad09b62ae844a84cb156412dc55d15f5092648484631faa2422122c4b10d621c140c5844f02e6316c03782ba8097012c468423f8d56481a11bd04511c904fe81c813f20a508ce22b8704844317ac60884ab07c5086618085fb10cd08562dd84bc83f31d6400085da83ef3ca46f485ed04d2073c35b8e7d0495078e2ab814281c707542af8de88097231c0c7881a808311d4020904d06ba113c5c786f70e1e3d5c0258f8702c9012e826920d009613842e685630b620ee4071816f0516304c3b740419f0e11d42b180410b86113c5c786f703c607dc2028f5706ba1404268859d0e9a3df413d80cd1fba23520fbc8cb061a23c20f1c44f0ea5010623e856305aa11d42f1890b0081038620d80e083b30dbc20b41cd86be1caa0dfc5612265069e2da84ee82df13a443941298ba207e205fc4af017e20f2072c2d508f60cda067c225044e0532066c1d9037e10b4072890712062404202845d019a45fc48440cd81ca241c480845d1206101406788dd04fa07640df85c3019a23bc29c89850ef103362e1840505fe0b540d283390cb20c142aa8d0f019a13445e6819d0a0d03960ec81a7019e23740ec81bf0de211ec46483130252039417f830111de22cc88c81d50399039661d847b095e05bc0728ba114763c7c81783d88253232406788dd037e045c0be903b05721adc16a877f181e23ba067c1d9037e17ac17d80cf095e28ec0d38128819f240c0f181f7208e1dec35e87790e1e3e2c464827b03b21e7c10a88ef2232402c7078dfd0ada3d6c0198095031602cc0678257035e3fec482840d079e121210ac9071206078c0fb85c303b206fc4b2890108ba404a0fbc1d905f606fc1828949114e23ba0f1cf87037d077e18f85e9011226920ecc1bf03b23e1c46441d99042077c48381d90dce23ba0efc1d911de20840df86f1119225240ef89012146435a0efc1d911de06fc3788949119242dc0df86f111920764477894908f620840598bf3120a11e448141d9837e076423d8903120e20840ef8901017207642278f7b18b1077e0ec81bf083e20ea0ecd14f037d07360048908837f243c0b181cf121a00040d1c55906ad05962b18164832716e40148c80825304a40724161822a05842004165a09a48343778349110905864728f7d0b3a16dc2e68e39039e064c0b28161138505960b28936832727f458c81658ab22ffa0b0c9ff02b315ac2a0413b84662eca091c01504ea0bf464f81330ed2297a08ac90b022a0b5449c4115a03615a40d08c9f060a22d2087c4db196503ce2ac8d468187158c06140e9984a462c5f040d980524172069cf87011718842b180e280eb1c9c448405d9a460e9468b403f90f617b2004c3ff0012129c2b1803f026a12d424e4047930219e48b840459da23a4c6b78ec91cce0fe4132403f88260d32017c319063a0322008c35f120500261ff8011005e166c23785630b3a14048f480df001201741ae8503039e16dc2d0834d08f616cc16b81df19160e0401f844f000201148bc889921e22b4a022c44f0002177c3aa86ff0eae1bdc8408b350ab206c454e8ac515c500fe2d9802f0b36158c2ce8503002211bc1ff850123d2037c0ef83810012017423d82d70b420d34645835d039e113c4a1883121e22b5438a8ae6801300441ff802f007e166c2d0856308de0d34645859d0a0247a40fe85790011010e2b180418b3a339a004c03f07fe) (ReplayFast.packedGroup 6 0x319409c8db0839b09d418c81f283931d5c0058025039e1c3c7c5806900da463c3e391450915062e00484b282bf002c4b3815f1e9e00920afc00b000201b40358e8a82bb002c012831718e60bdc2078bfa829316cc3ab870f0cce01a4036806702ba158c0af82fd09121f5413191d50291057e00580250f6a1a64033806b039e08ba0aec7570d862eba0a4c7d1169e1e0a08dc00120b9004600580110fca002418387e68023002c0b181cf02361d5c00884590fc100460058f0d0021046e8b787e88023177c01487c480170044005879c802300443cb81cd00ce01ac0e481490316063c3d2811b0cd6083c0048a690f51046e3cc81cd00d2019c08d8b4f0f41046e0ae81cd023601a4033815f183e02cc5d84149839a01a4033814903921e643348f650442073c8c742218cd23d940e48799039a057486b91910f42312c3d441cd82361e020afc14b0166057a008c1cd04420044034880500da08ec24687fe8477073411086a30c9215644074221802201a4036806b04421d0435190bf00120af4008806d00d6439c403422182ba004411090bf001201a4036806b17da154c40387ad138217346f787f684430574036806b0d46002411085530a5a1eb2110d1a110250736008811b00d201b40e6878d09121a8c32485590f250736008806900da073459886650cde1c3424482f50bd90736008800b00d201b43f184890d4619242ac87e883933e1c0ae40d3894e1cda008c7af01a60044036806b175e072487387d6839300440698baf00161f340e4800911ca15640e640d3802207240ae806d00d61b1c364867f0cda2fb42a987ad0442034c3eb422182ba1734005806900ce2d3c11087e70fee2cc46f7880c844301a403585670441072608d806900da01ac3c1879303921594363867f17da154c3c887ad044336ac0e78f768393046c005806900d61e0c5ee87848023072417c815d0236004411087932432129c254880f0ff22cc4333880108a22e3a110c2f9044215640ae811b002201a40339219094e12a43c790df1229088608d82f902ba0044036806b0ab207343c5921921320aec3d68451171e1bdc879895106ba41343c841cd972e2cc20e4c2f90236002c03480670f0a1fa42ac856523aa437c3ef415d82361e5400587ed02ba2044598866f113a205a0aec009102a046c3ca806b02ba2be43e0415d83921fec2da815d1016129c004881500d201ac8988b470fb9072608d82ad0f29057608d879500d2019c240815d0e2e19bc0a581490166062c0af8b4f0ff5057e256846f12a621941ef84cf03020a320aec0692126200a0adc28f0995046e3d8800b039a056c0aa879d02ba046c3cd82d300d201b470e817f06163a720aec11b02b601a4036806704da0c7c0e482210f860c347118dd302ba057c036806b1aae1f5c78a90e10fb5088608d81c9063e09b4034806d00ce0c2c7118dd302ba057c034806b17ba1adc2f685550e6d07260348220823701a408d81c904431f343e2903b21162d8a0e4c15b0516046c0e4831f044206043cd806900ce01ac171830b1eee17042e28da7039e07543d6823b1b561f2a0e4c06900d60a9208dc79d02b608841458181023607243bc879b0a721e8a0e4c5cf0b6201a4036806b0d861c3c5ee84890faa125c0e442218f3a0a2c0c0806900d60a84110831f0f860c3470c422180d201ac11042a180d201ac18581871c310a2e035828b05421f34168831f0f860c3474442d185a63a02150c06b00d20a842e182e30f390a863f0815b00d60b4403482a117b90b46034806b0f6e1ed417185c30f710a8635b88010ab617b2145c15b042d08861698e1682b7056c033806d04420a846ed42218442019c0ad806b05423722110c221051644f2150c28b096d088614584b7044201b40338ddb02b70a8408d83010aca1db489f815b06060b442ac855d10250b4617382d08607046c3b6856500ee01a4036806b0442386c11c8c0316de0f0c7f442e780da019c17387430fe90b9e034806d00ce1224389867d0cfe0fd45f683650ff10b46034880723e61fda0adc3010aca44fc150811b0eda0b9c168815b0ece0bd62ac880882b701a403684890e2e1adc0ad8baf0f99056e034806d09121a8c3be87170d6e01ac5ee8c0f0fa21f0c0ad85cf1efa1f3a173c06900da01ac3f2880511ca24547b88bdc85a301a403586c105a21f8c5ee87d485a31c34034806d09110af62ac90ba8543057c15041cd895e0734150cc1102363f7c2f5821b023601ac0c08cc0839b01b403581cd1f6a3f9465e41cd80160ffc23d81cd0d2e28ea0e6c2fb0de214fc15e81cd0fa21f3c3e984530c420a8215ec06900d61edc152c7b90f6a1ecc2e582e285430bec3e787d300d2019c3d6839b070e375c0ae8e24839b01a40358f7703aa00243d4400b80161ec40dfc47b229d0046869811a8017002c0df8011101601a403684890e1a0a943b340118022453c23a87f508fa1fbc0e687fc8023453c23a847d089e01a403682a10fe600447b742a185aa453c23e847505421c5c35b8baf057a0bdc387871d089e01a418a865c857b0a8438886cf0fa21f4c3e789551e721eb2150c06900da270478287f2837f002c034806d102220143ff840d037e1a5c2458b770e2e239435b8bae837f1ffc206806900da122c38b86b7175e239416887c90ffe17142fd914f089e))))) (q (q (q (ReplayFast.packedGroup 6 0x174403080090b66001c6098875187e04a423f8aa9092a30a201bc4e101be1744906904d001202bc2a480071642079c05785d109c216cc094847f1552098c0438c130bb9009e026801505ae032400e831f14da3a8200ec015030a060403b801d009a00242b384b70bd200dc8d991d5091e009c0e7823b164602c40598f871efa05842db829d0d5a3c44304854b00d20e7201bc015174a061c0c2801d009a159c01b80c9014601840fe82cd0b3a140c0e780c90012029a01bc009096e056c02685e9002a2e9410d8187030a01dc00e85670b6602a40fe8037059a16742818b13039e2194127826904762c8c07080b3209207cc2ac868501ed00de2e982d7195a00da054cba50ace16cc270904d01be304c432915d0ba2093c0fd905a814f03643ab875f1f161a9425d8236804f06145d2856723b614243de84e3109221940b3802680ef00242b385ff00ee476c28485a9005d01de2b3823d0b0201dc270857880ef17fc0048b13183201240ee8ba50012106425b401d803a16ac2d680090bfe2c4c017cc19009100760bd8009096e159c2d58b130b42169c00e802f179a06140048113021610cc131913f08fd00be2d585671646029c05682da803b1684026801d1efa147416b401d8b562c4c2d08015179a00741698f6d08ea096200ec5670b56037c026800902b60b5c1588c531776067a00ac02f05f22e9400484b704762c8c00a801d030e485a017c23b005e159c06f8023174a04dc03b802f001242540934077805e159c28182f916260dac06f91cf164604b47a3823915a100be2b385ab09c200bc618813b0b3a00bc03b85eb0b6613842d485ab0476065c0638fd9164604e405480a501560134016818b05ae10444a38df4818f013405480c880ef16ac0178fd9022e0be4271859d0b522e9402680090ace0984535812d03ba01dc59186b90a12094c003835d1f0e3db422780c703b62454593864b155e1bd20edc2ad061a076a063c009089e09a42b3850906ba001c026825b018e0a94156c04111e50a9679483250daa1bdc4a7425b922a2c9c37e86bf064a23da104c009072612ca07bc3250da63c44320402f8b5613842ce85eb0b6632b427085790b3a0134004856710b20c7401784011efa03da0fac8e516362c720f9c5591521067e23f8bac82b317040ac417582ea20ca0b5c4570ea5049e2d984b3226104762b4811d005225f208ec04d0ad2073c08e886d10be0c2c82289910d5904760268009023a2b5451f8b0716da29f208ec1cf009a049c478811d1461049e0268569039e02e414e86ad0d6a3c44346819f06ba41343024123a302086c00b807b04b501362bb823b0ace2c8c5d2901b03e605ac170804d030615e409384e1246214bc0fa8680809b013417e85670b66048c4a541f3a0362c8c00a8ba5009a09d417e856704120ab40f94209801216cc03d82090c0212cc7748578809b09d417e8567009a0a945d29181055b0c6410d42a585fa327c11d8b23026a406c20d851902f61292150c1cf124a0a844e389b517a24112150c1cf124a0a8450c90450d5a3c445b242a1924a073c8c786ad1e22448214cc4930ef2303a149c02906ad0a3e2f78504818f159c0638c0283170be42f5818b2431035e08b80d6839b07540e6428d913e4112145c5590e11076e00488cd00822342063c009122a0104488406197060a4c90681db09c20a2c030828d01b21d5c7c59045018e16cc2e880290baa0a5c13c8c13001211fc25b8ef680c30a3436280d90eae3e2c2708025039e16cc2e881db07da01842f891b50b5d018601281db0ace0a3c0e780d90eae3e2c01483ed00c2434c075904d1776350421983110d950a3e2ea828d000d018627085b30ba2018414785ae85270a34362428f8b5a09e47a5843c851b13841468b1306ba009489b80d90eae3e2c0e782970b1a1bdc014864701d610940d8800905322452146c28d01b21d5c7c58025039e0a5c2c3858d0dee03ac826835d106e2cd2146c0d90eae3e2c01281cf053a02cc77485fb13590a2e0ee802484c716cc1c242599eaa47a4149400b80160dea0c8c00b0321027e005809e8447002c7e14221801618620e3c00b0c21004e005801282a3002c7d540af89c2409c1b5837318a617442d984e1038e05bc90683bb03ce322c27f8151015e0b1c4fa8179078d071e2e885b309c20ee490683bb03ce0dac1b98c53191608840e382c503064582110c0af0bad07e62fe8503241a13940fe41cd8abe13e201ecba10079072686b80b92259057e236914e82bb00042ed87571f1641140a4d16f1479046e6e38259044638ea035cebf00ca006403583951d6101ae5e68eab00d601b61d080cc80d7455c75d4069a2760a72033c1f91fe500468228fc71a91002e0e4800b00220c84064806700d201ac06c87570d862f743ed82890e1e199c40985b3000201b401285630012203c2448b3110121e4c0988c9b051e36ec71082b70f75019e00580110642064c06440118016046c00887570292057c0ae825f0f521cec34c806700d62fb453487be82bb1b0c333815d03930c1c005415d801601a4033815d0fee2d3c3c884ab0d2e3f042cc802f2205057e3ab870f0e76002c183806900d6201c4098f190b1203ca0aecbaf0fad05260a4815d02be07240e6822104770024200422f8922008a110c00b0002009403480671646) (ReplayFast.packedGroup 6 0x15e23f8cea809f00342d985b50e4100ae2d985b10b6a0ffc0668cf106ee338c0008582801b166402f85f901020bbc027802b001e16440bd818506760b3402b800d169102060c3804e80bf0604027402b80be003c02785990bf23eb40c3817b16920cec015805680bf00ac006c08107fe013c006839f001e16642fc84b71f5a05ec0c381850302120419d805719f62fac6208c1706fe208c6808bb90202031a02bc5b30b6202c2015c00f0bea16040278599030e00ac0e18181023d00ae02781870ad2003c2d985990bf216c42fa805705da092c015802902f6060445b81d9185e30146318c5f18d60c8c16e402b98fe16cc2d8897d116d0036006804f010216442cc85b10b6a0ffc1de8099030e2d645958b4901b62cec16682a317b500360278081073e003c1db8187001a33dc6678093216618cc7f8817b0dd63112006c0990102003c0608be3009e061c665802b073e017c3158fe71f9e036c6448771001a04aa060c02b009e02040c3839f0126016c31980990182036e00785f5219e1602060cff1009e030464886eb02f630ca060cff10126095c13983210b321644166804f01821bac860817b17a503062d882d719bd02660c2804e8103020406080da8103026404080db813203342d985b10b6a48ec5a680eb0b05026604c8b59009e131483a4099809e030404c85f70b2e18342628048818303342d985b506ee40fc02785b1098a11fa04cc5b30b6a0ddc06680e101bd013e0278b5d1a8a03342d985b507620302027cced16ba013c007839f01b60ef41e18cd71a26347c6a2809300560d0c3ec862b0c5a18cc8108fe71fe2196c29d80dd17f204040838bc518a2026485586eb0232071c14f8d050b96111c0d68285040632840bf8257036a309c4278763104503760078cd70306341437580ef18a1036e2da83ff0b621b6c69d40c186ee344a02bc00f0b6617e42fa81bb00ad0206066908301c10176288894280af25cc0f0400f8afa015c06080cd0b6616c4007826716c22f340328d1700320e6469183a1247a34fa007c057018216cc2d88081036e2d84000800f03c222dc59b405780ae03042ca8591072a0e6c00f800f0afa14940fd80db04ed015e06080cd0b6616d41bb805701ba0172070c3b3075e345a06fcd11076234fa06ec0dd20c22d4206ec3a307562d32060c0c107fe16cc18389330b6a16e42d983070c4a47da06dc5f9059e0c6c27340c18b6616c4511800f07fe268406d80dd01be16cc00781e10b6222dc2da80c115fa2b2c674898a81bf16cc2d8800f116e16d448a8b17163a1a7c20540c18b6a16c42d9800f134209a42cc85f90c8a1c141078c7b01821cd42288fad045a28c206ec5b50b62083438288a081b716cc2d8800f116e07840d280db0e163bd206dc0b30b6216cc4d09048818f16cc2cc85f90b62337c6768fad016329b418380a0815f02e45d840ad90f613b2044c41304c101e6136808900f102ae227870481530f5c24440a789be137432a801280d70424035408b91e2114453940879b8e046c61e8dca80871c7c25e40418ab2280a013c04122a6009c7ce82d50086178a020c041004e09da03bce6f012d01a66118925008b0a3c64a40419f0e022c62640278012009c2ce8f7d0801009e01385670a0601a411e8f870b0205942bc40278ace140c034823d0b0215a45898f9b22ba0c0400a804d06ba073c0208ba507260f0c3108f6d03fa16dc2e78135008a009a034cb1300d208ec7be8b23026a167c1e18f9b00ee0074252407782fa02943b9406980ee01a400484b30ace01340348f87010e00540ef8736810f3df4104853c80ef0e4c11d4069802a00247c38567227e013425b831f00d208ea022c31f00ee0114228815311e101160228ed480ef152c228842680d3036c5914041802a002403440278012010401380699f0e0582020c04d0ace28444318041039e1424601835d089e0d4462588f08083013453885591bd22842013c027009a159c13e80691e92073c0208c0280d309f4034818f06160c9c31186d5039e3e2c6bf8c4b036101a62ac888e8083113c02082ad124e2cb44124027802a009c030c55911d5009e00a8027006e01342b38061089e18847b68c030b9e073c321864705423d943bc918f107226da030c01500121c144724027809a032406c87590c86175401b8009009a00940e78015004e03643ab8f8b046e1d7c352800100d207142dc8be70ab2286c670885c806f00540268009010e07cc03b8061006e250c05381cf005a08ea053c30b04fa05640fa91170c45021e00a8027174a159c01b806107da17b435b80871a4237a405981cf23b614242d5859d06ea2d9c18880dd022e40e459e8305040a0b340fc9214810f28dc5ab914880ef15645254061802a01340048567006e0182034c0d9004a1d5c0e78f8b0c8e411430f829c80c3250c2e0806114962d5c145406180c207cc2ac830b163a2c04455909f15cd018632385ed1a421b5435586b700360fec1858bd703ed00de0138015174a159c2d984e1209a48342e880df006e0494292854907723ba4030811d0a3a304a030c19b022100de0268567174a005400e8027006e1744270904d0b660abc15980611dd201a40ad8f9501b61942034c015004e4834826856709c2037c2e88ba50b66304c08e915d2149018601b82af241a2c8427081cf01be)) (q (ReplayFast.packedGroup 6 0x56e00088a082b3000441f41538002272a0a8c001127105360008980829300044cd4143800225b209dc00112bd04de00089b8826b0004518412f800221b2096c00110bd04ae00088ec825300044c54127800224a2092c0011185045600088fe81d7000446c40e98002224206dc001123903660008886817b02f44a940c980022512058c53101990206000875080cf00040048365127d0186097800c805f104c00640298bd60a2406d4025909a0332000c061004a005400040258002019c25c8155004a20642b08142804b16e40308067028600940e78081019a02c423180d90eae1d7c7c5870f0d4a282c8ac829723ea16340148487001900a60308025039e02c40148067097212a420980e9026a00bc599408180ce050c03082c3141647d2030c06112b6019a030c28700cd0006183800111ce01843ab8f8b11024112030c0670baa1544060400180c2000405880d90eae3e2c033828d103a1d7c35280eb209e3384457804d11b5000607580610102032400085df0eae3e2c14640c980ce207450588de810303ac030806706de000401285df039e1d5c3af916d01d23e2c38786a5001a411440e821511c1018603384b90102247c01281cf0002177c3ab8f8b208a16e4030907281031754061406780ce0204183819312790206004808111760c1c4998067004a073c2b0829281030c1c499806701b21d5c7c58025039e005411b406780ce032408a80090101019e0d388bb11a216fc033411f816604765f0800c81cb03943b6411b893a003207bca01181e2a1a072c2ff0be209d40d2833b067e05fc0c382c902d902fe07280bf07fe013407b867701020b3c31440f7809a0ffc05f837701ee06245d085448233114c06640cf819e08ac0a64107827a041a067c229224619a43368f650db20a74067832a820f2f5c2b2810682270d7c066411186c20332002c00511c5042e0028494820f00142c940f7800a0e02077c00523890386002906481bf001483f40dd800a15fa06dc0050b5d035618f807700d1031e82490fd01fd03061328928816308ec04040a3a11e087c507401383e2004a049c09502a10206183800102c6073c90581a31405017e0048266801b020447a80b100be453c227800d05fe024c8a988a7122a2b0418287528127028c066835f083e017c00682ff034a0b5419f809306ee09d40f0892d198a38fa058c05f01ca0032051c05f1f3a23d4040c0a30a6a157404040a380be3e1c4674099861607da049c02700bd020602f80271259017e49781711261013e2ae802b8e4608fc276400f86c2017a006c00d001e013c01589310de214d4467405f87fe0332027c02b009e00342ae805e809f009c2ae892c80870d8c066402b808600ac0b88b088057013c06c802b01021d5c21081e315a50206021804f01b21d5c2498894809f0034004804e80570c1c0068009001a12b4002804f01b21d5c7c5800d02c6073c1499045072e44c4015405f80122c2a02ec0052261010e004800d801e010c013805d112a2c0c00686e713e500360138b03031e1794567800d017240b202ec0431f0e1574413800f0bda1afc02e853513e1017683b88ce801f003c47a4043801e010c53e800f0192064c53d4043801e010c58380c903262c12021c0431261015e2ab911c8087015c021805d002a003c06480d90eae05c4827899280bb003c06480d902921d5a021c00f019203643ab86470002003c02e85571132063c051804280bb003c06480d90ebe1a9444a818f014612f202bc057039e01746f485591621017682286ab0ec2003c06c80c880af058c44d818f11062bc2015c0091471003e02b800f005624c44ac830505c9015e007802b126225641828057221631cc0be866121ed015e01589310b7222040ae402ba02a003e015800f009f0c1c4f98001055100ae015800f801e24c2015c163039e0134027887f001227c4015894c809f00240268163039e16e4000920b13b627c44a6839113ed00ae530846305860332007d14f08f6009c007802b009e2bac4f98caf1129013e8a98027159d00ae8a98913001e0b547ce80cd229e113c1b1802b0e5a09ec467402b9112176479c8896801f454c7ce80cd112627c448a81c915d100360138aea800b0034015800f000a017408181090bee133c590804f0b6216d41df86db00ad0176006802b001e03f40788103164216442cc8187059a017a007c005001a0f24027802b001a003c2d985f90b6217d402e809318f2015c45b824b0c2a32dc08182cf010223fa049d1f1000a0ffc29b405d800a0efc0064057993a34fc2ca85910b623474294805c800b003400785f90bea015c1ee800480af06740064005801a2e84006802b01fa042402b80cd009e17dc2fc85b10b6a05cc0498005013230bc5bc8c79028a183c8f84099809e16cc2d888b6800b003c5d58bb5044a0012049c0cd0b6216d44c086791786114c4c540578056040c006404f80560034081804f00ae02cc02f802b001a03c42c88599030e0b3459081628103003c6808cd50646313a02fc00d005603c4084800f0bf216c40d5865680af00ac00685f70bf217d407e800112b9013e015800d0212013c2d985b5060e189469d404f805600342fb8109099d00ae006802b009e0f2406a404f99e200ac2d880cd0b6a013c67283a700ad013e01585b1019a16d40278ce3075a) (q (ReplayFast.packedGroup 6 0x516020835d028a099c003815d1f5e072c09241458082017c1ae836f0002013c06f80890369037e2ae8321038a1ac2020c05f06ba010406f83c302ae0a648a7815f085a15748a7881f07ee1ac40a290fc82bf0a6447b415781be0f0c8a780270082017c216893311f21b9c41540df8082017c025c04b016224d449280df22a623ec4c1842d1059012e01389331246037c025915311f1012e4c1842d105501062f280270082453c238814a8083017c013842d118e2344025884b031e0104358404b809644aa0a3c02f010a10e202fc3ff00be057c6f785b70b9e051c004814b91aa02c44694147801204e4058893d11f215648cc41399276157429a88fa8267037c670405b873e016a098c39f02f504261cf8172819b0e94066410587520332081c3af019903de1d980cc81e30e1c06640df88ae0332006c4a30019034e09c800c818704c4006408d89560032042c4a9001901c6253800c80d717a40064069804e030a032c647038100a627085d10051018e2ac80c880b31b140c587770e1101162b2817905f217b4355866f1eea412405a91d70b1609e40e78fd918621a4c08b8205019205f40a3814b0d3a2f0404680710ade15c41ea8222807b05640c7814280633b542228e048047018c2bc803100c601640118f87007a01947b685a1008a08047378fad04ee2882022c31f14920804022406580b20f240848065056a0212031c62102123ce201ec03111f6008c45f8f8711aa0c34013893b0abe24940de90108063008c7c3914f079204240668065033a2e8423d8f39002e01640ff803100d600f4042892511d224d446a831302d500f622780270ad215f41098087007a14c445e403d924a248449a4031a29e04247c383c900ca005c79c81ff00b2041417b833f067215f4182847b019a0214492816b1269008e002890b0212453a002c0230792159400282f90bd6037c20040238bce03f47cd8f6d0b3e10ec7c385650c42080402c800500ba0be42f580270206008c5d0803d0afa077c20084c301a628ec006806300d21034066865f022e39bc4a083d71e3200c435183b50efa03da034c9251b6e0f5c4934063904a39bc45488a3076a0972011c5e70c423db42d080fd1f36167c00282f900b201740318fad00d2008c0bf82910491008e7b6862100b23e6c011835a80d30be42d082ed026608440ef835b0041001600283c90bce3e1c3108201077e03c4034857901a901a600283bf1f360f247b6806906b6179c07e810307fe16dc2cd8f87063e12dc0c08491182209345248d030c3a4042034c005079215943108bb3000a0f242f380f102063db407e859b077e0ffc7c3831f0aca09a42be8069049a090c11a874f182244fc10c851e80d33db42cf862104020c7c524806907c2055c2ff804882af1594034818102d2340c0228156800b3e1c7cd802700ca06745d08017003200ec795825103ea15f410581f3105e00120f9c527063e01ac08481f908d6025a002c20b0a4e0c7c2f381f3020603c406681fb1daa3b1c6fb84231d9a149c0348005019a060432f841c83f7184c1d6860683f3033403581090c163a6a0fac5650c6d07ce066839d10aa152c76e80a083e33d04110415790b621a40ab824683cf06d439141e391ca467c6f44037804e00da0efc22f07c504de13e827b026d00967dd802482f3077c0bc830501ca005404080f322aa23ca0efc2f903be078c19781870b5a0ba401184a483c7032400a800109aa0be40ef8305065e09e4144800d031211dc68741a1834224520efc1df002a0394182808104d23ca408a41df8192081417c801500020774006838d21ce15a41e682df0941077600a8001019206961028de4834323c434d80d881d703ac29a811482f3159417c85eb02f2039418e818305ae0ffc06f82b882af1b0c7c5904505061d12091c5651365041e075812b071e049a072c0c9009a000426a901b0ad2048c0728107001a069479f41238aca09d417e81230342055a0edc2330199076607980c902c2097c0068c5702c903ce0a881cb019200042ab8089064203cc066823303b103ce06481cb0002155c04486450cfe17b433784d508e603cc5f98c2501660b0408b90ed02b907664798165223a03a2079c0c90c8e1de417c800d03b223cc0798c0f040a459c0b841d9801a065e06481538c921a8c6f3408981ca03240e580010aae0224179819702a6058c1c788f2832f0c042b281970132059a0cbc535026e035e29c84930ef1022606481cb0002039418085650aae022406b809911ca031412240d78aae05840b18d2101660912044c56503960324000855709aa039406b82890112315c00640d78602032447986450ece19fc386809902ce0a24044800d032e03cc06b84888397030c01b40cf831e033a000c001127d041e00081068393000439a408b8002022a01bc001006d071e000867a838b00041204075800201d2023c001008d070e00086788137000404d41bb8002251a0dbc001128506d600088b68363000443541ad80021dd20d5c0012185069e0008676834b00044cf41a3800226820cfc00117ad066e0008a6c8037000400d419780020cc20c9c0011ecd062e0008b56831300040e541858002470a0bec0010fd505ee000846482e700042344171800227ba0b3c001146d05960008af682c7000450e416180022a120aec0011061) (ReplayFast.packedGroup 6 0x3c01ec149007a1ac2005c0470346000400d800b01d219143218767041e3d9438681d500ae0a5c0248f051bce0a0413f83eb00fa020c534404983aa013a005c0010022068c7d7800f0c8e1c743b38f110bda1afc0238049097e05840b2830f065609ac85a800b0399012600881c4808f068c8aa81268023039400880bd001203240da80090002003c706403f83b601d41fb4037809a056a008c01b01ca00fc02381b503c2004402f82f70192018401b88b9010a00bc02440378d1e00da030d177037214bc7d6405f802201840834011808e03940da8011007e018402f85d100c609a419480c904623c74103812c80c700fc02380e503c2004402f85d1059e01fc043909b042d004600d80e5008e06d400084b10192031402f801b01d604ac008802e808f00fc00d80e51e16011a030c0e50309017e072812480af021401783d2807f039401f4047824a049c0a8856103b500fe0db80c9029e049201bc02f00bd003601080d300190076042802f00ad006e06d803f0036031400e803701ca0b3c09b804700d602341b380c9000206d47774047807e006c0628037003a0b3c09b80e500c6190c7b28297039e06d471c84d101fd006e00e803701ba0b3c031804700363cbc06d404782a200fe0048047002e00fa023c03f003a12bc0d482ff00120394023816d022e026a023c0370202007400480e5006e07840da83ff01fa069c1bb8e431abe03dc722403f87fe002400e80e503c206d405e81a706ee37c47d381ad1b7d00de00e80e500c600dc00480bd015100de06d8127080a007403181510db6342c32c82ff01b9007608a803f006e011c00e80630ece1b0432386d504fa37a403080a3029901860318de90c921a343b386c10c8e1b5413e80611eae028c0e44061814604a201bc03f00c6018406f803700ce04d2030c03f003a018c06d91730116056a023c03f00c6011c030801500cf02ac4724061808e018408a4047802a00fc08a8063026a064c03381a0807f04540318047014a053400a813500ce00fa052c0090002007403180ce808f018c79e8115008e0b6425c801d00c60c2c07086470ece19242f686d50d821a345a080b9014a0362070c009000212e409e904503aa17b406cc27d0d7e1adc0d9908f141e025412a826f0d520652023c0090002011c00480170255011e00e806322e600ac09681d5002a011a067c1d50055007600e8114815306d4824401d803a036a033c30b00c6230200ec06701be00dc03180a90ece19c42b2835d06ca00048268509036e36cc064818b021e0072054c06701be00dc03180a9019e000402183ff00c6078a067c00902a100de17d8036815312e4062835d015237a4055c97902cd02a60e791ff0369019e1ae80ab01b6019c06780d900c602a206cc1c3007a40b409440a5825a029413e80a2815302a4045406780ce036a067c15b0292018c6748bfd0002073c8ff40ab80c600540558135007f00fc06c406180c634842b2806300c102ae00a856500c604ac690806181720c2c0cf81f6806f17ac6ab8016803b007401b8061099502a605c80ce814b4114070829c80e300bc0428473028e10dc1b48057814a003200dd0fd02e100361f0800c802b005400080c90aae02a400d80710c861be4022805702b6211c48a405781520004064855700ae0364045c97901d1015e00080c9011623cc02b80c8811700042ab80ab223a022a055cee305d623c2022c01b00e2005400080c90aae02a4017808501e607640978045016602ac21c407180e2017200dc17900360a240ee8c308037046c08b8015000203242ab80a902a6006c2ab85ed0d56438c8e64153802a0004064855705f217ac0f2815301e623ca08dc0c902f2005400082f9034a0bc200dc1bb0a6a006a07fc47703123c82052c0a507c2146a07dc8b101fe03ec70740eb961a0492070c12d017204d206fc063011a1d9c38680df0eb6032206fc4b10bf6037c046813511e20c2c808858501873c94064407d8bda136424d4017818a12bc05482fb01c2030c00b85ad001a0f8400c807c802f030c25782fb2172005c03ec07d1a29038600080c901c20bec1eb8ff303aa439c7b28297040a163413c876a81c3031405480c9001200040da8b250a7e053206fc0e1018b0554054c0150002032426a80a9011a030c17d855d02f20bbc2d6800d079a2672054c0a9002a000417d80c90aba05e41eb84d5133902a608b80c9002a00042ae8f23015102fe062868901920df42018533005d02f605e80bf037e03760e3815c817f12bc05981a905fe05b405f842903de037c86880dc81bf06a425780b305fe05b40bf8682817b02cc05e406f8a4606da020c04110fa001a02fc085023501061ae80070082017c1e18371076e0ffc000855d00de03940928faf02ba0bcc2a7816f020d01be1ff81510aba045407580df02de153a02fc0410002017c037835d02ae14fc0af4157895a157402e812703624552037c0010aba1ce408a835d02a2037c02783f7027a12c40e781b500de067c128856501ba094a0a2c1170019017e02080e5036a00041ae80e5024a157c39184d50191010600380091e161002003c0070082017c0a8404d9f5e0522003c041028a055c1338007009a0452003c267000e0d740afc1251f5e05720abc041036e0d741b7800109a6055c0d181e682af051402080e50229)))) (q (q (ReplayFast.packedGroup 6 0x51a029c00700a6027c2b985750125001e052805f04f6001c0368059007a010c26981190c0501b602f80070162134c13d85c10a1600f407885170e621ccc3a686270556110c1cd802d1dd5001e02f84d304f60a7c2b585c10a16001c054806d007a00dc27a874d0e4a1aec39882ab0a2e11141c5805900de167c03180a11ced00de01e840d080a01640318147006e02740568eeb0886381a056c44708823822054c5c1054e189c3bf80a881570164202803c8153411c01e40078a1a017c269827b0b82142c054805900c60014037859f000e10da054c03d080a1d34380844908a20ffc026409fa252017e2b5805f201602a42e08573015a02d47b2918f03a6014c28981eb015615b413d86d11bfa383c04f8190816b1dec60740ab861a02aa056c30d04f63d6c055c6bb0d7a3e2c36b918f064a089c323405f8012017a054c0a90012016a054c5730aea00243d380939c1e024c80540a584f60c3444540a3812a0014012c0250871003607a800c814303bc006409d81ce003204dc0fd0019025607c800c811b114448d408b89a60c3413d85c52232303c4458d291a1e383c0e881d503ae1de40f680951f1637f404f86a6810b155c29a4015802a0a644154045811a0212006c00d008a022c2004099800a10e200ac015103d025e00a80fa80f3005403c408f802a2152000c6df0001022e6308000811300545244039802a00e2043c015073902166088000810732940004081802a210a03fc015014101f600a809680ef150c00040759bde0002039ce35000101c67be800080df1784000406d802a18fa034cf6d0001019e2e7800080cb1734000406388e20002030c0151501017e00a8a8880b7005447c4059802a23c202bc015063d015600a8a7e80a30054541404f802a2a1a026c01511ed012e00a88fa809311b40004047a45a0002022c47d000100fe3178000807b0054479403b80b618d4084403780020214017843706d21b7a01ace4b1ac20414723402d88ea0002015c47b000100a60028f31068d009e7788ef9020a360a012d0690001008e43e8000804314b4000401f803600544788299119600767c38000803700040138916802f17042e18924802b00040df84011f3a0002007c001004e012c0a5400b8016003c6b681031d91003e03680cd1add002e7628d6b020a3b0a002c001004600047b6859f002a001421a85ff004e002c2f385cf0b9a080404284ad11721684258914f10ca01048ae81230afa005c007810d0536060c03b8ed8802f000445c914f01da05d406a4015895a1004000802703c20214258914f095a3db42e780fb1172005400b80011eda173c8ae882f0166000401380199e2a031a00bc3cb0082393200ac023000100463108000801f001443284ad080200141b480010bfe17ec2f2800b242a001421a914f001e008414887bc801f021425688b904220c7c0208a491db1001621b8c350876198c00580010012186c04285ff0bf6453c002812304d23db42d085cf0002453c05980150c420094275801f087e00440074015905623e449986ed11a500462ae8001229e004438a88fc8023370c03288d6801f04e446a400d8bce0002005c0010032002c3108371087600ec7dd400b935212b42004009804e000600480010396006a004c0110016050c00d88f300021584004806902c2065c00681da80170004004800b001e00340c2801b005e021432286470cfa1c7400a8017006e056c1ae8073023a0fcc05983cd028a307200bc5ed0cde006c0ed803f00ea03a41ae811f22450056094815902660522006c01b010a00bc0009095005a139427180cb1fa2003400e400f803601a4000400b830a002c0db91b70191002e00580010ece3c440078c0f02e200a420180c2801f1034061400b8022000400d800b02ce170c38490110336062c78580588017000400d830b2456013403480e880030304000801701020154915812a8003003c0008081001606d4024400b807a0004040812700aa103424d87670dfe170c005844d013a1c347828015061a01442f686ab03aa461c0158297006a0d1413f81f101a10056023800f80220054040800f22aa015c0b3400f8022005404080550ece1c3401e804f001d00f6040805f007a004400a801b00e2011202fc01b00c200f600d802f008a433402283ff002200f4000801b005e02145864045808a017c00881b080c301ac3b6405f808a000402b8c3702cd015e02a8001015a011c2b2819f0aba07da022c00100ae075400d8011008a068c088802a80af006c0088045002e068c00081ab009101560088114801f0c2c0b3400b80aa002c007808900350156005800f017e006a007c0010016005c00780550036059c0ea855f09620e0c586914909f2167c2d485690a1a01ba02ac00f01c60002007c0110016005c00081430276035c094400b8016004400a800100aa04bc0b1855d04fa004400d88f31eea023c0598085005e10e4007844f0e0a058202ac00b0aca004400a800100aa067c096855d0131015602a80ad000101560058011002a04aa027cde7019101362f686b70c863d9409f8718801f006c13e84091ee9002e02381a3002200040058143061e00442f686bf0c863d94322867d02b2050c05a804903a2075c007804d0656063413883f0809b01541fb86fb07f20662007c011001d0126008802b001f) (ReplayFast.packedGroup 5 0x2bc46a400d8002003402d83ff00b20d9401e804700020164002808d00c100360068021000a012a006c04d00b6000402c8043011a00f2002c0050026005c004800d003a234a006c0090f4e016c006821d228626543bc8f8b21ae37f44158033016e001c0538407001d001600985c1001a002402d88bd003a234c00291a9132a089c7cb40178002006c009c00d0b82002a007c00d171613ea005c55d0e11001e0358044800b016c18688d2800706bc0094001804600041ff8001000a020c04d807500ce02740288049000630d4020915d095a133c100818702420b2c0828d5b09e6111446640058012020c04d8049000630d4020915d00ea019c2be804f004d00060018001005a026c04c4001800e000400482f3001e001402e800a801f00b4014400b803a00b4007809703c200d2002c02d0009001e0318005000610e403480670002017405982c30031000e2cf802d00d1000600e800300160004161807f007e01f42ae800d229100060008003000e018c02b84b91172051c04e80310017000c00084b9000e22e4017803f007a021c00b86090efe1afc03982bf064d001e00180570112018c00280691db2167c020843680074364000c0030072001c0058049095a133c00080690b3e019461a89a9011e0104719853f00f602040c08dd90282389a005c00307fe00e2003c0030072012405140038012008c001802500ae24941cd80070092020c0058c47008235c476a81051d99001e01e89e915e6001c04581768007015c0128063000a107c034859f214210dc04e809500820f1476a8e051ae238bc09880910e0e00ec7f38002804b015c0298063000a00c404e80248063018c00280690b3e10dc1db80410061014e02b802d000a01a42cf8065086e10e4014804100a500c60188ecc80a73b3404e80308017311c00540018092457400084151869014601680a2809f014c2b4804f00ca0044010807100f2113c016805500de00f402c8043080a3d5c34686f70b1e13545c7805080ab013c0108011005a0194038807900a615a40378055007a0164089808c80df0c34032827b0a6a15542c08269064a1b5c35e8f5b03d2149c566810a809f014c006806f163e003402785590a6901be029800d009602144a0406d80962ae445f4053801a014c02fca01140600844fd8011005a27ac4ef855912f1014e00688d500420044016803791ae232c46888cd0aae25e2006c01d000e15ac46b400780a6001c28a850f00be134c13d85c10a1601b4151800d0e9a1c04226803c801b02ac01e8037081a0e6c703809d001a051a036c6dd00be014c2e0827b09a61d347c58dfd016602ac01e840d005a)) (q (ReplayFast.packedGroup 2 0x419c03680bb016e095c3bc80070006101c26b8294801f003400e80150026003a000c00112310056000801e80270074009801500ca01dc414861d03b6209200ac001001a02e40108bb1006d004e000801f001a0074009801521ae1ab4788804f22850056002805e8027007400a884a801f0004002801f105a) (q (ReplayFast.packedGroup 1 0xe0008047000a002449d400180120004008802b080100060028001000a24ec00e804f001e0034021801d000a23543d5827b176217148d49143132a) (ReplayFast.packedGroup 0 0x24000801d0006013c03885b70015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32705 : (runProg 6 (evenMask 217) (s32705,get4 s32705 0) p32705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h63 h64 h76 h79 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4607 u107 107) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5494,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),Z6234,(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7254 u28 28) u47 47),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5015,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5633,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨Z3500,(R (R Z7649 u28 28) u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5128 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),(R (R Z5812 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u116 116),Z6586,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3718⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5275,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1764 u102 102),Z6054,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6879 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4909 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1079,(R Z5523 u107 107),Z1079,Z1079⟩,⟨Z2145,Z6272,Z2145,Z2145⟩,⟨Z3328,(R (R Z7360 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z404 1),Z5040,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1353,(R Z5672 u107 107),Z1353,Z1353⟩,⟨Z2345,(R Z6438 u47 47),Z2345,Z2345⟩,⟨Z3534,(R (R Z7738 u28 28) u47 47),Z3534,Z3534⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨Z2659,(R Z6644 u47 47),Z2659,Z2659⟩,Z3762⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5301,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1820,Z6104,Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R Z6899 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4952,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R Z5568 u117 117),Z1115,Z1115⟩,⟨Z2191,Z6314,Z2191,Z2191⟩,⟨Z3382,(R Z7527 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,(R Z5753 u107 107),Z1381,Z1381⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6484 u47 47),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3589,(R (R Z7768 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z654,(R (R (R Z5183 u20 20) u84 84) u117 117),Z654,Z654⟩,⟨Z1659,Z5984,Z1659,Z1659⟩,⟨Z2729,(R Z6696 u116 116),Z2729,Z2729⟩,Z3808⟩,⟨⟨(R u65 Z847 65),Z5435,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z6148,Z1853,Z1853⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6955,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4247⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4979,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),Z5610,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z6356,Z2256,Z2256⟩,⟨Z3446,(R (R Z7595 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5777,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7812 u47 47),Z3645,Z3645⟩⟩,⟨⟨Z689,Z5235,Z689,Z689⟩,⟨(R u38 Z1724 38),(R Z6022 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6804 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3864⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5468,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6188,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7060,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4635 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z5501,Z1044,Z1044⟩,⟨(R u57 Z2091 57),Z6242,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7288 u116 116),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5021 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1274 121),(R Z5639 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6406,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3506,(R Z7657 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5132 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1555,(R Z5824 u117 117),Z1555,Z1555⟩,⟨(R Z2612 u116 116),(R Z6596 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3729⟩,⟨⟨(R u79 Z754 79),(R (R Z5281 u107 107) u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R Z6064 u28 28),Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4914 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,Z5530,Z1092,Z1092⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6284 u47 47),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,(R Z7413 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z5047 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5678 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z6446,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,(R (R Z7745 u28 28) u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5958,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6652,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3778⟩,⟨⟨Z800,Z5419,Z800,Z800⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4958,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,Z5579,Z1123,Z1123⟩,⟨(R Z2210 u47 47),Z6324,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3388,(R Z7554 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z484,(R (R Z5090 u20 20) u84 84),Z484,Z484⟩,⟨Z1391,(R (R Z5757 u107 107) u117 117),Z1391,Z1391⟩,⟨(R u104 Z2491 104),Z6492,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3595,Z7778,Z3595,Z3595⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5212,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2738,(R Z6708 u47 47),Z2738,Z2738⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5439 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1862 104),(R Z6162 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3033 57),(R Z6979 u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4986,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5615,Z1182,Z1182⟩,⟨(R Z2266 u12 12),(R Z6364 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3454,(R Z7603 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5110 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1485,(R Z5789 u107 107),Z1485,Z1485⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7827 u47 47),Z3656,Z3656⟩⟩,⟨⟨Z699,Z5242,Z699,Z699⟩,⟨Z1740,Z6030,Z1740,Z1740⟩,⟨Z2825,(R Z6844 u28 28),Z2825,Z2825⟩,Z3874⟩,⟨⟨Z917,(R Z5474 u107 107),Z917,Z917⟩,⟨(R u38 Z1930 38),(R Z6196 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7073,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4667,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5512 u107 107),Z1054,Z1054⟩,⟨(R u57 Z2099 57),Z6252,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z5027 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5648 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z6414,Z2323,Z2323⟩,⟨Z3522,(R (R Z7695 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1564,(R Z5833 u117 117),Z1564,Z1564⟩,⟨Z2623,Z6614,Z2623,Z2623⟩,Z3737⟩,⟨⟨Z778,Z5287,Z778,Z778⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4919 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),Z5549,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2173,Z6296,Z2173,Z2173⟩,⟨Z3355,Z7462,Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R Z5060 u20 20) u84 84),Z436,Z436⟩,⟨Z1370,(R Z5683 u117 117),Z1370,Z1370⟩,⟨(R u126 Z2393 126),(R Z6456 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,(R (R Z7752 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z635,(R (R Z5170 u20 20) u84 84),Z635,Z635⟩,⟨Z1638,Z5968,Z1638,Z1638⟩,⟨Z2669,(R Z6664 u47 47),Z2669,Z2669⟩,Z3786⟩,⟨⟨(R u1 Z817 1),Z5424,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6122,Z1834,Z1834⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6930 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,Z5590,Z1127,Z1127⟩,⟨Z2243,(R Z6338 u47 47),Z2243,Z2243⟩,⟨Z3424,Z7572,Z3424,Z3424⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5095 u20 20) u84 84),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1427,Z5763,Z1427,Z1427⟩,⟨Z2507,Z6508,Z2507,Z2507⟩,⟨Z3613,Z7783,Z3613,Z3613⟩⟩,⟨⟨Z680,Z5217,Z680,Z680⟩,⟨(R u65 Z1698 65),Z6002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2744 u61 61),Z6715,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3840⟩,⟨⟨(R u26 Z873 26),Z5447,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1874 38),Z6172,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z3059 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4383⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z4993 u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1206 u56 56),(R (R Z5621 u107 107) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,Z6374,Z2282,Z2282⟩,⟨Z3469,(R Z7616 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5117 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1497,(R Z5794 u107 107),Z1497,Z1497⟩,⟨Z2573,(R (R Z6562 u28 28) u116 116),Z2573,Z2573⟩,⟨Z3677,(R Z7832 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z703,(R Z5249 u107 107),Z703,Z703⟩,⟨Z1753,Z6038,Z1753,Z1753⟩,⟨(R u63 Z2840 63),(R Z6854 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3878⟩,⟨⟨(R Z940 u20 20),Z5481,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6206,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 Z3198 126),Z7087,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4904 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5516,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7334,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z5032 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5666,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨Z3528,(R Z7733 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z605,(R (R Z5152 u20 20) u84 84),Z605,Z605⟩,⟨(R u79 Z1582 79),(R Z5843 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2652,Z6626,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5294 u117 117),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6094 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4931,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5560,Z1108,Z1108⟩,⟨Z2185,Z6304,Z2185,Z2185⟩,⟨Z3373,(R Z7502 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5065 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1375,Z5691,Z1375,Z1375⟩,⟨Z2454,Z6468,Z2454,Z2454⟩,⟨Z3572,(R (R Z7763 u28 28) u47 47),Z3572,Z3572⟩⟩,⟨⟨Z644,(R (R Z5176 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1655 u128 128),Z5976,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6672,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3801⟩,⟨⟨(R u1 Z830 1),Z5429,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1846,Z6134,Z1846,Z1846⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6939,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4971,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R Z5594 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5100 u20 20) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1447,(R Z5770 u117 117),Z1447,Z1447⟩,⟨(R u57 Z2516 57),(R Z6524 u47 47),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,(R (R Z7794 u47 47) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z684,Z5223,Z684,Z684⟩,⟨(R u65 Z1704 65),Z6014,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6757,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3860⟩,⟨⟨(R Z887 u20 20),Z5452,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z6180,Z1885,Z1885⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7020 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5000,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1235,Z5627,Z1235,Z1235⟩,⟨(R u76 Z2286 76),Z6386,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3488,(R (R Z7630 u47 47) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5121 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z5802 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u58 58),Z6572,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3710,(R Z7851 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5269,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1760 u102 102),Z6046,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6861 u116 116),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z3882⟩,⟨⟨Z958,Z5486,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z6222 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z7146,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4615 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5495 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u63 Z3229 63),(R Z7262 u47 47),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z303 7),Z5016,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5634 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z6400,Z2313,Z2313⟩,⟨Z3501,(R (R Z7650 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1547 u90 90),Z5817,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2608 u116 116),Z6588,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5277 u107 107),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6883 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4067⟩⟩,⟨⟨⟨Z35,(R (R Z4911 u20 20) u84 84),Z35,Z35⟩,⟨Z1082,Z5525,Z1082,Z1082⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨Z3333,Z7364,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),Z5042,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5673 u107 107),Z1358,Z1358⟩,⟨Z2346,(R Z6440 u47 47),Z2346,Z2346⟩,⟨Z3545,(R (R Z7739 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1614,(R Z5858 u117 117),Z1614,Z1614⟩,⟨(R Z2660 u116 116),(R Z6646 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3763⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5303 u117 117),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R u121 Z2958 121),Z6900,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4953,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z5572,Z1116,Z1116⟩,⟨Z2193,Z6316,Z2193,Z2193⟩,⟨Z3384,Z7542,Z3384,Z3384⟩⟩,⟨⟨Z473,(R (R Z5071 u20 20) u84 84),Z473,Z473⟩,⟨Z1388,(R Z5754 u107 107),Z1388,Z1388⟩,⟨(R u104 Z2482 104),(R Z6486 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3591,Z7769,Z3591,Z3591⟩⟩,⟨⟨Z657,(R (R Z5185 u20 20) u84 84),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5988,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,Z6698,Z2731,Z2731⟩,Z3820⟩,⟨⟨(R u65 Z849 65),Z5436,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),Z6154,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6956 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4315⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4982 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1146 7),Z5611,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨Z3447,(R Z7596 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5107 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5779 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7813 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z693,Z5237,Z693,Z693⟩,⟨Z1726,(R Z6024 u116 116),Z1726,Z1726⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3866⟩,⟨⟨(R Z913 u84 84),(R Z5469 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6190,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7061,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4643,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5504 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z6244,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7297 u28 28),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5022 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5641,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,(R Z7676 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5133 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 Z1557 63),Z5826,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,Z3732⟩,⟨⟨Z758,(R Z5283 u107 107),Z758,Z758⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4915 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5542 u107 107),Z1095,Z1095⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6286 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,(R Z7449 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R Z5052 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5680,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,(R (R Z7746 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5165 u20 20) u84 84),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5962,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6658,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3780⟩,⟨⟨(R u76 Z803 76),Z5421,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4169 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4960,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R Z5582 u117 117),Z1124,Z1124⟩,⟨(R Z2212 u47 47),Z6326,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3390,(R Z7562 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5092 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R Z5759 u107 107),Z1392,Z1392⟩,⟨(R u104 Z2495 104),Z6498,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3596,(R Z7779 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5213 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5996,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2740 u61 61),(R Z6710 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3833⟩,⟨⟨(R u65 Z856 65),Z5441,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),(R Z6164 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3034 57),(R Z6982 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,(R Z5617 u107 107),Z1196,Z1196⟩,⟨Z2279,Z6366,Z2279,Z2279⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1487,(R Z5790 u107 107),Z1487,Z1487⟩,⟨Z2560,(R Z6554 u28 28),Z2560,Z2560⟩,⟨Z3663,(R Z7828 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z700,(R Z5243 u117 117),Z700,Z700⟩,⟨Z1741,Z6032,Z1741,Z1741⟩,⟨(R u63 Z2836 63),Z6848,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3875⟩,⟨⟨Z932,(R Z5475 u107 107),Z932,Z932⟩,⟨(R u38 Z1931 38),Z6198,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7074,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4461⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4679 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5513,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2115 121),(R Z6254 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,Z7303,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),Z5029,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R Z5663 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨Z3524,Z7701,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5149 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u63 Z1566 63),Z5838,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2626,(R Z6618 u47 47),Z2626,Z2626⟩,Z3738⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5288 u117 117),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1794,Z6086,Z1794,Z1794⟩,⟨(R u121 Z2950 121),(R Z6891 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4925,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5553 u107 107),Z1103,Z1103⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨Z3357,(R Z7472 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R Z5061 u20 20) u84 84),Z440,Z440⟩,⟨Z1372,Z5685,Z1372,Z1372⟩,⟨(R Z2396 u102 102),Z6460,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3568,(R Z7753 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5172 u20 20) u84 84),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1643,Z5970,Z1643,Z1643⟩,⟨Z2674,(R Z6666 u116 116),Z2674,Z2674⟩,Z3792⟩,⟨⟨(R u1 Z823 1),Z5425,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6124,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5591,Z1128,Z1128⟩,⟨Z2244,(R Z6340 u47 47),Z2244,Z2244⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5096 u20 20) u84 84),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u76 Z1430 76),(R Z5764 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7791 u47 47),Z3614,Z3614⟩⟩,⟨⟨Z681,(R Z5218 u117 117),Z681,Z681⟩,⟨(R u65 Z1700 65),Z6004,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),Z6716,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩,⟨⟨(R u26 Z881 26),Z5448,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1876 38),Z6174,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7003,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4995,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5623 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u76 Z2283 76),Z6376,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3470,(R Z7621 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1498,(R Z5796 u107 107),Z1498,Z1498⟩,⟨Z2576,(R (R Z6564 u28 28) u116 116),Z2576,Z2576⟩,⟨Z3679,(R Z7837 u47 47),Z3679,Z3679⟩⟩,⟨⟨Z704,Z5252,Z704,Z704⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R u63 Z2842 63),Z6855,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3879⟩,⟨⟨(R Z941 u20 20),Z5482,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6208,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u126 Z3199 126),(R Z7097 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4906 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5517 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7337,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),Z5034,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5667,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨Z3530,(R Z7734 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z606,(R (R (R Z5153 u20 20) u84 84) u117 117),Z606,Z606⟩,⟨(R u79 Z1585 79),Z5845,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2655,Z6632,Z2655,Z2655⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5296,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6098,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2954 121),Z6895,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4932,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z5561,Z1112,Z1112⟩,⟨Z2186,Z6308,Z2186,Z2186⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5066 u20 20) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1376,(R Z5694 u117 117),Z1376,Z1376⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6470,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3574,(R (R Z7764 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5178 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1656 u128 128),Z5978,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6690 u47 47),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),Z5431,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨(R u57 Z3020 57),Z6942,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4233⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4974,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z5596,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z6350,Z2250,Z2250⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u76 Z520 76) 79),(R (R Z5102 u20 20) u84 84),(R u79 (R u76 Z520 76) 79),(R u79 (R u76 Z520 76) 79)⟩,⟨Z1459,Z5772,Z1459,Z1459⟩,⟨(R u57 Z2518 57),(R Z6528 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7796 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z685,Z5230,Z685,Z685⟩,⟨Z1706,Z6016,Z1706,Z1706⟩,⟨(R u62 Z2781 62),(R Z6762 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩,⟨⟨Z897,Z5465,Z897,Z897⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7024 u47 47),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5012 u107 107),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5628 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u76 Z2287 76),(R Z6390 u47 47),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,(R Z7631 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5122 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1536 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2585 u58 58),Z6574,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3713,(R (R Z7852 u47 47) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5270,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1761 u102 102),Z6048,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6865,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z3883⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5488,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z6224 u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),(R Z7217 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4623,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7263 u116 116),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5017 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),Z5636,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6402,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3503,Z7654,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5130 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1553,(R Z5819 u117 117),Z1553,Z1553⟩,⟨(R Z2610 u116 116),(R Z6590 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3722⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5278 u107 107),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1770,Z6060,Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5526,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z6280,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z7379,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z5043 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R Z5674 u107 107),Z1360,Z1360⟩,⟨Z2347,(R Z6442 u116 116),Z2347,Z2347⟩,⟨Z3546,(R Z7740 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6648 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩,⟨⟨(R u76 Z796 76),(R Z5308 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R Z6922 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4954,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R Z5573 u117 117),Z1119,Z1119⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨Z3385,(R Z7544 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5088 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R Z5755 u107 107),Z1389,Z1389⟩,⟨(R u104 Z2485 104),(R Z6488 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3593,Z7772,Z3593,Z3593⟩⟩,⟨⟨Z663,(R (R (R Z5188 u20 20) u84 84) u117 117),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5990 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R (R Z6702 u47 47) u116 116),Z2732,Z2732⟩,Z3823⟩,⟨⟨(R u65 Z851 65),Z5437,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),(R Z6158 u47 47),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4319⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4983,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1148 7),Z5612,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2263,Z6360,Z2263,Z2263⟩,⟨Z3451,Z7598,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5108 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5781,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6542 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7821 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z695,Z5239,Z695,Z695⟩,⟨(R u38 Z1729 38),Z6026,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6816 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3868⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5471,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6192,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R Z3120 u128 128),Z7064,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,Z5509,Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R Z5023 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5643 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6410 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1560 63),(R Z5828 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2619,Z6602,Z2619,Z2619⟩,Z3733⟩,⟨⟨Z772,Z5285,Z772,Z772⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4916 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),Z5545,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2164,Z6292,Z2164,Z2164⟩,⟨Z3352,(R (R Z7451 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5058 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,Z5681,Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z6452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R Z7748 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z631,(R (R Z5166 u20 20) u84 84),Z631,Z631⟩,⟨Z1633,Z5964,Z1633,Z1633⟩,⟨Z2665,Z6660,Z2665,Z2665⟩,Z3782⟩,⟨⟨Z811,(R Z5422 u107 107),Z811,Z811⟩,⟨Z1832,Z6118,Z1832,Z1832⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z4961,Z87,Z87⟩,⟨Z1125,Z5588,Z1125,Z1125⟩,⟨(R Z2215 u47 47),Z6328,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3413,(R (R Z7564 u47 47) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z493,(R (R (R Z5093 u20 20) u84 84) u107 107),Z493,Z493⟩,⟨Z1393,Z5761,Z1393,Z1393⟩,⟨(R u104 Z2498 104),Z6500,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3609,(R Z7780 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5214,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2741 u61 61),(R Z6712 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3835⟩,⟨⟨Z859,Z5444,Z859,Z859⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z6992 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4989,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5618 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2280,Z6368,Z2280,Z2280⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5113 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1495,(R Z5791 u107 107),Z1495,Z1495⟩,⟨Z2564,(R (R Z6558 u28 28) u47 47),Z2564,Z2564⟩,⟨Z3674,(R (R Z7830 u47 47) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z701,Z5245,Z701,Z701⟩,⟨Z1746,Z6034,Z1746,Z1746⟩,⟨Z2837,Z6849,Z2837,Z2837⟩,Z3876⟩,⟨⟨Z935,(R (R Z5477 u107 107) u117 117),Z935,Z935⟩,⟨(R u38 Z1934 38),Z6200,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z7075,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4687,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5514,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z5030,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u26 Z1296 26),Z5664,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨Z3525,(R Z7716 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5150 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1574 u15 15),(R Z5839 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2632,(R Z6620 u47 47),Z2632,Z2632⟩,Z3739⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5290,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6090 u47 47),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5555 u107 107) u117 117),Z1105,Z1105⟩,⟨Z2180,Z6300,Z2180,Z2180⟩,⟨Z3359,(R Z7484 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5063 u20 20) u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1373,Z5687,Z1373,Z1373⟩,⟨(R u79 Z2431 79),Z6462,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3569,(R Z7755 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5173 u20 20) u84 84),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1649,Z5972,Z1649,Z1649⟩,⟨Z2680,(R Z6668 u116 116),Z2680,Z2680⟩,Z3799⟩,⟨⟨(R u1 Z827 1),Z5426,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1839 u40 40),Z6126,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6937,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5592,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R Z6342 u116 116),Z2245,Z2245⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5097 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1439 76),Z5766,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2512 57),Z6518,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7792 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z682,Z5220,Z682,Z682⟩,⟨(R u65 Z1701 65),Z6006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2772,Z6732,Z2772,Z2772⟩,Z3858⟩,⟨⟨(R u26 Z882 26),Z5449,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1877 38),Z6176,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3071,Z7010,Z3071,Z3071⟩,Z4391⟩⟩,⟨⟨⟨Z268,Z4996,Z268,Z268⟩,⟨(R u120 Z1223 120),Z5625,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2284 76),Z6378,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3471,Z7622,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5119 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1499,(R (R Z5798 u107 107) u117 117),Z1499,Z1499⟩,⟨Z2579,(R Z6566 u28 28),Z2579,Z2579⟩,⟨Z3707,(R Z7842 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5254 u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1758,Z6042,Z1758,Z1758⟩,⟨(R u63 Z2843 63),Z6856,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3880⟩,⟨⟨(R Z942 u20 20),Z5483,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6212,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3204 126),(R (R Z7134 u28 28) u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4907 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5519,Z1076,Z1076⟩,⟨(R Z2131 u107 107),Z6264,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,(R Z7356 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5668 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2342,Z6434,Z2342,Z2342⟩,⟨Z3531,(R Z7735 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z609,(R (R Z5155 u20 20) u84 84),Z609,Z609⟩,⟨(R u79 Z1591 79),(R Z5848 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,Z3759⟩,⟨⟨(R u79 Z787 79),Z5298,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6100,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2955 121),Z6897,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R Z5562 u117 117),Z1113,Z1113⟩,⟨Z2187,(R Z6310 u28 28),Z2187,Z2187⟩,⟨Z3376,(R Z7522 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5067 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1377,Z5696,Z1377,Z1377⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6472,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3575,(R Z7765 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z652,(R (R (R Z5179 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨(R Z1657 u128 128),Z5980,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2722,(R Z6692 u47 47),Z2722,Z2722⟩,Z3805⟩,⟨⟨(R u65 Z843 65),Z5433,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1849 104),Z6138,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3021 57),(R Z6949 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4975 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5608 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5103 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,Z5774,Z1461,Z1461⟩,⟨(R u57 Z2521 57),Z6532,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩,⟨⟨Z686,(R Z5231 u117 117),Z686,Z686⟩,⟨Z1712,(R Z6018 u47 47),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6764,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3862⟩,⟨⟨Z909,Z5466,Z909,Z909⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4415⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5013,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5630,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2288 76),(R Z6392 u47 47),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3495,(R Z7633 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1541 126),(R Z5805 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z6576,Z2596,Z2596⟩,Z3715⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5271,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1762,Z6050,Z1762,Z1762⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6867 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z3885⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5489,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R Z6226 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z7232,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4591 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4627,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5499 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7276 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1254 57),Z5638,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6404,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5131 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,⟨Z2611,(R Z6592 u47 47),Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5279 u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1773,(R Z6062 u28 28),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4913 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1089,(R Z5528 u117 117),Z1089,Z1089⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6282 u47 47),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,(R Z7381 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),Z5045,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5676 u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R Z6444 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,(R Z7744 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z626 79),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5956,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z6650,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3776⟩,⟨⟨(R u76 Z797 76),Z5418,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1826,Z6110,Z1826,Z1826⟩,⟨(R u121 Z2960 121),Z6923,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4956,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5577 u117 117),Z1121,Z1121⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨Z3386,(R Z7550 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5089 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R Z5756 u107 107),Z1390,Z1390⟩,⟨(R u104 Z2489 104),Z6490,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3594,(R Z7774 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5210,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R (R Z6704 u47 47) u116 116),Z2735,Z2735⟩,Z3825⟩,⟨⟨(R u65 Z853 65),Z5438,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R Z6160 u47 47),Z1859,Z1859⟩,⟨(R u57 Z3032 57),(R Z6972 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4985,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5613 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2264 u12 12),(R Z6362 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5109 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1476,(R Z5784 u117 117),Z1476,Z1476⟩,⟨(R u121 Z2547 121),(R Z6544 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7822,Z3651,Z3651⟩⟩,⟨⟨Z696,Z5241,Z696,Z696⟩,⟨Z1732,Z6028,Z1732,Z1732⟩,⟨(R u126 Z2816 126),(R Z6839 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5473 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6194 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7072 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4659 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,Z5511,Z1049,Z1049⟩,⟨(R u57 Z2097 57),Z6248,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,Z7299,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5025 u107 107) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5645,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,(R Z6412 u28 28),Z2322,Z2322⟩,⟨Z3521,(R Z7693 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5136 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 Z1562 63),Z5830,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2620,Z6608,Z2620,Z2620⟩,Z3735⟩,⟨⟨Z774,Z5286,Z774,Z774⟩,⟨Z1790,Z6076,Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5547 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,Z6294,Z2171,Z2171⟩,⟨Z3353,(R Z7459 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5059 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5682,Z1369,Z1369⟩,⟨(R u126 Z2390 126),(R Z6454 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,(R Z7750 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R (R Z5168 u20 20) u84 84) u117 117),Z632,Z632⟩,⟨Z1637,Z5966,Z1637,Z1637⟩,⟨Z2668,(R Z6662 u47 47),Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u1 Z814 1),Z5423,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨(R u121 Z2964 121),Z6928,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4962 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R Z5589 u107 107),Z1126,Z1126⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3422,(R Z7568 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z509,(R (R Z5094 u20 20) u84 84),Z509,Z509⟩,⟨(R u76 Z1426 76),Z5762,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2503 u128 128),Z6502,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3610,Z7781,Z3610,Z3610⟩⟩,⟨⟨Z679,Z5215,Z679,Z679⟩,⟨(R u65 Z1695 65),Z6000,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2743 u61 61),Z6713,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3837⟩,⟨⟨Z864,(R Z5445 u107 107),Z864,Z864⟩,⟨(R u38 Z1873 38),Z6170,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z3048 121),(R Z6997 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4375⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5619 u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u76 Z2281 76),Z6370,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3458,(R Z7615 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5115 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1496,(R (R Z5792 u107 107) u117 117),Z1496,Z1496⟩,⟨Z2567,(R (R Z6560 u28 28) u47 47),Z2567,Z2567⟩,⟨Z3675,(R Z7831 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z702,Z5248,Z702,Z702⟩,⟨Z1752,Z6036,Z1752,Z1752⟩,⟨(R u63 Z2839 63),Z6852,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3877⟩,⟨⟨(R Z938 u20 20),(R Z5479 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1943 38),Z6202,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 Z3197 126),Z7078,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4715 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5515,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2119 121),Z6258,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z7333 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z387,Z5031,Z387,Z387⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5665,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6424,Z2332,Z2332⟩,⟨Z3527,(R Z7728 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z599,(R (R Z5151 u20 20) u84 84),Z599,Z599⟩,⟨Z1580,Z5841,Z1580,Z1580⟩,⟨Z2637,(R Z6622 u116 116),Z2637,Z2637⟩,Z3741⟩,⟨⟨(R Z782 u15 15),Z5292,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6092 u47 47),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4928 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R Z5557 u107 107),Z1107,Z1107⟩,⟨Z2183,Z6302,Z2183,Z2183⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1374,(R Z5689 u117 117),Z1374,Z1374⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6466,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3570,(R (R Z7757 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1654 u128 128),Z5974,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2687 u56 56),Z6670,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3800⟩,⟨⟨(R u1 Z828 1),(R Z5427 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1845 104),(R Z6130 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3018,Z6938,Z3018,Z3018⟩,Z4203⟩⟩,⟨⟨⟨Z141,(R Z4970 u107 107),Z141,Z141⟩,⟨(R u7 Z1135 7),Z5593,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R Z6344 u116 116),Z2247,Z2247⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5768,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R Z6522 u47 47),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,Z7793,Z3616,Z3616⟩⟩,⟨⟨Z683,Z5222,Z683,Z683⟩,⟨(R u65 Z1703 65),Z6008,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),Z6733,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩,⟨⟨(R u26 Z884 26),(R Z5450 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u38 Z1879 38),Z6178,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3079,Z7018,Z3079,Z3079⟩,Z4399⟩⟩,⟨⟨⟨Z290,(R Z4998 u117 117),Z290,Z290⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5626,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2285,Z6380,Z2285,Z2285⟩,⟨Z3472,(R Z7628 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5120 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),(R Z5800 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u58 58),Z6570,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3708,(R (R Z7849 u47 47) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5268 u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1759 u102 102),Z6044,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2848 u56 56),Z6859,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩,⟨⟨Z943,(R Z5484 u117 117),Z943,Z943⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6218,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u126 Z3205 126),(R Z7143 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4908 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5522,Z1077,Z1077⟩,⟨Z2136,Z6268,Z2136,Z2136⟩,⟨Z3326,(R Z7358 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R Z5038 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z5670,Z1341,Z1341⟩,⟨Z2344,Z6436,Z2344,Z2344⟩,⟨Z3533,(R Z7737 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5853 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2658,(R Z6642 u47 47),Z2658,Z2658⟩,Z3760⟩,⟨⟨(R u79 Z788 79),(R Z5299 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u121 Z2956 121),(R Z6898 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5564,Z1114,Z1114⟩,⟨Z2188,(R Z6312 u28 28),Z2188,Z2188⟩,⟨Z3378,(R Z7523 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5068 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R Z5703 u117 117),Z1378,Z1378⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6478,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3579,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z653,(R (R Z5181 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1658 u128 128),Z5982,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2723,(R Z6694 u116 116),Z2723,Z2723⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R Z5434 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),Z6144,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3022 57),Z6951,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4977,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z5609,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6354,Z2254,Z2254⟩,⟨Z3445,(R (R Z7594 u28 28) u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u76 Z525 76) 79),(R (R Z5105 u20 20) u84 84),(R u79 (R u76 Z525 76) 79),(R u79 (R u76 Z525 76) 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5775 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),(R Z6534 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R Z7801 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z687,Z5233,Z687,Z687⟩,⟨(R u38 Z1723 38),(R Z6020 u47 47),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 Z2790 62),Z6798,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5467,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6186,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7059,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5014,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5632,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2289 u107 107),(R Z6394 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3498,(R Z7643 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5125 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1542 126),(R Z5809 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,Z6580,Z2605,Z2605⟩,Z3716⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5273 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1763 u102 102),Z6052,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6878 u47 47),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z3886⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5490 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6232,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3209 126),(R Z7253 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4595 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32705 ok32705)
