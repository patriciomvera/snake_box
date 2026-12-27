import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33765 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 828753600296828940) (lf 90117)) (node (lf 2885984291) (lf 837755299711893532) (lf 1071965576119238724) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080077512) (lf 1130512368859136032) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155211) (lf 94561490010123) (lf 828750302432985110) (lf 1155211)) (node (lf 837764100167843978) (lf 8486367059599694495788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996941) (lf 8456421460) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161204) (lf 134706147754032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 105562176667712) (lf 8560027928508030550048) (lf 1204243)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 125352782151780) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 8559919828922833928200) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 136347495612427) (lf 1044936279760633894) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 1008908577555529786) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474425509) (lf 1130525561656688652) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 828759097586614280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3424633) (lf 118759604977676) (lf 1335431)) (node (lf 55528894275619) (lf 918820091662532636) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1035937872303800392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 860209) (lf 1103492970386636836) (lf 860209) (lf 860209))) (node (node (lf 112711552835717) (lf 102258474123275) (lf 891813891356016662) (lf 112711552835717)) (node (lf 130303739125901) (lf 918828890439909420) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1117019159478976596) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 1130512370872401982) (lf 2056413) (lf 2056413))) (node (node (lf 10182836931262867980292) (lf 918844280247222283) (lf 8560172043696106668064) (lf 10182836931262867980292)) (node (lf 16577454265) (lf 136347495596084) (lf 16577454265) (lf 16577454265)) (node (lf 15101304989) (lf 1103472077786349576) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 6493929528659879837704) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651824268) (lf 1035951068658057312) (lf 8560181056392919564330) (lf 990895282651824268)) (node (lf 175926222913568) (lf 1116994970223198266) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238713586335782) (lf 134704671129620) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195211) (lf 972885280778911752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 1071944682176774164) (lf 4630618117)) (node (lf 15503515811) (lf 981870489130188828) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147973) (lf 9150620998433449492552) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007219) (lf 1103490771497566246) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 136347495333899) (lf 130856380448790) (lf 1187979)) (node (lf 4228259887) (lf 981879283881033772) (lf 4228259887) (lf 4228259887)) (node (lf 630857) (lf 1117018059967332438) (lf 630857) (lf 630857)) (node (lf 1720444884563509310) (lf 1103503967784779846) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14563860629) (lf 109959619084299) (lf 828759099465662500) (lf 14563860629)) (node (lf 16711688377) (lf 123152416636980) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 6051252706886319079432) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 125352782102539) (lf 1071965574777061424) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 9150503900445091135552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 1130512368188047382) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 6051198665889813790732) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 85770967351324) (lf 999900282278887444) (lf 188423)) (node (lf 1333122667527847944) (lf 94563771777068) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 58829174317131) (lf 8412697194487219961932) (lf 58829174317131) (lf 58829174317131)) (node (lf 958517) (lf 1130514568553513002) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 1026922978950807610) (lf 999892582073188378) (lf 1140957193)) (node (lf 401455) (lf 900822184887795764) (lf 401455) (lf 401455)) (node (lf 12544308434414017740820) (lf 1035947769519194202) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3350935) (lf 130856782831710) (lf 3350935) (lf 3350935))) (node (node (lf 14564139145) (lf 9060565076) (lf 972886382169604132) (lf 14564139145)) (node (lf 1126003273486450858) (lf 9150449853951027707962) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7181475939) (lf 1130491476795719692) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 8560027915313891016712) (lf 3424565) (lf 3424565))) (node (node (lf 106113677910173) (lf 774704903452196892) (lf 118760544862278) (lf 106113677910173)) (node (lf 46734412161093) (lf 8412697187890150195264) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258185) (lf 134703462531098) (lf 7047258185) (lf 7047258185)) (node (lf 3514795) (lf 1071939184081682444) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 6494019602851450667020) (lf 548875)) (node (lf 6644097059) (lf 864776896133988380) (lf 999917877820375110) (lf 6644097059)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 199018785882154) (lf 1130525562998865952) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 42333143965709) (lf 94563771711499) (lf 6493992586751244533782) (lf 42333143965709)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1117012562409111636) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956185273) (lf 134703463465030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570224147) (lf 1008911876090232843) (lf 7453232291282698944544) (lf 5570224147)) (node (lf 1532083) (lf 109958276907060) (lf 1532083) (lf 1532083)) (node (lf 1558295504352788506) (lf 1117019159881777254) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 6493920521460625080328) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635340) (lf 1008926169741606919) (lf 972886382303821862) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 8265123232001670463546) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474179749) (lf 1130485979774369812) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560081958509419560968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3539321) (lf 972885281047347212) (lf 1597579)) (node (lf 55528894341157) (lf 1008892084881096732) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 1130525563267301412) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 9060384820) (lf 972881983183503382) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1035922479140995116) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 136347898544212) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 1130525565012131902) (lf 2105565) (lf 2105565))) (node (node (lf 10537312389) (lf 109960223178824) (lf 8560181050895361425440) (lf 10537312389)) (node (lf 12819259543) (lf 125351037157428) (lf 12819259543) (lf 12819259543)) (node (lf 69825498701915) (lf 1103475376321282056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473693) (lf 7453160220494521352200) (lf 3473693) (lf 3473693))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 855785096081817648) (lf 2214846487)) (node (lf 106115691389089) (lf 900825484362317888) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 137998775828502) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490125) (lf 8560181037701221892104) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 2617548809) (lf 9150593952646429409308) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147913) (lf 1117002667207360584) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023603) (lf 134704671277094) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 864793387331960843) (lf 101165807435802) (lf 1695889)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 598033) (lf 136347495776342) (lf 598033) (lf 598033)) (node (lf 17248821441) (lf 134706147934278) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376969) (lf 1026932871938015243) (lf 972874287541518372) (lf 12416376969)) (node (lf 34638576115755) (lf 125351439925300) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490649) (lf 1130525561388253192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457321) (lf 7231844327605877866504) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1071984266475012144) (lf 1318945)) (node (lf 5033746499) (lf 1035933474257272896) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1103509462121775126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 972885281584218132) (lf 1237127)) (node (lf 58827831894059) (lf 1116987273641361452) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 138004682588202) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 1116994970222804999) (lf 130853695258650) (lf 3288473609)) (node (lf 4362477613) (lf 900825483422728244) (lf 4362477613) (lf 4362477613)) (node (lf 65427317907527) (lf 1026943867457142880) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 972878684649324680) (lf 136348770959444) (lf 6494019617145101828134) (lf 972878684649324680)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 828753600028393480) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 8486276978811053899804) (lf 1044946176573243466) (lf 10805813393)) (node (lf 97926090784102505085681668) (lf 981890280339488832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032777) (lf 16846094362) (lf 8121032777) (lf 8121032777)) (node (lf 3457381) (lf 855760899175301132) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 1071950179198124044) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 864776897476165660) (lf 1071984267951407174) (lf 15235063971)) (node (lf 56630687948871) (lf 1026930672914825288) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 1130494776941264932) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 8191102048734865047574) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 8486403088396713525292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793800333) (lf 123152416637012) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812360888) (lf 16846094520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 1035933476472012864) (lf 882806692772347936) (lf 14161191059)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967399051474) (lf 1103458883646619656) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3162391) (lf 7305577260705321746440) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 1035947770123173978) (lf 1071978768245702694) (lf 103914654638221)) (node (lf 12819325103) (lf 981886981804605498) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 1130493676355878932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 891813890416492552) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 8560181039900245147660) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 981870486714236956) (lf 125355869642914) (lf 125355869642914)) (node (lf 7047028807) (lf 8412724213885960978504) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 1130496976098770982) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 119852807651339) (lf 8560172038198548529174) (lf 253969)) (node (lf 8707709976289488486564) (lf 981879282807259180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 119853881704534) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 134704671522884) (lf 2007229) (lf 2007229))) (node (node (lf 10256777031044682629126) (lf 1008916276754251848) (lf 6494001601647080685604) (lf 10256777031044682629126)) (node (lf 16577257623) (lf 8456421428) (lf 16577257623) (lf 16577257623)) (node (lf 105784551419033653416149022) (lf 134702523547656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 720650709317664776) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 123153758814219) (lf 999900284157935664) (lf 4228112411)) (node (lf 106115288670369) (lf 9150485886046581620800) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 1130494776001740822) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260753) (lf 999917873659625480) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 7453232284685629177876) (lf 10000375941)) (node (lf 7046750217) (lf 9150620974244193681436) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 1117004865827668044) (lf 128107668906121) (lf 128107668906121)) (node (lf 1859795) (lf 1103509463195516966) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 102260219002891) (lf 130852889853978) (lf 1302663)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 1103509465611436106) (lf 3195139) (lf 3195139))) (node (node (lf 12416458901) (lf 1117004867103031372) (lf 882806693040783396) (lf 12416458901)) (node (lf 1414164371814629402) (lf 1117019159478976564) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564942040) (lf 138004682309640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309867) (lf 8560009900915381501960) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293649) (lf 136347495776267) (lf 1044939579503476798) (lf 53330676293649)) (node (lf 15235326147) (lf 981890277923536960) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 137999446966298) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 7453151215494289850380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637963) (lf 1071965572898013204) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 8264979109117012951084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416439491) (lf 1117004865827848268) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800663) (lf 1103490772168654896) (lf 8523800663) (lf 8523800663))) (node (node (lf 401425) (lf 102263642112058) (lf 122058139484186) (lf 401425)) (node (lf 106114751783085) (lf 1008911876090232884) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 9150621011627589025888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 6051162634893771505672) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 119852807929867) (lf 8560081975002093977638) (lf 32437539397651)) (node (lf 864795044787617948) (lf 900822188511789114) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 1130500272888872972) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 972868788104249352) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 981870486713958428) (lf 1044957171689521246) (lf 123705863938193)) (node (lf 125907571876035) (lf 9150593972437638709312) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835916005) (lf 1103472079396962336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 828750301761896460) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 855785093665898508) (lf 1335429)) (node (lf 12013887651) (lf 900805693153017884) (lf 130857454731368) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 109959619182664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407076245678) (lf 134702523777060) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 1116987273641295883) (lf 972874286601994262) (lf 112710479126669)) (node (lf 103915728511147) (lf 918828887755554860) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 125351439925332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056379) (lf 138004280049768) (lf 2056379) (lf 2056379))) (node (node (lf 29139004465171) (lf 1116998268757737483) (lf 7231979448788838760480) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 119852807913524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305051) (lf 1130485978969063432) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 1071938084301602824) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 119855828156506) (lf 7305703380186586021930) (lf 846764701413179532)) (node (lf 35738356162593) (lf 9150593969139103825978) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273482311) (lf 138001058529300) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260743) (lf 1044936277747367944) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 101165002080276) (lf 2483101701)) (node (lf 125355869642884) (lf 1116978477548617756) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899512329) (lf 1008916276150272072) (lf 4899512329) (lf 4899512329)) (node (lf 2023669) (lf 134702523793446) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 126452897726516) (lf 1071965573032230934) (lf 385031)) (node (lf 8707709976289488437388) (lf 94565114232876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 123152416637014) (lf 16040845519) (lf 16040845519)) (node (lf 9445858999802391134396) (lf 134706147917892) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1302679) (lf 109960223342664) (lf 1071947981785448484) (lf 1302679)) (node (lf 1107986675349635222) (lf 1117012562409111604) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123160269373598) (lf 1103489669972656136) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326241) (lf 891787497707880456) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 125351439925259) (lf 7305793455477668479024) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 8265060184905422045248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 138001058545686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 1071984263790657544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 828759098391920660) (lf 13221666949)) (node (lf 7046832137) (lf 864785690750517292) (lf 7046832137) (lf 7046832137)) (node (lf 8560262138234951729288) (lf 1035940071327055948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 1130500274902138922) (lf 2007157) (lf 2007157))) (node (node (lf 1695903) (lf 981886982677020730) (lf 909818389160312858) (lf 1695903)) (node (lf 16040452263) (lf 1035922480751755308) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1026940568922259546) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 134705745428584) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 119852807913483) (lf 999900283352629284) (lf 14564139157)) (node (lf 105015911276715) (lf 7379562422871689527354) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564909216) (lf 1130485979237498892) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506477) (lf 828752500516749320) (lf 3506477) (lf 3506477))) (node (node (lf 87046201075363972919820304) (lf 136347898544139) (lf 999906881764573252) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 105560230510656) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 138000118136858) (lf 860263) (lf 860263)) (node (lf 3375457) (lf 1071938084570038284) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 1071978767037743124) (lf 106507)) (node (lf 102816082649251) (lf 864785692227010604) (lf 102816082649251) (lf 102816082649251)) (node (lf 981896882577490058) (lf 125351037157460) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023655) (lf 1130525564072607792) (lf 2023655) (lf 2023655))) (node (node (lf 10805715081) (lf 105558753935367) (lf 127557845188634) (lf 10805715081)) (node (lf 97318457409680) (lf 105561572507700) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885001) (lf 1117015861346893920) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 828739306377019400) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 125353654517846) (lf 891813892429758502) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 918836587021303866) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604255219359170596) (lf 1130512367516958732) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309887) (lf 6494019600652427411464) (lf 3309887) (lf 3309887))) (node (node (lf 15101075617) (lf 7379535384781250838556) (lf 1044953873557291070) (lf 15101075617)) (node (lf 125907571875973) (lf 1116998268758081600) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093924) (lf 134702523744288) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 828752500785184780) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7010510422517748121612) (lf 155653)) (node (lf 6644080675) (lf 9150422815860589019164) (lf 1044953873959944260) (lf 6644080675)) (node (lf 1026930679425286276) (lf 8412634141893413404744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 58830516477995) (lf 1130514567882424352) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 837764092583575563) (lf 7010483406417541988374) (lf 1400971)) (node (lf 837765199679471754) (lf 864785693569187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1008926169741606996) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144808) (lf 138004682637360) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1543675923) (lf 105558888153099) (lf 6272640670563140157472) (lf 1543675923)) (node (lf 3959857203) (lf 1008916274136809524) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 1117018060370149476) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 5534689829625983565832) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 136348770959446) (lf 130854233096230) (lf 18143888236557)) (node (lf 11732696719620923834398) (lf 1035930175722405946) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 125909316706469) (lf 1103509461450686476) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 7231916385199915925512) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3449251) (lf 999900281742016524) (lf 1597575)) (node (lf 3557138469) (lf 8265060165114212745244) (lf 3557138469) (lf 3557138469)) (node (lf 1035937878814244998) (lf 109958277021768) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 24696913968) (lf 1130514568150859812) (lf 24696913968) (lf 24696913968))) (node (node (lf 112711552966797) (lf 105557411659787) (lf 118759605059606) (lf 112711552966797)) (node (lf 97318390243469) (lf 94563772039212) (lf 97318390243469) (lf 97318390243469)) (node (lf 647243) (lf 126452293746772) (lf 647243) (lf 647243)) (node (lf 2056381) (lf 1130514569895690302) (lf 2056381) (lf 2056381))) (node (node (lf 10182981046450943836164) (lf 109960223162440) (lf 1071964474191675424) (lf 10182981046450943836164)) (node (lf 12416508055) (lf 8456405044) (lf 12416508055) (lf 12416508055)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 828744803935240200) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 1035951068926492768) (lf 1044953872215113770) (lf 8117414157133615890572)) (node (lf 106115691421881) (lf 1116994970625966138) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777123) (lf 1103509461987557396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 8560172030501967134728) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 15503581351) (lf 8412724189696705167388) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1035937873914544200) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 136348770959412) (lf 8560289131788860375062) (lf 1187975)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 794701) (lf 125352782102614) (lf 794701) (lf 794701)) (node (lf 210015244501054) (lf 1130525565549002822) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10805764233) (lf 112155958018059) (lf 7010555471708161441828) (lf 10805764233)) (node (lf 2039993) (lf 1117015860944044084) (lf 2039993) (lf 2039993)) (node (lf 6510338081) (lf 1130514566271811592) (lf 6510338081) (lf 6510338081)) (node (lf 3326247) (lf 6125039683181291503624) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 125353654730852) (lf 999917876343980080) (lf 14966579351)) (node (lf 1597507) (lf 981890277923520576) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1130514567211335702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 6124985642184786214924) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 85767544340491) (lf 1044936278552674324) (lf 319495)) (node (lf 1333122667527831560) (lf 981879282806980652) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 138003206193194) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 1035930178205564986) (lf 1044928579017981978) (lf 2214731789)) (node (lf 4362477615) (lf 981886979388424244) (lf 4362477615) (lf 4362477615)) (node (lf 1531287650685190164) (lf 1117012562409242714) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3449251) (lf 138004683014238) (lf 3449251) (lf 3449251))) (node (node (lf 828750302433935496) (lf 7114227723) (lf 8560199067492894195748) (lf 828750302433935496)) (node (lf 1126004372998078634) (lf 864793391492759610) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 1071946880394756104) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954589) (lf 774704903586414620) (lf 999907981276201030) (lf 123705863954589)) (node (lf 55530505183301) (lf 8486484164185122619456) (lf 55530505183301) (lf 55530505183301)) (node (lf 860261) (lf 138001997414426) (lf 860261) (lf 860261)) (node (lf 3375461) (lf 747674506507796492) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 828755799320117260) (lf 286739)) (node (lf 11208532131) (lf 8043645193033766928412) (lf 1044953874094161990) (lf 11208532131)) (node (lf 47834058006599) (lf 918844283602698312) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630361895557480490) (lf 1103509462792863776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 981879282806915079) (lf 828752501456273430) (lf 42334217805837)) (node (lf 24741897609229) (lf 900814489111822380) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 119855223881812) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956054201) (lf 138001998348358) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422773267) (lf 1026926277217255488) (lf 8191102054232423186464) (lf 3422773267)) (node (lf 1466531) (lf 1117002666804314164) (lf 1466531) (lf 1466531)) (node (lf 12765570287405265141786) (lf 136347898544234) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 828743704423596040) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 1008926172358901850) (lf 8560181054193896308774) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 8412697184591615311930) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307497435301) (lf 137998641610772) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 1071953477464621064) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8560172032700990390284) (lf 1335443)) (node (lf 125905692565667) (lf 1035913683047972892) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 981894677043822664) (lf 4899528773) (lf 4899528773)) (node (lf 974947) (lf 1103509463061299236) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 5637570571) (lf 1071961174985654294) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 94565114216492) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1008926169741606998) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 130854635348030) (lf 2105533) (lf 2105533))) (node (node (lf 85771907383428) (lf 109956934729739) (lf 1071965573703319584) (lf 85771907383428)) (node (lf 12013854871) (lf 126450683002932) (lf 12013854871) (lf 12013854871)) (node (lf 69825498701911) (lf 1130496974085505032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 972859992011096072) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 1117015860944044043) (lf 882806693846089776) (lf 4228128799)) (node (lf 106115691323553) (lf 8265042170506912530496) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 1130491477466808342) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 1071965572092706824) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 112159246352395) (lf 6272640663966070390804) (lf 10000343173)) (node (lf 7046750245) (lf 1008892086894460956) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906181) (lf 1008918473160163404) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056419) (lf 138003206160422) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 900822189115768890) (lf 855771894291628058) (lf 1302667)) (node (lf 11879702695) (lf 1008900881645305900) (lf 11879702695) (lf 11879702695)) (node (lf 12396644405983100600336) (lf 8456585302) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303889002688) (lf 138004682817606) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14563860617) (lf 1035940073810214988) (lf 8560081973902582349860) (lf 14563860617)) (node (lf 34638576050203) (lf 1117018059967332404) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1103509461182251016) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522857) (lf 7305631303900850290696) (lf 3522857) (lf 3522857))) (node (node (lf 35736342749213) (lf 126452897923174) (lf 882809992917844030) (lf 35736342749213)) (node (lf 13356277955) (lf 105560230494272) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 1130531059885998102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 981870490002604060) (lf 1071964473386369044) (lf 1368199)) (node (lf 58827831861283) (lf 7084387488397454164012) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1008918475173527628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 134702523875376) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 1116994971229945914) (lf 107764488110106) (lf 139273)) (node (lf 4362477585) (lf 105558753935412) (lf 4362477585) (lf 4362477585)) (node (lf 52232641372183) (lf 9150612004428334268512) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 5534653800828964536328) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429704) (lf 9060728916) (lf 828755801064947750) (lf 972878685320429704)) (node (lf 12953559213) (lf 8265042167208377647162) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1103475376589717516) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7010510420318724866056) (lf 3391803) (lf 3391803))) (node (node (lf 12953329821) (lf 9150359765465805717532) (lf 122060287705182) (lf 12953329821)) (node (lf 97926681079912863791333380) (lf 8412724209487914467392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 991337) (lf 138003608223770) (lf 991337) (lf 991337)) (node (lf 3506533) (lf 891789696731136012) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 828759097855049740) (lf 1106053)) (node (lf 11476983971) (lf 9150449837458353291292) (lf 1044953874362597450) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1035937872303784008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307430383788) (lf 1130496975964553252) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81000834017453136398098442) (lf 1035922481355735084) (lf 8560054944608236683286) (lf 81000834017453136398098442)) (node (lf 1351104630041640972) (lf 900814490588217388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 1117015860944044116) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445854497302812229816) (lf 134705074077790) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013723795) (lf 1035933476740448320) (lf 891813892027105312) (lf 12013723795)) (node (lf 1387172460461703204) (lf 1008918473160097844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1126021967399051466) (lf 1130480481410842632) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211543) (lf 7453151213295266594824) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 119853881704459) (lf 1071984265803923494) (lf 121506840682637)) (node (lf 12819325087) (lf 8412724206189379584058) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 909828288926007304) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1071965572361142284) (lf 1089541)) (node (lf 1026915284114751620) (lf 1008892084881113116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 8486511190180933402696) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 1103478676869480486) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 123154631229492) (lf 1071964473520586774) (lf 385041)) (node (lf 8707655931444491223180) (lf 1008900880974135340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1117012562409111638) (lf 16040714443) (lf 16040714443)) (node (lf 1941725) (lf 1103503967650562116) (lf 1941725) (lf 1941725))) (node (node (lf 1252047977422446598) (lf 1026930675263766600) (lf 828753601907441700) (lf 1252047977422446598)) (node (lf 855785096216887446) (lf 1008926169741606964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025195727) (lf 138001058430984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 747672307484540936) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 123154631475296) (lf 1044936280431722544) (lf 6375596059)) (node (lf 141300197695665) (lf 900825487046672448) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 1130496975025029142) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 1044953869933412360) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 8191102047635353419796) (lf 11074117765)) (node (lf 3288637449) (lf 1116978477548781596) (lf 3288637449) (lf 3288637449)) (node (lf 1044953874296258756) (lf 112158642438220) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859763) (lf 134706147672102) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 102263641784378) (lf 765703198936973338) (lf 1433735)) (node (lf 12819226795) (lf 1026915281496997932) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1008926170412744794) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 138004682850378) (lf 3219847) (lf 3219847))) (node (node (lf 14563942549) (lf 112158642372619) (lf 891813892295540772) (lf 14563942549)) (node (lf 1414164371814563866) (lf 136347495776308) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1013431976714764448) (lf 666609718516678668) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375405) (lf 6125057697579801018376) (lf 3375405) (lf 3375405))) (node (node (lf 10625612834976808796176) (lf 136348770959466) (lf 891820490707484740) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 1008911876090413120) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 134701180551194) (lf 7047274597) (lf 7047274597)) (node (lf 3539291) (lf 972858892767887372) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490069641) (lf 1026906483658555403) (lf 999917874464931860) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 9150422824656682041388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 112158642618444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 102263037575179) (lf 127555697704986) (lf 9731940489)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 1035951068054077536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 6124949611188743929864) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 123154362794070) (lf 1071953479477887014) (lf 50031738724379)) (node (lf 1564735) (lf 8043699252721969889338) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 134702523580428) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 8191102041038283653128) (lf 3162431) (lf 3162431))) (node (node (lf 123708011454621) (lf 1026906483658752028) (lf 130857454469224) (lf 123708011454621)) (node (lf 125907840311491) (lf 1008911878103760960) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1130494776672829472) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 7305631306099873546252) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 882806691430170636) (lf 1597573)) (node (lf 15235113123) (lf 900805694495195164) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 981894675970048072) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040706222) (lf 138001058660388) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 8560081966206000955414) (lf 112711552868493)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 1117018059967332436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3113076) (lf 15973417077) (lf 3113076) (lf 3113076))) (node (node (lf 46732801122323) (lf 1116998270033264704) (lf 7305793446681575456800) (lf 46732801122323)) (node (lf 12416606375) (lf 123151745450036) (lf 12416606375) (lf 12416606375)) (node (lf 14832853197) (lf 137997836304392) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 675614712641273864) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489035404) (lf 119855223881739) (lf 7453277332776530870314) (lf 990879889489035404)) (node (lf 175926223028272) (lf 1008908579568877626) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1103486372243030036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 130854232850440) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 828750302298767380) (lf 4630585349)) (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056437) (lf 138001058676774) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 126453166161972) (lf 8560199059796312801302) (lf 385055)) (node (lf 1433647) (lf 1116987273641639980) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1117015860944044118) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69826975096895) (lf 138004682801220) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805764245) (lf 109958276907019) (lf 6494019616045590200356) (lf 10805764245)) (node (lf 1107989974287171734) (lf 119855223881780) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008928926708908190) (lf 1130511267736879112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 909801896485797896) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 125353654567012) (lf 8560172052492199690288) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 8412634137495366893632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 1103486372377247766) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 5534689831825006821388) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 900805696441352220) (lf 1071953478269927444) (lf 13221798021)) (node (lf 1333091880531165192) (lf 900814488306352172) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1044953874296258696) (lf 112157300277324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 991349) (lf 138001058709546) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 1008908577555300359) (lf 130853024088090) (lf 1695919)) (node (lf 16040583343) (lf 1116987273641803820) (lf 16040583343) (lf 16040583343)) (node (lf 119860928987282) (lf 9150612001129799385178) (lf 119860928987282) (lf 119860928987282)) (node (lf 3285391) (lf 138004280311912) (lf 3285391) (lf 3285391))) (node (node (lf 12416458889) (lf 123154362794068) (lf 1044936279626416164) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 864793388808405050) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214430691488) (lf 134699569856524) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522861) (lf 7010501413119470108680) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225552) (lf 136348771008632) (lf 1044942878038360132) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1116998268757917760) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 138000520839194) (lf 8121032807) (lf 8121032807)) (node (lf 3408225) (lf 7231799293808627335180) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 720658405899059222) (lf 221195)) (node (lf 6862972516324592599178) (lf 8043645201829859950636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 126450683002964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 1103509463866605616) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 105562176651328) (lf 130856782643226) (lf 11879456905)) (node (lf 864788446912544912) (lf 918844280247222324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 9150621013826612281444) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 7231754255613330292744) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 126452897726550) (lf 909828290939273254) (lf 85232590957989897477251082)) (node (lf 69823350956079) (lf 1008908577555513402) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604253569890156580) (lf 1130514566540247052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 828755799051681800) (lf 3350935) (lf 3350935))) (node (node (lf 8265006124671624773776) (lf 7527109337371195686940) (lf 130856380776510) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1116998269160849472) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542600) (lf 1103486373048336416) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 8560027917512914272268) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 7305658327697637818380) (lf 548869)) (node (lf 2886000675) (lf 7379562406379015110684) (lf 1071978770258968644) (lf 2886000675)) (node (lf 1026932878448541828) (lf 8486421118188385828936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 199018786078794) (lf 134704671227936) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1663115) (lf 864785690750451723) (lf 8191075027137100775446) (lf 1663115)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1026940568519524436) (lf 5167947789) (lf 5167947789)) (node (lf 136905775456473) (lf 138001461477438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 828753601639006240) (lf 1812111379)) (node (lf 3557187619) (lf 1026930672914726964) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275482) (lf 1117019159479009382) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 6051198663690790535176) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 9060728918) (lf 8191210143922015158310) (lf 15944730714125)) (node (lf 11732696719070832476190) (lf 1116994970223034426) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307766132933) (lf 134706147459084) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 7305703361494888349704) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1044936278015803404) (lf 1204363)) (node (lf 6778363941) (lf 918820093004709916) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 1117002666804428872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974965) (lf 134704671260708) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 109960223064116) (lf 1044936278686892054) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1008900880974118956) (lf 130304007577765) (lf 130304007577765)) (node (lf 647239) (lf 136347495776340) (lf 647239) (lf 647239)) (node (lf 2105589) (lf 134704671473726) (lf 2105589) (lf 2105589))) (node (node (lf 10182981059645083369476) (lf 109956800512011) (lf 972886381901168672) (lf 10182981059645083369476)) (node (lf 16577405095) (lf 119852807929908) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7231799291609604079624) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 123154362876000) (lf 130856380612650) (lf 1302559)) (node (lf 106115691421873) (lf 7527172407557188288576) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 1130531059751780372) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 972886380290555912) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 828752501322055700) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8486511165991677591580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 1117002666804592712) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023651) (lf 1103492970520854566) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 9060728884) (lf 1071984264730181654) (lf 1302673)) (node (lf 4228243499) (lf 981879285223211052) (lf 4228243499) (lf 4228243499)) (node (lf 630801) (lf 126450951569494) (lf 630801) (lf 630801)) (node (lf 17249018081) (lf 1103509465343000646) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458903) (lf 981896874993221643) (lf 7305703376888051138596) (lf 12416458903)) (node (lf 16711688377) (lf 123153758814260) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 134704671031304) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408169) (lf 6493974564656153624584) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 126450951569419) (lf 1044953872617766960) (lf 14966841503)) (node (lf 4765294659) (lf 1008911876090396736) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 134704671146006) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 6272559594774731063308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 85770967367708) (lf 130854232948756) (lf 581639)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 1103503965905731626) (lf 2007269) (lf 2007269))) (node (node (lf 139277) (lf 102261695397899) (lf 130853292556314) (lf 139277)) (node (lf 4362477613) (lf 1008908577555300404) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470535) (lf 119855224012890) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 134706148212840) (lf 3482023) (lf 3482023))) (node (node (lf 972865490509791368) (lf 136348502523988) (lf 999917875538673700) (lf 972865490509791368)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 6913024035) (lf 747674511809495052) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 6272640657369000624136) (lf 3506485) (lf 3506485))) (node (node (lf 12953329823) (lf 8264916049926136627228) (lf 1044943977549987910) (lf 12953329823)) (node (lf 55531042054213) (lf 981890278997311552) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032805) (lf 111058526748698) (lf 8121032805) (lf 8121032805)) (node (lf 3391845) (lf 765688905285713932) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7453250294686092181516) (lf 548883)) (node (lf 11476967587) (lf 8265006121918684200988) (lf 130856380842054) (lf 11476967587)) (node (lf 56630687899719) (lf 109956934828104) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 138004682506272) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 8560027923010472411158) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 900814489246040108) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1026943867054456916) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835801273) (lf 138002266783818) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570256915) (lf 1026926274868150283) (lf 1071950180540301344) (lf 5570256915)) (node (lf 1466515) (lf 109959619084340) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 138001460928574) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 7010429355525432049672) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305586188) (lf 1008926169741606923) (lf 999917875672891430) (lf 1279039888305586188)) (node (lf 12953575599) (lf 981886980462428218) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 1130491477332590612) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 855785093397463048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1071964472849498124) (lf 1597587)) (node (lf 125905692565637) (lf 1116978477548601372) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 9150566955237920948296) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 134706147655716) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 9060401204) (lf 7305793441184017317910) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1116987273641623596) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1026940568519524438) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 138004682752062) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 109960491614280) (lf 1044953871544025120) (lf 1237015)) (node (lf 12819161239) (lf 7114244148) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451415) (lf 1103478674856214536) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8191029983444245594120) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 891813893100847152) (lf 6375612447)) (node (lf 106115557171377) (lf 8486403099391829803072) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 1103472078725873686) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 972888579313844232) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 9060401163) (lf 828753600833699860) (lf 11074084997)) (node (lf 3288653833) (lf 9150611967044938924060) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 1026932871938080844) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 1103503965637296166) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 900822184887795723) (lf 891800691847462938) (lf 1433739)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 136347898544214) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 1103503968053215306) (lf 3162371) (lf 3162371))) (node (node (lf 14564139159) (lf 112157300195339) (lf 1071953479343669284) (lf 14564139159)) (node (lf 32439015923739) (lf 125352782102580) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490593) (lf 1130531058946473992) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 972865489569316872) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732817) (lf 126453166358630) (lf 891817192172601406) (lf 35736342732817)) (node (lf 13624713411) (lf 1116998268757901376) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 138004682424342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1008892084880637959) (lf 972886381095862292) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 7379535393577343860780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 1130507971886301232) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 108863999754266) (lf 3288604689)) (node (lf 532529) (lf 105558888153140) (lf 532529) (lf 532529)) (node (lf 65426780905495) (lf 1026943868799320160) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 630578716367486984) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320413320) (lf 8456405003) (lf 828759099599880230) (lf 972878685320413320)) (node (lf 12953559197) (lf 900822187169611834) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1130496974353940492) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 7305658325498614562824) (lf 3473723) (lf 3473723))) (node (node (lf 15100813469) (lf 774704906270769180) (lf 127557845844072) (lf 15100813469)) (node (lf 97926681115941660810297348) (lf 8486511185782886891584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 860233) (lf 138004279394330) (lf 860233) (lf 860233)) (node (lf 3539301) (lf 909804095509053452) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 8560081960708442816524) (lf 1138821)) (node (lf 12013854883) (lf 864776898818342940) (lf 1044957173837004894) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 109958277005384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902862) (lf 1103478676735262756) (lf 16040902862) (lf 16040902862))) (node (node (lf 112709673787525) (lf 1035922481624170540) (lf 1071950179869212694) (lf 112709673787525)) (node (lf 1351106279510409228) (lf 9150485875051465343020) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062970472097464516) (lf 123153758814292) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9187586568371679461560) (lf 138003608961118) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161207443) (lf 105560230330379) (lf 118759605141536) (lf 14161207443)) (node (lf 1387172460461703188) (lf 1117004865827602484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1126020867820241098) (lf 1130484879457419272) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227927) (lf 972858892499451912) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 1117012562409111563) (lf 828759099868315690) (lf 103914386137229)) (node (lf 864796144299262110) (lf 8486511182484352008250) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041038983332) (lf 1103475377126588436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 118759604944904) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3441021) (lf 999917873928060940) (lf 872488965)) (node (lf 125355399856260) (lf 1035913683047989276) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 1008916274808094792) (lf 57729259986953) (lf 57729259986953)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 125351036878859) (lf 972886381230080022) (lf 253963)) (node (lf 8707709976289488486540) (lf 1026915279752052780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 1026943867054456918) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 1103509465208782916) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 1026930672914726923) (lf 7305658340891777351716) (lf 10256777031044682629126)) (node (lf 1107989974287270054) (lf 1026940568519524404) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 101164196773896) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 1035953267949748324) (lf 130854233178160) (lf 4228112407)) (node (lf 141300197630113) (lf 918839882737614912) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 1130500273559961622) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8560289124092278980616) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 85765396856843) (lf 8191120062033862934548) (lf 13221601413)) (node (lf 7046832165) (lf 85770363551772) (lf 7046832165) (lf 7046832165)) (node (lf 972888033719779464) (lf 981896874993303628) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 138004682555430) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 102260353220619) (lf 101166210138138) (lf 1695879)) (node (lf 16040452267) (lf 1035922479409578028) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 9150593986731289870426) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 122060287156318) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 9060401236) (lf 909828290805055524) (lf 12416360585)) (node (lf 1414162721943142426) (lf 8456585268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9445746397716005191840) (lf 1103463281961631756) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391789) (lf 6272631650169745866760) (lf 3391789) (lf 3391789))) (node (node (lf 10625756950164884652048) (lf 8456585227) (lf 909834889216999492) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 137999715434522) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 8191020978444014092300) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 1035913685262712860) (lf 1044953870738718740) (lf 900799099506311300)) (node (lf 102816082665643) (lf 7379562415175108132908) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1117004866230616140) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 900825487650652224) (lf 891820483057057818) (lf 10805715085)) (node (lf 864788446912544912) (lf 105560230330420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 1117015860944126048) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 6272523563778688778248) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 123151745466379) (lf 855785095410728998) (lf 50031738707987)) (node (lf 35738356244527) (lf 8265060181606887161914) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139018789) (lf 138001058463756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 8560036922513145774088) (lf 3244351) (lf 3244351))) (node (node (lf 12953329809) (lf 85769020932124) (lf 972886383914434622) (lf 12953329809)) (node (lf 125907840344261) (lf 9150611986836148224064) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 1130496975696117792) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 1071944681639903244) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 891813890684928012) (lf 1138823)) (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1008916274136924232) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 1103490771363348516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 94567060717612) (lf 1071953478404145174) (lf 95118293049477)) (node (lf 130304007577771) (lf 8412634126500250615852) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 125352782102612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105595) (lf 16443621560) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 105562176995392) (lf 972885282389524512) (lf 46732801187861)) (node (lf 12819308711) (lf 125351037141044) (lf 12819308711) (lf 12819308711)) (node (lf 14832853149) (lf 1103469878763061256) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 6051207670890045292552) (lf 3195163) (lf 3195163))) (node (node (lf 990895282853224596) (lf 1026943867054456839) (lf 8560081977201117233194) (lf 990895282853224596)) (node (lf 175926223028256) (lf 9150611983537613340730) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 1103489670777962516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 8191210127429340741640) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 7231844334202947633172) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 981870487788011548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028745) (lf 9150611991234194735176) (lf 7047028745) (lf 7047028745)) (node (lf 2007267) (lf 1130507971215212582) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 7113965579) (lf 999917874599149590) (lf 647215)) (node (lf 3288719403) (lf 94566456410156) (lf 3288719403) (lf 3288719403)) (node (lf 794703) (lf 1035953265466703958) (lf 794703) (lf 794703)) (node (lf 210015244697694) (lf 1130514570432561222) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10134659209) (lf 1117002667811340360) (lf 828755800930730020) (lf 10134659209)) (node (lf 1107989973884518550) (lf 1026943867054456884) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160269275294) (lf 1103490769484300296) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 118756382818312) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1117018060974129252) (lf 972886382974910512) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 8486421113790339317824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 1130507970141470742) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 666609712409772044) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 900805692213133323) (lf 882806691967041556) (lf 1105927)) (node (lf 1333122667527847972) (lf 918828887084269612) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1044953874296242312) (lf 1117004865827684428) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 958565) (lf 1130507971483648042) (lf 958565) (lf 958565))) (node (node (lf 7600842271574581133446) (lf 1008908580172857402) (lf 101166478606362) (lf 7600842271574581133446)) (node (lf 1450033) (lf 94566456573996) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304900) (lf 1026940570264436826) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293443) (lf 16443621592) (lf 3293443) (lf 3293443))) (node (node (lf 14563942537) (lf 125351037141003) (lf 130854233079844) (lf 14563942537)) (node (lf 1126004373065261234) (lf 8043645209526441345082) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1859683) (lf 137998104739852) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7305649318299359805448) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516209168) (lf 774704901304713244) (lf 130855038550084) (lf 10625756967207516209168)) (node (lf 8338874188302428700867) (lf 105561572687936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274569) (lf 16845832218) (lf 7047274569) (lf 7047274569)) (node (lf 3440993) (lf 7453160222693544607756) (lf 3440993) (lf 3440993)))) (node (node (node (lf 352267) (lf 85770967695388) (lf 855766396733440022) (lf 352267)) (node (lf 783720904639398026) (lf 8265006130714777223212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 7114244180) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583272) (lf 1130531061630828592) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 105558753935371) (lf 828752502127362080) (lf 11879587985)) (node (lf 105564995960976) (lf 109956800512052) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 1035953267077333092) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7305541231908302716936) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 7114244107) (lf 118759605190694) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1116994970223018042) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604255219358924836) (lf 134704671064076) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375425) (lf 7305676339897124077576) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 8043618171436002656284) (lf 972886384317087812) (lf 1335331)) (node (lf 1026932878649893058) (lf 918844280784126024) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117020816129425608) (lf 1130507970812559392) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 6272640659568023879692) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 7453232280287582666764) (lf 155659)) (node (lf 3422871587) (lf 864776895999770652) (lf 8560199086184591867974) (lf 3422871587)) (node (lf 1026932878649892996) (lf 918844282260521032) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 199018786078762) (lf 999887086058979360) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1155085) (lf 900814492534374444) (lf 1071944682310991894) (lf 1155085)) (node (lf 26941055131685) (lf 864785694911365164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 119853881704532) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 141303956185305) (lf 134703329247300) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 7305658338692754096160) (lf 1812127763)) (node (lf 3557187603) (lf 1035937872303685684) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224209946) (lf 126452293779558) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 6124985639985762959368) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 8456421387) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 12953575611) (lf 102263037804602) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 138004682342412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 972874285662470152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3506553) (lf 130854232883212) (lf 1335435)) (node (lf 6778429477) (lf 9150503880653881835548) (lf 6778429477) (lf 6778429477)) (node (lf 1035941177349128326) (lf 109959619199048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958563) (lf 1103503965503078436) (lf 958563) (lf 958563))) (node (node (lf 7526974222789667537028) (lf 109955995041803) (lf 130854232965142) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1026915279752036396) (lf 103915728511117) (lf 103915728511117)) (node (lf 778319) (lf 8456585300) (lf 778319) (lf 778319)) (node (lf 2105581) (lf 138003206357054) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 109956934729735) (lf 8191246169420499304480) (lf 10537312403)) (node (lf 12819259559) (lf 123151745466420) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 1130494775062216712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 7305586267904576503816) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 123152416636939) (lf 1071978768514138154) (lf 2214846491)) (node (lf 106115691389105) (lf 900825484228100160) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 138004682407956) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 8191246156226359771144) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 7305649324896429572116) (lf 4630814725)) (node (lf 3288653861) (lf 1008892085552283676) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125705) (lf 109959619362888) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 8456142859) (lf 765699900402040858) (lf 1433745)) (node (lf 4228243495) (lf 8412724198492798189612) (lf 4228243495) (lf 4228243495)) (node (lf 794697) (lf 126452293746774) (lf 794697) (lf 794697)) (node (lf 17249018049) (lf 1130531063107223622) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942551) (lf 1008918473160097803) (lf 7453277329477995986980) (lf 14563942551)) (node (lf 1531963) (lf 1035953265466703924) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 1103503963624030216) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424553) (lf 828750301493461000) (lf 3424553) (lf 3424553))) (node (node (lf 999903581619609750) (lf 1117019160485757030) (lf 130856380661808) (lf 999903581619609750)) (node (lf 5033730115) (lf 1026926274868314176) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 1130525562327777302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490135) (lf 6493920523659648335884) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 85767678558219) (lf 7305793440084505690132) (lf 1122439)) (node (lf 58827831877675) (lf 94565113954348) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1008918473831350348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 102263910383674) (lf 891809487940616218) (lf 2214731785)) (node (lf 401453) (lf 1116994970222805044) (lf 401453) (lf 401453)) (node (lf 47834326425623) (lf 1117012562812010586) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 138004683096168) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320429716) (lf 136347495596043) (lf 1071984265669705764) (lf 972878685320429716)) (node (lf 12685107373) (lf 900822185827434554) (lf 12685107373) (lf 12685107373)) (node (lf 7181459491) (lf 1103473177566429196) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 6494001586253917896712) (lf 3522869) (lf 3522869))) (node (node (lf 15100813471) (lf 8412490002516081475612) (lf 130855172767814) (lf 15100813471)) (node (lf 55531042086981) (lf 9150566950839874437184) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258185) (lf 138002265882650) (lf 7047258185) (lf 7047258185)) (node (lf 3424613) (lf 101164465209356) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3539313) (lf 8560054939110678544396) (lf 548899)) (node (lf 12013838499) (lf 8486367050803601473564) (lf 8560289158177139441734) (lf 12013838499)) (node (lf 56630687883331) (lf 1008916274136907848) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906676909) (lf 1103473179177041956) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 828753600967917590) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 8265042159511796252716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849485) (lf 1035951066443415636) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445854497302812360920) (lf 16443441336) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 1026926277485690944) (lf 1071953479075233824) (lf 12013707411)) (node (lf 12550824099) (lf 112155823800372) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 138001997799494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 7231790284410349322248) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 1026940568519524363) (lf 130856380579878) (lf 88521223348365)) (node (lf 12953575583) (lf 9150566947541339553850) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 1103472078591655956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 882806691161735176) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3375485) (lf 972886380558991372) (lf 1597603)) (node (lf 94569074278532) (lf 85770363371548) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 981894678385999944) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 138004682539044) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 5771788299) (lf 7453367393773962166294) (lf 139275)) (node (lf 6936768500368374268044) (lf 94566456393772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1035947767908483158) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 1130512371275055172) (lf 2007261) (lf 2007261))) (node (node (lf 1252017190627065862) (lf 981894675969933323) (lf 130856380530720) (lf 1252017190627065862)) (node (lf 16577454231) (lf 136347495612468) (lf 16577454231) (lf 16577454231)) (node (lf 69825364418639) (lf 1130500272620437512) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 8559964864919107715080) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 123154363039840) (lf 118759605272624) (lf 2080595991)) (node (lf 106115557105825) (lf 900825485704495168) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 1130493676490096662) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 8191264170624869285896) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 136348502523915) (lf 7305658332095684329492) (lf 13221568645)) (node (lf 7046832167) (lf 1035913683316555804) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 112157300260940) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 918836583665713163) (lf 792723697592205338) (lf 1695883)) (node (lf 16040468655) (lf 1008900882987483180) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 1130525565817438282) (lf 3187075) (lf 3187075))) (node (node (lf 10805747849) (lf 1117004865827602439) (lf 855785095276511268) (lf 10805747849)) (node (lf 1414164371814629418) (lf 126450951569460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345441441) (lf 134706147426312) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260715) (lf 8191075019440519381000) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 136348502524010) (lf 118760007991358) (lf 53330676293661)) (node (lf 14161584323) (lf 105561572671552) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 134700912082970) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 7305577262904345001996) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 1008892087498440732) (lf 8560181044298291658772) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8043618180232095678508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 1103489672657010736) (lf 8523800679) (lf 8523800679))) (node (node (lf 270353) (lf 1116994971498381370) (lf 111063023042586) (lf 270353)) (node (lf 401425) (lf 981890277923356724) (lf 401425) (lf 401425)) (node (lf 12618104422856248672326) (lf 1035951066711900256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 5903588682303826657288) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 119855827861590) (lf 7305703377987562766374) (lf 32437673631771)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103478675124649996) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7453232278088559411208) (lf 3506491) (lf 3506491))) (node (node (lf 106113677893777) (lf 900805692213329948) (lf 15973679288) (lf 106113677893777)) (node (lf 112713432342723) (lf 1008911876761583680) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032777) (lf 16846274586) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 130851279159308) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1071953477733056524) (lf 1204357)) (node (lf 15235080355) (lf 7527172387765978988572) (lf 130856783642718) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1117002666804412488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040902830) (lf 1130500274499485732) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293082253) (lf 94565113888779) (lf 828759098526138390) (lf 95118293082253)) (node (lf 97318390292645) (lf 900814491930394668) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1035953265466703956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056411) (lf 134705745166440) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 1044936279357980704) (lf 1220629)) (node (lf 11363716796102272647188) (lf 5772050484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126021967331868874) (lf 675614718748180488) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277079) (lf 8559955857719852957704) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 1117012563684425818) (lf 7010555475006696325162) (lf 121506572181645)) (node (lf 1581121) (lf 1008908578226700346) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 999900281473581064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 8559964871516177481748) (lf 1409359877)) (node (lf 1026915284114751620) (lf 85769021210652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 13651122103079349665842) (lf 101166210785318) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385035) (lf 125353654517812) (lf 8560181045397803286550) (lf 385035)) (node (lf 8707709974640019669132) (lf 1035922479141011500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1035951066443415638) (lf 16040714439) (lf 16040714439)) (node (lf 1810621) (lf 1130531062973005892) (lf 1810621) (lf 1810621))) (node (node (lf 1237139) (lf 1035937874518523976) (lf 8560036937906308562980) (lf 1237139)) (node (lf 1107989974287270038) (lf 1035947767908483124) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123160269373646) (lf 1130507969201946632) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293473) (lf 882780298318921736) (lf 3293473) (lf 3293473))) (node (node (lf 6375596055) (lf 125353386131556) (lf 8560145030894435418160) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 918839882871832640) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 134702523662358) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 1071978766232436744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 1071950179734994964) (lf 11074183301)) (node (lf 7046733833) (lf 1116978477951549468) (lf 7046733833) (lf 7046733833)) (node (lf 1044945627757707400) (lf 1008918473160179788) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056518695862450) (lf 1103478677137915946) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433759) (lf 981886979388424203) (lf 891803990382395418) (lf 1433759)) (node (lf 12819226791) (lf 9150620983040286703660) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1008926171754922074) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 134705074339934) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 5772050443) (lf 118759605174308) (lf 14563844233)) (node (lf 105016045559979) (lf 136347898544180) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214564941984) (lf 1130484879725854732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457325) (lf 6493992579054663139336) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225564) (lf 136348502573176) (lf 118760410644548) (lf 10625756967207516225564)) (node (lf 15235342531) (lf 1035933474257289280) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 137999849668634) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 85769020735499) (lf 130856380432404) (lf 1138699)) (node (lf 102815948431523) (lf 7527136367765052981292) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300426) (lf 123151745466452) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040055) (lf 134704671359024) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 918839882200645643) (lf 1044943972181000218) (lf 11879456909)) (node (lf 105564995961004) (lf 1116998268757737524) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950553) (lf 123153758896224) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 6493884492663606050824) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 125353386082390) (lf 882806693175001126) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 9150503897146556252218) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134604255219359170628) (lf 1130507969470382092) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277119) (lf 1071947979906400264) (lf 3277119) (lf 3277119))) (node (node (lf 15100813457) (lf 1116978477548339228) (lf 8560181067388035842110) (lf 15100813457)) (node (lf 112713432342661) (lf 9150620994035402981440) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835899593) (lf 1130500274231050272) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 6493992581253686394892) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 909828289194442764) (lf 1204359)) (node (lf 1351717) (lf 900805695837372444) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 1026930672914841672) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407076245678) (lf 1130512369127571492) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 94566456066059) (lf 855785094336987158) (lf 112710479093893)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 126450951569492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056429) (lf 16846274744) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 105561572507659) (lf 8191237162221244547104) (lf 46732801122309)) (node (lf 12819308695) (lf 7114227764) (lf 12819308695) (lf 12819308695)) (node (lf 15101305037) (lf 1130491476527284232) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 6124994647185017716744) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853224588) (lf 1026943869403299936) (lf 1044936280029069354) (lf 990895282853224588)) (node (lf 1441187619047604256) (lf 9150620990736868098106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400238713586335814) (lf 1103492969312894996) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3162443) (lf 7305793433487435923464) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8191075026037589147668) (lf 2483134469)) (node (lf 11745419427) (lf 9150566931048665137180) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125765) (lf 1026930674659786824) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007251) (lf 1103489671985922086) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 136348502523956) (lf 1044953870872936470) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8265123224305089069100) (lf 3288719399) (lf 3288719399)) (node (lf 6510190665) (lf 125351439925334) (lf 6510190665) (lf 6510190665)) (node (lf 210015244697662) (lf 134704671539270) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416376981) (lf 109960223506504) (lf 8560054952304818077732) (lf 12416376981)) (node (lf 1581241) (lf 1035951066443415604) (lf 1581241) (lf 1581241)) (node (lf 122610177917086) (lf 1130512367248523272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 130851010723848) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 1117018061242564708) (lf 8560181059691454447664) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 918839884214009920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 5903624713299868942348) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 891813891221798932) (lf 73735)) (node (lf 1333122666856742920) (lf 94563637559340) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 1130512369530224682) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 118758664650778) (lf 1187857)) (node (lf 4362477615) (lf 1116987274044571692) (lf 4362477615) (lf 4362477615)) (node (lf 1531287650685304852) (lf 1035947768177016922) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3318163) (lf 16846274776) (lf 3318163) (lf 3318163))) (node (node (lf 14564139169) (lf 126450682986507) (lf 8560172045895129923620) (lf 14564139169)) (node (lf 1126004373065261226) (lf 8265006138411358617658) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6913040483) (lf 1103469879031496716) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 972867688592605192) (lf 3391797) (lf 3391797))) (node (node (lf 10805829789) (lf 7084324429206577840156) (lf 909835988728627270) (lf 10805829789)) (node (lf 1613893) (lf 8265123235300205346880) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 138001460477978) (lf 8121032805) (lf 8121032805)) (node (lf 3490145) (lf 8559964867118130970636) (lf 3490145) (lf 3490145)))) (node (node (node (lf 614411) (lf 85770362912779) (lf 1044917583901573142) (lf 614411)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5167996997) (lf 136347495612500) (lf 5167996997) (lf 5167996997)) (node (lf 1693419988264583272) (lf 130853695823920) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 792721505079361672) (lf 105558888153095) (lf 7305649331493499338784) (lf 792721505079361672)) (node (lf 105564995944592) (lf 109956934729780) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 1117018059967381604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 972854494452875272) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 136348502523990) (lf 999900283486847014) (lf 1286173)) (node (lf 69823216705583) (lf 981886979388653626) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474425541) (lf 1103503963892465676) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 1071950178929688584) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 8264979100320919928860) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 918844288368394372) (lf 918844280918343752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 1103489671583268896) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 6494001588452941152268) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p33765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec96a92d1017e04bc38887130d9e1b4c397871d03aa05e40bb852904d22952970c23925ee0b3434c92e107294bee416871ca5f3361c11c92f725ce383407192d5059a01e414286990d2e0a5c1418e2f005e00fc6f78183011a1bd4367871b25f20e5406c81c5038211ec7718dcd1da6041c27f8178a5f308e497092f78d461a7c34c82b50572020c16992f2a5cb08e4351869f0d32030406280c7072a0bcc97282b525eb0ae4979c20d05054b9611c8699018a031c1ca82f31d061a8c34e80f501e64b941e052f188fa1a5c93b848d1d963aec1e2842b25da3b8c977c4b10a7d1e4e4158792a5db129403281b3017e1bf438086cf0dae1eac3cb84cb0a4e104a975c71d25d320b437f52e7837a1a6416683ab072908e611c8e9ea5bf1cbc0ea52d1820e018496f489d8d461a7434c889ca59f1a641ca80dd072e12840e980bf25a21cba966d2cd030602046c352b58c9e190c034806b067108e634c92b5075208e474183a7072a031417a43a98d3206f41d4839484731d047348239050e38bc1448d87259e4b966a8831d25c7093472a52df8dfa1bfc38086cf0da61b5c397871d0e2a07540bc852702614b3e02980810d461a8407980a502aa067295ac0c7019a1d047348239059a3a0c1438e2f0512361c02980a505ae395495a824d02aa354239fc71710061cfa95ac6a30d4206740ad824d1aa12236388888b90561baa371c82d0e1508e611c8e9f074e3a0c37182311c5e091c18e8e54847308e434c888b072908e611c92df2569222e37182d7059a39547418247046238ba11cc697111a222c11c87411cd203140e281c1037a3b8c6e68def020e4b3c76992771d9613ac55852b58d2e07140e08ee31b9a37bc27f8ed324ee4ad476552e1874e3a7a95ac4eb15791d0634c808325691b7e36f8740a5bf1a8434e81c5037a3b8c29685290aae2aca96ec8410ff320cc3fc52db859a4b6607b82f8a5af1d0405f86df0e094ad6169827e847337bc0d792b4846308c400c8238a5ab069c6f752d38a7e3b8a95ad2b51b994b4641586fca59f37bc70692cd257601ec34c869709fe2b04537826902f21c7436986ff01de02fa966c17f0302060c6d38d872583014405252bb8d2e12b42558ad99d9649dc76946e980ce2b62371c6e30d3a190c31d86e906861a42374c6e31dbe1a3474f46e39dbe0dcc95d85cf0dc62b7c37484510be6354474f8ad7063a19bc72a86bf049a2114405c6230dcb1b9440546e9a5761b8c2e78a9515be1a8434e837325823a0c31182cd05f2201407e86e9107a131c3618acd0a4a155a960c2ed150a0cfc74f4ad98d461a7434c8ad88dc7173c1b992cb0dc619b455e4ad980ea05840ae80c5113b031c07d83c107291b8e2e78edf0cfa20843718809103a1ba41b992cb259a2a5c44e862305ba130455092cf15b20bb454392c11aa210cc1268ecb0b663952960c6a30d3a1a5c3258643258249dc2e6831d02ba0f02960c6a10d3e125424d83fb25814b3e3f78a9715ba158c2cf840d15794b3656e85cf08a217cc6a88ad90cd6158c33e881d10421ba437187ef101216841268622a59719a435f92c9a44a19f295dd2bb0bd63b9a95dc64b0c761a7c2c68ee70c864aec54a85dd15ae4adc2e252bb91361a5c5618adb07ea0fc495d52c780da0f2c21152c5803600bc11752c38a5a2aea960c0f300e94afe35f92bd907a1ba4417c82f0d354aee54f847908c63b4a95cc0fb05f1489e3349226a56f0c7474f52b5863e3a7a94dc0d90729085e94d8768842b085410b8656a50b0db429192848dcf1b9c41352b38132127a958c6690d811d7e419875ea55f2084371878107351a0634086e3106a196c34d46818cda196c4108680a55b197c26784dea55719cc20684eea55307141ca92a781b614f2952c6772547198c36383410d254a863c2839ca53f1ba43be47dd8a8a197c26787dd0f72137a94ec2ed248d4a6e41f875ca4cb0c543b0c69b24ca1d8294cc65b0d014a5e206920c902b205431b47b990461ee23e4c7c9107e1c8a94ac7b5252720fc3e452918c6e1f344118814a51f13bc946c7b50f8320fc3e0528b8d320d741af830f04f94a264118760a50f148c04c81f1033d4a160f78099033d4a0e1b686b8a5030b4413e527f9042208c3ee527d8cbe133c26e527b802e00b41ff420f841e0834939527986ba49cc041820d05a609f2924c3d3249149de04284af07a611ea93ac4311f490d8634c836706c149ce34c83608ee720ac3b9527186d61ae220fc06d083d49be3cc926d90061c5a2d7c5a50b5e195a935c0cf01aa00c2934c65d0afa499e34d87e724cb208c41a4211841e084432b526380da12bc20f52618972037292fc51f0935497633a8694a4b700b409552598a3e127a92bc2fd24ab035c0fd525380ce03ec03a525180ce113c03a524f81fa49361d882fca4970b3c30e5249810a12bc23945399a8613fc6a445378a72036429b52478d360e6c41888330efd4916291836f0d71490e29186b8a483118c91fc503247b1a6c3e4923b907e20ba91cc2d504fd09ee109827aa46f118c30452358cb619fc2bc9233903e1f9641987e4a4630a3c917c69b0eae203441b522d8a3e1ae2915c4630a1148a632d86690b92173c913c67f0d7e489640e9223907e20f2910c65b0cda1a0290fc527243b134c281521b85d20a3a33ec65b0cf9) (ReplayFast.packedGroup 6 0x3aec21792eca6234c4476753bb89d2139491d5361a7764d829e4c64f0c8607140e1833c902720cc4098636a78f0dcc19e53c5840a0d2c9e1c28504d94f062968b5aa7774eec06c80d7277f186c36753bd87960ffa9ddc12d25a14ee61a58380a76f03649dac0d70c354ece083807b02ee4ec634b871d105a1cc49b381d4a75f165c30f53ad9cd24e1c71753ab858a0af473653a98c363b8a9d3c0d901ae12a47618ee3274316fc30f443b80be00ec21d80709c3f16fc9d08e1f04ae3b1a9d2c59704894d8606c80d726c14e8e1cb82fca743036406b85ad0c3d4e7e1cb939d850a0bd2979d37f26061c7a974c011017e4ba436847518fae1d4270bc6991c2e396404192f2a7374e6c6f75387841a4e1a9cdc34b1cd11e3e40d878ea733083415a53978ef61e729cac3a705f94e4e0408699053609fa9c8c2cf0c354c9e99380bea71f014c14f820d045d4e3637f80bea5d70d2c05f92eb02ed1c2e01b805f01ce0604038870b02414e2e72c834b1cd94e260419368a70f1a64041829705014e1602b934ea7070d2c0bb4d9780be03849c14d91806a00dc6c88d57265a365a9c1c08d00e24e0637786f8a6ff041c097537d89a6149c282537b8a4e33b29bcc61b1d054dde06b8dd4a6eb01f4136535f8cb64d7a9b9c2cd05614dc617283a0a6df0de41cd53698d324da29a4c8410ed720cc3b5533580be039c0d481d3025e37a698187329bab031417e4da98d421a5c34e8d8b8ab614da508c0f726c927d607e82fc8df71dec37d46db9bd21b6c6c581591bb91b6e6ee86db0ed3057c6f4474f85960bf236dcddd1ba21b6c0d58dab063e377a36dd3351bb61a8c3508117033a377419f87691b1a4cb46ea80f7010227d46ef8a1106460b2c6d486db05ea01849a48dd925ca0a1438b82c50402200c3a74a119bba375c96882490292346a4fad3351bb61a8c3508117033a377419f87691b1a4cb46ea80f7063a0c7c1668dd71b520bd403181ff26920a1414d87171bb24b9440182c30e9f1d3c13747698d3227d45088a5514020c0c1bc8768a66b1a8c3508117033a37446ee833f0d324dbc4fa8a1114020e6499a8ddf048e0c746eb536f9bba0cfc1768af5023a2f2a996c08101ee0a8c996536d83f2156a9b5c8210f014da610982d105054d9e2a08536a6cb0a8c17c467f8cfe4d8e34d881f106620c23a4c80d0e914d8630d8dcc8dcf1b9c3de527fa4fe15129afc6690cfd4d7642087cb90661f2a9adc2ed0735208641188208e0b1c1405f5359867e0eea9a6c7c70fc2211a3dbc8330f6d4c1e330830306294b46327864306794a7e1d38ddc8ed30d441cd929f0ed14b0e338852b0d814ac618183129b734d246d44abd81ea4b4241ec83f107a4ac2385c70b105a1bb2175c2eb0d9d227606280f911390bae9a682dd0d46193c321869d0d320b6c175839507822af419c8e3b049a050c69945398a72346a55ec2db269a0dcc19686170b7e16b45438db91d2a4b0c9838abca5872a1c74a86430c761a743488697262a4b0c56153158bd64b2a543c4b90c350bae16d934d0e820b74351869d01b206940e081c5037a187c97283c1262a16fc5438e8b1d2a12b416f82eb1b7237749abc4eb020e4c02543c697150e29ec53c852d1d294d5615e82bf1c614c360308e671cbe4c340db888aa6a703cc992535185b6186a9a6d34d0d9d4d3e105822ea583031406592c09b1b36349a78d57030235729a7c1870306362a6c6cd8d1ba206146b0533d8d324cf299ac66126694d3616d8699267a0b6c9a5c0d90c354cf619f8394a66b0c0c99e4daba66a36a40d38daaa69304bc08381031b154d1e34b8e6124ee397a9a2c81b0e794d0e123824d1a454d0639986ef90361bba987c6971a8649dc69f46d78dae4c3a99fc061025d4c0603080bf260204d299ec313042e0d4299dc83f0ed14ce607680e91a3d4cde0ad8d2aa66b06a40d78dd08def20b437b523b8c6e1a6c91d8810a6674af436053318cb64af4958532fa4461f8a996c05301494cae0f983c0a65312d498953278dfa20ac37a5325810201240525323827a0672990c6a30d42012402581a08dc31e7405f86e10e0d4c7e38080bea63b02fc20a87012637206c3cb531980c601947215317863e3a5298ac64f0c860ce220cc3c909d61062989c6970a7d4c4693b8ec2a61f1c54097530d820e3762985cde324ee379a984c1070da54c1e2758e8aa60b4c0405f46d38da602fa981c81b0e294c0638a881b0e011b4e3698702a5ff06bc0d98dc6a5cb01ec03e8dd8a5a302040c792c08e2320ac38852b781de37da445c4eb02691c8640187208db71a6410982828d9f4adc11cc2391c5e1b3c9728e550492092c6a88ee700ce012403a84511dbd1b4e36d8717025d08e63678239053e0a8c7348e8300fa0af436981a5038a07040de8ee31b9a37bc70692bb00c203b405f92b71caa03b41268d511d3e4bfc968473b91161cea97fc15b02aa38340c08da68da71b3c11c82a31d061b4c6a8824d256e395297ec1af025d4be601b8da68da71b4c706815b1d3d4b862f982348da71b4c6a88e9f02c23b7a369c6d305ae3954367823905464b561268e828da70724367823905461a8c34e8699072a0cfc1e046cf8d9e032c97046cf9b0e08e497b92e71c1a038c03c86a30d424be473492e1038a07047718dcd1bde067c0c1810700c2)) (q (ReplayFast.packedGroup 6 0x4da4714417582ea0b6416782bb01b6033427f8697075249dc23b847b08fa0f0c9768e43049a39ca1d4ce75049a391a0bac61b02ea2de41d484ff036601ec350869d0d32128425b84b31d7a3a8c9d88d89170e03ac08384eb0a524c045c082bd0aae4b9c73a43a989fe186c34c80cf09660ea47304b79a7aa37041628e1309fe06cc0ba807b00be362408380eb094e02fc37e86ff0e0220ac416881b0f561c743a6879702ee186c25380eb019e035406484b71d7a10cc6bd8b7904d9370627f86971b82371c04284b3004611ea535c28914d5384e03481751b8e0b149ea861b00f613fc07581b300be129c05f870110361e5c37f882d0e9a1c7437e882b0f561bac03480cf019212dc75e84331af609b45bc81771b9b000c0384d7b80be07f40078205082a4e947234b7982fe1a8434f828516f20294055805509292de625386a10d3e1a6424d8d7b01162de429484ca9b8f13fc6e093b31c264d1a6e0c6991cc2020c1d4d3691b9905d60b9817527be37041d482db27c63aa21d4cdc70dae1a649f18ea9072a0e5c99a8e0907523a5270fc02301b937066e0807b0d2e4f4c04284b308ee11ec23e83c327ca0aec16d8e1f27b54f969ea93d39b8213fc9ef817502e61b5c34c8d891d460b6c1ca8397266a380c1d48e8c9b8313fc34b869906963704010801d0046034c06a828327a54f7e9ef93e3262e3aa29f1c6990696399c041936905aa38a61418e4f041a092471453df80d237049f193db05b64f7a9f1c4ff00d2370434b93b1010a12cc23b847b08fa0f0c9ef82bb25d94f7e27f93b127ab12cc30d53b19d460c7c7464dc189fe1a641a593b12786020c9b482d5050608346e093b38d32020c16a8283005e1a5c259847a9b83370472353b18696384e27f86d70d421a5c34f8e13274f1a64730808326d20b546e6536185aa186a709c085096611dc23d847d005e0f0c1e6849f1c264bb603d8e1f81d610cc9764e138d320aec16080dd050603dc72c4dcd8506391c1068dc18492388a36bc0eb0dad36be77184eb1b991dd62758b7e8daf4d8406c80d71c261b5c6f193a11bdd1b5e709936127124b940d280d901ae017c36b8e1f037606f40df8daf0eea02fc37f882d0e3a37049d08e6925e737349798eac9b83370472f8ea125e7041c1a5817c9c3f4edc70f81c3038a1b5c9b0938925ca069402f93a71b9a3ab4083834b25e605f29d3d3b726c24e0e9c48e689c3f4d8470f93b701ae036470986cf1b5d387e9db93611c261dd436b938925ca069402f80bf0d9e1bfc416874d0e3a4b940d28e1f02f639a41a58eac9c3f06940628e691c1a3ab4966834b050a05f4005826c8daf384c36b81bf27bd36266e384ff1b851b5e7099361034a036406b93e3038a070c36b8e1f1b124e84756834b1b9a4ecc7064d8983860714709936127124b940d28e012762362270fd3891cbe4e847344daf9b5e0b1475093a11d5936be9c48e5d1cbe4e849ea4d899b82397c750810727051b5e36b93b71c26128c56c46d7a7c607149b093891c3e1b5c6acd3d51d591b5e9f18e1f26c24e2497281a500be02fc37f8701105a206c3a687151c1a05cc0bf81c30dae4d849c492e5034a017c0c0818326fe36246ac932d1b5d387e0bf8e130dae4d8406c80d70c3e4e8470081831af24cb470f477581b2035c34b861b25763b0c9d38774a7c7384c9efd3b71dc613fc56cc69715b14f6e34b8ea11d5249dc27f8ea2a7874d1c27f8e669c274edc3678e13276e3ab2960d2e5273605f40838dcc9c27035c36b83732582384c0dd864f0c86493c19b52c1a76e37ba709d36127124edc7348e1326c24e2497284a5034a017c9db93d5017e1bfc416874d0e3a1b5c06280d7069605dc005826d050a0be2709d2c126c24e2497284a5034a017c9db93d5017e1bfc416874d0e3a384c1a5817d001609b414293da9c2705fc9b0938925ca12940d2805f276e4f5405f86fd10561bac36b8df50866060c6b6932d1c2600e403852c1a6c24e2497293b727aa12940d2805f017e05cc36b870310061ddc9ef4daf9b6635646d792c104024f0a9f0c05f02614f7e9b0938927aa069406280d727460e029eec0c501ae0be29edd36127124b9425281a500be4edc9ea80bf0e06200c3bb86d7018a035c17a839707014e7e136939f07014f6600c8244970f1a5c34c8b91170e13fc9ebc4eb1b854f561628e68a7a711ec73053798dde1eba36bc6d701b2035c9bc4465858a0d2c006800f02fa119413946d781b2035c30d936127121b3c9e686d725ca069406c80cb00be1a5c7568def1c1a4e6c0dd81bf1b9a3b8c08392bb017e1bfc380882d10361c743cb817d09fe3b4c93b847b1d960f0c1e684eb082610bc75d4775a4ee3b3a36bc0d901ae186c36786d707323ab236bd36101b2035c30d86cf27124f34756936127124e6c6f781a500be3a7c19183811b9a1dd408386d6a7a31bf405f4a6b87320d2c53553cf86463a129e6d3ab058239729b0c0d901ae186c9b0530b8d2e12ac256930a9cfb39f42d58e72a7930d2c5c45361a6c207049e493cb9caa0b1c75653c981d64d840dd81c12792035c06586991caa38347568ee3279639a4141820d049238ba9e5cdef00f6069402f92bb017e1bfc416874d0e3a036406280cb0d2e0d2c102826d050a4b340bb817b001a13fc769927708ee11ec765847d079a) (ReplayFast.packedGroup 6 0x4e240ba807b00be1a8434e81c90aae11ec05f837f0a863aa41628e6686ff1a5c34c8b8919ae334c134837f1cb911ee00782cb04e32e1c09fc70110361e5c37f882d0e3a2de46bd82711d45003e36b800f094212949898d90801f003c09f82cd277d003e00786cf027d003e09f92e70972043425b8699059a1b5c1ca83a7001e3a2a086c1b3034e3822007c13f0d320b3436b8395074e38ec09f84b30d320b3436b8395074e01ec00782c3170e3a341e48b790d320b3436b8395074e05d403d8795105a1e8423384811cb60e146ba400f80be02fc380881b0f2e1cf40868d7b001e08f2086c2cd170d042e086810b247504fe23d813f0dae1a5c9e1853e9b0f20b43d0447b88f6128425284a327222b6223dc13f0dae1a5c23d853e9af3020c16480dc88ef021423b447b827e12e49e5847b08664da223dc4b900f606c402f80bf0dfe20b438e86fd10561bac0ba8d7926fd04fe09f847b1b22361c9c88eac9b231a5c25384a32621361e23d9391279601ec0d8805f017e4dfc0d8807b02ea1bfc416871d1ad24bcc0a38ede9af30d2c5b4cdcd02f911ee09f847b1d4212dc756447b894204fc0ba807b00be06c423d93cb017e1bfc416874d0e3a06c403d8ad926fe119437f882d0f421c740d884a10192033c0ba807b15b24dfc233834b08fa11fc240817b1d76361c0bf8055014d11ee0d884a101b6033c03d8699096612dc75e8e43058e02fc37e86ff105620b437a871d0e9a1e8423d8467000a119472f838504fe35e4142809088f70b1c06480cf00f611f423f84811d5e35e41c280551cbe4f14054413f827e4e44756813f27224f2c252817500f61b5c02f86970c9e190c0d880bf0dfe20b438e8d9101fa2da4042847b00460374164931725812da6380881b0f2e12940ba8daf1af61bfc41687a1086601ec34b86991da639549bf84670b360d2c76f847f1dce2da42258eba9b5f0f247694d91a72235a634e86a10aae05d434b86991dc638349bf8543279104fe09f8ea91c7a06cc75680db094a05d403d805f09663a8c1e48d691aef2e1c5bc4d698f2a1e5c416881b0f421c0423380bf09020b0c37dcd77070a397209fc433094a0b7403d805f03621bec9e580bf0dfa20ac3758d691b5e04fc09d92f900e104fe02f86a30d42193c3218335027e01c40ce80391b2135a6380881b0f2e1bf441586eb086612943cec05f27b51bee0d884a500f6017c9f286fb27c602fc1638e4f09d636c40a38e4a8df712cc0d880db019e10cc252807b00be1a649f380bf058a0b1c9d38e3107920e1413f84131ad20a143ce84810df64bc29f3c05f0dfe1c04416881b0e3a1e5c1388412a7cb12cc0d884a502ea01ec02f86a10d2e1a7434f855727c602fc16282c7274e393c7188df3070a150c24d8d690902317a9f1c4b301b6129437f8701105a206c38e879704e22e1c6bd53df8c9e190c0a6833484e306c40ba807b001a0f240be834b274d05d60ba86970dae09c429f53db80e200142094dab834e36ac1968dfca7b31a5c9e9c08508f509c61388175278712e4756427181d609c2977c06b05960372138c69702ea1b5c9778270a76310e426553ad810a1a5c23d83cd004611dc34f82cb01ba03dc92c427182ea1b5c34b8271094214fa9d0c2d9274109c613881750dae1a5c9b4853ea74b0b2c30d4e7d849a094473e5369896a12e476542738192036c17c427182ea09cc13893679da64b5625c83a985b2186a138c1750dae1a5c9b4827084e74b5413983a8a5ab05d49d282cb04e22a1c769427180d64b54162807b0362017c05f870110361e5c37f882d0e9a1bf441587ab069605d436b86970d322de49b3859708fa118c24093d911ce09c429f8285019212e40548d86a74b05d41398ed3272712e49c84273a5aa0b1403d81b100be02fc37f882d0e9a1bf441587ab069605d436b869726ce118c139853f040a12e472a53678d2e10cc9b384caa6d3036c29f52d582ea38bc734808326d2395496a937f9cd2020c9b48e5504924eb2976c4a509463af295dc2c1058e38d2717c6970dae384e25c853e870b0b249c9417582ea3b8c0ba8ead02ea384c71781b300f60d2c07582c52576017c05f86fd0e021c0c415881b10061eac3cb87770d2e49dc76592bb25da0e1270fce1f08f54bb602f8433010a1a5c29685290826132c1e1847d08f138be0ba8e2f1d5b1b3c7564e2f9c26021434b8e2f01b60aec23b847b08fa0f0c9bf938925d94dfe717937f059205d49c1d2d51ca94dfe70980850d2e38bc06d847b078611dc23e82bb25db4bb49e14e2f82ea03ac9c1817506e64f2c70992bb036601ec02f80bf0dfa20ac37a8e2ea5e300d40484e2f810a01ec36b86970d3239a413f8283050a00bc10684791c5e11f497880390122361a9a3c33d262f051419a4e2981920bf2709c4ff02ea3b4a38bc24d1d1a0e9c73a417582ea1c5c2598e130c351c5e0ba87171c270b3c16c8dc79cf2093472747178e2e186a5bcc4a300be0f245bc4d7b80be2de621984148e2f05d476780cf096e3b0c6e38ea916f2399c38b931725fd1c5e21981751d9e0f24251805f1af63b3c25180eb00f6017c3cb87991036200c3808717017e0b0c727832d26fe36226e3c175096e3b0c21983c9019e128c075807b00be06c45bc8e67058a370605f870110361e5c6bdc415170f165c30b4b798d32))) (q (q (ReplayFast.packedGroup 6 0x193c321814906692da60078d271a46344c163803f090203943bbd32701211b5e36b82711ad237ba138c7771bbe4e4c1384777a7261e8236bc64f0c860cf45b486d71bde1ddc6c84da79d5237f435086970d3a155c2a18cd29aa31a8434e8d509b232e440a18ead1da61a5c29f86a10d3a3b8c27f8d518aae35423bbc6d71722050c36b92e516d22e446c893290eee3ab41a593190942032472a8e0d040a03bc05f86ff105a1c743a6826d050a4b340bb8105027a369a6c8ced30d3a1a842ab8ee309fe3ab46a8c6970d320d2c5c485431c192e460078d508daf1b5c07e82cf0c9e190c92683348daf1ddc5c88dd101de1b5c9c84b91a7222da43bb84b90dae35646c88b9101de38226c8c0ef1c052e461a5869d0d42155c27f8b909ab303bc6fe4b7f801e03bc68f4b69801e34ac0a58e628eef1ddc16282c31c791dde5b48e5c8daf12dc98c84a125ca02fc38087031036200c39e87770dae2dfc6ac4d7789fe3a526acc0c9170f0b3c17e4b7f872e12dc98c8b8727722dfc6eb4b87896e4c6471e8b7f859e081438bcb8704791b5e9ef8e6282eb07ac1e0400f82ea1b5c18e800f1bb91b5e5bf8175001e1b5c34c82cd253e0e520bac00f02ea377a23dc4a109524e84750417582ea11ec38b8d0f89660ea20bac1750e2d32c61cc81d282eb05d41d4847b88f62dfe0078ddb001e09346eb417588f605d256cd3ab279a39620bac00f097209c407584b70942036c6ed8de71bc60b040ba447b88f61c5e0078dee88f7003c6ef82cf0c3611ec25b871688f712cc23d8ad92712003c25c8271094203ac1678dd9058a05d256cc4b315b211ea5b4c2c71c612b6600784b904e2128407582cf1bae0b1c0ba488b8f261baa38bc00f1bc511ee0078de684e306e46f54175970e04fe02f807f0dc22de2007c0eb001d04d697d879482170e645ae400f801e12942518d911c5e2b62007c10b0d9e003c085813f2712356475681b100f6017c05f86ff105a1d3438e9389026904fe007810b25c504d60858e69273609c2007c00f1d06042e09a810b027e0ea418e8daa827f003c09f8b6926a104fe73984b726a1042e09a800f02ea01ec02f86970d321c5c09f938907524f3425c84b3096e1e846878ebd1d863a840858e5e827f04d438b86d70d2e2da444581350e2e2da4007847b027e38f223dc07b00be04d438b82c1017e1bfc416874d0e3a11ec1a5827088f704d438b8b690c360b5423d4b69896e09347214717801e39cc25b93a11c6a04fe73e8614826b04fc36781350dae1a5c445813f0e2e4e240078b7e8e2f003c9c1813f826a4d4409a83a90dae1a5c4458433001e01ec02f813f275602fc37f882d0e3a1d3438b82710696093471e471780f6017c00793ab017e1bfc416871d0dfa20ac375826502ea4e2c5b4413f801e1c5c09f92bb057e38f209fc717026a01ec02f80bf08f64ecc16a93af027d1c5e0078e6d1cb24ecc16a8db0826b04d46b4800f0e2e4e2409a86cf16ff3a0c6ac807b00be02fc37f882d0e3a1d34734827106963ab2138c17500f605f400582e704d904d638b84b9026a1e8419692fe826b12cc25c87172712036c219800f02ea017c34b869904e20c741968daf026a0af46d98cb104d22dfa09ac43300f6017c05f870110361e5c38a81351d2a35dc9eb4db39cf213ac6da4daf8812399c7308db307924c342758719272e104a138c4b301b6003c03d805f1b5e12cc38b938901b6003c03d805f1cba396416082709ad306c47564717801e4e0c00784b90e2e06cc6e34717801e35a4132871726aa0b0c71a47178dae036c34c8dc3072a12cc6bb87171c8d35de03d805f017e1c0440d87971aed35a634c80db019e003c03d8d69050608346f48dcd057e094c7084dcd81b6003c6e64de981b612cc02f80bf0e02206c3cb8de90c2e165c1268b791c8d37a606d8dcd9c6a092470b4dc38966036c0078db11c7a09347364db1801e01ec02f92bb04e136be9d5827184e202fa6b4ce5908f70934718400f8dae003c23d84a10d2e12942518d9115b214ec9d093ad1d79236605f8d870dfd042e1a5810a911714fc3d0447b88f6236444586d70d2e4b4a46ccdaf1d5a11ec00782cb271201ac0ba86d70d2e1a646b480fd01ba4e6c46c4d698a4a35a26d7c47b11174e94007447b801e11ec18e888b0d9e36ae25b8e8a971b37a40ed488b88f6222c3674135882600341e481351b85222e23d800f063a12e474a847b001e0cb425c92e70d3a1a842ab83731b564e240ba807b00be1a5c5c6888b017e2e441348ce519a635d62958cb097231a5c34c8b91171214ac5bf488b896611ec007832d06e64b9c6d5805f0e02206c38a8d751b86041c4454d758e02206c3cb800f059635da5c6c69d0d42155c34b8df51b66150c2758caa88f7003c23d81b1035e4f3c6de447b88f63ab4007938908f6356403d805f017e1c0c40187770dfe20b43a6871d01920b2c0ba937f069605f4005939e88f7003c9c4817500f6017c34b8699097212cc25b87a108f63a846878e5f1d863af41a582c502172e345c880bf0c061aec37f882d0e3a042c0be47a1836206cc754447b80f6017c23d80bf0f4235d41628e849aeb003c9c487a11cb50dfe350869d0392150c2ab837e88f712cc23d47a1896612e4064800f05964e2403d805f0f4211ec05f924d1bfa0b146fa47a1801e) (ReplayFast.packedGroup 6 0x2fc24083c90e0e119c3bd87a48e3b042c973810d0e36190c32787150672070495a871d0216190c32787150672070416692b50e3603ec06e86a30d424b9c0cf807f0d2e1a6472d8239096e0dfc98c813d1b1a27f413492ce8e3b0b3407d92e7021a01fc27f8e4f1cce360403182c30306038c967471b82f61c560858699059a0e9c6ea83948e071bd4380c82b0e3504be081812e8dff0adc23dc0f705f90d3619f82fc82f7003c699410b82f6042c6f38def1772378c254834d0e7a4e249728ddf1ba206ac5dc8de300ca37641628ddb01da02fc380881b0e2a003c68d864f0c8611ec5b4833688f72ee46f18065001e346c0aa81491b710d360858de702f64e246f78bb91bc60f2425482d91bbe3764162800f1a364b941388ded086211ec1a68dd088f701940d580ef1b81042e23d8e8508f63624085447b8216193c321847b0dfe0d2c0bd800f172234cc0078bb91a7e0b6434b869906462a1c68c85390eea352237fc10b02f64e245b98e5a88f7050c0ad8336869b056c327864302860cda138c2cb0b5a185a085c10b1d4605ec9c492e504e23ab423d8dfd034e39b4076938915b22ee47508065017e1c0c40187d51cba343434e86a10d2e1a641d484b90aae3aa427f85431b4e2e242988603069a4eea085c69d0d4609c41de817b2712042c73a8e031cc20e641a5936716c51b5e105823488cb082c119410b82f609c434e86a3077a042c9c484651cd20d2c37f86d70e3a1a5c3a6c0c5019214fa38ed3890d3a1a8c1de86d700d61a8434b80751b161a5c27a85368daf34546a8834b1cf238241cc86d68dff1a8434b869f0d32012c0249321009e363424e89fd1402118c4fd446582f62ee416c82710d3a1a8c1de810b03624e2456c92e50752032425c8a6b1a2a236c6b480491b5e1bfc380882d10361c743a6879708ca185c9c48bb911b601ac2cb85ad0ed210a403a4769894610543108ec682174e2408592d5172109c6138817b172203ec165876884e309c40bd82cb150d0dfe07780e51ac109c60bd938925ca1e841388ea31d5213fc7568ea90956003c69b8dfd27122ee46ac8ea106fe150c03280bf0e06200c3ea853109d636f40a58ea684e305ec165938904e203ec3b4c76905f9236e34e86a10aae1a640328e5f1d8638041a5854311b52ee625b93a08ed31a8c34e935884e3003c695834b18a905ee138817b0e7b1da46ee427182f609c45dc8dee8dfb020c91c427184e205ec6ef8dd72576376c6e880ed1bce01fc0d580631bd64c2c05f86fd10561cbc1cc8deb1ba203b42a181da82f705ec39e8e851b13003c0ad8d368e7b05ec1388ea31d5a38f45dc873c9ae30b5430f4d6d80ce013403a4bb989724ed4989473d9bfa069c03d8e6d01da018c15f8ea9095602fc38188030faa13fc34e8d0d0d421a5c2ab854319ae14c438bc671257d1406280923a8daf1a5c34c8b5d09fe3b8a0bdc17b0dad09b604186a30d3e1a6497a827e82f709c40bd87170e7a09b434c82d501060a0c1068d6c8e7b003c1368d2e8e2f05ec34c82d501060a0c10682710e2e391c73a82471c451c5e138817b05aa4d2c34f86a301060b5434c827f0506083415c81fd0042003c38b84b901ba03cc6b68d2e8e2f1a7435183bd0d421a5c6b48d6d01e6037425b855726321c5c6f98bb91c9d1c5e03d81b1257636bc380881b0e7a1c5a6b6c00f2686349a6b4c6a10d2e1a7434c8df71cf213fc2ab854317be2e241bc8cd682f74edc138800f02f6350c6b4815b1d1935a6730834b1cea1a8c34b869d077a380c1cc8e1316c71a5c34c8b5d16c64f047674b73801e4cda55ec703017d29be0a4833c94d71a8c350869f0d320ad40cf8abd06962dcc53784ff1c1229ac6c04a6f8d2e1a645ae8a6f07320a246b04b738d2e1a646fb8d711cf2060c27f89fc957b1a5c72c8d6d1bea399c0c1839909fe282a085c00f0d2e1a646958d2f1a3e14e41a5810a82f709c455e817b16e6056c71d4b7382f638c41a582711c6a1a8c34b869d0d320ef46f9839916ba13fc7098e4e82f709c455e817b04db193c321815b066905ee1388abd25761a8c34b869d077a2dcc70980f300c606c403d8d15069608146d786ff105a1c743a6826d050a4c946b4817f02f605dc0838d889b5f128c05f80f1256d35a607986a30d42348e99193249a2b1a7435085570d2e39646fa8e6717730e6427f854317bd2dce34e86a304e20ef435086970d3e126c0cf8e130d461a7c15a86a10d2e1a7434c855717720d2c6b484ff13fa2dcc5c48b5d14de022c0e78d6097731a7435085571cb235b46fa8e6709020e642a18bb8957b4aec0d8807b001e349c6958d2f00c603c4251834b040a02fc37f882d0e3a1d34136828505120a1c6898d230102014c6d78abd01ea3454052810502fe05da6d7c34b0d2e384c62a42718c9e190c19e813904e1354627f8d509b5713d42ad4d698d3236047048183090227ea62ac69d0d42155c00786970d3214e46a48d1f0a862e225b4c1491bb909c613886d78c9e190c36b8b908df7134c9204271801e193c32182711a361b5e6b4833c84e31b5c5b484b709721a7c350838509360994007869704e234dc75186fb1d523a846b4848109fe36f42758c5496d30b2430d427180f609c436b808305921a6413f8285070a4e1c98c92ed16d236466b492d096d3003c5b48d429ad3)) (q (ReplayFast.packedGroup 6 0x4df4723ce470f99392e0e483ba9c8f208494c4e438ac2182a71ec4d10a1138d600b822e9c63148c942836d01ba02040cf4e2f8d6a1adc24a4e238a36145270bc3cb087e107a408c5a10fea20426c4c1d31b120232708c055014d383602b82349c131bdc3ca4e0380c213ac20c926f0261380601e806101c6380409787110de938060c3808c9bfb0b041cc83809bef199411a4df58a42068a6f9c03b085e1054445c88b00e137b602480a69bd7184424e4de98192031c30d455989ea154e2ac86a90aa5378e16682f89bbf03ec02792509bbb06d499f4ddb81ca010424280908b77013422880748b6b16d42dd8656854f0a9c35c43d787ae0f5432b4dd780fa0b149754dd5906e0ffa1d7c3b5075e1ae21d2c3a505f5374616680fd07560bd26e6c4410841371e253879e838301a40e080dc9b87162430043ad875a1ae26e0c035087212140388dbda702023a6dcc3951b6b0da46d74db3859e0be26d8c3ab05f936be18492729b530e9c16682fc9af707146bd4da7878a104a6cbc05b07fd362e0ea808f1b131bdc3984d81906e100a197c32f0652195a6bdc2db24c135de25a84249ad31c3437c4d61896a107a6aec303069d35660ea8d518e664c0c0974d4d890a023a6a4c02f0469350e2d583849a7f1624686473f8e7e08f269dd26d0db134de3e885029a674c0c51e42ad855a0aac35c4d2fa67620ba695c3cb083d349e27581309a471e7c96f4d1f85b6187268dc20f045d34661e584209a2b0f1420a4d138f0e1a6a159c4b701b90abe15986b5055d34361e58441080531563d584ca96e7499c2bd4b698b12100a5b1c39726692b663888a3c94d7041c0d3883f8df24c0c99f483b8796100a41cc69b0f0e0e7241bc3d1079e195a419c053055a124c0544831911a28f219dd2bd0d790cce1998649067520b600d925a8eef01e43bb413f895204fa415c0eb2761106625584188e170414385482380f2365a40dc69924f1205607e9256825f06a4097480d83524f82401c4a51af514e603c92f0801f003c29c407180be01c22bdc65d0af505de03d8176812301e4048426f80fa09ba0bcc07b02f105f603d817c882b019420a408d80f20232234c07f08d1104e0328412882f019420b423d80c608f2098c061026104ce030813288cf01fc233408f80f2023a049c07901250c5e3308316862b198418a43198cc20c62271c65f09c5138632f84e089bf197c26f43138cc20c4a235c07f08d51a0e32d868289bb197c26e457d8cba15f22bbc65d0aed15e632e85788ffb208c40a47f390461fca3e2c8230f891d1e41187468fcf208c3f347e1906620c23aac8330ea91c9641987248dab206c36a470d90361c323cfc82b27a11b3641586cc8f1320ac3cf47878f121e1a3b8c7890ee11d9e3c487668eb71e243ad474b8f121d2a396c7890e591f7e3f087de8fa31f843e847c78fc21f1a3dec7e10f791ea63f087a88e571f8439547f7901a1ff23fac80d0fe91e9e40687a68fd320343f446dd907e1b723f7c83f0fed1ece41f87ee8ef71dec3d947918ef61e423eac8030fa91cd640187348da320b4368478d905a1e3234dc83b0d3520d641c869a906320c434d4819906e1a6a40bc8350d3518de40c86369023205c31b46dd902218da008c6dd00211b6636c80108dab1b5400846d18da20042366c6cd002129061a581b1058a0e0251ec1071447018497e441b834e106a500c661256127ee041928091b7198c92e4473810a11ca056c081015902a604080a88b1f19942c74475810a11d223cc08508f1091603582448507020c141427d810609f213fc08304fd09ee041827a8503020c140435d8d320d72347c6630d1d144634b85108a271a5c28945158d2e1452287c6970a1d10860368420814f020405340a581020292055c08101551636332858c8b2b19942ca45918cca16422c9c6650b2501d603380748d23198c34846958cc61a52349c6630d250d8e34c836286bf1a641af435b8d320d6a28bc6970a2d108e0368422884b01b421240bf88be02fa435c00f261d1f5e1e992628f4b013492947a1801e35223cbc00f1a851de60078d3e8eeb003c69d4769801e34ba3abc00f1a551cf60078d268e3b003c68f471b801e346238ac00f1a251c1e0078d1a8db7003c69b463b801e3532213c60d0d71106e03d8105030205da1f7c763033720343ab419983361adc0cc43bf8c220ac21dbc61109290e16036842686ff06fc29e42398fae1de2086c3bf0d560eda05fc10b25ce0dcc35186a10c76193c321869d0e2a0ce438d80bf070a067c09e8d8d02961a4c6d4810d1aee3772086c697148227c451f86610bd6489a05fc71b0216190c3278715067208e405f810d25ce1b6c35186a1033e1a5c09e8d8d1aee28f211cc0fb0216190c3278339256a4b9c35186a11a46042c0e082cd01f6020406e804925ce1a8c350864f0c961934151813d00ea08740ce81370062029c20d83ef07b902fe08580bf021b4e4c36740bf8d461a8408592e7033e1c6c321864f0e2a0ce434e869f017e37446f58d5d0936155c2a184810472288a05fc10b25ce1c6c16686430c9e1c5419c80bf0d461a840cf8697021a13fc4358239827a3632086c0cf275102fe08592e7021a1c6c07d86430c9e1c5419c81c1256a0b3403f80dd09421c746f98e091bea358403182c309fe08e425b837f1c02) (q (ReplayFast.packedGroup 6 0x216e42d85f10fba045ca3c928d098e256a946c4c7251951e621c9478a8f7133c955528d92e6268426792ab251a138242dc023002647ac3ee84f90806045c2e7806710b624c44ad899f07ca25cc26784e10f761ed43f487c10aee4e442198f8e90b713e408b84c71246197c494925b25591f768f584f910b6008c00987dd1e1e100c2f884c700da25cc4d0840d20bd1f7642d806900ce24c44918163125207243ee485ba3d651ec033806902c607ac27c806d28e6478c219885b124551ee06a80d100ce14f47cb547980da019c2158f909e1f01b478784330872419a787c06d00ce3c442158f0ea80f10cc21c91d2a41f166c8f84fb58cee0d04a034fa780da019c7da920f087a3e9a7dac43308623ed2a3bc60f0d7147aea39834323d551d617683a09be70f146f9516f80da01ac0338f6d226b44d4129916ea7d34fa41894fb180ce3ec2a39c0d501a214f2a36c34328d951c630d85ca90b7216c08e88a4a8df01b48f1546d81a603440358069066619dc19c940706120e52a35c39b28d31e1c4245467848e3e22971c36f25c5519628e819ca8c7148c1ff5461849e3d5aa2fc0d301860bf2a2ec51d0d71516e9e59306a8b33d641238f80a8af09341249140a8ab183c2ca545380da01aca28c5690b91513e03680671f2251361249152a89701b40338f91049a46b2a24c013004208d29e4c6b127911e76378879908661e726fec1ab1bf9511e141827d288b0c24a1ec36706b91c0e07281b3030a13fc6a687032879510e28e81a2884312dc21054418b664daaa1fc48d079a11caa1ec105030a05e2a1dc0a50152490e1b4924282fb13fc0be543987b6195aa1bc0c301820f3402c8030a86b0b0c11e543381e601d2a18c8190fee1812a17c7f70f9d50b63f7875ca5cb0d94972542b80d6091401380dc8f931f240c452718d9249c2a14c3e5284f15842bb53cd8c5a18bc9e654258a42155aa11c1bd2615506e294941b0c6218b4a10c605283f4b7435e541d8d9e0b6c30b541b8a524baca0b54198d6a1acc0cf819d00a202a2a01c569280549762c7858d00b64972940c56125021812a0bc5290a0550562b18604a8270dbc30880a3056950461f883f90061503e10f93e58cc24f92a06c7e71011502e2ec89c8a81319d4a03c6c70d21501640b92890625500e2f9858ca803230c08e887aa0170a3480553ff810a4ff628e85129fb7120423f8fdaa7f70b0c3cf530da61a15129fccd3b025d4fde0fc83c0a7eb488c35f53f38c6e4fc63de84dca7df148c24d503b822e07240b35039a07640e40c18fc8a7db0c543b3882925313a3608b8e8ca7d7020404182b5055e183c9e053e98fd21d8a9efc36d01024f7a9f3c11703414a7e94f869aa7cb1d8450053e3903e1d7c50048b78446089445b53e18ac215e29efc52103e6067a746c65b106a205c3de8e8ca7b7118c30253d78bc615e29e8c4630a054f3e26884dea79b137c18a93cb8ece1efa2d1c5a30cad4f266fb82b6a78b202c40c53c390321fa42bb53c1802a009c11a53bf9ce6181a9ddc7a507814ee61819264a76b14a428253b1806a4e0603893810a714ebe0f583baa75b020429093ab83da067a373c6e709bd4ea606680c105f14e9e37288189d473a8c40b53a5a4b6137233fc65b0cfd4e861688213048910ee21d888d267d4e7e165936aa737015405453918c5618c4277538b8432086c32b53878d561a9434e830f2707195c10d9272a6ff01f415e8704a6d7082c1224dcd879637329b4c66f0d7d4d9e07e935d837a03729aac0fd269706fc06e5343896e109299bc2c905f120f641e881ca467177c2be92330cf94cd62b0857aa6534c2c939532785d2491a992c6230dca2092445c88b08254c8e9ae8504a62f00d4989c481011d4c4627f846682ef06bc0838176a61f1344920530d8fbe20d2985c08305a60372982c58904694bfe02d8030840308041459374a5fb15bc97cc6790cad4bd62c9860d0c1e02b2137c2bd04020a1c13752f381b60324122801900e94ac625792b0826706a49828132a5e3181c976c37304ca0d6a975c7d1108e1f3c3fb860525cf18ac35e42ff81ee02a217bc2ff018e0bda3c0d2890f014b961c3835ea5c7148c05181a2a5bf17ac2f18b4a9c970dcc72552d38abe15e23d9c7b30fc54b0626792c0a5a314ac967d2c3259b15143ef8846a5834b0c26f87b910854aee36386b8938b1fdc304495f80fe01f44e286090fee257c95bc65f10314ad61a28692a5630f4c210529f8e5a062a940c5770fce1fea203c66110310ff61fe801b080d49e640092638eb6486a930c055091a49761e683fea4b71ef441a52578a521512285c52d0a154946267924d8f6e137291cc37906a5489e03c807d1cf13b9e28d80a303413b7e4178ed38fde1822767c8190fee182a763c6510b1e163402d83cf07fd3b0e0f983ba9d7b0dcc1ae4ebb8a3a1442757c56d00613aa629485069d4f13443e68ea38f72137a750c66925313a5616983949d1b208426f862d25313a2e2b6856b00613a1626e83df093d3a0e1b386b89cfb19b494c936b073907c60f881e301b939e617482909ceb04740c54e738fee2062736c373073939a6396869a86ab20bc181933b06a9399e18183549cc7083413e4e6180fe01f47214e5f8cba206272ec4b90c31396e41087fa9cb34d8c94c4e5580f601e40e781889c9f) (ReplayFast.packedGroup 6 0xcca6dfc37306653566430806d1b7e3d248de8f491ebe35627a4c15f10c1378621c843d23fd36fe1d8945e8323064435c48619ab22184036806b220e10a4124825121fe44a45b48439223521864308d59085201b40358439087a3d246df824d230e2da48c54dbf80da46e45b491be96c701b4035944b22f121867c18429041235646f08439087a21845b1806d00ce1de40348023002636fc85690b5216e1a34a3183ac96c7040c5b1945e90c33784104811700d2019c0b28d59087210f443784f710c2219443c84cf0cda19f4926881e9bc308246ac84391bc13e9602e86d29bc306040bf806d00ce1de4061806b002637847f590d721da43d4053849109260a6412690e690df131c4374f838412045c7a5c06900ce058a7a4d49b00da45bc79cc24922893c5e0c380e3011d3566033806d1f4a019c0368f9102be3562381c0450e053566104806700da3c5c2a08f4b01de019c03680691e4e06a402e8d5900da019c0c08f389e33061c6c54d69807a038c6b44f1780ce01b47c8834300ce01b4a488fa49e2701b40338f4908563d2a787c06d00ce3c3c7cf84371f513c3e2188efb88563e8a706c42b1df5262e2158f828413262c104806d00ce38347c88f0588563e3a781c06900ce10ac7924e0d841238340ac8f0e931710e403682090866474c706815920cd13262b4858c841310a4011801307fe262c706815904110ece035806701de3d0a1d6d4830533517c1d983ac84130a648c484ad1316019c21984311e2e41bc0338f030b123c1426482089e0701e403f8ee9091a3c4a104c06700d63c1c0ff820900d23c0c0db805d263e4d1411e80d501a6019c2cb861d1e3141be8c48433131610c40338f171c1a1a34a274f158ece0c624c5c2991e2a12b4214802300260ffc23e898b00ce3834292806b00d210cc21894651e163da4791884b02a613ac7a380ef0a8641bc2ab868700ba04cc4bf92cb130941be03380691e123c8a78ac06700da4e547c8498b8852383414c806d0046004c1ff851f0a36122478a843320be477c87684ff02a6262c2a191129e2b019c011801307fe146c244851f1e163e4c79a84ff02a6262c2a18f469c1b0a6403680211ef63c54a398e0d20de411c21c916123f951ce292949302a251caa49c1510aa53c560368f15086641b278ac0671e293dee0368f7b08664782a39c43300d2019c7a68f2b0a863c2627589729c1b01b40338fa4853338342198f0928e60a64706949300da10a48f0843923fa3e34a4a549b85ba09348b754938d92524c219806d28be46f2a49c4331ebf09348374e0d853251cc784806d00ce3e947bd806d00ce49d421480211f6610ac7d08f8d1c1a3d7ca49949582a2156aa49c06b00ce3dc4364945f048e3e1a41ec83d26bd3e3601180130a3e0ffa7bdc0671f290e9601180130cca100a14cd4931e12019c14c81591f2d0a6678494732926525421884c70852034c061806b00ce152c2a38549085605640bd8f691a623e3c7a3948f0d72526c16182c7057e3dec7c68f8105320e92a4dc42b00ce3e3c214802300260ffc23e884b00d63da47cc8b691eb203bc0348f230352129406980c300ba1e7c39781db072e091c17e8f80a933034c06182f8817f02fc3cb549786120d72a4ad4931e1201b403381591f21524e784806d02b2501c9cac42900da01ac2199394a91f008c00984030c1a0ffaa39d473291d524621484faa91f523c0339491292610ac7d05493898e1f744d4895b00ce52440348f2b291e01b41ef92750d06207c3db84e109ce25caa48c433291f01b4033918928e652267d2843923f9513e2148600a3133c2403680670042513c8c4906ea89f10a4036806b00ce05647c89395a2f210f48f28b69289d46267d2904722c338341249160a0df01b40359188a08f10f49054f099e1201b40338f11087a41bc787806b209e10a45b48249208d3c36011801307fd3c2621994888413019c0358f0701a6030c16382bf1e1a4e5478442078412081c36e548d8cfa1b7440e548980ce522478c548b8cf21732a44c0d501a6186aa43c5690b1d519ea338f74a90b18042ff85690b25520e06980c30c02183c17c54498abe15da706c5891c19172e3af83188b8f172c32285c696d3008c0098b68a19b1624a244ff38b120a8c1194d69830e35a27f5cfeb219a06147f94feb830e06047f554818c6a18bc27742a789220a9aa3fc6690d7904ce1638132a8fb1844051849ea8e710a4a37c7dd09f551b640f94598ebe0c4a776ceed1dde06147984eed830e060477651eb845215f26b4c08f1ad2048a425c06700f201fc4258ef9091a3e4a7d3c84d26011f768f587dd28da1a347d380d3018601b4035945922f20bf4a2554598852034c061806b00ce008c009843308563da47c784030b120bf4a2c520fa80e3e427d3d1eb09f201a48f5946d0d1a1a14035833906020ccc1b987dd11ea24c445289231252483c3b2878500d2019c18a8fa70739519603680671f2210c47cc4f2f80da01a40338f2f08623c9aa02c06d00ce3d442188f4aa51b088ca02520f80d2019c3de87df255a15147d3c1170392058a42dc36928c91f761a086c723d61f74348867528e63e9c42d946f00d6483c8bf485b89f224da3eed1eb0fba045c27c885b1262248c9468928a8f300ec03883eb0f1a1bb2946c06b00d20ccc49f83732581))))) (q (q (q (ReplayFast.packedGroup 6 0x21ba3bbc4a30eed3c5e01e8f169bdf148ca3e4de78ba24b4a097c061025d14e607085389bb301ec03f8de700fa37649d98dee9edf0124a19427b85a209ea798cf311e9202a27afc47708ea0f642884f498032006c7a2c27d01b611d27a1c6310a113cf6288865524e53cde03d807d1ccd3cc606380c904fa00bc23a4f1d89720b5406e493b896a385a0c4c18911011e9e0c5811d12c50626798807b0f4e3c7433086b30d4e01e426189a71276156c0e481f310ee1a6c39681888f4f3cc478e866100fe01e479e8f3710321e9c24383e712c53cf679e8f310cc2225c7a0d22f244d3cf679889149e7708a4149493b9e623c7426084f512753ce644b8f378c1e26e2799c1f3284924d62f88691063a1712492c4f3126a0f9c4924f318cc239ca78ec66100fe01f478e860d1dbe2532797d22f05213c7678e8661137239ce7398f2180fe01f43044f1d9e5e3c843088f1d12993cbe03e807904520a4c3ad8f2b8cc21a6a790c8971e3b39842b087fb0fce22f2769c309066922f611393d69103220445a865d00fe01f476f88bc91033b4c30782e711013b4e45e8f1d1da6220278fc8010eb60a42769c07f00f201f41488ed30ea53c7630788b5117a39842f187f9100e188a78cc5d3044a4b4a789c02b002e08d2787c6550671223644680709e1b01349a74f03840a50d202bc05702553c061f393349dff19cc33686711a111bee29686fa9ddf17842eb85e919f537b62198de09ab319e42b485c2987730ec93a4d5181f60bf2693d273052e206a68bcfb3187710cc8234b69823a4b024fdc5ed0bd630f24f9cca107ce31ba4f3c5d10bc2177c62049dd987a175461d498ba81a188a4b9c0f31bd921be14b8589041a08ca430c66925921af23bbc3c708fe119a210c5ab0841185e10989fa8c2b44d41268f388817011c21b857507d50ece1d989dd044e279a1d9c223044a27ca1d6c61501b6185a021c2cb0489008e021802310c210cc03480671e55010e430843300850a6629181a28087019c01180691a2e0a64021886108623cbc263868d13520e969b186828533008c693804310c20eb479784291f1a0e9403480670e36523c5b48f1d07660a6479043b380ce01a403582471e3d0eb62198f028747133426e420989a21372099c6bd244a4a62048c03d1e31008e0488209008610a403380230026057c693898b0266021c1d18f8d07fe148c776886e8747102c4c58133010e10a4011801307fe523c24d413390c2082402180911a4e262c2058431094a354421483a502be01ac033813307663dbc7798f75098e01fc6ac868d07460eb47b343a380ce01ac0af8f430352040c1d1813126061ccc0ea81811e650e8e2148d5900ce01ac0af8f43074a035406980d109d63dcc3bb82c11ed614f42a4948f0d723bfc1d183948eef06a44b9413380860244693898b0816354421483a502be019c3bb8f8d291e04cca028b6905323d041238f44826708244308d270816019c0998eef00fe01ec79d4eef81de06a4252897382063e92099c8610412040c048898b094a10c43bb84f7026613b41ef82bf10c210c442689650c464944403484da64a19f2099c0ef0352150402e884d12fe04c4981813326021ccc15f81db255e1a0a3bbc861012210a4263897309d651ba245c47d07fd102e4c584290046004c1ff84291316008c06a93d9074a010c244848b0532262c24684291a4e21840358067081601e47798ef708623c045b482471de1102e4c5848d08fa0244693804302be2184104806708163d1477784a5280a03c43bb81af1e611dde01e806700d63d0c15f805d0eee0a348668f408817262c246847d0122349c021815f0412040c430806b00ce01740d48f0d1de63bdc07784c7057e102c77681d49e1b06a4104803d01c6131c78c4eff8d621aac35a80c300260d9ca1d4db1845e164a6a8c0d301a24cf4085498b80ce349c6d8886113160244021815f1e2603b40d482090856131c6a881d503023cda706d3750ea24dfa6a8c05d1aa1102e399872f26061e7c20581309b63349c048804302be2184104842900ce3c4c78781a90d1a520ca4c945f290a0a141cb82a31c1a00f40c38d8981c63622425c4db0cad02464308433012120f61a1897e875f04744aa40918412045c034806702ca010c43082090852019c21584a51f420ebc048883d0206019c02e86d300f201fc77f8fad091a3c32048c06701a603c4048483d80ce06bc79e43af80d6019c7b880d3057e02469278f8680872184104806900ce004c0108d271e46040c21584a528ca3e3c41e81b709d63d247c08091007a010c77c8ff31eb102467af847d1096019c6938429041201a4791810310c212942158f8f107a06dc2758f491f0236c438986f71f0651940358f691a6205ec06980c300ba523c5b48f5903fe1b441e48f93091212341d78ef901ca4e740484f5f80ce349c214886108563c347c7484b9a4e019c430842b1f1e10a4425847d1e193d2603380691e4601ac7b482bf01e23e9a41ecf831a4e019c43084311ef601ac0348f970a96131c3ee89a906660dcc41e4db19f06349c033886108623dec10480691e46040c6ee8b631f2e152c26387dd135220f641e89ae907f00f408181a9107e3c5a6acc023002612441ff4d27886621825b1c1b71a4d21866ac8b631ab221847a480d3018636c27a4c06900d6) (ReplayFast.packedGroup 6 0x115a51bce470dce35d428d860d14aa327c3308699102e1ee451b8365253e294c08e94c2946f35d472386e70a36295464f8661106a1cac4179223102e1ee43068daf0992293c9568a3717b2073c0c68087093d293e08e8a4f1a6e4f226d7ca53023a531264fc60d0cc2329c65284c9105e327c9118eaf279135d672386611922291c08e88170f72137c2678cb88dcf391c6ba847709665164a89847701b611e4017827d07b6198433d8daf0d6a3e342c68ca70b9e1b9aa2cc6611922334c52384d1023a3a8a6bac60d28b2117c52a8661297650cc2648d75199552ee6538ca5099235d252ac6611f1a329ca5d8a54a67b20bc949933caa33173c2c84e479c8e545e28e8f3d04321834a664e47a8b2546472384770966544e93b866108be545c330882f2446544ca1993751ae9544e65293752a25391ea2c83690cca1a6430685231c8e1ae2a84c35b0c2e5422723c45f2a361b1c6528ce31c8e342aa8dc66108be1b2c26495171aeb198441792232526544c9808cdf1aea4f22a89cc872a26327aa8cd4590cc2117c7c69517994e332e67284d119955166330845f197f32fc6694a258986289269bc52b146d177e5658ce919ee08a42ef866928b132fe69b8cb88af7198466588170c62134c3f38cbf157208a42bd5515879a11e2a89c529279154463e287cc9a6f134c67b88350a5a34da665c8350fa2487ca0b8ccaaa1f19b4a575459a6be48d440f863328b1543602880a4aa170dcc957549f8a52527aa84c3431da5541e33c85710cad5416296852919752d1e5a694f7168d540e30b835aa9ff194432394feaa0349cc1ae82d304f953fe12085cca9fb0dcc1af54fb8cb63e32a1dc62f28754a8639592a0a9f30c241c8835aa9ef505496e93689553198c34c83090cee195a551ca8b15524a5c551524da49a09f2a7ac33f1da553ce33087e0a55f4abc33e54f1a43e31faa77c30906c553b641a87d1243e32029f8c4d318fd1faea1393f10fd553ae26894e9899e32caa73c6b7093d4ace29192b2a9cb197c3f05405a4ce509a560c65f158250145654c638cbe319ca028c6299b3197c66c940519d149362b6924ca9c7197c7c68ce2a9c319a433f4e478cbe391ca1954df87ce4e92a6ec3e509b9490e34c9242a9b7099493954d989a24e9265ac52d1969535e07a80a4a9ab18e431e85c2a9a7099472154d186124b941c386770682185c19a544b899e512a736c1c91cd93abe2958c7c9a2f16542c783fb1d5d1f1e3e387bd0ce2345aa67c52b2665345e267852b1a2d53361b4851b08da3cf428886510caa206c1ae859305a6123413e819f298e0084a1154cb8ca6206a9d2c65f274953265a18b2f25862d5aa63c09903d2067aa62c65f102e1ee4a61d2ad1991530697686bea87319a4a574f3d8a3a0da479e4f5f87b250e278acf150d353d1640c87f7282908667a28f491e62185c7af8369033e11c4935851103420864323813b02a20ce2a5fc36506120e1c1ae4f45805600b47a254bd811620d43d48486a9770474a2754b980a6029aa5bc1cf1071513e9e6944ea96b04743b0c8350ec20c543de863509c152ce27d917ca963136428852d3844e4b4aa57c6611cb152b692d84e2a5fb1a6418492fca95714ac98654a987a612bc23a54a786120e4c1ad54a58ac2528e9338578a8631584a184e838d323a0aa50c6710a5a4ccaa4fc52b195952761b5929ea937196c32e8b4aa933008c49e48f5804623d249cc02312715256a428594a927196c33088bea9230b24141548f87ea37baa46c6630d8a1ae2a41c66d198551f60ef80dc9d0b134429193010f9a1ee474254738ac619aca4653b98cc24ee2a32c7bd0fd550be25982d528c93d0e7a186270c52182ca1785089e8720bc76792931e8551be1ed83cd0b1951b610d820d0b1d5196141802f27a5391e3348e472601518e1fa9402a89f4a647d6c81f0ebe1edc7d6544ba796137a94ad21f252a4ab2a1dd46d0d0550d62ef8622a867342ca028ce2a8532084341540d8bbe0e929bac5f10ad24dd2837d06f09bd13262f884c8a80b48f498047fd86e61ff4180943ca7af1a347a353c98cde1af29d9c56111794e766f38623272b091c2d0537f87260cda9bac6750b854d9e08e9060a69f4a2418c533da43e31f2373cd0b19ca295434184d1023a1b9a980c4d1282d345e26e842b09dd30ee61d8d16a59f134471e929509b94b262968cb6a577006c11a529f8cc64aea733cd13073d085e7338217140149d6206859ea49f0de45ce524d841a164a912c52b06f2073c96751ff823a4ab28fec3e524f9474e2e685c50bea107a8dfc4c7188d46e6069803087ef0fdc24f518b8c1246263fb88450d7d461e1fd822d0b2545be08e84cf146d458632d865f164144d61fd849ea253087c18c511b8b36218287fc5d510c143d619f8332a1cf1f8440f935e914b008c45250cd85920bf2856c167089a058a72dce5b0c1141be9e583189247008c49150678cba3e9a823c5e128513fce10982d105053fae2638b089f5b137c31a83149f4f15847674fa58cbe047494f4f8d8cd239627c3c66d1cb13e0e70285431dad375e0d88dd68123038c0484f7b8d5a4f223cec0eb0f39380e0db8e02827f03ac09f417d836605f26a6c0e51a993dce16693668a17134c2854ee786d23b9a6e0c0e51b8110660328418904700d4411486f80b6)) (q (ReplayFast.packedGroup 6 0x53c45914c8b9366458464549b3a97e26ca746c1c91d1a06724d9c66113663e1c6d88b0f18a60da4292830906ba0dcc2618c750fc221043614f87936619843f08841161e0da46298cf9177f14945df86c29e9312c423a4e59a4e60d74169924c955f0f8493e49b386d22c3ca5a851d1b62199434c8c530a4a1b2c35c89b31e920dcc72c866126622abc9938bce9e930da4a8d835f01064a9c94549b386d219847a489b317e62b3c17487e1248e1dfc1b983a12516072406394189e9314741b4933106e60d7c1ae8655060214547a49265022e549a72cc66127ea513c34d81170ece549c0d0819d00aa072493f951898a71474a8b8512961f314c8b08b0f16723e1c5924b0f98a62c3c5908db1162a2d0c8b084d116a652f49204b0f98a645846458e5906122c3aa78c82f244651fa587c3691b62314c8b08b0f106a1ef4a954b0f961e46fc5914e599f1a2d52645cf87164d314e6d88c5319163194672c4c319a9338656d830906ba0dcc360862f19d1322e6728661106a1f446498ca518a2118ca784c5398a6322c3308ce10c5a3962670c661102e208494493a507be50e4a57862f0cd633842b49518991750e46454c539b62339462955298d9a1e2c1f555198d06546418954ed8ad21642672c30909a2198441a94d90f7a0f7c26f8117194f0da4a944c5398a633943308369194e118ca76866106d23052653c3090cc2329c33485291d7a4cca629cce50cc2314c41792232a5b19a429486bc99cb1984625882f24461fbc64a8c9106d23392a8cc21f2a3154ae1b484d129b2137c1ef81172a5352d440d95010b2600643599527833a068407a80a8a49b493413e9525803200bc1ff5523a96a206c2c752f98cca15a497c54598d361d9c189862f1cb14ed626893b4841f0da4a5a860d0b1a163c1f9820f28b1548658d84c715f944d6291860d013e44d2a8fc2e719955476173828ea96b194c2b69500861f0da41ae835f003a0c3ca5a551b8196321aa89c46d0929533630694cd27f9543e04080850935542645280231252543c49e54fd899e4e9200ec01d28c553d68968543242945be01584db22dd538e010821d04f203726d8c60d29c636c41fa83fb07e60da418492e52996185c6778679296a17fca3654b5a96a5162a71c6cb18e5532e01395009b6318346d88c730d96148c306849f0102027c972924d01a609e4a2c4db1805e006c2b58db0a98b130c2638afaa987158c30354bd8a4e2cbaa5dc4b10a792cc6a5d8b3b0a4e2cc2a5dc52b0a522c92281c4630a0552d6069827c874b196c1d2546386ba0d7c0418310a8b30da4a808311861e0c44018543b81020682a19c56d043949963309264a82f0ba456d53f58c5e52ba9f3cacb17de4cf6174839aa6132b2c9938beea60320bc949922aa5e30f3423a51bf88c630528b7c6650d320c3c2b68656a253118ca0d4eaf80c24c22742c52b0ce21af2723c56325e24da26d7c3730c0e09941af4d758be21a5269bc52b17a13406a3586be99df0e1ca7a4ce984460c4a672c463246e2f2c5554cdf8b1a532c2ca4cd988c63b7c40c882f04ca1fdc911835b06e62aaa665d32526bd32fe08b9128993f17242e28c99896e107a643c0d7038a4a2a63ec60d28c531ce332860d2485318e1b98ac09857173c3114c15905e4a4c40c87f70a52505c318862d0c164ccc5e5c26529f9140e269852d25d6140a108c211045d2b0633b830906d2542255cc6710d7d2aae302862b0d7d29561b981c9073d177e08e8f14862f198440b88192512066c18b85df052525860cd87830735177e04393e68af750ec33f418d831a177c4b08a5515720f6475d818d08be15ec5558cd907ce318a555cd0107ce31ca52ac52306d2295423685110caa0d74a808021298e0e4c9944a5588be06342ef89610af62b043308ccb0cc2336440b882f04520f943f392931bce4c0466f94e31856291e2fa8343146f13e446d457b831a117c560845f146e15ec6724a3799b208a42f19268944b195475e92c292c319845558ca7193208a4512851d1e7a258410c4a2588be4cf464349618a46258455583691e7a11b42888c7d04ca19541ae83732586531c420930b0eaa0e2c90d8bca8bbf063467485df19ea289455c83d907b62aa2512cacb0452198422f8cbf0a4633dc1b485e90a2232e467786550ce2379c1ae87e306e64fd22f4c6750a463cf4237846d0a22185c9b0865123a506362f4818d07be198422f8a55148e28dc33094b51449291e5658a47297a319a52ac5e9031a0f7c1fa8a55182a198440b87b907be4e948b784e294ab198464894b5148d17a60c683cd15721834a668a550cca1834921848d07ea0f7c330845f182a327c36394330bd2536467245e99d0a439c2f48c2a993f0fd422f8d37193e2b065608adc9a6f131c5d74c9f891a0f7c33082e9193e045ca564c9f86d20a640e4866118b71f843bf83a0982b131c60a4a55831a0f3455c866114a92ae623c851d04323cf252acc9106d20f7c3068489091a533466984d1102e1ee4373d3e709c106367238d750dce28dc52a818d29a2313a0c6c661106a1cac40b87b9144a0474956818d15712efe1b994969573130c5df418d839e063455c808b18b5313e2618c7094ab50e42618c72946f130c62746e78dce11b42378d751c8e295451b8d0b0a3618342648385237e127c2fb8a4fa6a6) (q (ReplayFast.packedGroup 6 0x2ae411482e915e933ce5f98bdf29422f4a57ac56110821f943aa87f9266a0a5457a8604990f2d141148c78957332ac55c8cd69593021470f41dfa52e14740c6836912b617a4328865529960d74939950110360dcc1328617298e077ca71846d27fa149425c84b529fe47ac5128acf19e61fec1148a678fce379a0efc36912b61954939861704ca0d741b994cb0a3a4a5c26b86510c8e063406c81df190e299c0cf8513010e117c72188010eb63cec56794f715914a5e0c6836912b619541ae927306e609945a28b270ce22ad20c6d4d103194a2e96686c0a3d7289496e86c2a3a74b9c30351898452486a280c82f25261f84420867125864df4280837306020d726d7c5290cbe1f846d7884125cd34de1768d369b5f14a43f0882f10821fbc6d786c29a6f178c3114c7988be0ba432e869b0eb60a5404388190fd24cd41ef8496968f1f843bf93709653198419d4af5810e0f7c22f849695bb19c419d418d831a0da43318adc862f08a418b4add861219dc4d94ad58cba1f82569c5291a6d2ad68c48a2494cf4d848e94a5f8cc24ccc3179264944b1584303418d831a17a628e836912b6191c32a950124e6006430b95270432546c29e80c9068602a419c813b033d0a4e34c93832a010636149851d041e0da493386470caa135ca8092730032185c201818d2a3614f4a89834315aa0ce40a38141033906361b492670caa540428e94c706ba0dcc939826500421334149820f0a26117c2f4846d2846067408b818d144a1474289845f20cd28965a386611d463274a7b8c96831b06347f5429385261474107836912b6191c32a84d72a0249cc00c861709f2549c20282192a3614f41a184b5067204f422a42198a3a0864289495b8a3a0da475d85152a3652ea149c29306d2499c32a835d06e62894330820f12b62b4c52f8ab492b7289427c926715aa0a4c1b4865506ba0dcc939950100421474a6384cd0cc2083c5338add261611b44ad849495bb0da4933865524e60994a6586610a3a321c289845f031a3b3c3198223062d2b5632386a706861a4a533cc9d18f2297e33894ce85270da4933865506ba49cc27c86470a3a531c1b982652a0200845128a5f26160d0c23686950d264ff42e785f50d4e1494a89849b07be021c1498661280a2b7456a866f26650a4e11491eb05261d6c3f64a5f86d2499c32a927304ca532c51286610a3a321c289845f1f4e0632512c20f14be2c7432f87e11082083c5a68369165228949334a5f86d2147427c83090cee0d0ca65950124e60d7434a869300424e1c13282d30726173c35394c7099a0374236849b092a021c1ef8af514ce1fac52f4af58cba49fc57a87eb15d549fe1748f2ea4cf0da47118ebb08da546c29e524da7d24f828b7c78307353c0623685129d1b54442784e5989663d7c9e942b380da0aca2f3c5e71515082623183e704121eec3fb94d324e530661f394fc9647149c2a249b38d325404939802b13652c3e1eb8384936700bc26d938a8dcf1974a52457da8ca15f2187c65f24ce3c02107cb0f0dce0c3c4d988a91646083c2fb9520961f0da44d98c190c1a2c3a60cc6e716472c8c60c47838dca1e0a727c66d1c9d24d62b489349b630bb453a4ca78c46201c65388049a3712c423b4cdf85ce188a653c7f92446391a651c65f19034e9c5df4c678a564f22187c9b329a20c3a629c05503410c3e18786e718330da44d9851d18a614943ee820f061219dca80952300321a9c926952702a21a425f6c3e127492a8ea08858c95130d0c34a430f93662a8c2fb85cf061e19843f088070986131c5d28bbf15112a8e4d986e7299a0da429294b518e61a1c291860d0be20eb42fb8309155249cc1ae881b099a143413283730b2635dc1ef849b010e2a8c9d28c8119464a5c60c4aa3a74a2a8c36188410eaa088c1494bbf85d2188a591c9b306860da462989b30bee0c2433b8e590d4e1614926869302a6329a587d4b506122aa440d84cd0b26256e1ef93a48dcf256c4d9468987f21642187c9b329a20da433089b3061e1a245f98c6b159e0ba458783090dce0d74a918c5306e649340e48e66961f17dc2608c388d1319844d983690d121f8441788410fde256c62985250d7a1b0c3158dae92b70da4373c3090cee5404017916e8d130c3c1b486611366319c3f0869b102e21043ad87b90d121b9c5df8c528dcf2b2c5f782e919220da4a5a866119a613444ad826524620a4410f80870b1e164435983df0dcd256e330835f06e64c22344c5f7098230d2187c6610fc2201c1878bf3135e36c4567430f9366198466f83690c1a31cc18794cd0a4a1a22187c3690c1a0c3c1849522861f44d44d9866106d2148c30687e1100e256c40b87b90d361d6c4208c73296a17c468d8593161e0f7c1f984d109c20c3c08b837303424da42468bed16462b224adc95b154a2f146d8c20f05d230aa66fcacb134a2fbc174820f0b9e4f12107c5230c1a0da466f83fb2a1e083a344d4b5061219dc554927306ba548c26682650c2e0dcc2f88689067204b4361884110861fe43e286070c56158c2788cb699170d0c3484b2385d2183431185cf0936163c043821f05292c3e55f8bdf05d217c434382f7075a471a4d9cdb113662c3c58a84c316852c3e6458369161e26cc8b0851d18a614945918e8d261949361b4951b28323e1e064853c9647) (ReplayFast.packedGroup 6 0x35360208d4c850308341404e35805638d29a6c3cd00614d2623c856b079a164a098c103026146fe8df8a68a66b4f64085532987b211ca991d505196614ac66a51618cc24582986c3352613053419e52e785ae091296ec37907394b3699e878114014ad62378494a52f147426c8ebb1e921452107c20f29d232220e3c139038d49fe3238c9ea4f319e488a8656a4cf00dc0384daf9b5e3d64a2b913284bb088c12e5263844628028f5cbcd06f22df28e7c0c7018a0e528dfcae704ce2d4a8c4c431087a3e4288ac30b2229300603580d318013cee32d94729b5f3cec6d75115861a00c27d3c2d904893e3635e86c30cde2e7c1bc8bf6826719a40994f81a2fe3e5c12691b086a70de4360934906a52fa62938be89e77094c1238f689e3f26bc4cc852713093c067cc91b3049a4602746c1570331390e05193ee9c3f195419a43558cc20d52706d1cf235e0e6488a434f86f20d3a6d7d16d28ae3e0267bcbe70a522fc2677c521291932e608781110cad07a60f4947c98e306f41ca4af595ea45b41288f8091bb0d0c19a48d391ba14ac4694c19a7c64d7a60ac37926d1300603480d1072a0cca5f7c097033d172e2e58806969b19ac6634af5849e09647b44acf898e130c6004a5585da4f124d9c2ed15ed26960f6855892c319b4494495b89662b220f1c9a503c51fae33692ae8e2f19e42e2420987ce31c20f1c30903c62954104838b831a086636481f306d20e1c9ac420986d20e2c10c8b4d041e197438b820918311c5e63a8c1518b908661c582191992133c60c421986d249cc132835d06e619740c68521043207b4292819f010e47ac56f927f17f50e2e6528ca918fe19c41b4835d24e60dcc1328ab483c71c5c0f1421b86d2546a0f1c1e3071619741b4821b1992342c60a8ce28437078c0c686c903e6148410d895b041e258463f87eb1b5630924b0c65d06d230524adc38b19b22b0a18bc67112b61af210dc18d0d9207cc2908ccd1952133c3f58dab1891078e32e8369043633245fc8d0b182a338ca0b8adb031a14841b4835d2a0249cc1b9827904ca33bc0f1819f010e2584148421b843606342908369197226cc57a820f159e19c418b4acf95762b3c5ed4af5831a14841b48be7158632cc1748671167208a457a86bf06e60d6c132927914492b3e56793a50aea2fba65cc18d0a4231fc5568bcd0ce20ba467b8c890a5a089465c421b999a32a42678adf17f619740c6852105d220d43f087bd0efe137c08b821a99ef0634290836906ba49cc13282d319de14d40f193fd033e117c0438f1f1c852b1633a8ac493670da41ae8391072633ba38bc7170cee26ca3f5c3e50bc21faa562c6c509e617d434743178a5a1af4420831724e526ce27e866306d226ca560c6710a5a134c99186bc8e2f534438b4ab18d8a13dc95a438b86d20d741c4838b19dd1c5e560837307220e4c6778cf70cba321c5628717156133de5f28cd914f533be1b494cb031a5404943802101ba11b429993fc98e30f946044c19994a537c6384b4d996630646324a5586d2063429086990c26523210dc36906ba29540ce420f89a24fc20c6c18d0436083c5a694af2872520a5a6c65b1f1a2d32670d2ed073532e61748af50d79305675e94a092b74d3427845018c6a141218bc2650ff2289210dc9a5031b0c2410d818d041e340c6758c9b0cbe1f84420836906ba0dcc9618cc084370c2418b818d043633d467c865d06d21f8441788410fde391c67892e50cf2185c6774317831a086c5668b430cba0da45f8869b0eb6256a10dd4bf04350c3e3f78a248437063432e836904360c3c56f8adb1586158460a850115750c3e184818d0cba1a6c3b387e11082086c1b4830f1a162d4c671852919c10c3e0c68cb904360da467b830f062e36bc6324317831a086c18b8cf6861f19748df830f04522ce218bc65d06d249cc13287e110820d741b992c30a4632cc29493330c5e0c5ca644cf78cba1a6c3ad836916ae2fec4add27304ca462210dc18d0cba0da44ad835d04360dcc56f87e110824b0c55d495b8caa256a10dc18d0cba1a6c3ad836924e6099410d8b5323122fe210dc36924e6540400c826506ba0dcc0c6865d1972205c3dc851d19ee086c10c95270a4a045c9608c5d07ce4ccc31684e0843706341b494cb06ba49cc132950119ee086c30b837310361474a63839329c611b49fe852523d533de32e8b5717f608a4931869a99e71d543bf4cd98bc62fba65cc18d06d2329432e882f0fde0c249398c7984ca2892631c7ef0c0d2fbe32e87e1105e529440387ef0c460a1c5124beb840a2b2e15e8e0c934b1974a0645e9a79613820efc4d31d1a14120c6d4d1031a083c0ef8ac717d62cf433082e518c6491a0efd4d1031a077c2f48cf719a632e4338852d15820dcc36088490f0e4f9a2f4c5e9031a077c65c851d17de2b2c5a08229134a0da41748cf724ce19c432a927306ba09941b994c7051e1d4c91183930d824ca42928f008fab0dcc55c4531957a1f542984c6b8612540c7694acf8cba31e4a1841dfa9a2077a55cc67109a614b499186c083bf077c0c68369159e0c24560837318d6197441792231572528466c8c5698d7197466b8c6b08c63cea567c18d03be2b041b983690a460c2432e8cf31c3e2b3ca508ab3190f19749934acf8cba2b3c6438f3ba9b63e9a70fcb33157e)))) (q (q (ReplayFast.packedGroup 6 0x13e4a45417782ee081c034806702d1081e0bb80d501a214f42e3806d00d601a41be85990cb619a4750881d24460ebc29592c32412463485e9073058e139c88d8103036a4cfc103873e875f16641be80d501a214f4456813312de255401189291d42207c3db806d00ce513c1d7845507be137426688648b330df40bb80d501a214f441e85c700da01ac034806700ba14ac3ee8fb12412463485e90731daa213c01b810302ca07244b2841189ce19c429585450fb61f643db9223040e49f496183c51a7637721bec11f01a6030c0368069130a0df44eb87dd2546247417e82ed213213ac8de437d804624fc4c2806d00ce488440f87b70c6e25aa0bbc177130a045c2e3806900ce25ac95687bd0f6e209c3ed837d02d6072443e854486fb2614910834313ad05de06a80d10a7a171c035801f00260084095817f02ee14ac7d8918d0046093412491c322ca08bc14282a3104640d2190d2c112c905de00f80130256171c08b80d501a214f408f88ad12aa0c840bb944f1e120d0c28e806b00d23c3c288432192de05de3ee944f12fd047e4698177118a1f74a498667023e259426784ef0fc21f0a08fc8d3118a1f740bb859910ea0354068853d023e19e44e3841100d601a484888f113ae22fc42785c700ce2594190837306f60df4199815f02b2442c82981d102361b4a190d2d1258246140e481170642058a08fc8d3118a1f740bb89d7117e524c2e38965099e213c333805d0cf2271c207859d0d7a0c5c42088470f6e204c3ef92ad02120c142a2811f27f123c63ee89d70b8e24f44b248d382ee23143ee897e918b19dc0bb8f090b8d21f6036806923c213ac85148758b8e245c3ee89010a56247231bd4cf24f905de31b817690cb3aec43246378cce52ba0bbc1770b8e533445641778b8e166433380d501a24a6440e92230c6e19e429e817712224f2448e41778cce4a64414878700d6019c43a817707360b747c08321230a09347ce41778cce4a6441387df294a21f4462881d0f8226444cc84d31c9e13c40d78a3d11a61c4c1ba817690eb199c94c88c5104e1f7ca528679103a488c998837d06f6234c4788991279221d24c8c6471d7523c69e4899091a74a6440e87c1103e1f2c2698e4f243e13c403d84a31d5d2316414878703a203c41d046378cf2261487f897a8b33234c46294cb0cce19e419f90f506e60e1c998865b130a25ac4e588f1099e534c18187b50f7a18dc3e088272722166433e50f580d601a487a53ed82e64df2084c1090206137a78fc30306a1234e46294cb29b62614a7188d30606199c034806727da045c1d78f1f10c9538e0358069070e43d2a6dc6812995534e034806712d64ab408b811d02c607ac43e49af899e13ba462c5c7115a0354068853d118a14ac4d7806d067e478a4d7c5c7115a231429580d501a214f4a6594d300d601a484888ad067e26baa69d11b0cf222e2a66c52b11894d0607381d3268201c249ec4cf00da019ca668841108e1edc3e384dd127a533e1ef8454a99b199c35e54cb8b8e19dc4eb8f0912fe259433394cb0d793c7e0f58f1ea99701a40338841108e1edc3ef92ad0a8a045c0e48f1f867e058a4b7c5c71e3e14ac294896ea917008c8e0c9290a5624fa784c9d70a5625fa4d7c06d00d645e4275917e935301ac03486530c8a0ce24d0c3030db9267e512821f04ca0ac2498c06d00d601a433c93f50ca60cf22e3c0d501a6186c2e3490785ba0ee22e3c907004624c48e089a90b8e26842ec87dd004624c40368069135e267c2fb90c51e1248424d7c9af004624c42e389a10cde4e749b4837300d601a41a08332a73b157c4208843108a1f943f986e52739171e036806b0bea171a8e0c907238226844d7866b25322074911806b00d24da41b990f4a46b17aca8f51c180da01ac4d7948b0cd2008c498806b00da171c2f9899f0bd6019c2ae92351996094c1238f76920f241c17691c1135e01ac03685c7004624c42fa89a90b9e332a8e0c9070186034c17e89a1238226a43359299104a532637294c8a3830bb403680690fba4704784909ca9930bb42ec8622a88f0b549c594469e671b2479951878c22461aa4dc51d29614fa630793e89d971984a4d49358cee1b141a194ba91171a5c76586cf24ee042a369c0610da5126633a8934892f12643598496826306a4098480d887200ec038479d8f3a10cc936880d001a000c44554ad8cbe52b2a63c2f305e20372a5ec11d260d52ee27b8692a5f701641ff4177a5f605daa5ac27506bd0e7e174839e8bab175433f5355859e4d52a52c1cf0a89528615c82b705e20a0aa41c05500b20662a3ec081010a1272a39c0850a2951b609b8338803b0da404180cb019a36e400e546581e602a2a2bc37915c146e606691b8a85b194c3228336a8334bec3765417807a06ac6c4540d8b7a195a6fac36d03e637d2270c4d109c14ff60e28394a7eb19e42e453f19d2a06f40cf53e98ada08ac2c753e7822206829e3d46d05053bfe9e392ae969b3bfc5a653e384ce0a3a9ecd15b204a0a2c8cf4715a85a181a175c76905d61c529e5c30327054b3611192cca78b09946ae5387810649ca8cac6ab034544f61bc933ca0174654805913ca69b02149a6538386f20d428d4c0c301a60bd213fc2c904fd453e29e8512a03346a480c828d229d1d0602d858c85d71d0417582890ead) (ReplayFast.packedGroup 6 0x23bca5f94ef11c20bd41179131063a45020b7c9d30466096412880cd004e173c0b7824511223d520b7c87b046605bc135841904d2020404190d31ffa060c0c2910302a2412a20cc0850102401c86c8183030a44240a8905084d7020480290d7030606148838151209d09a6119816f010210d41348fff1fc635941a59003074e491c48d426984ce05c6070803509024e020b7c05f010a020403b808322f6400486a917922d6038401a816f02e212a41e4826904d64ba2119c8b7117608cca0589350b9e10647da80cf019a18640138245019603040408025002a020c47189131c3e148c0fd822f025610b4429889492271834a8748e3804e033412288e31346130c4a548e391c63dda487c309270d238e2cd8faa917722dc45d48e181060c241b048bb819a03042e782fd1f6a502a45bc2330b9e22468e18d5890a702040418891116e166c7be8f5d10a63c4245bc08101063d947a98f0710a70a2c776885291233bf42cd8ef2885b02040418ef5085a3bc41438ef6885b0a241458f56846708cc2e78f55083319dc060801500ea08de27c8a88846708cc06680cb0b9e08dc20c89c9139a238c7da839512260de40668015004e091411a8f6b04963d6a20cc237046648242e7859b0ba603340658027137e270c4708fb5072a243c1bc82451ed508de1199209019a0054041802706120d8411b84190b36174c44888b7048a3d4a20cc015004e020c1848361046e4b9406680c1136a22ec44a8229048a0bd4a308f52846708cc910842d0b2e482404291c308323ebc27585e312f110667db84191e7d08ce1198373010a173c7758f1b0a26145c9ff86a90c8e19442e4831d0d22276c4c189ad12d221ec5b488c29e373de4775c0850b9e146428a86470ca2470c2e1442d8466033c06580850b9e10b4910853d0a321454323865114ba170a3d1c18303a910b62168233019e03342e78679065a51c2216c5972412021401480151e363cb479484ff095a0f2477584670f464c6c20a8429085a100c7924eeb810a3ca404084811dd508ce1198f549ef3033c4ddc0cb0a7910660838e02846719d406780cd0182020400a8083004e173c7da94ef06861a4435386ab0c360bf415a823313763dfa09ac419026a05f24ddc08101060abc2f189bb1122099c4704f558bc626fa77acef51eaa0a347bc5221819e032c29f52099f56470e06780cd0c35345e3068d16a38318342c6457b8bca15ea8c6c49f09360f7c22f9280860f0d9ca314119860e046418a518587ce509a8b2cd4b08663b1289bc147066d449e97785c4a2172cf41128a649a93016c6a48402958f089c1118ac6a1ff18cc18950f58cca198c30050e38cca013411a820d04621ac43568f6f0f4a0ad2864c1ad012142f63c9878aa1471234202509181d62032524ca49023a324a842c04f107541f6332883aa0e7045c35786b10cc650eca00896883ef1abc35281f70ab5414e35f932f27c140fea3784748ccf0b74333503587b214349e94ff1997200c27d8c657064e17327cec27706c13e0602880ac8af7089c2bd4f758c1e163a7b0c4b926a9175e2eb92749e9f3d3ca338f609e9f3d3c126824922953d3e89b825322e13c9e0d781b321853b5602f8ed49e130c1418a4ed580c201947934eaf84aa091c7ba40e980be03a415e8abc9c9f1acc35a819e9c3f1acc35b82b480930124a324ddda66a0f340854d3ba4fa133c9474a5d89724d424e5cd3b139629726e7c60d0b2936fe3588d5b8d5e067269dc18714b92e363238e1e965301f403d90e289070a2c24187d8961f0b541414aa195421fdc3028aab0c4e4af2550c8451032189435f4a999532373c0c38d5a953306140c08d5e94bb3fc40c08fe69397061486449998bd626624cfc223044a2d2a108c04d042126662f185d919f5264601c8070930b00d4046496f820e05e24b5c36d033d25560d5907c927b0f242548414920f00d403848f195ba3122475c32d06460432469c07d00f63f92462c1a9171a4cfa446c04d046a08bc43ec60f0b1921d62b485f10b1d1d3e07d874e90cb12bc1e98384909f4da4176946a907b0b3c714924a8fb31f642f58a9e8fb30d0c3ec48278d4e13223eec241045d1f662e787d90cee1a423ecc6c515362a8454c852b0ce22ca452e47c38cba19fc31594a28e7f1944288851507b63d2236cc4b108e51a3e35f8373120d199e2b087e90fee267c2bc463780b64d322e3c8410d79166636284f30d1d064e03494628323064c0c84411878e011c36c440b8b6637321d7c037020a06040738179283201c21bec47f08150c8618d8325161d081e25483c90825074608281a702f10346a25930680bb017434080d082ef14ac099411b81ce04bc01b888c81a3017445694391309017602e837d12fd01760bb85c700d601a402e811702b203443ee89d706660dcc19040d182ee171c1038f0880bb05dc06a80d10a7a047c2e383af004601743ee84f9238101760af806d00d601a4033805d2926275c784884f117e259408d8411067e06a448b81d1122e25942678671109e16649618841108621243db87c50f0e0e6c16f810909de167625286d28b33245c035837306f24c2418488ea8823133c18b411b9e9e40fc8859127210a00dc08d8410875f171c034806702c607241be8f0913ae01ac03485450fb2488c6df92c286fb05dc2e387dd040f)) (q (ReplayFast.packedGroup 6 0x347e545a985b216b4a1545a38796387a2cecfbf1fa6057c7e44025804a3ef2089c07d016f4b5c7814025804a3eec0d7807b02263f3c05b81011dee1672103c0c9083d044e08984b51faa00947dd84a1036e3bdc08080b7095e3f4403f86d2822700b420f8ffd1dd2168c7e182071f8e3f4c2228112840f00ac16582068b473ff477482511e5a3f5a18fc101267d0a0e03d8fbc840f3f642df8244822709647eb4025804a3f6416c8fc3059e3f1c12685a91dd10096012831f1f9500967de8113020200ac1b98fd905061c8401284b90966081c7ea40259fb23bd47e18115022600946ab8d551772168c7eb8f299ed6093c1288fc71e523ba25dcc61f1fb1081e7e8817d0696081a2dad3d308ea146c28842839fb23bdc7de81b11dea3f0c031807b022a044c05b8d571aaa2af425284a31f9e3f442da8864840f3f14141943d04f904d62dc85c10cad02de7ec8101026a12dc25c84b31f9e3f547e88e03016e3eec2758b6324de081a05bc0b71aae355408a8331065a3f2ca238bb89c0710cc7db43579c063eea09ac0b7057600ac09a82831f8a0b147b24135804a0aec00f80b7005a005c0158d571aaa0c4409a82450b6e503209ac02d068e02dc15d81011ed6045426c8fbb27a63ef47e8861f0b2e16fc7e781350a7e3f520ffd43d0c2e0d8a05bc2bb1fb202dc30d40b99f9e385c7e940b79f860b0c7e282bb00560a0c7ec84b31fa212dc7e783c909723f5400f82c31f8a0afc7e382c71f9602e405b8101005a005c012834706220d5c7de817d0e3e349c7e081ff0daa00e47db49a3805e268c7ec4f53836e06e47a94f2d888a3f4a755c30b29fe541a5dcc2c51f8900360da80611dee3cb480386eb0dde1e4c388933f001a3f645dc8fcf094a200c78885971d55401e77b8d571aaa20347e6883700e210a4219843d1f9e3f5c2d984229e5b06d4002800300724cfc7e08719273e4e5c2cb88031e5905167e581b51f7606ac0a28fbea00b1b7c7815003888e1f5a7ffc77b09953bde07580ef1ded3ff62238fd29fef01c400284149fc710ac6d34faf895a3ebc7e74fb79dd63ba27d7c4ab1fb23f441e984209f574e2c1414ef79dee3efa7bfc5b304893df62d68fd89ef313ac20b4f6ba76e3f627b3c29705f13d967788fca9ec706d4788434d869a3f227aec20b26093d6e1958657106e045426d4f57879210521bec3c706f93d561cc8705047229065208fbc9e9f06a47a74f539e7e3eea796cf2d1f9d3d3e7dd81ab1e7f0cb47e54f2d8b7e3f6218fc31f1f913ca603380fb01b93c9614b82f69e3706ac160879e9e2301f4162931e9e0f20dc97f4f01a746076a77ec3a71f913bee3108fc69def3ba40ae8fd29deb0c8c7e44ef3896240d2778c31d1f913bb622188ba9dd73f4c0b08fc89d574e847e24e679f9205347e945a982923f222d1c5a90b45387e22084209bc310ac2198fa09acb272c81c4d41a49e2fd2699cbcd1426047457b4c8b8a4612521bbc9cb20160ddc7e44c63873245025b4cd39135a350257ac6650dad276e08186d28c3301f430c49cd80b610124e4c0e12761270e028812a935b015433289ac936b016409549ad879a428a4d1c4b70709260e9d0939f056d25e602a907c8497092c8ad918104923e62125c97904a2092c7ac4979a266095c7b4496995ea3c0229dc24b04a23d8a135c53b0ea6037212acf4f04aa09ac4b48f4f04aa09ac7ab42559e9e095412b824b1ecd25a61278f52929719dc645491b86860cca473cd330df1238e2198efa91c303ec45dc04f00e922de27b8536912b49741fe48918032214e01784028dc30de4923416f8bd605ba134c11d24c908de13380850102020c045900d1fca118c0b988e682df05bc0678029070a08dc134816f10a626b43708c7d09862542429c2371ea91d4e06780cb010a453a11bc16f019e00a411b83848dc3033c014841e8c330b143694237819e00a40b7841f0cea173c11b4435a55a197c92d437785160a24821426982de033c0148269083e2b141c24269886a226c4e9837706d64f7c43d808325ca23bc364816f0812033c0668081002a009c30d888b04d20adc6fb86b90a3e14644b48951132e197ca758173260110d6041837725ca23bc4e993df10f6033c06680810106099c30d90e52022060c0fc910c86ef033c06680cb01820204041891b06ee0dcc30d83951b72238443d88c311360bec33082e9202e43a40c18e66885b1974a1843779236020ca77837711dd1066308924486ef033c06689db0c360de475592bd0d7e19c44c142f5a7c6099c63187528467173c21a8de082df08cc06680c102de0dd420c82f505fa4faa17ac3750182033417a825704b2017c042808100ee00540418027045e0ddc8a09147219e45147fb913b048a0c8c18e84a9079210d407085972112450c20a81af058a1b8220cc6770b9e1aac6454377819a030400a802705ea08bc13543758b9e3ed2135c25104b2095c898416f82de09ac1b68375121e23ba1bac23304ae4f94461426b923605bc4e9823304b2094402f80cd0182021404080770106009c20c94ef11de09ac17a889b04ce45a48cd91992012465c122843509520f24070837706ea165c98e426b819a030417e836f04d510660b780cd0196020c6dc426b8102020c15a82698c1e3d520b7c23304ae096412880cd01820054041802702de) (q (ReplayFast.packedGroup 6 0xa261448984880301541e6848d080137863238f0e96ab3784a444b418c8a194c3258d14965b147c30683f509292c265968b550ce23d945a0852b16113ede0c6861124852d4e3999303025d2d3e2b985f8969317d4a044b0996aa2c240998b52963f4e5c1374b099f7a2c245968b491082210c3db87c5163d2d265aa8f651682319c5238b4e963f13e458f84cf24fa13bc1ef840908a63edc5a44fbd9eca131c5a04da986da36a27ddd3a106b53ee62b4945125aa170a7dbcf65168217dc7f54faf848208725a4cad516913dfe1a086de9efb4e749e44f778ce20de49b794690d813dae36485210ab507fe0ff83349ecf045c0ce4f65963e197c40b882116aa24d47508b529eab18447414f538cca51da51bc5f5146d3d3e2f88fb49e7f158c2d04f2d979e047450a4f29811648bc14a498b85ce262a792c65d0cbe304278cc05908053bf619b833905ae180a77dc5850bf53a8e32f8ea29def089c778c66110321a6c3f487671de13bd611487e50ebe3bc687f8578869b0d342e24eef838614f2775c37925853ba682491011ff642348b18481107d15d621b85749d87008ca4c92cb127d1e76252879c9ccf06a40ea450187ea373a1a8c76b0f9614041a84e439fb642ba70fc0870512402a601c3d7083d15d624285751805380e015802f2a4a345c20140ab81ea02aa6e6c0551b01371e24f851b27a6125a6d4c33f275d355e25593109aab067c028819c9aa7099ca614d4380a2029a68ac3d7084533469918cf8804b3bbc012498b8bc6262c78c43db87b611e25dcc661248d14ee29d919322ce09247dc453b8a763ddc12b91388d2b13e433b8694948304e4184937e8d1315a42f9868893cf0dbc0ce49dda2de188a1cfc2e9073e1e0e3c1862293470214258934a828b051480a8ffb050e403a437c6a70d6a0ee2408ccaf0a563342406c36507751dce3238655066d1b7e364836d1d85141e23192eb0a0d16a652e86ce827f01ac09f459d896a0e12274c11d28b6138a217c60f0b25102e26783e709b90e160e2853c86af1844721434d8ca6191419a42f58ac60bd2168c4a703721e7a159c2db26b90a0e246951484270db41de4145828a4674145914a828b0a34144913e81731aa48ca40b781de371a012c9e713b9003600180f705364cda005c48d2735000e0018eeb1dd2002c7e182bf058e0b0c1248fc71f963f147e08fc9074e3c92005c0031dd63ba47788fcb05822ee47e34003800612947e7800d0192031c060800b1f86128c7ec8fd107a63ca46a18fd6801712947e784a71faa3f642df83848007000c7e18ef10015000e7338fbb001a037c06480c701823bac774805f049a3ca41248fc71fae3f0407e8fbf035202dc3cf86eb004a000c36940b79cce3eec00680fd1f7e06a405b4025801a037c0648eeb1dd220340388fcd086602e2005cfcb00163f0c1418e671f7606d400680df018e3bac774805f263e4c6c1ab80251f8e3f3412c82531fae3f04a20936b1f9e165c13740259dd63ba400680c3018200946ab8d5506ae3f1c7e4831b064a04fc1298fc0827f082c783400b9cce3eec7e581b5001a037c0648eeb1dd2017c1248251049a3f047eb8fc7016e1e7c98f86d30dd64d14001800b101a01c411e8fcd0866165c6e68fce816f00347338fbb01be3bac774807d000e3f1499f886f24da3f34378880c801b02dc0068fc31dd60934774400d9dd63ba409f82d11f8a0b5c7e5800d0b3904fe05b82dd027e3bec7eb413f9efa04fc7e780b71ed60914109942a827f16cc20540b79dd63ba47e387731f8e04fc0368f6b069a02dc2518fd91fa20b3c04280dc816f05141598fc5058601f47758ee91dee204402f80b6828b3f247e38da902890d361a68fc685673bac7748249085d04fe1a68fcf10223dac4d18fd105663f140418d7925de3f0c6a980691f763bac77484e9027e0b1c52044e9835206d427442b39f9e20447758ee913463f445bc879b0dbe0acc7818fc285670d341598fd71ed616a47ec49a39a2a268a6a9cf6b28be35e268ac34d1ed602149778fc31f9e20447ec8d1526c23f1268ac4a51dd63ba477b805f1f920e9c7e581451e224d14781434d81b60d32520cefd1f9513a62748fca93472e1c7ec48118b2e0eb47ec42b39dd63ba4159877286af3bac5dc8ee885670d5c0b78f6b0b363f647e782cf05650d5e7758ee906ae01ac1288fc28ee72ee47e14603842a09121abcfd902de3dac16780dd06ae3bac774825104ae3f0c9cf8fc086af05bc7758ee909663f4425b8fcf16f24e5c37984b91faa10f477b86031f8616f40388eeb1dd200946ab8d55000600ec01c8fcd1f82082c783832b06ad180e77582511dd113a61d58fbe885f3f1c7e082c91ecd0d2622485b325e61092137c4a508563452109cfd909663f4425c8fd51c060f2403f81fd00ca3bdc2508d530476082c1098fc11f8a0af41438f530e0a4c7c56586210ea24c6c1378413082a180c27484e509d620447dd83491e7d102e4d18f7e870b12d41c2802f1f4e3f62006cfc9081600347e3440b858a01f47a780e700d6017c012825904a63f5c7e08f55041612843b98a4100e210bc7e6805b08152906250806b004a00cc01d8fcd08174d342058fd109523f3a3b9c3990ee510be214842f1f5e3f3c7ea85b31aed1dce375877314812ee67e4800d86460c74192831b1f76) (ReplayFast.packedGroup 6 0x13c41c184cf09a62f0a278cbdd2a5a2f421c1c4f115a62fa212fc54119ee485a0b3c20b0c32091406d80d7019a4b9c02180730b76173c0268af500ce08d42fb858102ce050c1918331065623ac2de853f0ab238345f894e117e5059e30c804d041618dc11a85f7048a0aec7d392e7008601cc2dd85cf043e08ec03786d70392059c19f90990e0642a407681ab03b6097c39b87450e9608e43af88291bfa0e0c500935f13651c0e1cc90aa8daf18641058fa7214e056c84346378416186412282bb1f4e4b9c9d080430692053c09e81552142420431b909f0732425a31bc4a500ca42ac07781ab03b61cbc3cf807d21291866026825a8b7b1a5c32b847389b211ca2dbc1ed0a42279a239c4d700611016049820b064b013411a856911190b668588fdf20fe40dc86187032175096e10592e083a73f6c72184851fb903e651386811441024e22780930d2a458410f823b00de188434d874b04b502f61058d59046902ce5a981d2812701341058235080a0b641058fa70b6e165c2de80f9064a10a42218093016602f4252804d15ea019c1f8858b07ea11cc04193891fa242347ad90372176426c83f8f5701e21e5437b86191fbe0a7c0244619807a06149894473880a11cc06783a888e7162c1f8840504163e9c2db80f9064a110c05980bd009a2bd40338fd1282211cc1968115021649e2239c3f11f4e165c16c84a500ca10a46e590bb2136424c846807f1eae03c415e907f26364c7c0d28e131e4d1016059804d0416019c2028245019a08d4a08813721890c9668783cd04160134202824501b608d41fa847481f3113405980f9225a050c85f40f981264e7c20281c9009a082c11a83f10596354419f90ad026e49ac30d40bda16e0c8c8f240b3889a110c105804d00ce02cc02193a1048a4b9c7d380cd046a50440809211017a4cfc0da91f8817b12949818061238a468c8fc80f11ec502ce05e844d0852019c2cb8243064a11cc38c939701663de4896921501f2268a239c44d14d50c962268443241502f6049844d088610a40268af500ce02f49c493a1080a16dc83a812f0e324e5c9058597010602cc7bc83cd24f23bcc90a40bd8852110c226832526d610142cb80ef035207240968093009a019c36b83f107ea059c18e9075020604bc38c93970c3202f4259869708e5186605991a123ee481c25186188167129405944058cf2110c0268d59141a170c23286110ade1012192c443089a03bc0d481c9025a024c026806701b60b5c6ee9075017a040c909920b234647e42548618817b082c9a6830d15ea08d40b3858307ea0c9432b84d92a29024e049903b21061134221920b020206a4077830d009a082c25280bd1db6428a05ed3a116522612049c067041618dc0268a15012601dc0aa90832076113422180ef215e4792049c0cd26d6165c0409083207611342218429017a40c404990cb850a3c32818c0b30f3249b4535ca3d21f102ce7ab9212812702cc818920721ee12040c18a6b012542be0d484a50da6041c87c50a382224be411a5083827a0554852503b829e11348964a15a82208d2506ca0d0dad283e02682348daf013436b4a0d9ab2110ca0145a98b52042a503c057136a164a502c935141a0d0c5048a07141e13e45024a0f899e28542959083141e319c4208847062e1edc3ef812d255a40ec2a25083946e28162638a04a0f7014c11a495592aa06bc0d481b5219525564aa81a70362420a4aac95520f5177e33085dea11b01ac018824509b24be2704ce091bb53c760418f1ca1132d142968b26996b32d467650518a52149c613504f88fe18127f8c06700963fc2824cd090ba2340a3c1c36f209228741b58a1306ce280c17685ed0f064dbc52b504986de413c51389f7147241243398a5118fa4142824c36f147228b426789f706ce280c181866121122934824923aa1130dbc51c8a2d099e27dc1b38a030606198491d836f209e289c63e8a510ac6294a827c36f13ee19841b58a13209e294483ed4c91031413e1b78a2d147227dc33088350f7a2abc50e904f20a33bdc526504f86ce0dbc50189f70d6a503c80a504b98061732824c36f0ac2294a77bc5e31ded410e32e940499ef33dc5fd503981f235b281ac66b0bb619f280ac5f3290d403e2b4842ea0130204157439585b60e527fec24527420b2c157401f8026007c0338ffc95474fa455150078ee60b5c6f04d3f80b634fa7fec12b02d13feea2d93ce9fd70de44179333267618bc9c14fe385da2fea7ecc1cf25b93bf63298efc9faf0c0c7eac22724993f4e08e93b89fa3194c1868aa29f9f0b1c162916a9f9b060496e46498c92190432786551f552c3e32986490c9e19549c58ff3161e17127e5d32319cd3f262638c5f8982317a3d1c1a70f453cfe3378f3e875f069c1d74f79895a3de2471c43111c53abe1298eae81d301f40744fbf8ca23efa0f1c57303c52d0631e8b408d2b0d0c34a4b4d894a3f8a175d2f705d5241e070890683ef13d40fb41d189664d82014c18103a10076014801c8cf719ec5a648d380f2234a7c6d47f1f193f1e32f93f29f8b0da4a314fc386d652827e0c66128b13efe26b927e9f7b1a8c0cf401d802a00727b2c51b25692d363348b4c87ef147c6d54095812a0fda614cc1b185e14ac6144f0f8fae126a32dc65b0cc22ce23d1c0e30f45261612282bb0da5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb433c833106261d9c41489610cf90cc60358069060218bc77f432586de028c30882b886430dbc3078cee86370354069861d238d04ce02e813305b313d400fc06900ce007c0b5428d89ea0172099c28d1e96045c0999499114a513c491428d80d201ac1998373039201b40999499004639f4494401f83da007a099c06b00d237844d48aa9180101b648e805d120223d427a828d122e19a494c881f0f6e0354069806d00d204cc18d82d90b2e187490684eb21810b6633482d8863723d403680670b9e11641ef927d11f50b66036806905b242fc275920a85b3244494c88250dca23d4036806b00ce17cc485943508aa0f7c919824704a63dc2099c28d0266245a146c8f501aa034c036806b00d22b1427989110c3a19bc480920d2182463c275859b243217dc7be890a83df07bc5f741d380b2314a0dbcded11c63ea209ac4c709862d92086c56d0416163a05ec4810a7102e6563910a811325cc9a9851f076d012e09a80bb017a0d24a768f6f0486022407d874f05f201d41cb8fb5050a012c10380b90296057420f84af096a0c8416c41099662422459940b9869216fc90c4089826a02ec05e834929da02240ae88db040e47b2044c5bf01121b3c12081350b72170405d80bd069253b405c8157064a236c1038e96817302247b78135017a0d2405d832d017204248d9902520c6429488b828d1c0104263eb8ee881730cb42df94ed040e252c3eb86a70d5602e424b82b90c2e409c0849141208a43f48458e1f1c0104261d985752222061c82e40899ede04d42df80bb017a0d24a76810d06361f5c20f84970192128403a804b0752252c46d86a70d5602e40a582b90c2e0cc44aa91f306ee06dc3ec865f03a620d420287bd02121b4c23283b313960224001446581e245021bbd01906ee0ecc5028c6321f90ea605d80bd069216fc09a94ed040e47ca192c04b1fe2030403a431b817602f41a494ed026a057446d82070b7e47ca086d4ed1f6a0434103815d2431059e3ad93e2826b05840a4815b02aa0cfc1a181351ede02ec05e834929da1d3c10382af028a3dbc3eb841f096a3ba42a994f5158e299209ac1350c7e059c30b86b70d561ad47418ff282cf04d418e8166840f178c4fd41b78bce2a9a0b3cff30caa0d7209ac7d702ce0c74085831b0269059e7b7816102b6055405d80bd069253b435686b10d5e068c0db8207056e49dc24f816715320ecc71242079ede0cfc30b86b10d5a02ec3a782b8836f1abc3eb851482cf36546d18d9f000636742418d8e82870a1c7fc413d88060ffc3069486817b013c22180750796110c10340bb809a082c0a18075018e03249b580bb069234ac19240bb8286013403a80bb01920ea205dc0bb017a05540ab91e0817b02ec0a18f6f017a40bc0b0901c817b02ec0a19039225602ec09e804d02863dbc03a80c726d602f47ae907102ce20fa05dc04d028601d4063936b017a3d7409e804d028601d4063936b0b2e40e47b780bb036e09bc3cc926d08ca05540ab902088cb000c0978ff4836f02ec0a18f6f2052058480d40bb8416050c026903900ea037c063936b0b2e02ec09e84a500ce030405e85a70cf22bd403c84650a7e055c0b08581207a040c36981b5036e446488f83270b7a1d322c0c4a503521b4c081905c8a7f129488e81a90da6040c834815523ad119613785810f2a15cc37b8465050a376a09ec04d028601d4063936b041602f409e853f0b2e3dbc11a85730b123f848598581890a010421583c504de42f41f5453f8646052c8f7413da19604f485a8161214104f60a187a520723dbc196813d0646052c706906d205e47d48928187282d02ee0a187a520723dbc05d8f0d050a14fc85c832d029647d416091bc8a7f40cc906912b1c02055c83840bb9e1a02ec026814300ea031c9b5820b017a165c81c853f0b0244bc0ab82352082162408191230c324cfa2c0c1431ede013403a820b050a031c9b585970b0205540ab91ee8b0308d42c485811c0204bc8168619963e1c622c0c00320d63824137453f82861e9429f909d064646d229fc2c10a7e052c0b090a68a7f430419691fa880b101415e91a5202244340ab8e0120ad10168e39017221e055c700905a84bf01e403f8fec84b71434258932882cf480424290328287024c0b381550a7e0134105825b1f4e47ba096c07d00f64392049c16702aa050c096809304161014973825e864343cc8ed9117204a06bc190453f82ae059a190c041030636220b3c143025a024c1058167048a4b9c06383210b76058412f44ad86ce0d6a190c20b02ce3e9c9d0804d048a08d406d80d7019a4b9c0218143025a024c57a80670a7e097c0ad888d0c963a2c1908101238e47ec8d2920d225e06d403e80ed0732261446284ad0a8214f490b453f8416059c021814306923e9c97393a1238e47ec83b91a5241a129407881b5020601f44c244f18e261e341f543838bc631b2198c07d00f201fc80641678416013497084048287024c105814302ce0c94105804d00ce091409b8235019a3a2c44641678286059c1058fa725ce024c12f81612181097ea16888c82cf10140a1c619028601cc2dd820b1f4e43020a1c1670416186412280db01ae03347d392e7008601cc2dd85cf009a2bd4033814306460cc419588eb026e08d474585f70b7a14fc706825f0cf619f440e92230f82) (ReplayFast.packedGroup 6 0x204429492c8949f13449e8486590ca293a4b2c965056103d607a82b4846708cc21884371f3d29be231826701164032535c15302b20eea510c36f1ea528561f991c08b234e842c84a0d822a0cda502c1e9034527ee2b494510796327a4b0c60d12c1275e95e8e84939f14843649282938f11cc28749bd8612391a4dbc60f24e126a6189863509b92616a4386b30d4e53b42ad89850aad268e01789a28e27183c38949a3805a006c962860f12f5164612282cb0561024e0498590930b24ec7dc497f95ca0de4578497b82de173c2dc86370b1925de22180bb28a105a665c816892cb52e415a496182de173c2ca83f30b8107ee06480d903f525562318f44927f047475148cb9196019a49cc5190d7124c69d0936b056117962f28930926f1dcc3014933996a333a498c5db19f924a66aa80a912d5248e0f083ba923b0db4a214917818a3e1a175c0bf05d5024e049845692234944420490b94de0cd21c8c39107260372480c0a1093d23ee1e58c9891eb0ac483d82b491d712546e6849a91c7016c22b48cb9cda216a406c38710190d3633c82cd059e0d32186c30d28d91e06500878126dd231627a8824917f09049fa48b986e6019a456c37304ca12b21cad3b7072922a609b8030914b0e3c06e42d985b22ff22f4c4d10bd24c1a449c51f0ab5223661485290a5a3072443c36f10f3028c291819e84271b240f98212907f1b249fb482583e63daa40ec65d27851f263e48508861f0c3c3f147eb974a130c5d547d9818e49523e0cde307751d363a6848108fe406a3a6d1d5090a407a39bc5d706710cc61b783308dff1bfc15847178ca21954825401380263c722dec0130b7911ce00984728e27004c55147038026268a36bc0131c051b4e0098f068567004c159430780260c1a333c01324f118de0098e8a84d7004c135461f8026531a30ec0131ec118660098fc483d3004c0f445e780264d322ebc01322290c4600983108bab004ca3145c18026345a2dcc0132821160e00994228b03004c6bc457580264c2a2a9c0131ee507c600981f08a7f004c718453b802635ea06ec01301b900c600980308a733bdc5814483839e51d2232c1c90aa51176231842c88b33d540f14413983e19b4a578b0481a30474068439b8736099416e9412880b1844a4e43e984523bc20b3c16727c10d261b993268663184405182b686371b94333862282cf059c3f642d98986303a104cc17041230f2146c3690341095613b8523014609541e783d91bd50956009836927ce00c211ac0131e7a3aec13b84728163183492c405d81fa433200fc2410e2d004e00980b1068202c400f805c83bb158c2eb41d7878a0fa2099c6c906da4caa058c0b12a11047e87e854322b1034e1238d2481873d1c2a18f968163017416c833f002501b60ee80b103ad01ae27992a4803f13dc00f4069a2e609247c5406786d2525a011c4a50825008633b8598802700840098133004608d41a4834301a6030c035806705fa17e412a4023804601a408f84f5069201b406980c305da0bf418d406982660d0c036806900ce0cc420287650ebe1ef43bf9475039225fc146816512ca045c956428d851a008a202c33100461164146840488b30d240998343138e01b4035806906020cf41b9884f13ad1016036813306860cc445f949300d2019c18a811702ca07241bbcd1328e90cc601183770b9e0d24036806b00d2019c1d488b905da0cc4202881f10521e1ca3a839b03920dcc19e86530ebe0c5422c81170896059222cc31319d2087c2178892880b19f4336897a875319ac2ea437780d601a41bb83a9067a0dcc22c821f0809116603681330686524c035806704aa0b7492344058046019c0098021045e10142c1828d08b91016307837702660d0c2c683df12ca22fc4bf84050f7e1d9c18c8117023a21e42db805c880b49f44b243a982660d0c45f896500260084180865308b225fc10f822f0626183c3b2858d0f7a0f7c93e437780d601a41bb8373067a0c0432983a908b2087c1898767105240d4202445980d6019c12a8f75235110161a480d3018601ac033897b0cda4a6440f875f06260bf410f8254875301ac034837706e60cf41808349117222a445685db099e3cec584437780da0d241bb88b9206a20a43c3839b05da01b21bbc06d05da01b41cd877f0ebe01b406980c300d6019c2f582fd1f1245c4198824906250d260118679069217cca29434982660d241a1806d06ee26f42f582ed255e19b44bb437780da0bb40998349068601b41bb88bf044e0e6c3bf87e50ebe43fc45e437780d6019c06980c305fa0084009823504aa173c03683490af61fac456434980da0bb41b989310b9e04cc1a18349117e0354456434986e604cc01189310be6173c1a18349139e15ec4db43498c46201c3f293b3137a25dc06ac66d1099008e0998343004601b4a4c88a501aa0d242e782ed12c221321a4c023044e24cc11188870c1e087c036806b00d2019c7578f75290e194c3228937067a176c335950a81ab04cc45283432932008c009802106920ddc49b85db206a19ac40f88250ebe1fd41898a010c660c0446583a9045e167c2d08023127e24dca4c80d500d2446c7618373095a24a46b884eb21890ea606a80d300d6019c30f853a86ef008c33c9453126624e42f286e68693173c0368133114a0d0ca4c80230bfe)) (q (ReplayFast.packedGroup 6 0x173c2f18c1f0ad2222c5b384f107de087c7ba8a8c9117308c61382ed1fe230947fa85e3183e4dd4204888b0cea198c1cb8309180637ac1a191b49feb19d433182ed15fe0e5c3118807101e1f943c393b326de307c5b393750be21a641848c031bd647227f8c5eb19950fbe11193e307de498a75dc2d71d753fb6219800294ff0bb41738a7e9a271e1c3b387711a253f865868a0116e13e4e6248bb106f22dba7bbd45715d13cd6116822b0061000e0018070998714ac7bb4b4f88561be43c7931b078a09bc1f58597169d2bce13785d107d5296652c8af3044629fa5f6c977280525ae02d8055180124ce7c98f9709fe3cd22a2c96b1266330a140c18d050113c6176878089df198455087e1105e210499d86c309fe4f2a207c4cf17d90c5e267866f0a563a1448883171082210c42387b70f8a1f7c95684ef0a8a0114097840f09e13f7e3eb92c709293f763648fcd8cca3f3278ac6611e290a5e14b82309fb716ac9a14fd1894611fc4154e2980fa4fea4b5c93312d50a9615282f693bf0bb44ef4cf385ca33ca6f5c0db1c51005e00b8dea9f9b183491646918be21a427e5c2771d5d04b629b83ad19a204b4902907921f6469c8c88045020a018c102952881eb0dac1d580f48b834fa4018822d0b8125962fb8fb481eb03d44b24b2d8d2e146c2024a0d941a195a432c32f02c505b663e8b2d0c1a0fd4432925881574d4c055816c9e3b158c9df4ea7823a3a9c78e4fc5900e021c3aa82949f7b1494a104fb982124f227d9c5d91f513ebe2fb86949f5b0f7c7174fa9a74e337a7d0c65f0cc22bf239bc04d02961cda213c523084d3e7e1f983fb0bad3e2e32f866116393e062f3849a82db3e040b64f8985ee081c300914a9f0f294c08e8ca49efb328408e8a509ef32ab408e89ea9ee7089c1128a5a9ee30e3496c46e7844e1b9a2bec2270af93db69d286311039298e113822514c524de33b8663126e0cca683cf5f08f117962f28d069ed71a9c35a83c092470db41c789229ec719c4296833a9ec319747ae480d86120e1c89b880c922324447424f5d8ce614ac19d4f5b98ea0f9c6544f578106020415a48a98cf2175c9868337048222a27aacf6f093d3aee06d82db1d753d463738b089e9b020c8044f4b8a4207b46d54f45809e100a6e6c03f1b17038c6c54c8b9b9a322a2e6c5cd088a171279ecd45104635f279dc54301713cb601792ba9e4f3d9c9834f1d82e64ed2757c5711d5d2816a1d8a0492ef113c4bb425581060952683d4272892341a78dcad30552273a786c2e71e513c1e36481f91e0b0cfc4064eff8c023a5a77ec62f100e1d7c6744e4b9c96495a582c2db077906de0db81611609387e042851298db0db46364d1786de345a4e3c5e7138d164670f85909de7133c4d04af99e5a2be2774c0db253505d61b6833f02e93b6e328864b1df919ee33d867e874f042c1d3817a84e302fc1388b90925307cc290836d12513b0e65c8a069d77107c2e64eaf86163eba745d349021520fe19f883e9cfb17cc4c2467d823a4f347d6867c9cdb17cca764e438d6e0ae2718c44b09f5387e9d0823f0dfd24e636489389c1b178c9f046158c2a3db41238f8494cf0bb45334cf3851e33cc99e430f861e4f82704c5e315a12dce2ec8cf08547178c64d405380a60a8a533c2e71509274e2f18b9c932f0b9c42642f585ce0bd21f1ca67102d029600c80a484130f8c10448ef8cba2dca43dcd411a0508de4e9887b11de226c4a88237132d212e41b884a874b17ac1d245a18abe16823d9cc451812118c616459f81163cba2bcc55f0b3e1ecc2bc4c6d8d2e51721f1c3e318da326a1eec6530caa1f5c1ee842298db0f841f28c6c87c70f8c1f28c509c071464a5845e58bca412249cc697127125ae9bd8cdc876b1aa41da896a99a34c8c6688fcb0a4e33326fec6011bf938060d387069bfb081c31d4ded81160a5261dcc3b277a367a6f5c02d0805367e6cf843708723eca6eec52307f9372e6e58f689b9f22343d0459ba306166c8f34dcd8fae35e26e5c43322f1367e901843d1f4136762df9342987313ac3ce4c29890a2722446c88d1852414461c4003806e00d4001423381ce076a0dbc233036d0f761ee85168eeb1dd421587789b1346246c44d799af2483a6c4cf99086647926bdc5f1281135e6a038f04829f053c9dd457d87ca15f48fe43dd9aee0f722bbc65f10321fa41f285770c624e926b8cf5127ae3d3268bc6970a3a3d4a689d3cb1f9a4c1a67ecf6f057133de7b78f68935f0c044d74cb59ede377c15c4c6388c6121a629c60d290a373a02ec32500ba0cc2600c2b729220ae25f9cdef0bce0d5a52cc227044a29625f7c3ad23dd25fe4bf8b44869b0b2c1a649a18cc2268211ad3ff04691166291845883df0dac0f74b0f8c822c3a5a9c66f16a50a2607082888daf009c36b479d81ce1e722e0ca150b81007e2b8801e851b14741464be9805a4a5a5e1c6a11f7928562b58a1484bf01ec12f4bab8cba205a5b2c5e327392d4e2f18f7c96530b7470f46d780321b5a58fc0ed1e3502de0d680b6882301fc20845db8bb653820eec67303b92c168ed842b23c91c5e32387168d1f201c420868f0c452b4e0f9852112d52b1e359869f1972549a4d7c26506c10bfe20489ae85470a8c17f4aa789ea1b249b64aa383f20fda54cc1f902d924cea4f89329023) (q (ReplayFast.packedGroup 6 0xafe310916c827704ec84740b780be1ebc3d586ef016e000403842bda71a06a4159c14b211d0a0e25280eb09961ebc98d86ef1fed09c66d28da30d7109b6051918c81b317c406c41e786d20c24033927306e6099467941c78cca109a0b3c2e7044a178c0b341bf8e060d5a0ddc3ad23e5043633b88dc821717142e484b726c1036630686770cc61a5c2648c7d0ad20fec7cf86570b7a04347df40bf86f213ba016c64b230e0174307802d142a3dd42c683f5017e4cb47b787690c4218ea05fc6a3017e01d447080c704da0ad205fc697017e4f4c2598b90817f042c175831d02f500b6350860f005a02fc2c4829f093d02fe34c802d1fe6376435186970c9e192c321864d0c1e265c1fa83f3196a1c1c06c82b9017e50bc5c840d98d323fcc39e806301061a5c23e828301360a6c08587970ed2128c07882bf1722108429d87790f420f246ab81b311b100b632591870d461a5c02e860f005a0adc97a83bf0506377c138402d8d42183c2c4849f005a026c02e932d0c1e1a842c4947d050a12540dd80d91ede31f4a0e8d9081b31a5c93b931908be1c1c3ab876910d603c439e8b91094a081425982b30db60d2c0d88aca805b026c016864f0c86183c06c81bf025a02ec48541bf80ba4cb4307802d01360a1406c86970d42162424a927708be06ec98c8d910ed21c1c3ab86db16fe21ac39e834b094a2faa0ddcd0f01762e4206cc6a10b12125406c86ce825b380438e40d98d2e0b6c4ad402d8c1e1a842c4869701b204b401693d3092904b630786a10b1251f402e86a31e6a21e499681bb025a0e3c1de412d8b124cb40dd83c301b2031406b86a128fa376424a845f07a606fc0f3812d0382071a096c589265a079c0d285cf0d2e11f42b982bd1ede02ec2148faf18fa270c33d812c857b376443587070eae1da43d0871b094e2dfc15e935683cf1a5c29b41bf818a035c350869908fa150444985570b76070c9fe886b0ed21b6c76a87750e3a2dfc2528b1f18a906ee0de81bf0376079c321810b07a6193c19b869702be056c5aa84551b9d21e62c486a10c1e127a02ec36f10f2028c291836f0342183c6f783f30a46543c09383311e6a0172456c6c91b510cc61b781eb10f106de5a88d09036e3df45288ca10cbe2b5c1988b9f0fc209a46828841060218bc54688ad0d7d2fde1b9944495af2b5c0db8a5119422d4411185de836f06dc5a848b984ee078a0dbc331173e22e40db8bf705da2ee25d4c46315410c96330883917721a6c0e482dd0ece4b8c65f832495ff0dbc33088390d3617fe0e485fe86630cc4684439b8a52045c983875d0ebe4cec3bf839b1ab914a629180a306de0682198c33116a10d46294817306a10cc61988a010ece2ea2198c1b717ee0de41988d5d267627ce330882e8663087c5ff82dd04ca0a1c56b8aff06de0cc41588d050c1e33ec4f985610c4220725ffc1b717ee0de45dc4ba99e562d4257fc1b717ee2d443308a511a261a6a3b0c65f0ec117fe3b38f26836f06dc35494bf173e2bfc5a8830303d60db40ce811724c906de57f8da9071a0cfc0f5836d07822d440db8cf10bfe2ea42618c6e97533bdc67d83f50c1a523c95982f88bff33c42638c40836f2bfc19f81eb06da0f0441288c518823ccc6bb85ff0bda06dc4708d8896cf088ca8e4aff96a252fc5cf8a51060609a46504a8d8cc24efc31992649433039c69149978cca164c34f8656925b31f481f492b8b120ff2493c65d1f15222e27e8536905312e42ab48219ef229a2406c2311c561f763ee899f044e29a23eec99f15a11e060e285748e2b1b14a5d46918cea35d22edc6770d8e0d0440692a4861f19d4348425595fe1f742ed8821151a0954611818d0f010956290830f175207cc546836d04aa308461185630e2a53445b347159ece1c52410c5db0fba09541878ba91dee307c4108321283a3dfa410c30f1752176c3638ef7183e1f7468b8c1b04aa309c3328c1d111a14dc4108bff2252308a410c6c708320eb477145db984e095461085db18491f766068a19184e1f74612830f17521b1c95283410cee20347e98b668fbb09542ed8c208e2b099c38a93068c2b0b941f7430f84aa3084177c66120f9095612a8c1f1dee2bfa12ac2550b9e17c461282ef101220849af8c2685df0c3c12a85cf0be2309457f87dd151a183c4148fdb0b5a19e42b485971256249c31182dd05da0b841778ba906d6309c91488610372129c382931f04724c6c1c084171402087c30a8cb5085d20a63b388290d051f764cb8efd19bd1e065b385e985ce0fba12acaff0cf215a4332830f125a309c3c08a8d0c1e3dd49f4858d043e08b41ef89fb01761f745ff8a151f3e170460685bd183617a45b386990cce32e4a228361063a396414f825524be2864446853726cd17a650085e90ebe045c08e877f14324b8c0e481eb25ba2ea23eec47d111630947a78ba90fba13c45b347dd8cf2199434c87dc911719e433285eb183218ec5b387dd861237523c0cc27050a2bfc33082e7044648d46128f4f17521e045b383090fba2ffc7868a1906d21fb699392ed24611f7633c8569142a47041fd8c9f0fba04f2187c88b18463fc45d48aff0cc2309c1878c1f1e9e439c612430f844e4ecc18787ed04ca1d9c9728a0116cd3fc64458ba90b9e17ac61283412811222e6118aff05da309c7f88c251fea) (ReplayFast.packedGroup 6 0x17c1ab8b6322fe1c0c86a82bb00f606bc98f408f80724134081842680c310ac2528b6309d61c649cb8da6807b00e4826803d200200a40c290d4807b00f4028c4b3230500f624692f0805300e48268029020a4352014d17d025e039401c904d007a01847b4802922f6120498b81d70df210a46e5843d0e1a0f2c49d9181024245fc0708d3f0846107c27d91331b5e17c411382731bd6151459683fc805301847b4812f01ca00e4826803d010e043c8bc8dcb1fda075c37586ed0e221c04371812300524414261805122fe2d8c213405180720394043810f22f23fb4379877b094a0f34042810700a100a601c904d025e0f7ca6c802921a9018609783df00724134027844d02ba44140a5908f02a645e4030917b079a023c0d4848b0121023e07290d5098600e4826803d04650186252806101ca00f403c84810792023c6b486f90dea1c3498186d50f120484098830508d2139c27685671f8d054e097815d220a052c84781a90072413449d917f021e150c8bd8481012104be01c904d22ee37046a68f690df24c0c8be815d02964414088c12f211d041e27e810721a9043e21f87d6820f00e48268185020a1bac37687010dee05e401c904d030a0d5c0d981b122fe45d425885830aa60a22053c0a7003611d2076c0ed196103a627582b322f9038607083cb0b76041a070c0e1276e460a070d17d22ee1504070854b22fe129c074815d1ed103a684880b70de645ec3bd882b08fa52a2070d17d22ee150488280e11ed202dc074917a81c3111c3eb82b322ee45ec23f84a300fe03bc2a08039209a0d5c03081a901224004040808902fe348c15d80dd096e460a05bd09126f23f42028c4b10db250fc23e900101ca132a01cd17d0072054c0288111016e45dc02c83cb10764bec28f860d1e1d02de088815302ae3da407084a30cf5014601c8357016e350c28f950d02a601441db80e989ea1f5a028c0e9016e01440a983cb087e26d4963810f027903a601c8357016e350c28f950d02ae3da471c8e3b265a0a7c0c782ad22da45ac8bf854f01e203a4882415386ae00e405b81571ed2150471d91790222372c25280eb01c245dc0a9847d0506132c2cb87af0dde00144838991200244cca8684930a3e1624155948d0bf9063e2a385490559054e070917701d602dc01c854106ae384497d9001079a241c8bd86f309023ffa088c4f50071038605b80390a8204448489379105502de01c854102fe02dc800818f220a43540d380e122ee03bc0ea87330dde42440a940e1816e40040c7910521aa069c03d817f0072150407781d50e661ce4377877b01c245e403284a51a460efc7b48dcb132204ec170913300a645b2070c35701c23bb47b440e1816e40040c7910521aa069c01c854102fe03bc0ea87390ef61ccc37781950a420d5c71d806f01c226448998833291a04ec02989690882370a09dc47d091a0bac26540e1879602dc8008051010210a421e91811a7e043c36d8030816f00e42908541010e0b648bb83bf1ed2038488280b7085204ec6e586a707963c3c97d4289a2d60a248b6413b8a42156ca12893b1b9503861df817f21aa04ec56c8f6901c21bd43759317120e45ec21487d71b950b668be815702fe37047b4423391ce023a0ebc90701c236f20a9c3bf1ed100e601c917c816f241c37887350f46435201dc1ad01de1ebc3d880b70dde1cd448389910466400416f9133265a45b201cc03902ae05047b4908f007645e421f81d68077054c8828141211e06a40ab8f6900be03bc01c84291c6e12943ce84eb09ce45fc16c844b230205bc86a807b000a1be438f931f063e45b401d9001030625bc98b923e863f0d5c160824ba30614ec8ba403b82ae3da402f8153220a050484781a901de00e416c844b21aa01ec2528429000a4c7c15d803a800b46042048f6926361bbc4838071200200144b4824b1006166c1678a1084070aec10180dc85b3050484781571ed2075e8bb90910dd61c4451e90d482230d5c23e84851a86400201dca11049500e68be803902a6441201cd17d0076050484781a9105a055c7b4803922ee18ec84886eb0e22044418f89c2822345dc84886ed0dee40040eb9179020f32648c1403ba2fa00e48bb863b02fe435403d81a702ae03bc1ab8f6900be00ec84893410dd61bc41cb873503aa12f43cf82bb05c60bf48b64039a2fa00e40a991050282423c0ab8f6909f604448bc879d09d645fc0838f19079e0f3471188b6840712e48c1410789f61c6c2f884ee8073055c7b48153220a039c0a0908f09f604448bc806500b20f7c08b8e391c764bec1e183cd22f601fc2548dcb0f3a13ac27684e722fe0b6427187b525261c6c49586852266375401c899106021bac3768fc70f261e2410188030da2158c083850508d51c6e8c0862122da4e4c8c144ef875a460a088c0591c7238ec41d871b136a4b1c2b48cb90cea52ca087c111021e0f2c71c8e3b09dd1c6e02c83cb07fe20ec2918913024e01641e5803122fa016441d86db1a7e4b1c27d867513f51b6e36b85a3230519ee3eb917a8c7710e40ab8f688c3b05748be45bb887e45f2277c5af08451156223917c884f051c8474421894e460c30e917e81d306b42a184a701d21cd417681da877f055c8be43579bd2460a175c4a322f5075e48386ed0f1a1bac3c98035090a2d3478b843503ad)))) (q (q (ReplayFast.packedGroup 6 0x29664880a518ee2dec05386811925029e17482850cee0d0c58d866117721f841b987451da631ac11d86ab1296173c12e40a58c2a2c6a047c3790ce23402044c441258d01c6047808900e21f0c01b408f94b20bb40528089044e023a052c03700e20352047c22514c1022653f803700e24c9434140718bd600de01b8e0914ce1f7401b92df1d961a6c91893e500761e1c3ad876704ca274c9939371052a0c641848373030e0d6c1b480458bc6293201bca6704621f7417b8f89006e13d48a440378462299c3ee8f8908523b2c34d803b008a1e1c3a5875b0ece2b445a58ceb26e2098c14a83190986073c01b404594ce1f74765869b24d23bc401d87870e961d6c5348b4326e2098c14a81cf1b8100f67788f5080772bdc77b8bf4806f00dc0eb403983623c42014c16f0102020c9d481451135008e35a86a70f823daa009c0c7059e449a002d17d002610a40118f69000a00ec8bd8445087e46048bb80eb08fe0f1c0474013807645ec009917700463da421c9091016e1bac37685410f1200a43bb905122fd004e0448005800a4414009814722f9004e009908e8047001430e91048027001488290d5002603ac30e8f68802700e48268005220a45f40ae8f691b9600dc4188070800b00f480080050026017c67b40138026150c077803b22f612ac0d6807f0072413401180a71a45008e0229177000a038484780e70046022647d9182804745e401180891b95008e01d917b07921bbc98d80ef0072413401180a524ce3da2073c0130a8603bc0d68039209a1ccc08340e18576004c2a180ef035a0d5c070916d2306039c98187331e01039e01c904d020601148bb800501ce004a070c0e12305039e5b188fb22f1038601c904d020601148bb80130a8603bc0d6862105c646040ed85a30e6645e49818b62808b001401e90010026150c01d917b016e33da002c0130a8600ec8bd800522f201148bb80b708aa3da2022c0050b7645e2002c429008a45dc002917c808b00ec8bd83c90026150c07784ab08fe02dc2658f690f5e029498d8022800b10a401e90010026150c07781ad06ae113422580050e661ebc02281d4814b03a40094089829645f2024c7910e1d01160bf813b1c21004e8be917f0092004c022803d1b963dbc8004045807241348bf80451ed200dc07380710dd61c44088917f007a4004040804922f200e482680451ed200dc07380710dd60d5c0e180890356092a044c081007645ec254806500fe0d5c101879e808b01140098357117500f601c803d2099011601d917b009245e425483c922ee022402286ed014a1054032807f212203bc7b482bd0b2e0aec72e9182811345dc01d917b009245e42548039209a1504077847f016e132c7b487ad0f621bdc39a8f17200202240bf814b1cce423a052c03b22f601248bc84a90f2a4c6c3d780450a8203bc23f84ca808b00ec8bd80299b0e0292009c013005200e4826801322ee0114214803b22f601248bc83c909521504077847f016e132c7b487af08a24c6c3c78af32301004e214803b22f601248bc83c90952019401c904d06ae11342258f69230203bc01b807102de001437587930e2210542cd853b22ea06ac788916b0026070c86a908f020a4cfa014d177007645ec024802908a23da484886eb0f1202964458776805345dc8bc918121aa05bc01d917b01de00e48268045079212a4032807f06ae04140c0802920021884052916d230644cc167853b06fa45d43c58dd70d9a45ac0fe829b04f902961ab862122da460c16793648093072401d917b127645dc1e380ef08fe01242148447088a3da48c0808f8bc651e2024c0e1096a107c00d804880a3145429b404980720d5c03a8eef02c500ee01c904d011e441401d9001007b061c014403b807645e4047910522fa00e482687d70852111c86a8f69075e13f493b403b811e4414024847d0072413401e91771c6e435403d8105034e06040878121007601440428357057603740e291751f9e0b048b6829b014a09f2090c039209a023c88290d50302069c082807b00760144024848f08fa00f48bb808506ae38dc6f7819d06d2043c15d80dd038a45d47e786fd2305043e21584a5078a019407780450f3e4c7c97487090f164c6c09083eb04de08841f1403b809200f48bb842b094a023c88280ef08fa45fc09181ad0a860754265817f0f5e00ec98d810f1ed1041e0ea80a783024352024c051011e44148be8039209a041c024917924921f5c27e844721aa0ebc7b44049814e3da40248973011e00e44f3851d08ed029e252803d22ee0f140328107014e1494047910501de00e4826804508be38dc8488df30dd61e4c3808b4d0ce6435403d8105034e0604385817908361b3490e84d30606159494840a7811e4414077835722fe06b42a1812303aa05fc0534123807a45dc8be87330dde42447b48123200645e2091c03d22ee1ccc37790911ed24c6c8bf810f81d22d32083c03d22ee10a421587d722f1023e01e917722fa02141ab861d1ed203ac047810722f212bc3eb84452302051c847810f01ba069421d410f810a45f430e810722f212bc3eb8445028e423c01e91771ed2424437780d71ed203ac02f8357021e45d40da812308421604788916a82470afc8c0410f85b6460a083d17d084e12948be808f007a45dc30e8f6921221bac38886ef01d6) (ReplayFast.packedGroup 6 0x51ec46f84a9861e257a251c07b00fe38f490f89568927122c4d5898d12ea134c03d807f0a1203543e987711e6e176c0d8448b891611da0bcc1791285122e2ed86c70cc6122c46888a100f601e47d2818918da215a245c6c70cc6123c24580d4891f01ec03e83548917231c44088af18da05dc42a447780fe01f446089d1297e23b479b846b938a1db20d3c1a7035a43c21c6c38d11490f561ea80d488d3289c5e081cf18d1116691187ef0d7e28946854455a7320ae2220c03106223e7221dc17b113a01d2213c11b1b9110868d691cd0732444a20dc69b24ca1d9c1818319044629ca209c20b20f510361138223153910262c385fa8807172c66f43eb85ce37b21eec4c709863d8418b43d5a60e06c21e2c25322a50efe1738db086a31a6c477876721fd05de26181770a5619c4493833a82ef0d447d783bf06a231f4214857302ee06dc18b83ad18fa05dc0db8c6710921e1c7ec8c7d036e2f3419f8e9b1eb90d46263852b0ce2171ca7987cb27da1fe41df835102ee0d1c1ea8f7686a305dc295867125862104423875f0ed61fe41a887df294a4a2c26383c515d20f565858b010d8e0d14596830f14b62c246a98b06878b3c7c0c09306877f0f1491283be878b0f541ee83c507c713e495243c587ba0f141ea83e31dd6291c5de43e39082212456a87871fb22eea1eec4c715f60f0e77b826c877f0f540bf83c3077e131c5d243bf9e9e0efa1e1c3d5022215cc1ee92c310921e1c1e18fd917690f761bc896517690f560bb811118a10f162148f6102ee0c5c62884291ec20c5c7d78c4c8787259462643bf877e131c6028c6710821d7c57d94bd17f90efe2638a16876f0d040bd43b384464f921d7c66117724f9434d82dd043e1dc49e282b08753148451042d98c7e0b620ebc03503ad03b60d580ec87132fb480a40e581ca4c5a1abc3cf08050c7e0318e28857f191415f430593463cb2175c571117d0516335814485c31ad456342df889e32d20a7c155029d0b6e2148c3a85b3193438b42bf8c7a3b6a15ece1f138d0aee27b882483fb0d140fe42b386d21a6422c81c704d900b634e802c85570da4a80429f97620ba454a429b86d20d6a144c661102e088c9a7426d882630f46088c3f126a09540888c3084bb0bb404742218ac64f6a06acb09040603541b58221167a15842f1825d0fd21fdc18d94270c22413c589425d8442397c59e422181aa08847a7825d1685088610180d506d62cfc2ec822116861b1c1a08b45075a19bc74d82338fc21a3a110c3a9167d035606a8220844b17c44a541098c4a340206ac10901aa2cfc2f685e3160631f459e4109968a2c241018af1044a332c31189dd1686201c402837312fe1fe4911836706120d6c132860723a608cc084422585da2bc206ac5d9168a2bc410180a50cbe089460a936903620dcc1848b0901aa12b2112c8450dca09b4578420384ba2d0c1128af106ea29941738202844b0894584425d8bd60972141c3f12805097612e867e84fb10b423f881c84bb19b45934225964e22cc110825d014a197ca7288190fe2201c3f4826d0b9e1a545a28b031ec6411c0ee8225166509b6176862284bb2c9c5a1866d049717ac176884c846722cc2b08563044b2cf406c8b3e84432d140528b1329f62d0c5938b09256e1fa42078b031f5e1a5459e85cf2309080e311880729ca02920fec6c7275d05ce2318173260e1d8c3ae87f72526070e91586310c0906d63308834836728542e041b1874a2e640d88faf036906c60d881b317323f0457241b3836202940e18b5f15ca06cc5c08117099e41ba0e1c1fd0bda2daa0d8cae5036206d45b5822314e2017411041b1844a27fc10f81c31732080c0d84225836a2dac306822189822dd2101c1b516d621d42ee8b94836327fc0e18b9903fa2d7c0d892a483fb02940edc65f14a9070e05285eb0cfa2b920dacb931dee2b920d8cb81068a13e45b581b1036a2e543dd87f503ba2e5a0dac0a5099e137c08b81b283632b945b581b1014906ce5c092a509f22dac1a280a515ca06c45ca840d0ce606cc29289171aee34ec82f83df07c20f9408e8d7916ea2e4c4ff913500e906ce0d98b9b071a19dc3638b81254a13e45b58345014a2b940d88b95081a198c0da81eb02ea070c8f1852d171231b448e82a925b1070e21284231682032400d83d500ea05ec43241b597022dac5ca840d13fe04746cc905f20c24b1c68a852d07ba2e220d9cb81254a13e45b58345014a2b940d88b95081a1b1c6d4894b13fe047482f8fdb20c906c6363830f28122e4c2e7857c835f0bb437041a586ce26f20c7c027002a4fac1174185823a1d820bcc3e104a9054e3a0858e828b19bc3398ccc827715ac2c94131a36a45741298f9a825f1f7470c4123876602e40e78a588243148c308826c822319c4295865f0675043e33289b6820f0d9413a838906bd041628d860d070e041418383f31ec9041630683fb120103a608e8a4281cf17ac34140a5814a2c6a053c80b080d02960708bc50cc2029455280a716f62fdc94e40a7992a3bdc64680a701c22f140528aa50c1e13c41bc821f109e21d464740e19dee32340538965181e03842608c4a81c3029455280a7192a3bdc64685db16f62cb402e8c83145205cc5608c7681ab099478e40a5814a029e64994fb1929029664880a5178a176c5bd85e91635)) (q (ReplayFast.packedGroup 6 0x1cb49498ea91e5622c2092c007001a01ec03f80791146241475487d30e5a0122004c07f2835001e00388c7000e003448f8179001226c472a872712da1ee408e92ad130d0026092800711e60d9c0578dd9001105e6003807710fd049603b8125091e2152092c00700f601e44b681250ede1cac0a8ce75118d0496003825a8143197434d40499cea23f2003c00700ee01fc03e8049014221dc2358124814301ec03f807d0142395439487230fee4cec304923911c9028600684768093001c0508048824b01dc006807b00fa215c91c8858814301fc03e860910021dc4050800d03f9028603f807d0c1220043b880af00f648e449a81b080930034003807700f601e403e887711ca245491c876f0e561e9c5844007815e01dc6ec8367014205440bc8007134e002628c81892919001e1b380af00ee376403f807d0c1220043ff87f70ff21cb43d488070322000443886c50a323d4c69b887280030024003800100f601fc03c807d090e4adc2039067031613041f68049024906460578935128d05e60c884c302f2217a0c8c4c3129905e603f807d1caa1ca439687f7032105460508367001a245447b800d015e376403f807900fa182426187ff12121ea43628519090e3d4c48184c1124a243433885510ac23ef2050c00d00fe01f405089150c121fdc20388a2814302bc28d80771bb20d9c308948d0142194426b8179134e25f4295867102a105e603f807d0c121fbc5509067105e0dcc32f8307230e2572050c367014218ac31280af0a363764308948d00fe01f476781788143028429280af0a3637641b38611291a01dc0a8c07f00fa077ca0f8608814302bc28d80771bb20d9c308948d0a1e05440e880a103bf21dc4d38e550e46488c35e41d18a3637641b380af0c22523403e86250c564efc0bcc07710ee269c7348e5482a3146c03b8dd906ce02bc308948d00fe054435d8aa110ee269c0e792a11ca9054628d850f015e37641b38611291a02844d3852b12f90286237851b00fe01f4304918b0fde0dcc18386110142127c1fd8927105d02be4e8807f00fa3b7c33088c080ef01dc0cd8151256e259a03bc15100ee22640069227123101de03d807900fa01dc7f2825f03a23fba03bc15103be02bc0bc817f0f0601dc04e8097046a14cc29a80b381ba09d4a7c40af82a2265405780b30f9d077e0a881df11d907a632f882e815f054403d807f015d05e60a888c1135605e44ca8661247a01ec9be898082f3054403f807d13a205e43bf87f90c1105e60a881df11da019c1b989d902f2226400689191182232c08b8129046a149452f41df82a2123c460417982a201ec03e88c102f223b4111821682f30a140c64151801a24d40bc8151031905e60bc807b00fe0d0c877417982f214940a8847703d205440ef827b02f212c4140877f04fe4cf2140c07900fa1d5473c427f86e63bbc48d41df80f601f40ef41e980f601f44428883113e0d4c33888888323182c313869a82f305440bc86fd02a205e4140827f04f601ec86d90e9048e43420bcc07b00fa43840bc81e921bd05e60a8866302f2234c6ec807b00fa150c8638189032107a603d807d0d1643720bcc07b00f201f448489b10362223c0bc923883bf0d0c86e415183be097c0ef88d302a207a4a1781df00f601e47f7415183be0a341b78523110e068403d807902a23f9a146c1df00fe01e41468343203d0a360f483db08f20f6455441e983be0dbc03b807b00f201f428e8355051a097c0cf8fe504ee09d42458be903d204a4238926a891714741b7819f08da07a21aac48b00ba249c739807b00fa23941aa8b08891714740ef836f00f601e403e847709263f949f8848b1fd1124e03d807d136206c405292390cbe34ba12dcf37118d07f64648f371145077e05181df1362130c4a941df83fa028c12d898d03be14b44ba425b80fe130c4a2941b129907f60fe809d0146096c23b807b00fa130c4a988cf24721dc44248eeb1285122e261895306f2233a23bc07b00fa23241aa88a284b7147403b8be90e7e110426b8aa883fb147404e80a3136207f423b82350e7e096c55444779362242403d807f00fa06c491c876d0fee18244d341fd921201dc03d807f1bca145428984d909ae14942208feb0361077e03d8947134e26c4283898c82f31db40cd8e78801b003423b80b589ee4a92059c7f700fa01fc30489d0815f38f44b3400d8916124c00689d91302124c245800d02f201fc03d899512ce38f43e587db0fa61cb41cb80af016a01e433892951646077c4608e75016505e62458493001a26542938980801b06240bc88b1254a256427c892f12e20d14363866300f201f44cd8537097e14ac3e389450ede211c79b92c311ae0dcc1b29243077229ac434811d001a41520bcd2a5031213e41a286c70cc601ec03f807909461f4c396877109523cdc25a81fd12ae4b3c73a81792486219a0fec3450d8e4a9427c84a30fa61dc479b84b506ca1f2c3ed807b03fa25b47258ab883fb149c26983450d8e4a9427c84a30fa61dc479b84b506ca1cb43e687c50f7201ec03f8079259e39d41ef84bd12be4aac42e89410faa07f225ec663099212f442e82b30986248225ed4dd155e21cc7db89488953128c3e687c50f7222bc45388ab09a6149ca6e947b095222d225ac4a30f9a1f143dc88d111aa2334268852729ba) (q (ReplayFast.packedGroup 6 0x1ec63d42399dee2caa092cb2b024a32f455b83e9024a178c65e41698bee1662092cab702d224d40924169956e05a4092c125036d05a665b8faf098e0952016c22f06ea2cac662827f02d200b43738cbc82d308e45958661251a2ada016cc7b045e32dc66286c706d600b47a98169047a2e0a0b4cc7b165608bc66381690a462cb451a8ea7195d00b66638b2b0cc21a5c0168caf10224c3c62c427f816a08ba11ec5db045d08e6595822f0606176c5c1422f874a06da092c125165505a62618c58824b088c7e0408b80fa022c5e6407d80fa2f24523812480fb022c5e683430b2e176403e8bc701162f340dd85f7024b2e9c49a8168811753ec5e7407d979e15cc2cb808b00fa0492045c66f16ca4da203ec5d10116188c03e88068117129c0dc866f0ba223e416080f1011608e41c0823d0ec608bc2d087f100fb1f9403e8aea845f091c117423d8cde17442af87e90fea4e546f3422f94022baa076d2650c6a3a8a049c1ab058203b439a8092842308ac7e541f58e7608f20b9c51f005a043a0b4c4c7014904fe60b8b0b1812047495b876124ca1fdc319904f188904d63328ec2800300044ed41018002286207ac0011a4503960008b1e817b000416840ad800214c2049c0011579022e000870480230004008406589720e1201cc135036100a61118b0a800f001c2b485f3007221f42c686a7061e00a42f5816f00ca090c05d8093083a16fc04580ad065a0e3c06e938503ea058a056c6b50d4e21bc1dd93dd01fa4bba049c5f30ad2024a045ca67054a46d2032c5f30ad200e42c6869f10fa001c332867928a2171420e93510c362e341a6821112d100e67d785f300720fe41758007045e19e401485eb000e25dc0bd816f0be600e46ac856907e20fe42eb92f90b160bac4bd8665141a16f4032808b06ce0e4c6938e1309ea33448d882591f2d022e1f8802902de0fe42eb86790cca15a42f9803905d6001c4bb817b27ea090c97c858b12f604545068cb918fa4f1c8568c7103d603d201cc41d005205bc2f986790cca15a421f800712ee05ec1f883f90bae4be403285b9003e04fc9a88334800f00a40b785f30ad2199433c8e6d202a1a241f8869f0cce001c21f844300ca16e4120810b1d5d001e014816f1cda405434f83f10cca15a434486670bae1ad42f98f75049617ac63e867905d635649fa85b90b7a185c08a8a0d19720b84683950114ba02b40038039153e2b6c4f58821158605cc53940398072088c822403986e6458499390ad1a660eac41f818b19a2408a014c5f318fa15a433286791d320e9404582eb27ea00e41258e6d202a1a247ba83f10d6a185c01485b90bae199c65c82e109b2540483180ad1a0e001c9ec8f78807315a42f9808b27ea02ec8f282eb04fe00e422b408b8be631f4a5491e9085215cc045843f088e476c7cc83c708fe03aca3c408b8be647b2032c11502d100e62f980bb1f32162c01c91e9096624b201cc0eb094a17cc03284290b2e24f41e487950f324c6c6c386f724da022c1848b0f064e467c8e8803921e5022e2f98e990ad2199433c92f9020216e4425808109fa409423380bd01160392080c101022a429451190f284ff17cc8f9427ba372091213ac5f907c617ea12fc60f005a3a2a12dc22307d5092e18786a710e9085e2608c6084070ecc5c741fd8bb2337a0efc2e705da29ea0e8c1d1074a339c0ef8faf185d077e0ef83a519cd07460e88cdc83d30da467741df898e24d466b41d19dee2cea0c8c1cf168d062e8058b29051645020c4c455141d05e6a2583d482a319dc5444125978e2f3c5a98bc8820b3bdc64240af8986035203fc301053501f62e992d280f709a431a893e80f3045c29440498cbe1a6a006c5d9194d002679784811dbd001e5848b1513ee2ce45738a6f14d100060008009000e2754334824a801300042f58f2128521fea003c00101ce002440f80070ff23984000857b1611001e40f8007001a207c0038b08801b207c00686650f962754024836500f23ce444b807b134e24e40c4407b8f9601ec03f84c31d522534082899280f3207c3aa807900fa0b9c14840498ed63cdc47240078ed61c9403d8079000e231c79b88f3070e25b473a806710fd00364dc80071381002600086811205001e000807f00fa396c750400180020024006800100921c9c3dc88a311fa47fc4814001809200040578007111e39543958785090502be0248001015e01e403e8e790eb21cac72a80770cc23d0203bc935040501260008077001a214442c88630cbe3d02004c077001a01ec03c88590092228a003c935015d0006003807700f601fc03c8001133621fc4b68e3d0fa61cb40a84001801200040928007014a263403d807f00f238f43e9872d1cea0352000c00700f601fc03e81790ffe1f440c480011e86001c03f807d20ce263a000c007024a02bc36281790ffe1f440c487a910021dc439687f71bb2003403d807d0316241491c800111ae25141b38fcc831705e43ff87d10fde01ec03f85090c5220ba0bcc00700fe01f40bc8609031301ec03f89930a1625f20bcd2931e4207a44b1412580ee01fc03e81250f9e1fdc3048876824b001c03b886900f601fc2858866801301dc092887f10ee01dc003800910d10496006800700f601fc03c81251336247c0e787c909a6261a092c00700f601fc0928e550e46) (ReplayFast.packedGroup 6 0x5c413e86650cc6130c2f18cea84fb1994331838284db208c4e48255890a06120b8cd4b1da205c46c142439bd64ddc332863d0c72198c06e8013027f266409f42418bd63b62114c6652782187c118412f8cca198c118812e83771994331880c827f0eb4772410d8cca0a5a06ccdad0236363a053c129024e0b2c3a7817f0d621ab4142847b130609045f980a702b23cf421490f505b5029e31c8641066e0504747407786f220e2028c15702ba3dbc6b24029805224d4028826d0a72014403b83c3161901de02883c3027e2bf2028c0a70052014433b80771e9e132443a85f10686054445b89fb111a090c05d91f11f2e09648d88deb1a56186c9ba405180520d0c014810d00ee029c26488750be215a4187805b0d521d4c06c952524f63b1c44a80510579029e0538c431866304c09fc11104a9043609f81bb04da3bdc06a8ae9039e04320ddc13f04da00a42ed8ef7161a03541458ae0827f09b47d080770052198c77b8b0d01aa27bc09f86c718d904fe2f18ae9035e2b840338373190e296c584812109862bea086c28d28e9029e7d080a7052219bc086836b00521b1c2ec8228821b06ec14880a70b2e00a409f829914362ebc13e8b6d0612213c1b984ad2742043214cc0a7052204fc33087e1108220bc3f781a5100e1fc42ec8f3f0c46295412393e516b104fe148813f014d06ee2cb80a7052219bc01483ad0bb206ec1a0813f05de0a6214dc66114a90a660148597014e0a4433783ad0bb206ec1a0807706de0a6c6778baf05321faa0ddc02900ee0dbc14d8cef1d3606ec2fd805d14aa1fac363823285370d0c74f4299814e017413685d102410a466238563014e01dc0148b0d0cc217643f093bf0d36201c13287670c460b741768bb306d6176c158821f1fc10a3656a877e851705dc12a4229868208ca053c229014e0ba41cb8597075a0a2a0f4c69903d20632145c5d91f520bdc73f40a784520e5c1df85d9014e296a114cfa104523ecc52d422984520a2c2ec828d0cc23ea2146ca8b00522a5c2b992a509ee095454784c3062d0a2e2cb826d0462089c2e985fb00520d148ad422995d229d40f3c6611f6504fe574884f05da3ddc1b38309001a2c2203bc28d051608a409f8ae903ce1a9c01486630c1a18441598f2514b627bc0c88076851b04fc586428b827e08a457482ed027e2bec145860f161209b42f1825e8517079c184813f0d6a1a9c0148b090c2600341128b0683cf04fc1148ae915c22c3412e8254827f08a409f8bb31dee09b4114813f175e1ad4353869f0d663d4c53a8029077e0fbc5ac8309001a08945d6413f827e1acc35a80290d3e3bdc13682290d4e3d4c30686610d361e1c1df81af28ea4d6c0e4837305163ecc0f3822518090a2e01486770d6a1a9c34f86b31ea629b41a18c6a83cf198435a86b3102e4a2440c819b044633a45b3825b052a3c541808265010e045c1ad81a313f104fe35986b50d3e3bdc13686a71ea62a5c3068c0b0cc2088c09f8f0d03ce287a13ecc151a26212212fc56104f908d63f48406845308a4307826d005218441a08677046a097c60384c31869097e0148fb50b9e176c01c8fd700fd08d638a8028845308a40148fb50b9e0d0435a86a7046a0c3c1d68e9b1f5208cc3378a90846b08a40148fb50b9e0d0435a86a704da08c47b98255046a0ee41dd80fd1b66457211ac3730d661a9c338905316122a4c77a82e71082450436092c31ba214942ab8c34845300a42ed813f988e2c345b885e9152d01fea6280d480530e9458583c30052287409f8bb100fe0dbc307822916de3e4c1d742298cc208a46048c45046a30b462486fb04a908d60148a1d00fe04fc68b86cb0052287403f866104aa23c42928235025216da03fc13f053e2a541118029143a04fc5d886610d364f9499392310ece2dbc1b9826500fe0c4a114c029143a04fc5d8866104be2dbc34d87870452017454a937103920a2c08b828885170da4291819c845304fc3308bb10052287434d875b0f0e097c5b7836904da0a2c54a829f04524dc478a82950392045c0438298851709b43308029143a04fc5d888190fee097c5b7832506e60c246228c790959097e6248029143a04fc5d8837907364b3454a42198ff6210ca608a2480530f0c12f8029152a183ca4a83df030a305a014c0290431097e10f82198bbe305a09fcb0b0432287460b811d2772101c5b7819b027e2a5458592e504ca2d9a09fc13f04da3bdc585413f8432097c61b8a1d02e604fa12fcc49161619843f088411d0a095210cc219297e2dba10cc219186e2c2c12f8c45051601742618c0884bf0ecc54a4219961608645b786c9188a31242f48a950516345c0b987b315a6084c1b98aa0842705cc3648d170752084c029825e85170c0c13682071fa908f62b1823c850312c41bf418b8a3e543a0a1d00b0316050c809427f859e2c1211ec6731de508e62b593e90c1e3cd4018896b0b2904960b08736805b00b40db8b2b0cc2039e9b180e6805b0d0c0928239043e2cac0168bd727ca2e0c1b382ed17720dcc33b8ed306123eea11cc23d18b2049411c8cbd04fe28d41408f750c960c842618cb6850308f462c8239197a17dc260825484ff08f462c8c7b165608e465e811d04fe17dc12a83e10ec109fe5958125047232f4307859507be061211ecb2b047232f4092805d146a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3c1428df70066016c0478d2d1c6635bc73780251bb6121421c8e7b169e00a473880a7888a39da047c083041a37dc02d80330cca08c4142938f00960054331808f04b209346b38e3f1ca2376c2428601169e39042d584451db9023e041938f041a37dc02d80330cca08c4142804b002a198c6928d111a7200946ed84851a96353c5a785ab1a79020e00a805e80cb34f449e826f16d1017e02f80651a420934707406584a6034a02fc0031a5a38541248e328097005400186650cc617e44cc8d4b1cf60934728401580061994331804b0bf226649d08d4b1cf6029c00186650d621ab410580148097017c047805f018a0364025808300c903663328663085218048b24083810616b41d281ba810700a431e86390b86112c76e40658cca0314025823100ca017c06c85ad010503668b284570051031602f85b30b7e3b92025c05f0096023e6a585ad1a9d012e02f804b1d8a16b4764404b80ca017c04785ad22ca00a422b804b014f094c715408f850a01942cb8665011e3ae413787950dee376c1298d85082638b2047c04b0107094c716406580be000c73d85ad1d01018e2258e7680bf000c3108d2d087a00a42e78e810b7e115c001804b04ae385202bc0030c4239aa025c05b15e900de1d287dc804f1ac4320938700063d34357863f28e6198c356818b275a0e9411b4025800609441278d2c802b23d411840138a760cf2001c015000619943318601000600940138d9d006e004a013c037000618f431c804b004e327c6a5801b24a5012e01280370006199433193430bfa004e7628d4b1ede1e940094025806e000c3328663009617f40128d4b009f3b640b08e968097009c01b80030cca18f431c86630b8a535402582071a95012e07d80750036012a01bc003009e1f5c35786ad00ae00dc7874057804e000c02787d700de00a4332866307fa367c27d8541040e3b4405b8eb4809f000c01486650cc6013c21e86011d89013e001803d886600a201bc9790929009e00190f4802b000c3328663040d004e01486af0cca1ab46a5842b1d6a0ff400b86d7009e3e02001c003002a020c01380811ef64ea2001c003067e00dc009866504ea16b474e4037806e000c009866504e900de009805f012a017c0018037018a032411480051a62092470c4037806e017c02b803d0d62000c35283bb0026165c03181c10942107474786631c6237e46988e871d1203bc6f940638d621a941dd863d0c7205ac22285cd00ca37e46988e891b6e30e4749405f867e000a000cdc51c0a39247528ebf1b4203bc16384a50001015e00180370d621a941669358807b1abc3528daa800700dc35786a51b56004c00180370852198c33285f900e20b2c23d82850b5a37ac6a8803d00ae38c4031805f1ae5018e18e832302b2366c6fd8d35023636ea02fcd3118523a1a02bcea5063a3a3a01ec28500ae198c1b9803d074a361402f8e311db9017e331805f0df21bbc4838d1d1a721214234405f9bb63ae202bc6af0cc61ab423e849f1c6235f44e48d44807b0b2c35786b1014e2812001c013007a00dc21486650cc60bdc1428d510bf20bf423d859701be07dc48b808f021a000c68e8d251a8e34a40d68063094e0b0c08940038cca3c4c0018e4d1cca35fc10282c303ea241a001c66300063e0c2a18e311abe30a46ff4003894e0354052800304da357a001c05f035a000c08088231ace0b0c6b5400382fe047402b8d931b2a000c18f86ea811f00f417b82fd03ee245c23d8d51050a00dc214808f1be234847138d630a86272441180d504aa0292047c03d0cc6004c33285f91bd6354431e8639011e186c2e6408f9a8a0924724403d8026173c1d282cd0cc61ac432082c906b60b7433286590076491c43d803d044e057c597808f16ad00de01b89f5059a0b2c31c8641268d02562288e8e806f0eac1d886390c8244dc747401388521abc33286b10cc61ab40098037027e032407d80fd01ee07dc22d845707be060c06c8285030e05c497882a313324b7c1e680950ec2061417593d31bee045c0228ee718010366332866304621f740978d211be205640a680d8830f1abc35886a50d5a352c7058d831d2e208c0ac818704e1060e1ef80f701f6032406286650cc60bcc11487dd037634846b18e1d0546266448384a50b2e1bac3c98415082e13549d2415f8cca198c5ce822715cd04fe121813f048600dc00984290d5e199431e86390cc618fc4cc85970b9253540af84b309722a9c2878cd11d9a3b0449e87950f1a060c71380bb11c62bd20c1c25706fa351c759844d1dad057e1218183006f10a435786b10d4a1ab42f58e97048205840af803683071ac4352833f025e0bcc30f838d03ca0eea09fc33f1d2d004e21486af0d621a9435680130bd63a5c76c815f088e00de0ac814d1c16352c21382708027004c3328663083a04fa009c0370306004a022c6650cc60112009c01305e203741c781e50d621a949ac40138cca18f431c866327ba09cc17c81bb002626620c1c4290cca198c06280c901f603f407b82f304521f740dd8d211be2358c0c194a904fa120471041839ac611f40eb81831ba500de21486650cc61ab46f5824301f603dc0fb817129520f4c23e8dc707be385c01b828b050a352c4e48d828517198c332803725be0a8c14281851e7905c635786ad0936198c3328037050a) (ReplayFast.packedGroup 6 0x7441748285072e000c17b91b706f20634032404b83a20a1401985cf0bee00a4031804b06f2019626381b080c70ba44ee405f926a00ca02bc22305ca19843f6404f97c22f945ae8309043100ce01994fb03a100ce59c804f19b6089c59c803318ca013c66d80a10ece0c4c31988ef07ce3222027c001009e000c02b803318ca183c34c805f139e339202fc1d100be013c02b8ce317ce196c30787e1105e21043f781a5036e521c2e78a5480bf013c001805717ce196c0198c65045a32cc3388c89257e103c52a837300520c1430c4057971e2ce432d804f00060dbc0198c65102e4a2402b8be70986335429081f31e4d015e0d781d0809f2b0c0278ac30006074402b838b17ce0ba468086711965015e001837300ae22b40c6405786e6338c0018369158600cc6328be705d20c241ad82651912197c004403380be336c01983f5005217b4000800300be336c02e860d00ae1a640c689cf17ce322432f8c81158500ce671800300be336c02e8ac300661574329856d055632245c7865f04ce4efa019c00300be336c671805d158618340e885930066036c0648e6300e62e3c1338065005235b43ab8063171e032406d8ac317ce3ba417d82e906f2465a039c00100be336c306858d0b9e164c10f800300ba2b0c34c818d139e2f9c05882e91f8a2efa019c00100be336c306858d0b9e164c10f800300ba2b0c29180330d320da40c689cf25662f9c1748bbf100e1d5414a828f010e099424e94f9294e2b22019cb8f0006017c66d805d0065019602f8cdb0c1a164c10f8ce3000601745618c7d05ea06da031c36d1fba131c66a405f8bc6000c02f8ac307d22ce2030c36903c2067a02fc12119c5015e561804f84062ce2025c18d000500ce56183b31671009e260802880070e940138a3f00063224107893e80070e9400189351671009e49a800280430f9401440138bee0082001c1d10066009c001801316ba282c0bb8bd0804f00cc009804b13e2009c571404b802600cc02589fd03a228c41768cc280971984022c7e10efe120a019c0d5002606c41818a3b04d20292009c3a5002600cc51f867706860c240ff403380260dcc0e88003141628c433882ed1a01004e0e88003074a004c019804514f651141b9866100064afc3388bd0808b0e940098309008a2afca1e8045006607441b98cd3131219843f0883915422ee495f8841039a072c17186710d8612ac056404580661984184804b008a52da025c1cf18b6000c0ef404586e650f2019c00315de03540e7837701aa000c29b8b311c0e3b843ec81fb0c35004e001801301aa2bbc0c8865f1631004e001866100262f9c0c88cd480271984009819100f60292009c00300f601f2001c0130cb6039c00140138bb624d400989f115c60354013cb2502ee0742009c9350bb6004c0128a3b03620344655402587c60056263802880270f8c01484c701c1000e59c8003171e0c0c51f82691911000e009838719c62ce451f8309095a09940018a8c80272b0c32d881725122ce493194bf171d000e08e8c88800300040258edc8003005401280330292058400980010892113c75f80571b8a3ac476b810300c10006000804f002900062e78015004a0004332823102aa056c05d8033004e18f431c866313320a8c96f85c90886000c02f92e3008a047402b400380061ab43328001002a08c4358804d1bee1154357849500c625ca009c015004a1ab435880010cca08c40268df7000611540a480f3278202ec31c86410025018e00a802502b61ac40aa8d5a80bf005400080bb0c7218f4a5485c88003009400a816100c6009c02f9073022e00cc01280150006199435886630d5a389476c8449089e3afc75887dd05720ac4079815b02920b547028dc50352040c0308ed70a7600042d6893080c7000c3108e7680af015c00a4033802a000c35886ad00c633f40194063a1c60052019c015004a058471280270cca198c3ee4027804a00540ad80330972000c3588063031e009c4dd40638066017c08b8063004a0cfc00a807302c214942f588610a7636fc57c80031d4a39dc1cc8e0480c700a42f78025002a000c332866302c239dc76c85fd21c616b471282471c91017e025805f0049012e02580248067009400a803300af058402f403380c6005435786b1022e068c7b78025002a0584214806302fe00cc001866500ae39dc7028ed701e206b42538f83014a075439787390ef6132c1f3899d19da039498a4063804a00540b080250066000c02f8e771c0a3b5c07884a71f06029406a811d10da292c049931480bf36840aa801480af00540018e771d62113c3108ed88097058400a4033804a005435786a502c21552012c0150cca00940148033086e10c474390851d1100ce01286650cc63bfa012c01500ae025474b40158066012c00a80030cca1ac433186ad00be08c415a80630106349469480251a96180421485971e061d0c9cb8d4f0b560192041c6ad00061ac4332823111ea006415a8f2d1e26198c0758259049a394430084291ca2165c0418e3f21221bac3c9826f1c8216ac72940838cca34fc4d689cd1c8239140518b7902564e5c0478d9280c700cc0018665002a012c3318e571c66009473d86010106018c737408f8de6499a041c5970006020c738826f200a1e6a041c003014d00ce00a80030cca198c0418231041a)) (q (ReplayFast.packedGroup 6 0xe94036428f874a292201fc3a5007d01ee1d2807a809f0e94027428d874a267a145c3a508b109f61d2841a84e30e94410403b874a00ea137c3a5237d09b61d28f5a84b30e947bc4257874a3e1a12ac3a516e5094e1d28a6684a30e947f1424f874a34ca121c3a523d509061d289b2846f0e94a824235874a2542115c3a5118508a61d28c7e844b0e945c24219874a32ea10bc3a5165d08561d28b6084270e945f8420f874a3142106c3a5153d082e1d28b1484130e9462e4207874a2f02102c3a518d1080e1d2894e83ff0e9457b41f7874a2b9a0fac3a5164107a61d28bf883cf0e9465241e5874a33220f0c3a51559077e1d28acc83bb0e9454241d7874a2b7a0eac3a517f507461d28c7483970e945d141c7874a33320e1c3a519f107061d28ca883770e945d041b9874a2dda0dbc3a514e5063e1d28b7c83170e944744189874a2d5a0c3c3a51425060e1d28a0282eb0e9452b4171874a2aea0b5c3a514d105a61d28d0a82c30e944fb414f874a28e2046c3a5145901e61d28ca5074a52fc5d0807914a6197c40b9289011901e658483a5029e00cc67a94bf1742198440b928900f2313a0adc817251201e20a7c3a516122b6c0a783b3174105561d281e318e601ea0a7c3a506ca2b6c1c3833f18d619e40db81e7161104eea5a80dc82670e945d08661264e20e434d8adb03921d9c1b783af0d663c9a092c60d07e604ea090c0bb0249046ea4d800280c71a64184806281c73dbc3d281888127118c0e1408da97a2c2203ec11b000501b611389f6806b0f84014400f8d3a05d4178869700060db40f5806d014601f401a800f27aa2e4203ec36d03d61a840ce815502ae3a42036c6a1033d00fe5be93b9164100d634b8d1b074d00ce15d88c5024200cc01a83a5041100d609088c500660ff436482bb03e614842a0828506da05fc1cb82070c02448475b806d01261cc437b807d1bea40ac071808d007e00d48af814f1f4501f675b8f6f00fa0aa47d1915f04a646ea090c8c50a42043c5698213013a0cfc21d407b82b601ec099812082b733ac6608c9b0222340a03dca4d169601ec64d413382b6340a090cbf502422fd45688b4b19fe0e2c2f48b9c824326fc19f86c903e6148409986df1246187c1b988291d5a04820afc85b0005056e0af839700e22fdc0ad935a82bf0e5c6a0815b072e35049ad415b8efa488c35f8671198105663078367061208ac13b943325ca1642027c159009e340a0accca90cbe017452b8b57023a20d43de92ad1999013e5ab8235044e013a0a6c6110a3e024a0a4c5a70b62018a09fd1d923aa13fc875412f8d66390a056caed015a3bdc5ea40ad825e2edc05684c317a502b65ee813f0d8a04bc5db808b15da19845ec88ff256e1fdc0568225005904be5768149025e28220a4c60d17b204fc02e81e914f217a45ad40ad8fc22104a618955282a4da49e482c508c2130c26281b9015904be045811d025d01e603c9306827f2f74a7d8bda825f3bdc5ea876127720f7c5ad84070bbe0a2493294e50fee087c53c83011082403c1b3802d17b2391c5ee400180020a9a095c0010c0504860008f1a823700046364113800224e2086c00111d504160008f5e8207000468a4101800216ba07ec001139d03c6000832e81df00047d540eb80023eda073c001180503960008eaa81c3000436940df80023ec206cc0010831034e0008d8081a300046ea40c580020a4a053c00125f902560008e8281270004938408f80020852041c00107ad01f600082ac80e7000441b406580021ae2031c0010cad013e7068d0a8097146c001403383e6221a009cd790051000e00180330026012c032836d0d8e013c0e3834100c604cc7bf8ad306423dc2027c003009607ac00180330026012c03283410d8e0db41dd83c1009e148c20292851bc5013e0278013042e00a2027c001000600cc009804b00ca3ed42e783410d8e0db4014804f066201cc1e08f1b00fe15dc0824073809607ac001406586821b1c952836d076e4c840ae86e90775013e118804f009600cc1a0800300ca04cc56980f71251019600980639f9200a2027ca630066012c1a08e1b00060db42919285253e07ac011404b809600cc027893517bd013e00a80138066013c4b28033009e17dc0e8804b17a201f4338801317be14ac742891110860f7c27c87c505fe114a009c0330026013e019806509e64a940258bd100c600cc27992a500962bbc5628be30abe07443388003044e174c5a9898b117a15e453d87e30fce13941b789a1009d019603181d1009600cc1f1834317a22f7c51b852b16a62f8a031c04b00660f8c5f0404b80c6012c0198b3500e6023c0258063166a00cc58c806501062cdc1f085f10ad24704588408f87be020e0258063166a00cc039804b03a2018c59a8065166e15a40198b1905da17b43118807101e1edc3c3936f15c60e8c5544065809601940318b3505da00cc33b85d90c46202440287f32446020c0ee8b24810700cc01481d102d23ee2032c04b1611018e69b8ad5100d012e77b8033126a012a02fc379075d012e025805f00ca018c014800300ba317c031800300ba2b3a032c03300ca01ce7d7802880cb131c55f405f999e0744330882f24463a14656404b80be012c0e88003044613c45c583690612015a025c04b0052018e7d78032809717b433083490096) (q (ReplayFast.packedGroup 6 0x94c034914c80070184049869901fa0da40d98065009e002c001821b0a9a067c6aa809524e6071418880c7048202a204ac3691e624a1c12085750ba9002e03080930366013c1b48655044249cc40d950108ea09e445c928703e201ec0cf800b0b25024e34c80fd06d206cc027822d00060534328865508be0a4c25784b306ba49cc03c881b2a023cc41b9826501ca067c1178095039253dc2c781d703aa173c1cf4061831a013ea22804f025a013c0f6804f0a420da40cf89e7022e025c043809300c201ec184836100f209942b086070ff61ffc3dc87a909c2318c1074097809e14844f3811706e60184049807b04da0c241b0807904ca289404b87fb0ce21ee49e78228812f2ad4136409580f201ec117814505162ad43f1826d0bc90186027852106d24eac0278033003a14841b4809d012e01841168095045604ea04ac04f0a4200cc00e809d00c208b404b839080c3046c00182210881013e1b480b3009e184405180eb0d960ed47ab8060809f52fc05981b306d21b2c04a804f06be0d741508655033e0a641408002809f02cc0d9804f06d21a641b98db504ee0a841ac819f034206f4082814d053214f4110821101b9041603c845f29ee08bc33c81051e9211d408d80dd825249aa059c0b301d60cc436540b3809e024c03d80790166117410240b380f2024c03d85610cba44a4104912909a619c40f388410ff2204c4d78606809f02cc0d994bf0d961a641b48065009e074406e8299000612c41c2837f06be0a840cf40dd812601ec26694df038102ce02781c300f20744231800d13e64a4c90f81c680c3148c0518061110e041c0f781bf01ba0a4c0a64093816652fc03c805d06d20034307809308c6198440b882f25121fbc30292370c660994189821f06be4dcc37f41c586d20d7c0e28db8816752fc00e83690d3206cc0e98f530d9608ac116854d033e025c05941d985da081a0e9c1b306d2053408d8003010a19441ec81d28303289403d86070ac608bc304845f0aba0da40d98181053219541108211270e07640e9c60f08823cd40e9859283b30da432a927306ba0b4c9c38647031a206c30b822d03e2186c73e82d88303053422f8608829b06cc14f412d83da221a058c5e300f502ae0018f490531024e0e8820f01260822036c189023a05d2035c0b10d9207e41fb84f500d601b40f9808d022e0cfc54c8973139501b636481f91e0a02c436481f907ee13d4036812d067e07e40f9811701563592096c1f3016201ac036827102c20ecc0c1406d816201ac006806d0cbe205a036c11d0cbe4a24058806b03e607e41b586c9025a087c036807b0c1e405411785d9067e05141198174825b28047828182816304b405a8181004e02c40a681e5001902c605a8027030202c408e820f0a3e08a40f9827105ce0a948b081f90d92155c292881704464a243a387c519d2098c01e9480816302d40fa8217099e009c10581f304e20b9c09693a50a3e0f7c01082ad005201ec7ee860d18a602c47178f55265a1f5c7c2418183e602d4046814f099e06040ec80f8830302d40f98161025a0534783818083b300d49d2418183060ecc138412d825a07cc0b98643022e2ac40fc8d8d011a05d4049814e825b07cc364812d03022a8c4b9418183f21a8c35086c9172209fc5438556825b1a84321869f0d923dbc0968ab103f237f4a4a92610b52155a096cf6f03e64cb49c7875703f21da438386a30d920e5c2a0871d025a0f041de93390302076418e872f0e7a0c7c25093510d9d07ce08b81f30a420db40ce42bd83ea088c0f040238782019407b82a90045089e32e8350806f01ec113800d006d0aee33c8984846f08dc0e18527038d0ae613294ee856b0ad4006816b102e1a6c3dc878726e207246408559054e085c93e81f4856b00340b5816103220352159c429099500a62158028856310c401442ad887200a2155c43d00510a9e21b8028854b17b401442a389fa136a001c51100050a7e28980028533145400142978a2e000a149c46d00050a462868002848311bc001422d8a66000a115c5350005088626b80028423136400141b38a3a000a0b9c6970005056600c896a822708440ac410f879e3c62057cc8b0051024e32f8f6280030aa4000400d801a01ec03c809304164b7c12f4093801a01ec03c8ecb10324b7c308842d08be410c7d6831a801b062411581730416024c006807904de0844057800308e608b43448026815f140c10b400d845e024c1b381730416183c0c48079001a130c06a81130006458405781f4801b0904184800c815f158c337822108c613443fd87fd29ed024e049869703ee06248b080af0a32043c0d940af82e602bc105409383ea45840b9820b000607dc95b88350fee1f4404941b3835e07fa049c18900f22ea4049834b246d05ce0c4825702e6000c8b08f63042d05ce0b9822b22c21f8440382170ce20cec2928e030366173c120862284df15a433c806284af07d40c480d529ca2104742821682cf09bc03c81f722c20b9c0b3800900f6082c30692311f523c7410f85cf290e08ba0f4d4c10c0d079e74281d083cb047410741bb8bc200a20b4c6b70922352415b4133a2261a3489240b981aa06c405c93e480f3079c03c8b0904ae03b203cc1e5161205a403c81e903760de409941e583ce05a4033837303ca19c432f92be80db) (ReplayFast.packedGroup 6 0xde405f8aa10d86012c034400d8196094c005865f00061f8442088070012188c2e782a5007600340ba814f01f23a1463e816d04a90036005865f01961f8440388410076094c31182a50b9e1dfc004800d03a2080c1048e8526b651d41bd81cd017900ee0658070801b032c001816d0a02087c2ef80928017002403c80030382022c046820f0016032c0f08cd900f6458464081910b9e0a940b680a48013002404581c10016032c0f082e9000602348b082bd1e51002e045818f04860bb408481ae8013000c005800d0076002432f87e10efe089433889d7067606c4292802728ea13d423240098076000c005865f01961f8442080090d7e19c49938170801300ec03c80030cbe002405182b480130dcc00180cb0012096406294ee80130dcc32f82e90572002201dc00d000608540c380cb03ba01243ad825b03fd0036001800b0cbe205c94481af030e52f40ff400b8cbe01e40ea817500921d9c00581cb0076075ca5e800c80770ba4133859e8017075432f80cb03ae0ba42cf82650cbe0c24993837306c5000e00181d50382197c00581d7264e0dcc01d8067039500ee00581d7068e04b2005c2510196072c0c493b9022e07541b7805f00921e1c1d081c90339000e03c91610076000c00e805700be002c10581b9041a0dbc34d85ff00ed002e005807b0162097a005c03b0006007402f800b03ea063c0f0824315fd002e8b0803b0006007402b805f0016082c0dc8235041a02fc1bc80850b9e07644ee40858c1e03cc055946f0531002e02f882f24461fbc0ed800b06f22aac5d486c300d3117c060400b82de01243b38787003a05fc0fb818b036e002c10f83130c6651d49ad860503560dec23084c3098a03d201dc003003a015c04581dd040e085432f87e1108207fc9f2821f0076183c26180270426269480a85251f19002e307836f0b9e3dd4a43855d04723e349ed810a8007000c045865f001602b433881148017000c0ff83b30429000e0018661001601a40308369010a01e2005c0030cc2015c34d878726e207243ad82e917720de4142805f048606e4005811b07be00d413e82231f66045c14a822f010e03dca01411b844606d43de86610d361d9c4d4400b80f60a340054003850a000c02b861300f21ad408d806122c20216184869b0fc220646408787010a21043fb85cf26e2087c72381c9057608ba08dc28502cd000e00181f703ea44f43c3804880af458408d805702b6003202bc11b00ae04b40eb81dd04ba05c2096c0790bd2059a08dc057031e085408d81b7025a04bc03840bd8ce21af429780bd0f560aca097cc7d054a328a096c057042a197c64085d9045d046e02e807b00ae3bdc0fb405780ae000a08ac0790006015c1b48207015a4adc28192bf0fee2f2c0c0409381aa45840b081cf0125042e292811a820b102c93e807b07be0412083c1bb1ed904167368079047a08ba07bc6b5034503ce307865104221c4c76340e5827e0ab449940e187fa18444a58343126a352400b86770d421adc025848902d2124409782df01ca37ac07040e587fa18442ed8fc302b2214a070c88b1a564d840728c01061201cc1518933029200f4a268004819f24cc01e91e321da13fc8ef401f868603cc7cc801f01c2479200fc94b0d521a9c1a181511f6a1f5c15691db1c2e0f2c96380cf003d03ce4a586a90d4e0d0c0a88fb502de03841558f910fae0a9c7c78e1707964b1c00fc4b7003e03cc24d80550bae49ac454813d1dd24e3c1b08e3481e7365c43a83fc81c30ac401e8f9881bb00a41568f9080db07040e3806d2559032e065807b17561f9c03c8561117a0032065c00d009e198403c87e1105e201c42087ef019605d40c381a5045e03741768c2a819701e406586610fc2210441787ef06120d9c13485df030a18cc317821f07be07a4a2a81d50b9e0a6a06ec5690d32183c0278679026a09bc065811306ce243c184948710fa03841ef8115288a49cc1b9810b063a02ec0b181c90cc2061441c8186819701e402786610c1e0d9c34c808d011607043f0882f0efe21043f781a5045e15a433c813514aa4a74a3a84830b9e0a941b981c9014a054c27a83890506064c0b240c584ca2a32060c525053d02ce01c93b900fd028e0c491610a4a2b7410b4097830604740c7405f8366458441792930146017c059805f22c2028c35980030366063c04581c106f2025a059ca4f00f1017e8b0869b0f0e20bc99d86b30006148c10581b9040e07449f283030d6e1acc1a7936f00be0a1c1064097a66618b404b40a38a4208dc0d94097a48201e204ac04f000606343538f4a80070da4184927304ca0d741b994bf0006197c00e93271032066c5b381fe810b0ba43c3875b0109024e0c480d52956085a042cce1243501a602781e300f5015e353804f02a90076184804f003a0774176816b06d23af45dc401d809e0e2a005c3e7044d000e0e0804f03c2000c005822f03fa201491193c90a5a08a2005c00b054a013c0f091611f51002e34c806101fa022c02781e100160da4038828328060fe4188805703e9002e34c801d01fa0632001c6990366000c04280c101960334067801d029a03f41354003809e0da400186510ca61914062400380c2024c34c8369036601940278003029a0a642a68655033e0d74939881b0f0203dc0798a5d009e185c34c80fd009e)))) (q (q (ReplayFast.packedGroup 6 0x2ec15f80d70666018c047403981c2087c012807b006605ec00f85890812016c0818309007235dc3eb8fdf01ca012a02dc02500f6007c070858900250136019807100490046012807b0036013402d801080e3051c03840918122409a070c02500f63cb401993c1024217ec00f40d7a00e4dac6f040cf848a36ba056c02500f6004a04cc0cf052d00a6210802901ad025e0138143010b005454d4077936a004a035c1b30531019e1e291ac804b47bc5f7808500d616ac8f08025012e03ec04c402597de02142d591e10b5a001403b80670d561a9c03580ad235e0264012824722ad035e8e591ab0732444204cc03d1f2901c619c833306120272010c071004228bc4278a2a80bb017404c806901fd03162e780c5000700f4001403980fe4f9401c4023905a008c78c40cb8c1a17ea001c133000503166b88002803f007c00140c181c2000a007c00f024502fe00789de817b003c1ca40b78496000a05ac00f1dd102c60078dea815b1a4400140ab926e000a051c00f03f5028600787d8813b003c6384097801e2e1a04ac91b0005024e007883c811f003c8e7408d9552000a045c00f1d29021e00792a8810b236c0014083801e205203ec00f06e101ee27c800280f313dc00140778cea000a038c00f011501b62f8800280d717d40014069801e0bda033c6930005017e0078a8080af003c53e404f801e29da022c00f150501063438002807f023c13d403b8686000a01ac6b529cd00ce33b8002805b000c05d801f0be216cc6a48012804b038c1184021801e000c010808b004a24d41a180a509061df477b9223002a3ebc51b8c9d18ce325a012c00f0006022c49a80a5039e51d43c380a1163a3ebc00a402180062c5c0108935014900860078661008a022a007c0030682000c010803307c60054001803b001e176c05a83e3007e198405281b107aa3fec274876502e600d43de84df099e00b462b8fb30c1a012ca4e8ab2801f000c2ed80b5001e0094052817914650086001804f00820dac1f182a5016a00fc007803b0cc21b1c0128a4b004208ca012c0250005013e00183e3016a00ec08e80528083000c1f180b5007e003c01d804f023a010433080151f662912029c0150149013e00180b5004a0292020c003016a00fc00789e113d2278c4f283dd13d900ce01f8275006500fe0018d7b1692003c01f8041002a01ac01d804981d20292020cef7007500fe0018b49002a00fc05a80a4807f03b401d40238afe04d2007c1eb001d008633786710059003e001805f001e00fc01083fd0b123ed2010c00306da1b1c1e0805f001e014c01f87a5077605fc9528033004205040cc40218006004c3eb86c71fb600846bb8d6109323cb2010c74d00420ab48ee40219e8e3e3c77c8f23018601040d48d8a801f000c024803f00be00841b686c70782003c1dd806705520274011804f032e058c034813700060ca47da80130016015a034c3ff07a20f3c0784067800600fc02f802106da1b1c1e08199024e52fc033829d00d254947e1406980060db436383c100420a740278049007e003c1dd82cd254a004c7da80570d0a002c32a80ee80cf00841b68e4f056d0126001803f008e4a92010c0030d8e0db41dd83c1059a4ae4001803f00be00841fe836d0d8e0f0413983bb25b605fc01d80b5070a004c02487d70e9a1034030811f016e4552010c0030d8e0db41dd83c125b60084001836d0d8e0f0401f83bb059a0be46bd82731a32000c01f805f24f654945e18fb503323beca1b80fd009e245c0674021800635ec001836d0d8e0f04139803f004101867cb8f591e8e030c77c81ad1b99015e00980572562039202fc0030d8e0db41dd83c1059a0cc413993dd0a7d015e6bb8012809f000c363807c809308c48a891111e764762023cf6f1d1900ee00183e3007500fe1f180028077000c05a801501a900de785803d20bd00ce7da800280431094009401da3ba00a48f340118846004a006c0030cea17c418789fb104d002e001867501060a8c080400781ae4a9a001c007042e07d4001800b00d610d2005c257000f002c0068007012e0072006d4bf0005002e330830300161a6c3b38315000e000c035828e8017198400388350f7a0c0c006800b022209a40a7400d800e01b2005c08d02ee08a2003c00d000600cc00893e5006e017401d8007040a07440888208800f000c006803300224f9401b805d0076198441a87bd043e20bc1818021067e009c2618079000e08641178563001500860e38105006a49f2008c021022e000c0068033009e07ac971801080770294261820e80430034027801d81da00fa006c003001a018404a801d00d60a941118402801b003403c8661000601ac0108ef700f600ec0db8fb31f5208bc1528c7d002100ee330800300d61f8442085e903be3a140b8402183ae0ecc0e540118362130c0dc400da2c209f2005c65f099e19c436e40098042041a001c00b0012000c0c381ff049e197c34d8767051252f40ee80cb04290026001800900160034008865f031207dc00187e110820de436185250569004632f80790d361d9c3f0884100760044a5e81ca8023197c34d8767023a0c6440c87f70e5a01241bc837b031609a40c281191e122a3431980470c0a0f1c20880110e421d44100862f1cea05f419d40498cbe4afc3178268807701e40ba818301f2) (ReplayFast.packedGroup 5 0x34c23e80550045001e012807b000e007c0bd80110066006421280890846040c5a085fb0612006c06480db004a01ec21781250162192405480968033001c008801d003212e405881308033007406d80250032050403d8007006e004c0a380110162008423e802324c20eb425d4021804a01eca9280ce803b009400c814100f6001c01b8013028e04e40bd80330a7a0074184802101a2015401380228043001c0bd802500f6004c019801d061201cc00c81390a7a050401b8147026e007c23e80cb0046020493080550922043431b808d05460a7a00ec019027214f4012814100f6001c01b8013028e004400e847d0042008c200805506ae0262011c02500f6007c0628023007a3e5c06190c91df1008e8f1901d0a864322010c02500f6001c00f80110032004c09c853d003a032c09b817b024a0fec2bf802100460ca4078808b05460874025950f0061008e012807b00260fec019930d171a0c2c2f380988043001c012807b0026007c0088019027214f400e83fb024a032c23e8147018a050401b8137008205ec01983ad007e09ec151823f009650ac032805d00fa026c4e581a700c2024401e854323c500760bd802500f600cca92807f003a0cac9d08fa7048a03448ae82cb00aa088c1578027010900760028daf012645741248f9a8033009403d800702f600640108023084a004c0148163003a0dfc32a92f1013100a6012807b022e02ca011c0db016a02aa010c02500f6001c00f80cb0042004c0578425084620b405181628043009403d8007003e032c00c804102f600cc01081630046148c0328195004a01ec003801f019600cc0bd80190042058c01185232a1e05fc02c92c708fa00449f783cd0bae0cdc04380b51a3e018401e91e68043009403d801d0052008402640298caa00cc0958021819a3e7c2fd401d80660ce419b82d70139006615f802500f6001c00f804102f600440198309011a040c19c8337099a004c06e93a125ce0dcc44880732a4a161400c802b18e6044c151804b0042281c03484dd02c61eec3df81c929ae1fdc3c3849b02860e7422f805f282a0112003c011004a01ec019806f029605747b78157057e001c1848a41011a0ce419b84cd200e08ec97993a125ce0dcca15802b005e03ec15182af0286057c00e802907be3d144b0802109ba1eec0288749017e0982014c03524e50076157802500f6025a003c025029601ec7b7815d002200cc00e8095066e1dcc97993a10c9e0c2c21280ab00863ff40638007028622ec03a801b005200e402b84c3009d00e62da8496803b009403d808f117602d42128d1f00390046012807b0066004401c814b00ea)) (q (ReplayFast.packedGroup 4 0x2400f85b3002202c4016803d00cd0046003802500f6002400f832b0b6604e4036853d001b009403d817b00660042005c00902f6001c019802500f6007c0368015001604a400c800d1e32043c686856f014e02f406f400d804a0504003807b0012007c00987d70b6616746f0800d052d0066012801500160504003807b0012007c04a85b30026009400a800b00f6045c1ef94ad00a50056003802500f6002400f806d008205ec0a38019012a1dcca1685b3011a004c1fe80d900290066003802500f6002400f806d00360ff400c401b804a001c03d8009003e01b4020817b01b203ac00ac01501710066003802500f6002400f806d0066004c2d985a5009a0b3475d8f2d1b5d002e012807b0012007c0bd80070066058c09b80190652006c009800b01ce057c05a401b8012058c00c832d000a0094194800700f6007c036804102f600cc1fe8d4901a611f497180eb013e01a405a80870036385c01140198012001c012807b003e01b40cc801d290637741fe848d1a1a0d5c00c8298803b009403d8009003e001c00987d70b662e34035800d804a01ec00480130fae222c0724009804a0024006815d008d003603d80248013009403d8007001a005406a80a500120124076400d816e02ec006401ba0b2091c822401991160262008c01307fa) (q (ReplayFast.packedGroup 3 0x3d1c00285b3000500060088007004a01ec004801f000216ac7cd400180660044006830d000e009403d8009003e01b4020800b02f601dc05681631e1635241fe81391b5e11f40588069000214f4011400d800e009403d8009003e01b4020800b02f600cc2d9802d015a3d6400b83fd001e26d430880c102c63c2c195800d0292043444582908023001c012807b0012007c036800b000a16cc008882d1e32004a008c02500f6002400f800700da00142d98163002200da002c02500f600141248015007a0ab400c841f1c2e3cb48a84019804a01ec0568d4922a50056002824d016236bc6a482ad23550046012807b000e) (ReplayFast.packedGroup 1 0x3b000201e40124001800e009403d8009003e002c00080a1010601342d6802d02610006003802500f6002400f806d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33765 : (runProg 6 (evenMask 217) (s33765,get4 s33765 0) p33765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h54 h55 h56 h61 h64 h76 h77 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33765 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R Z6961 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4975 u117 117),(R Z7802 u55 55),(R u1 Z817 1)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R (R Z2718 u84 84) u120 120),Z6324,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4191 u90 90),(R Z7192 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),Z5242,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 Z1928 40),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6530 u55 55),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z7409,Z387⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨Z2313,(R (R Z5859 u117 117) u127 127),Z2313,Z2313⟩,⟨Z3385,Z6729,Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z4615 u107 107),(R Z7595 u28 28),Z653⟩,⟨(R Z1574 u27 27),(R Z5552 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2590,Z6092,Z2590,Z2590⟩,⟨Z3616,(R Z6829 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z6997 u28 28) u44 44),(R u65 Z26 65)⟩,⟨Z873,(R Z5003 u107 107),Z873,Z873⟩,⟨Z1814,(R Z5675 u107 107),Z1814,Z1814⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6378,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z292,(R Z4259 u90 90),(R Z7250 u28 28),Z292⟩,⟨Z1112,(R Z5267 u127 127),Z1112,Z1112⟩,⟨Z1977,(R Z5781 u106 106),Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6576,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4471,Z7466,(R Z461 u12 12)⟩,⟨(R u91 Z1374 91),(R (R Z5380 u90 90) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2390 126),Z5974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6753,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u77 77),Z4654,Z7671,(R Z703 u77 77)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u55 55),(R Z6154 u44 44),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3663,(R Z6859 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7081 u55 55),(R u1 Z42 1)⟩,⟨(R u91 Z958 91),(R Z5035 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨(R u121 Z2953 121),Z6422,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4307 u90 90),(R (R Z7289 u44 44) u55 55),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5288 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5805 u107 107),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6642,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4511 u127 127),(R Z7512 u28 28),(R u76 Z576 76)⟩,⟨(R u91 Z1427 91),(R (R Z5399 u90 90) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨Z3505,Z6779,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4691 u127 127),(R Z7717 u55 55),(R u71 Z748 71)⟩,⟨Z1658,Z5606,Z1658,Z1658⟩,⟨Z2659,Z6208,Z2659,Z2659⟩,⟨Z3716,Z6887,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u106 106),(R Z7134 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5199 u90 90) u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1874,Z5726,Z1874,Z1874⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6472,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4400,(R Z7340 u77 77),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5328 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2161 u46 46),(R Z5831 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3328,(R Z6705 u55 55),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4574 u106 106) u117 117),(R Z7548 u44 44),(R u76 Z592 76)⟩,⟨(R Z1498 u77 77),Z5519,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2512 57),Z6044,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6804,Z3566,Z3566⟩⟩,⟨⟨Z787,(R Z4927 u106 106),(R (R Z7750 u28 28) u44 44),Z787⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨(R u56 Z2678 56),(R Z6266 u77 77),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3763,(R Z6916 u55 55),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z6971,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z4982 u107 107),(R Z7827 u44 44),(R u1 Z827 1)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6340,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z262,(R Z4219 u107 107),Z7204,Z262⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨Z1955,(R Z5766 u106 106),Z1955,Z1955⟩,⟨Z3115,(R Z6542 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z402 1),Z4443,Z7417,(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5359 u90 90) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,Z6737,Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4621,(R Z7614 u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,Z5559,Z1581,Z1581⟩,⟨Z2602,Z6104,Z2602,Z2602⟩,⟨Z3620,Z6837,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7012 u44 44),(R u65 Z30 65)⟩,⟨Z882,(R Z5014 u106 106),Z882,Z882⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R u57 Z2936 57),Z6392,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,(R (R Z4274 u90 90) u106 106),(R Z7261 u44 44),Z296⟩,⟨Z1118,(R Z5272 u106 106),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5788 u106 106) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),Z6592,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4478 u107 107),Z7472,(R u76 Z477 76)⟩,⟨(R u91 Z1379 91),(R (R Z5384 u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z5982,Z2404,Z2404⟩,⟨Z3455,Z6758,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R Z7688 u28 28),(R u7 Z710 7)⟩,⟨Z1638,(R Z5589 u107 107),Z1638,Z1638⟩,⟨Z2644,(R Z6172 u77 77),Z2644,Z2644⟩,⟨Z3677,Z6867,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7093,(R u65 Z62 65)⟩,⟨(R u20 Z973 20),Z5040,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1854,(R Z5707 u127 127),Z1854,Z1854⟩,⟨(R u121 Z2957 121),(R Z6434 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4371,(R (R Z7297 u28 28) u77 77),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z5812 u107 107) u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u126 Z3306 126),(R Z6650 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4531,(R Z7518 u44 44),(R u76 Z580 76)⟩,⟨Z1458,(R (R Z5404 u90 90) u117 117),Z1458,Z1458⟩,⟨Z2486,Z6020,Z2486,Z2486⟩,⟨Z3512,Z6785,Z3512,Z3512⟩⟩,⟨⟨Z758,Z4704,(R Z7732 u55 55),Z758⟩,⟨(R u1 Z1672 1),(R Z5612 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6226,Z2663,Z2663⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R Z7148 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5206 u90 90),Z1038,Z1038⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z6492 u55 55),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4413,(R (R Z7352 u55 55) u77 77),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R Z5340 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2206,(R Z5839 u117 117),Z2206,Z2206⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z596 76),(R Z4584 u106 106),Z7567,(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),Z5524,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R Z6808 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z795 76),Z4932,(R Z7757 u28 28),(R u76 Z795 76)⟩,⟨Z1734,(R Z5631 u127 127),Z1734,Z1734⟩,⟨(R u56 Z2683 56),(R (R Z6280 u44 44) u77 77),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3780,(R Z6923 u77 77),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z6981 u55 55),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4987 u117 117),(R Z7832 u55 55),(R u65 Z847 65)⟩,⟨Z1782,(R Z5666 u106 106),Z1782,Z1782⟩,⟨(R u126 Z2818 126),Z6352,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4232,Z7224,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),Z5253,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1968,(R (R Z5770 u106 106) u117 117),Z1968,Z1968⟩,⟨Z3119,(R (R Z6556 u28 28) u44 44),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),Z4450,(R Z7445 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5365 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u77 77),Z5954,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3422,Z6741,Z3422,Z3422⟩⟩,⟨⟨Z692,Z4630,(R Z7631 u55 55),Z692⟩,⟨(R u91 Z1590 91),(R Z5565 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,Z6116,Z2610,Z2610⟩,⟨Z3641,(R Z6841 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7020,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5021 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1824 40),Z5687,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2945 57),Z6404,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4283 u90 90),Z7270,(R u7 Z304 7)⟩,⟨Z1124,(R Z5277 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R (R Z5792 u107 107) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z6614 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4486,Z7490,(R Z515 u12 12)⟩,⟨(R u91 Z1387 91),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2423,(R Z5990 u28 28),Z2423,Z2423⟩,⟨Z3470,(R Z6764 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4671 u127 127),(R Z7694 u28 28),(R u7 Z719 7)⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨Z2648,Z6184,Z2648,Z2648⟩,⟨Z3692,(R Z6878 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,Z7101,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z5049,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1864,(R Z5715 u106 106),Z1864,Z1864⟩,⟨(R u121 Z2961 121),Z6442,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4383 u106 106),(R (R Z7319 u55 55) u77 77),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6666,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z584 76),Z4548,(R Z7523 u28 28),(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5410 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2501 u104 104),(R Z6028 u55 55),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3524,Z6791,Z3524,Z3524⟩⟩,⟨⟨Z778,(R Z4715 u117 117),(R Z7739 u28 28),Z778⟩,⟨(R u65 Z1695 65),(R Z5617 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2667 56),(R Z6236 u77 77),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3739,Z6895,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R Z7157 u55 55),(R Z163 u12 12)⟩,⟨Z1047,Z5228,Z1047,Z1047⟩,⟨Z1908,(R Z5748 u117 117),Z1908,Z1908⟩,⟨(R u57 Z3030 57),Z6506,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4418 u127 127),(R (R Z7359 u28 28) u77 77),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1210,(R Z5345 u90 90),Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z5845,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,Z6717,Z3355,Z3355⟩⟩,⟨⟨Z605,(R Z4591 u107 107),Z7586,Z605⟩,⟨(R Z1547 u90 90),(R Z5531 u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z6814 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z799,(R Z4944 u90 90),(R Z7766 u28 28),Z799⟩,⟨Z1741,Z5636,Z1741,Z1741⟩,⟨Z2694,Z6294,Z2694,Z2694⟩,⟨Z3786,(R Z6936 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R Z6992 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4993 u107 107),(R (R Z7851 u44 44) u55 55),(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5671 u106 106) u127 127),Z1791,Z1791⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6362 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z288,Z4247,(R Z7244 u44 44),Z288⟩,⟨Z1104,(R Z5259 u107 107),Z1104,Z1104⟩,⟨(R Z1973 u104 104),(R (R Z5775 u106 106) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6564 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z446,Z4463,Z7453,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5374 u90 90) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z5964,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R Z6747 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R Z699 u77 77),(R Z4646 u127 127),Z7636,(R Z699 u77 77)⟩,⟨Z1614,Z5570,Z1614,Z1614⟩,⟨Z2616,(R Z6132 u28 28),Z2616,Z2616⟩,⟨Z3647,(R Z6846 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R (R Z7058 u28 28) u77 77),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5027 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),(R Z5692 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2949 121),(R Z6410 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4294 u90 90),(R Z7277 u55 55),(R u7 Z312 7)⟩,⟨Z1128,(R (R Z5281 u107 107) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3210 126),(R Z6626 u55 55),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4498 u117 117),(R Z7500 u55 55),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1391 91),(R Z5395 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5998,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3475,(R Z6772 u77 77),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),(R Z4679 u117 117),Z7705,(R u7 Z725 7)⟩,⟨Z1654,Z5601,Z1654,Z1654⟩,⟨Z2655,(R Z6196 u28 28),Z2655,Z2655⟩,⟨Z3710,(R Z6883 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R Z7118 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z989 20),(R Z5195 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1868,(R Z5720 u107 107),Z1868,Z1868⟩,⟨Z2965,Z6452,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z331 71),Z4392,(R Z7326 u77 77),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5306 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5824 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z6694 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),(R Z4559 u106 106),(R Z7528 u28 28),(R u76 Z588 76)⟩,⟨Z1484,Z5509,Z1484,Z1484⟩,⟨(R Z2505 u104 104),Z6036,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3533,(R Z6796 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z782,(R Z4731 u127 127),(R Z7745 u28 28),Z782⟩,⟨(R u65 Z1703 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6248 u77 77),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3758,(R Z6900 u55 55),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R Z7171 u55 55),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5238 u107 107),Z1060,Z1060⟩,⟨(R Z1922 u117 117),(R (R Z5755 u106 106) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6524,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4429 u106 106),(R (R Z7393 u44 44) u77 77),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5351 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),(R Z5852 u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R Z6721 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4600 u107 107),(R Z7590 u28 28),Z621⟩,⟨Z1557,(R Z5541 u127 127),Z1557,Z1557⟩,⟨(R Z2582 u54 54),Z6076,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3611,Z6818,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z803 76),Z4967,(R Z7792 u44 44),(R u76 Z803 76)⟩,⟨Z1754,(R Z5648 u117 117),Z1754,Z1754⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6310 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R Z6949 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z6962,(R u1 Z5 1)⟩,⟨(R u1 Z821 1),Z4977,(R Z7813 u44 44),(R u1 Z821 1)⟩,⟨(R Z1762 u106 106),Z5657,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2738,Z6328,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4199,Z7193,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5243 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,(R Z5761 u106 106),Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6532 u55 55),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4435 u107 107),Z7411,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5356 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5862 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6731,Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4616 u107 107),(R (R Z7596 u28 28) u55 55),Z654⟩,⟨(R Z1578 u27 27),(R Z5554 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2596,Z6094,Z2596,Z2596⟩,⟨Z3617,Z6831,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R Z6998 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z5005,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1815 u107 107),(R (R Z5676 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z6380,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4263 u90 90),(R (R Z7253 u28 28) u44 44),Z293⟩,⟨Z1114,(R (R Z5268 u106 106) u107 107),Z1114,Z1114⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5782 u106 106) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 Z3199 126),Z6580,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4474 u106 106),(R Z7467 u55 55),(R Z462 u12 12)⟩,⟨(R u91 Z1375 91),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R Z6754 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z704,Z4656,(R Z7683 u44 44),Z704⟩,⟨Z1633,(R Z5586 u127 127),Z1633,Z1633⟩,⟨Z2640,Z6162,Z2640,Z2640⟩,⟨Z3665,Z6861,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7084,(R u1 Z43 1)⟩,⟨(R u91 Z961 91),Z5036,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1848,(R Z5701 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2954 121),Z6424,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4308 u90 90),Z7290,(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5806 u107 107) u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6644,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4519 u107 107),Z7513,(R u76 Z577 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5401 u90 90),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u40 Z2463 40),Z6008,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3506,Z6780,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4692 u127 127),(R Z7727 u44 44),(R u71 Z749 71)⟩,⟨Z1659,(R Z5609 u106 106),Z1659,Z1659⟩,⟨Z2660,Z6212,Z2660,Z2660⟩,⟨Z3718,Z6888,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u106 106),(R Z7135 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5200 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6480 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4404,(R Z7341 u77 77),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),(R Z5332 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5833 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3333,(R Z6708 u55 55),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4575 u106 106) u117 117),Z7555,(R u76 Z593 76)⟩,⟨(R Z1499 u77 77),(R Z5520 u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z6805 u55 55),Z3568,Z3568⟩⟩,⟨⟨Z788,(R Z4928 u107 107),(R Z7751 u28 28),Z788⟩,⟨Z1724,Z5627,Z1724,Z1724⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6268 u77 77),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3775,(R Z6919 u77 77),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R Z6972 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4983,(R Z7828 u44 44),(R u65 Z840 65)⟩,⟨Z1770,(R Z5662 u127 127),Z1770,Z1770⟩,⟨(R (R Z2744 u54 54) u61 61),Z6342,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4221,(R Z7205 u28 28),Z267⟩,⟨Z1082,(R Z5248 u106 106),Z1082,Z1082⟩,⟨Z1956,(R (R Z5767 u106 106) u127 127),Z1956,Z1956⟩,⟨Z3116,(R Z6544 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z404 1),Z4446,Z7420,(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5361 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2321 u61 61),(R (R Z5871 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,(R Z6738 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4622,Z7616,(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,Z5560,Z1582,Z1582⟩,⟨Z2605,(R Z6108 u77 77),Z2605,Z2605⟩,⟨Z3632,(R Z6838 u55 55),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7014,(R u65 Z31 65)⟩,⟨Z897,(R Z5016 u106 106),Z897,Z897⟩,⟨(R u40 Z1819 40),(R Z5683 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2939 57),Z6394,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R (R Z4275 u90 90) u106 106),(R Z7264 u55 55),Z297⟩,⟨Z1119,(R (R Z5273 u106 106) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z5789 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),(R Z6597 u55 55),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4479 u107 107),(R Z7473 u55 55),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1381 91),(R (R Z5385 u90 90) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,Z5984,Z2407,Z2407⟩,⟨Z3456,(R Z6760 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),Z4667,(R Z7689 u28 28),(R u7 Z713 7)⟩,⟨Z1640,Z5591,Z1640,Z1640⟩,⟨Z2645,Z6176,Z2645,Z2645⟩,⟨Z3689,(R Z6868 u55 55),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,Z7095,(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z5041 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1858,(R Z5710 u106 106),Z1858,Z1858⟩,⟨(R u121 Z2958 121),(R Z6436 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4374,(R Z7298 u77 77),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5294 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2052 40),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6652 u55 55),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4536,Z7520,(R u76 Z581 76)⟩,⟨Z1461,(R Z5406 u90 90),Z1461,Z1461⟩,⟨Z2487,Z6022,Z2487,Z2487⟩,⟨Z3515,Z6786,Z3515,Z3515⟩⟩,⟨⟨Z761,(R Z4706 u127 127),(R Z7733 u28 28),Z761⟩,⟨(R u65 Z1689 65),(R (R Z5613 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z6228,Z2664,Z2664⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R Z7151 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z5222,Z1041,Z1041⟩,⟨Z1897,(R Z5737 u127 127),Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6494 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4414,(R (R Z7354 u28 28) u77 77),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u20 Z1199 20),(R (R Z5342 u90 90) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2207,Z5841,Z2207,Z2207⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4586 u106 106) u127 127),(R Z7568 u28 28),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),Z5525,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z6809,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z796 76),Z4935,(R (R Z7763 u28 28) u44 44),(R u76 Z796 76)⟩,⟨Z1735,Z5632,Z1735,Z1735⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6284 u77 77),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3782,(R Z6925 u77 77),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R Z6982 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4989,(R Z7838 u44 44),(R u65 Z849 65)⟩,⟨Z1787,(R Z5667 u106 106),Z1787,Z1787⟩,⟨(R (R Z2821 u117 117) u120 120),Z6356,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z271,Z4234,Z7236,Z271⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5254 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,(R Z5772 u106 106),Z1969,Z1969⟩,⟨Z3120,(R Z6558 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z427 65),Z4452,(R Z7446 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5366 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u77 77),Z5956,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3424,Z6742,Z3424,Z3424⟩⟩,⟨⟨Z693,(R Z4635 u117 117),(R Z7632 u55 55),Z693⟩,⟨(R u91 Z1591 91),Z5566,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨Z3642,(R Z6842 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7021 u55 55),Z35⟩,⟨(R Z913 u84 84),(R Z5022 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1825 40),Z5688,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2946 57),Z6406,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4288 u90 90),(R Z7271 u55 55),(R u7 Z305 7)⟩,⟨Z1125,(R Z5278 u107 107),Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5794 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3207 126),Z6618,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4490,(R Z7491 u28 28),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1388 91),(R Z5390 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,(R Z5992 u28 28),Z2429,Z2429⟩,⟨Z3471,(R Z6766 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z4672 u127 127),(R Z7695 u28 28),(R u7 Z720 7)⟩,⟨Z1650,(R Z5597 u127 127),Z1650,Z1650⟩,⟨Z2649,Z6188,Z2649,Z2649⟩,⟨Z3696,(R Z6879 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z7104,(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z5052 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1865 u104 104),(R (R Z5716 u106 106) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2962 121),(R Z6446 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4386 u107 107),(R Z7320 u77 77),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5302 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5819 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R Z6672 u55 55),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z585 76),(R Z4551 u127 127),(R Z7524 u28 28),(R u76 Z585 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5413 u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2502 u104 104),Z6029,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3527,Z6793,Z3527,Z3527⟩⟩,⟨⟨(R Z779 u12 12),(R Z4716 u117 117),(R Z7741 u28 28),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5618 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2670 20),(R Z6238 u77 77),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3741,(R Z6897 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4099,(R Z7167 u44 44),(R u76 Z185 76)⟩,⟨Z1049,Z5233,Z1049,Z1049⟩,⟨Z1919,(R (R Z5749 u117 117) u127 127),Z1919,Z1919⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4419 u127 127),(R (R Z7360 u28 28) u77 77),(R u71 Z361 71)⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨Z2285,(R Z5846 u127 127),Z2285,Z2285⟩,⟨Z3359,Z6718,Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4594 u107 107),(R Z7587 u55 55),Z609⟩,⟨Z1553,Z5534,Z1553,Z1553⟩,⟨Z2560,(R Z6062 u28 28),Z2560,Z2560⟩,⟨Z3606,Z6815,Z3606,Z3606⟩⟩,⟨⟨Z800,(R Z4946 u90 90),(R (R Z7768 u28 28) u55 55),Z800⟩,⟨Z1744,(R Z5637 u127 127),Z1744,Z1744⟩,⟨Z2695,Z6300,Z2695,Z2695⟩,⟨Z3787,Z6939,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z6993 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4998 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R Z5672 u107 107),Z1792,Z1792⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6364 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,Z4248,Z7246,Z289⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R Z1974 u104 104),(R Z5777 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6565 u28 28) u55 55),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z450,Z4464,Z7461,Z450⟩,⟨(R u91 Z1369 91),(R (R Z5375 u90 90) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2382 126),(R Z5968 u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,(R Z6748 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R Z700 u77 77),(R Z4647 u127 127),Z7637,(R Z700 u77 77)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5571 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6134,Z2623,Z2623⟩,⟨Z3649,(R (R Z6847 u28 28) u55 55),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7072 u28 28),(R u1 Z39 1)⟩,⟨Z917,Z5029,Z917,Z917⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u121 Z2950 121),(R Z6412 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4296 u90 90),Z7281,(R u7 Z314 7)⟩,⟨Z1129,(R Z5283 u107 107),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z5800 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3230,(R Z6628 u55 55),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z573 76),(R Z4499 u117 117),Z7501,(R u76 Z573 76)⟩,⟨(R u91 Z1392 91),(R (R Z5396 u90 90) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2451 u127 127),Z6000,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3498,(R Z6773 u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),(R Z4680 u117 117),Z7710,(R u71 Z736 71)⟩,⟨Z1655,Z5602,Z1655,Z1655⟩,⟨Z2656,Z6198,Z2656,Z2656⟩,⟨Z3712,Z6884,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R Z7127 u55 55),(R u65 Z71 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5196 u90 90),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1869 u104 104),(R (R Z5721 u107 107) u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4393,(R (R Z7331 u55 55) u77 77),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5308 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5826,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3324,(R Z6696 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z589 76),(R Z4562 u106 106),(R Z7529 u28 28),(R u76 Z589 76)⟩,⟨Z1495,(R Z5512 u107 107),Z1495,Z1495⟩,⟨(R Z2506 u104 104),(R Z6038 u77 77),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3534,Z6797,Z3534,Z3534⟩⟩,⟨⟨(R Z783 u12 12),(R Z4732 u127 127),(R Z7746 u28 28),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5623 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2675 20),(R Z6252 u77 77),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3759,Z6909,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R Z7173 u77 77),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5239,Z1070,Z1070⟩,⟨(R Z1923 u117 117),(R (R Z5756 u106 106) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3071,Z6526,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4430 u106 106),(R (R Z7396 u55 55) u77 77),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),(R Z5352 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5855,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3380,Z6723,Z3380,Z3380⟩⟩,⟨⟨Z623,(R Z4602 u107 107),(R Z7591 u28 28),Z623⟩,⟨Z1562,(R Z5544 u106 106),Z1562,Z1562⟩,⟨(R Z2585 u54 54),Z6080,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,(R Z6819 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z808,Z4968,(R (R Z7793 u44 44) u55 55),Z808⟩,⟨Z1757,(R Z5652 u127 127),Z1757,Z1757⟩,⟨(R (R Z2715 u84 84) u120 120),Z6314,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,Z6957,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z6964,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4979,(R Z7816 u55 55),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),Z5658,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6334 u44 44),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,Z7199,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R u40 Z1937 40),(R Z5762 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3105,(R Z6536 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R Z7413 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5357 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6734,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4618 u107 107) u127 127),Z7602,Z657⟩,⟨(R Z1579 u27 27),(R Z5557 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2598,(R Z6098 u55 55),Z2598,Z2598⟩,⟨Z3618,Z6832,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R Z6999 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z877 20),(R Z5008 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R Z5678 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2933 57),(R Z6386 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,(R Z4266 u90 90),(R Z7255 u28 28),Z294⟩,⟨Z1115,(R Z5270 u106 106),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5784 u106 106) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3200 126),(R Z6586 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4475 u106 106),(R Z7470 u44 44),(R Z464 u12 12)⟩,⟨(R u91 Z1376 91),(R (R Z5382 u90 90) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3452,Z6756,Z3452,Z3452⟩⟩,⟨⟨Z705,(R Z4658 u117 117),(R (R Z7684 u44 44) u55 55),Z705⟩,⟨Z1634,Z5587,Z1634,Z1634⟩,⟨Z2642,Z6164,Z2642,Z2642⟩,⟨Z3670,(R Z6865 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7085 u28 28),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5037,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1852,(R Z5703 u117 117),Z1852,Z1852⟩,⟨(R u121 Z2955 121),Z6426,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4310 u90 90) u127 127),(R Z7292 u55 55),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5291 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z5807 u107 107) u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u126 Z3302 126),Z6646,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4523,Z7515,(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R (R Z5402 u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6014 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3509,Z6782,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z4695 u117 117),(R Z7728 u44 44),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5610 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6218 u44 44),Z2661,Z2661⟩,⟨Z3719,Z6889,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R (R Z7136 u28 28) u55 55),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5201 u90 90),Z1023,Z1023⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6482,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4407 u117 117),(R (R Z7342 u55 55) u77 77),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u20 Z1193 20),(R Z5333 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2200,(R (R Z5834 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3335,(R Z6710 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z594 76),(R Z4582 u106 106),(R Z7561 u44 44),(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2522 57),Z6049,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,Z6806,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z790 76),Z4930,(R Z7752 u28 28),(R u76 Z790 76)⟩,⟨Z1726,(R Z5628 u117 117),Z1726,Z1726⟩,⟨(R u20 Z2681 20),(R Z6269 u77 77),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3776,(R Z6920 u77 77),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z6976,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4984,(R (R Z7829 u44 44) u55 55),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5663 u106 106) u107 107),Z1773,Z1773⟩,⟨(R u126 Z2815 126),(R Z6348 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,Z4224,Z7213,Z268⟩,⟨Z1088,(R Z5249 u107 107),Z1088,Z1088⟩,⟨Z1957,(R Z5768 u106 106),Z1957,Z1957⟩,⟨Z3117,(R Z6548 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z405 1),Z4447,(R Z7433 u55 55),(R u1 Z405 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5362 u90 90) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2332,Z5918,Z2332,Z2332⟩,⟨Z3415,Z6739,Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4623,(R Z7627 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1584 91),(R Z5562 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2607,Z6112,Z2607,Z2607⟩,⟨Z3633,(R Z6839 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7015 u55 55),(R u65 Z32 65)⟩,⟨Z909,(R Z5019 u106 106),Z909,Z909⟩,⟨Z1821,Z5685,Z1821,Z1821⟩,⟨(R u57 Z2940 57),(R Z6398 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,(R (R Z4278 u90 90) u107 107),Z7265,Z298⟩,⟨Z1121,(R Z5275 u106 106),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5790 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),(R Z6600 u55 55),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4480 u107 107),(R Z7484 u44 44),Z493⟩,⟨(R u91 Z1384 91),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2413,Z5986,Z2413,Z2413⟩,⟨Z3458,Z6761,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),Z4668,(R Z7690 u28 28),(R u7 Z714 7)⟩,⟨Z1643,Z5593,Z1643,Z1643⟩,⟨Z2646,Z6178,Z2646,Z2646⟩,⟨Z3690,(R Z6870 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3939 u107 107),(R Z7097 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z5045,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,(R Z5711 u106 106),Z1859,Z1859⟩,⟨(R u121 Z2959 121),Z6438,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4375,(R Z7300 u77 77),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5816 u107 107) u127 127),Z2083,Z2083⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z582 76),(R Z4539 u117 117),(R Z7521 u55 55),(R u76 Z582 76)⟩,⟨Z1464,(R (R Z5407 u90 90) u127 127),Z1464,Z1464⟩,⟨Z2490,Z6024,Z2490,Z2490⟩,⟨Z3519,(R Z6789 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z772,(R Z4708 u127 127),(R Z7734 u28 28),Z772⟩,⟨(R u65 Z1692 65),(R Z5615 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6232 u55 55),Z2665,Z2665⟩,⟨Z3737,Z6893,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R Z7154 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5223,Z1044,Z1044⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u57 Z3021 57),Z6500,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4415,(R (R Z7355 u28 28) u77 77),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5343 u90 90) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2209,(R Z5842 u127 127),Z2209,Z2209⟩,⟨Z3352,(R Z6715 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4587 u106 106) u127 127),(R Z7578 u28 28),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),(R Z5528 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z6811,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z797 76),(R Z4936 u127 127),(R (R Z7764 u28 28) u44 44),(R u76 Z797 76)⟩,⟨Z1736,Z5633,Z1736,Z1736⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6288 u77 77),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3783,(R Z6926 u77 77),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z6990,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4990 u127 127),(R Z7849 u44 44),(R u65 Z851 65)⟩,⟨Z1788,(R (R Z5668 u106 106) u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6358,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z286,Z4236,(R Z7237 u55 55),Z286⟩,⟨(R (R Z1102 u30 30) u54 54),Z5256,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),(R (R Z5773 u106 106) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3121,(R Z6560 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R (R Z7449 u28 28) u44 44),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5371 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u77 77),Z5960,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3425,(R Z6744 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z695,Z4643,(R Z7633 u28 28),Z695⟩,⟨(R Z1603 u127 127),Z5567,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2612,Z6122,Z2612,Z2612⟩,⟨Z3644,(R (R Z6844 u28 28) u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R Z7031 u44 44),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5024 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,(R Z5689 u117 117),Z1828,Z1828⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4291 u90 90),(R Z7274 u44 44),(R u7 Z308 7)⟩,⟨Z1126,(R Z5279 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z5796 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),Z6622,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4491,Z7494,(R Z519 u27 27)⟩,⟨(R u91 Z1389 91),(R Z5391 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3472,(R (R Z6769 u28 28) u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),Z4676,(R (R Z7696 u28 28) u55 55),(R u7 Z722 7)⟩,⟨Z1652,(R Z5598 u106 106),Z1652,Z1652⟩,⟨Z2651,Z6192,Z2651,Z2651⟩,⟨Z3707,Z6881,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u90 90),Z7115,(R u65 Z68 65)⟩,⟨(R u20 Z983 20),(R (R Z5053 u117 117) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1866 u104 104),(R Z5717 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6448 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u107 107),(R (R Z7322 u28 28) u77 77),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5303 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5821,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,(R Z6689 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4554 u106 106) u107 107),(R Z7525 u28 28),(R u76 Z586 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2503,Z6030,Z2503,Z2503⟩,⟨Z3528,Z6794,Z3528,Z3528⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4719 u117 117) u127 127),(R Z7742 u28 28),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),(R Z6240 u77 77),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,Z6898,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4102,(R Z7168 u44 44),(R Z190 u84 84)⟩,⟨Z1051,Z5235,Z1051,Z1051⟩,⟨(R Z1920 u117 117),(R Z5752 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4422,(R Z7370 u77 77),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R (R Z5348 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2286 76),(R Z5848 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,Z6719,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4595 u107 107),(R Z7588 u28 28),Z618⟩,⟨Z1555,Z5535,Z1555,Z1555⟩,⟨Z2576,(R Z6064 u28 28),Z2576,Z2576⟩,⟨Z3609,Z6816,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4948 u90 90) u117 117),(R Z7778 u44 44),(R u76 Z801 76)⟩,⟨Z1750,Z5641,Z1750,Z1750⟩,⟨Z2700,Z6304,Z2700,Z2700⟩,⟨Z3789,(R Z6945 u55 55),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z6994 u28 28),(R u65 Z24 65)⟩,⟨Z859,Z5000,Z859,Z859⟩,⟨Z1797,(R Z5673 u107 107),Z1797,Z1797⟩,⟨(R (R Z2876 u120 120) u127 127),Z6374,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4250 u127 127),(R Z7247 u55 55),Z290⟩,⟨Z1106,Z5262,Z1106,Z1106⟩,⟨Z1975,(R (R Z5778 u106 106) u127 127),Z1975,Z1975⟩,⟨(R u126 Z3195 126),(R (R Z6566 u28 28) u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,(R Z4466 u127 127),(R Z7464 u44 44),Z459⟩,⟨(R u91 Z1372 91),(R (R Z5376 u90 90) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2384 126),Z5970,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6750,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u77 77),Z4649,Z7641,(R Z701 u77 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5575,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6138,Z2629,Z2629⟩,⟨Z3651,Z6853,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7074,(R u1 Z40 1)⟩,⟨(R Z943 u27 27),(R Z5032 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u40 Z1837 40),Z5696,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2951 121),Z6416,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4299 u90 90) u117 117),(R Z7287 u44 44),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5802 u107 107),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6632,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4506,(R Z7502 u28 28),(R u76 Z574 76)⟩,⟨(R u91 Z1393 91),(R Z5397 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6002,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,(R (R Z6775 u44 44) u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4686,(R Z7714 u44 44),(R u71 Z739 71)⟩,⟨Z1656,Z5603,Z1656,Z1656⟩,⟨Z2657,Z6200,Z2657,Z2657⟩,⟨Z3713,(R Z6885 u77 77),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z4075,(R Z7129 u28 28),Z88⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5197 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1870 u104 104),(R Z5723 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6460,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4394,(R (R Z7333 u28 28) u77 77),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5309 u117 117) u127 127),Z1182,Z1182⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5827 u127 127),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3325,(R (R Z6698 u44 44) u55 55),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z590 76),(R Z4567 u106 106),(R (R Z7530 u28 28) u55 55),(R u76 Z590 76)⟩,⟨(R Z1496 u77 77),Z5513,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2507,(R Z6040 u77 77),Z2507,Z2507⟩,⟨Z3563,Z6799,Z3563,Z3563⟩⟩,⟨⟨(R Z784 u12 12),(R Z4921 u90 90),(R (R Z7747 u28 28) u55 55),(R Z784 u12 12)⟩,⟨Z1706,(R (R Z5624 u107 107) u127 127),Z1706,Z1706⟩,⟨(R u20 Z2676 20),(R (R Z6256 u28 28) u77 77),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3760,Z6911,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4118 u127 127),(R Z7179 u77 77),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z5240,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1924,Z1924⟩,⟨(R (R Z3092 u44 44) u64 64),Z6528,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4431 u106 106),(R Z7401 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5353 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,(R Z5856 u127 127),Z2295,Z2295⟩,⟨Z3382,Z6724,Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4607 u107 107) u117 117),(R (R Z7593 u28 28) u44 44),Z625⟩,⟨Z1563,(R Z5549 u106 106),Z1563,Z1563⟩,⟨(R Z2586 u54 54),(R Z6086 u44 44),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3614,Z6822,Z3614,Z3614⟩⟩,⟨⟨Z811,Z4971,(R Z7799 u44 44),Z811⟩,⟨(R Z1759 u106 106),(R Z5653 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2716 u84 84),Z6316,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,Z6959,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z6965,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4981 u106 106),Z7821,(R u1 Z825 1)⟩,⟨(R Z1764 u106 106),(R Z5659 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6337,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z247,Z4206,(R Z7201 u55 55),Z247⟩,⟨Z1077,(R Z5246 u127 127),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5764 u106 106) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3114,(R Z6538 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z398 1),Z4442,Z7416,(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R Z5358 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5865 u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,Z6735,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4619 u107 107) u127 127),Z7605,Z663⟩,⟨(R u91 Z1580 91),(R (R Z5558 u107 107) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2599,(R Z6100 u55 55),Z2599,Z2599⟩,⟨Z3619,(R Z6835 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R (R Z7000 u28 28) u55 55),(R u65 Z29 65)⟩,⟨(R u20 Z879 20),Z5010,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1817 u107 107),(R (R Z5679 u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2935 57),Z6390,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z295,(R Z4267 u90 90),(R (R Z7256 u28 28) u55 55),Z295⟩,⟨Z1116,(R Z5271 u106 106),Z1116,Z1116⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3201 126),(R Z6588 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4477 u107 107),Z7471,(R u76 Z467 76)⟩,⟨(R u91 Z1378 91),(R (R Z5383 u90 90) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,Z5980,Z2402,Z2402⟩,⟨Z3454,Z6757,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),(R Z4659 u117 117),(R Z7686 u55 55),(R u7 Z707 7)⟩,⟨Z1637,(R Z5588 u106 106),Z1637,Z1637⟩,⟨Z2643,(R Z6168 u55 55),Z2643,Z2643⟩,⟨Z3675,Z6866,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7088,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),(R Z5038 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1853,(R (R Z5704 u117 117) u127 127),Z1853,Z1853⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u90 90) u127 127),(R Z7295 u77 77),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5292,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5810 u107 107) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3303 126),Z6648,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4527,Z7516,(R u76 Z579 76)⟩,⟨Z1447,(R Z5403 u90 90),Z1447,Z1447⟩,⟨Z2481,Z6018,Z2481,Z2481⟩,⟨Z3510,(R Z6783 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z754 u77 77),Z4702,(R (R Z7729 u44 44) u55 55),(R Z754 u77 77)⟩,⟨(R u1 Z1666 1),(R Z5611 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,Z6224,Z2662,Z2662⟩,⟨Z3722,Z6890,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4087 u107 107),Z7145,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5204 u90 90) u117 117),Z1032,Z1032⟩,⟨Z1893,(R Z5734 u117 117),Z1893,Z1893⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u117 117),(R Z7346 u77 77),(R u7 Z339 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5338 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2204,(R Z5837 u127 127),Z2204,Z2204⟩,⟨Z3337,(R Z6712 u55 55),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z595 76),(R Z4583 u106 106),(R Z7566 u55 55),(R u76 Z595 76)⟩,⟨(R u126 Z1535 126),(R Z5523 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2525 57),Z6050,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,Z6807,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z791 76),Z4931,(R (R Z7753 u28 28) u55 55),(R u76 Z791 76)⟩,⟨Z1729,Z5630,Z1729,Z1729⟩,⟨(R u20 Z2682 20),(R Z6272 u77 77),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3778,(R (R Z6922 u28 28) u77 77),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3832,Z6980,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4986,Z7830,(R u65 Z845 65)⟩,⟨Z1779,(R Z5665 u106 106),Z1779,Z1779⟩,⟨(R u126 Z2816 126),Z6350,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,Z4227,(R Z7217 u28 28),Z269⟩,⟨(R (R Z1098 u30 30) u54 54),Z5251,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1959,(R Z5769 u106 106),Z1959,Z1959⟩,⟨Z3118,(R (R Z6554 u28 28) u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z421 65),Z4448,(R Z7443 u55 55),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5363 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z5926,Z2342,Z2342⟩,⟨Z3420,Z6740,Z3420,Z3420⟩⟩,⟨⟨Z689,Z4627,(R (R Z7629 u44 44) u55 55),Z689⟩,⟨(R u91 Z1585 91),Z5564,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2608,Z6114,Z2608,Z2608⟩,⟨Z3635,(R Z6840 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7018 u44 44),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5020 u106 106) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z5686 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z6400 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4279 u90 90) u107 107),Z7266,(R u7 Z302 7)⟩,⟨Z1123,(R (R Z5276 u106 106) u127 127),Z1123,Z1123⟩,⟨(R u71 Z2016 71),(R Z5791 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),Z6604,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4483,(R (R Z7485 u44 44) u55 55),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1386 91),(R (R Z5388 u90 90) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2418,Z5988,Z2418,Z2418⟩,⟨Z3469,Z6762,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z4670 u127 127),(R (R Z7693 u28 28) u44 44),(R u7 Z716 7)⟩,⟨Z1646,(R Z5594 u117 117),Z1646,Z1646⟩,⟨Z2647,Z6180,Z2647,Z2647⟩,⟨Z3691,Z6871,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,Z7100,(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R Z5047 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1860,(R (R Z5713 u106 106) u117 117),Z1860,Z1860⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4379,(R Z7309 u77 77),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5297 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z583 76),Z4545,(R Z7522 u28 28),(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5408 u90 90) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2499,(R Z6026 u55 55),Z2499,Z2499⟩,⟨Z3522,Z6790,Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z4714 u117 117),(R (R Z7737 u28 28) u44 44),Z774⟩,⟨(R u65 Z1694 65),(R (R Z5616 u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6234 u77 77),Z2666,Z2666⟩,⟨Z3738,Z6894,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,Z4094,Z7156,Z141⟩,⟨Z1046,Z5227,Z1046,Z1046⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z6502,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4416,(R (R Z7356 u28 28) u77 77),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5344 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2210 u44 44),(R Z5843 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z6716,Z3353,Z3353⟩⟩,⟨⟨Z602,(R Z4590 u107 107),Z7581,Z602⟩,⟨(R u126 Z1546 126),Z5530,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6058,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z6812,Z3595,Z3595⟩⟩,⟨⟨Z798,(R Z4940 u90 90),(R (R (R Z7765 u28 28) u44 44) u55 55),Z798⟩,⟨Z1739,(R Z5634 u117 117),Z1739,Z1739⟩,⟨(R u20 Z2686 20),(R (R Z6292 u55 55) u77 77),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3784,(R (R Z6931 u55 55) u77 77),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R Z6991 u55 55),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4991,(R (R Z7850 u44 44) u55 55),(R u65 Z853 65)⟩,⟨Z1790,(R Z5670 u106 106),Z1790,Z1790⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6360,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,(R Z4239 u117 117),(R Z7238 u28 28),Z287⟩,⟨Z1103,(R Z5257 u127 127),Z1103,Z1103⟩,⟨(R Z1972 u104 104),(R Z5774 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,Z4462,(R Z7451 u28 28),Z440⟩,⟨(R Z1312 u28 28),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2347 u77 77),Z5961,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3427,Z6746,Z3427,Z3427⟩⟩,⟨⟨Z696,Z4644,Z7634,Z696⟩,⟨Z1606,(R Z5568 u117 117),Z1606,Z1606⟩,⟨Z2613,Z6128,Z2613,Z2613⟩,⟨Z3645,(R Z6845 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z7051,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5025 u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1830 40),Z5691,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6409 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4292 u90 90),Z7276,(R u7 Z309 7)⟩,⟨Z1127,(R Z5280 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z5797 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3209 126),Z6624,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4494,Z7499,(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1390 91),(R Z5392 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5996,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3473,(R Z6771 u77 77),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z723 7),(R Z4678 u117 117),Z7703,(R u7 Z723 7)⟩,⟨Z1653,(R Z5599 u107 107),Z1653,Z1653⟩,⟨Z2652,(R Z6194 u28 28),Z2652,Z2652⟩,⟨Z3708,(R Z6882 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R Z7117 u55 55),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z5056 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1867 u104 104),(R Z5718 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2964 121),Z6450,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4391,(R Z7325 u77 77),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5822 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z6690 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4555 u106 106) u107 107),(R (R Z7527 u28 28) u44 44),(R u76 Z587 76)⟩,⟨Z1475,(R (R Z5417 u90 90) u127 127),Z1475,Z1475⟩,⟨(R Z2504 u104 104),Z6032,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3531,Z6795,Z3531,Z3531⟩⟩,⟨⟨(R Z781 u12 12),(R Z4730 u127 127),(R (R Z7744 u28 28) u44 44),(R Z781 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5620 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R Z6244 u77 77),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,Z6899,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4107 u117 117),(R (R Z7169 u44 44) u55 55),Z194⟩,⟨Z1054,Z5236,Z1054,Z1054⟩,⟨(R Z1921 u117 117),(R (R Z5754 u106 106) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6518 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4427,(R Z7381 u77 77),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),(R (R Z5849 u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,Z6720,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z4598 u107 107),(R Z7589 u28 28),Z620⟩,⟨Z1556,Z5540,Z1556,Z1556⟩,⟨(R Z2581 u54 54),Z6068,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3610,(R Z6817 u55 55),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z802 76),(R Z4950 u90 90),Z7780,(R u76 Z802 76)⟩,⟨Z1751,Z5645,Z1751,Z1751⟩,⟨Z2706,Z6308,Z2706,Z2706⟩,⟨Z3801,Z6948,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R Z6995 u28 28),(R u65 Z25 65)⟩,⟨Z864,(R Z5001 u127 127),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z5674 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6376,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R Z4251 u127 127),(R Z7248 u28 28),Z291⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R (R Z5779 u106 106) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3197 126),(R (R Z6568 u28 28) u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,(R Z4467 u127 127),Z7465,Z460⟩,⟨(R u91 Z1373 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2388 126),Z5972,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6751,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u77 77),Z4650,(R Z7650 u28 28),(R Z702 u77 77)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5579,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2634 u55 55),Z6146,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3661,Z6856,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7079,(R u1 Z41 1)⟩,⟨(R u91 Z954 91),Z5034,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1846,(R Z5697 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2952 121),Z6418,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4306 u90 90),(R Z7288 u44 44),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5285,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2041 40),(R (R Z5803 u107 107) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6638 u44 44),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4510 u127 127),Z7510,(R u76 Z575 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5398 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6004,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,(R (R Z6778 u55 55) u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),Z4688,Z7716,(R u71 Z740 71)⟩,⟨Z1657,(R Z5604 u117 117),Z1657,Z1657⟩,⟨Z2658,Z6206,Z2658,Z2658⟩,⟨Z3715,Z6886,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R Z7130 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5198 u90 90) u106 106),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6468,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,Z4399,(R (R Z7339 u44 44) u77 77),Z334⟩,⟨(R u20 Z1187 20),(R Z5312 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5828 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3326,(R (R Z6700 u44 44) u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z591 76),(R Z4571 u106 106),Z7544,(R u76 Z591 76)⟩,⟨(R Z1497 u77 77),Z5514,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2509 57),Z6042,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6802 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z785 76),Z4924,(R Z7748 u28 28),(R u76 Z785 76)⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨(R u56 Z2677 56),(R Z6260 u77 77),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3762,Z6915,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4119 u127 127),(R Z7186 u77 77),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 Z1925 40),(R (R Z5759 u106 106) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6529 u55 55),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4433 u107 107),Z7404,(R Z386 u104 104)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,(R Z5858 u117 117),Z2310,Z2310⟩,⟨Z3384,(R Z6727 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z4614 u107 107),(R Z7594 u28 28),Z652⟩,⟨Z1568,(R Z5551 u107 107),Z1568,Z1568⟩,⟨Z2589,Z6090,Z2589,Z2589⟩,⟨Z3615,(R Z6828 u55 55),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),Z4972,Z7801,(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z5654 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6318,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,Z6960,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33765 ok33765)
