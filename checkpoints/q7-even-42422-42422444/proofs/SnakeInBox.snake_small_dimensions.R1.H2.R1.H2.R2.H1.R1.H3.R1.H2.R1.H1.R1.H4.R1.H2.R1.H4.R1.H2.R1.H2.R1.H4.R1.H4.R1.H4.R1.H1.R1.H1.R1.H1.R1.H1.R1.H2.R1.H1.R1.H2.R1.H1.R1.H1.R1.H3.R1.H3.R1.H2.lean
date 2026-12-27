import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31714 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85770967089180) (lf 8781623065464292442182) (lf 155653)) (node (lf 29140078338053) (lf 1035922479409578028) (lf 29140078338053) (lf 29140078338053)) (node (lf 113813212455107) (lf 8486511192379956658252) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 738678302235164680) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 15301927012) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1117015860944044084) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 1144050653250650218) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 6272586616372495335436) (lf 2089211) (lf 2089211))) (node (node (lf 85771907383428) (lf 1144039658134208523) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 15435874390) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441441) (lf 1103473178237517846) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277083) (lf 7969714098252183502870) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084564) (lf 94565113954348) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 105560230494272) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 134702523875376) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 828755800930730020) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 94567060111404) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 17046683700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026940568519524436) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 792724797103849480) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1144016568389681163) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 137999849668616) (lf 8120967257) (lf 8120967257)) (node (lf 69826975227967) (lf 7453376395475658784780) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2214780937) (lf 1144000075715215388) (lf 2214780937) (lf 2214780937)) (node (lf 69823350956091) (lf 15301689444) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076771388835266596) (lf 1130496975293464602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 8560081966206000955414) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 7084387488397454164012) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1116998268758081600) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801099) (lf 1130512370872401982) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 828755801064947750) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 112155286732811) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 109956934729780) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1117012562409111638) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 108863999754248) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 1117002667811340360) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 14698569883) (lf 1103463281961631756) (lf 14698569883) (lf 14698569883)) (node (lf 17249018081) (lf 6125057704176870785044) (lf 17249018081) (lf 17249018081))) (node (node (lf 87421711769747) (lf 900805693018800156) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019321196232862) (lf 9371864826031473524794) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029942616103) (lf 1130507970812559392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 6494019610548032061466) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454609) (lf 9371846803936382615596) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278150) (lf 1144024264971288648) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315497005) (lf 747674506507681800) (lf 7315497005) (lf 7315497005)) (node (lf 3375473) (lf 7453277332776530870314) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 126450682986548) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1144034160576118874) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 6124985642184786214924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 7114244107) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 125358016593996) (lf 12550824099) (lf 12550824099)) (node (lf 17114554575) (lf 1130488178797658132) (lf 17114554575) (lf 17114554575)) (node (lf 3293453) (lf 8560081965106489327636) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1008892085552283676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 9372062984415078187066) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805726941383) (lf 1130534359360454692) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8560036935707285307424) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 1026915279752052780) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 9150611991234194735176) (lf 119310502125765) (lf 119310502125765)) (node (lf 139654017630382) (lf 891794094777597960) (lf 139654017630382) (lf 139654017630382)) (node (lf 3391869) (lf 1071961177267748926) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 12482723892) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 8486529206778466173004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007667) (lf 891800691847462920) (lf 1007667) (lf 1007667))) (node (node (lf 6346382602072256233604) (lf 1106026) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1144039658134208564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 138000118751274) (lf 66526963769431) (lf 66526963769431)) (node (lf 208915397509228) (lf 7969732107153134878732) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10470203524) (lf 774704901304713244) (lf 10470203524) (lf 10470203524)) (node (lf 11585104749883086422042) (lf 123159932829786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 134702523662358) (lf 7181475939) (lf 7181475939)) (node (lf 3473693) (lf 6493992586751244533782) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1116998268757917760) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258185) (lf 1130512369932877872) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 7453277329477995986980) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 900825483422728244) (lf 3288653861) (lf 3288653861)) (node (lf 1062970472097464516) (lf 123152416637012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056371) (lf 1044926379994693640) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 12483117114) (lf 11879702699) (lf 11879702699)) (node (lf 16644833497) (lf 16443179016) (lf 16644833497) (lf 16644833497)) (node (lf 1720444884832075838) (lf 6124994653782087483412) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5972959253) (lf 119857237147676) (lf 5972959253) (lf 5972959253)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497681061) (lf 1130511268944838682) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391797) (lf 1044936278686892054) (lf 3391797) (lf 3391797))) (node (node (lf 1564831) (lf 864785692092792876) (lf 1564831) (lf 1564831)) (node (lf 1026930679425286276) (lf 8265060189303468556360) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133265261412394) (lf 1130512371275055172) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 8560081975002093977638) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 5771788299) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 109958276907060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 125351439925334) (lf 1695943) (lf 1695943)) (node (lf 8523800663) (lf 891820483057057800) (lf 8523800663) (lf 8523800663))) (node (node (lf 401425) (lf 1026932871938015243) (lf 401425) (lf 401425)) (node (lf 532529) (lf 13422477384) (lf 532529) (lf 532529)) (node (lf 15101305051) (lf 1130488178260787212) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 9150503880653881835548) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 1144016568389894202) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780423) (lf 1130522264463933472) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 8781415875692177211418) (lf 3440961) (lf 3440961))) (node (node (lf 8265006124671624773776) (lf 8412634126500250615852) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 109958277021768) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 909804095508938760) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359091) (lf 882806693846089776) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 1106004) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 119852807929908) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 7010429357724455305228) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 1026940568519524363) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 139651667968076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139653010899102) (lf 1130494775867523092) (lf 139653010899102) (lf 139653010899102)) (node (lf 3244303) (lf 7305793440084505690132) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 9372062967922403770396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 8265042170506912530496) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 134702523793446) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 882806692772347936) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 1144008871808516140) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303684) (lf 1144024264971468872) (lf 118760746303684) (lf 118760746303684)) (node (lf 1144045712428351662) (lf 1071938082556772360) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506557) (lf 1044942878038360132) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 85767544340491) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 688180) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 765702099425329160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980775231620) (lf 16643981323) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 136347495776308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 81372115009544) (lf 8120901719) (lf 8120901719)) (node (lf 2105589) (lf 7453250294686092181516) (lf 2105589) (lf 2105589))) (node (node (lf 10256777031044682629126) (lf 9150359765465805717532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 136354072559706) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 6494001593950499291158) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 11543429164) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 9150566950839874437184) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 1130531061630828592) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 7046832167) (lf 1008911876090232884) (lf 7046832167) (lf 7046832167)) (node (lf 8707854107422429315212) (lf 1144039658134208596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 101166881308680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 1144019866924613643) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 138001997414408) (lf 1794139) (lf 1794139)) (node (lf 17249067199) (lf 7453160227091591118868) (lf 17249067199) (lf 17249067199))) (node (node (lf 1269787) (lf 10469851164) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 139654620758136) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307497435301) (lf 1130531060154433562) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 7969903249436533407766) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 8486367059599694495788) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 9150503904843137646664) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742821) (lf 1103509465343000646) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 891813892429758502) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 125351036878859) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 981896874993221684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510190665) (lf 8412724223781565628506) (lf 6510190665) (lf 6510190665)) (node (lf 17114783975) (lf 972886377069330440) (lf 17114783975) (lf 17114783975))) (node (node (lf 96767761850508) (lf 1144026463994478603) (lf 96767761850508) (lf 96767761850508)) (node (lf 864788446912544912) (lf 126457259802696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 1116978477548601372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389089) (lf 981886980462428218) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 1130496975964553252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 828752502127362080) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 981879282807242796) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 981894677043822664) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735143) (lf 693635708220506120) (lf 8523735143) (lf 8523735143)) (node (lf 3408249) (lf 1071957878195994672) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 704523) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 1008926169741606964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308434414017740820) (lf 9371981940512506298464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812229816) (lf 7969660049559096819724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 1035951068658057312) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 15301640276) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 138001058529300) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8560181044298291658772) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 900814488306352172) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 918839882871832640) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 8560172043696106668064) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 112157300260940) (lf 1663051) (lf 1663051)) (node (lf 909361) (lf 792716001010696200) (lf 909361) (lf 909361)) (node (lf 3408255) (lf 1044953873154637912) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 1026906483658555403) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 15301640244) (lf 6912598055) (lf 6912598055)) (node (lf 5167947789) (lf 7114244180) (lf 5167947789) (lf 5167947789)) (node (lf 2007251) (lf 909817289648668680) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 137999446966280) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 10604437638) (lf 981870486713958428) (lf 10604437638) (lf 10604437638)) (node (lf 1126002723126591642) (lf 15033253984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195179) (lf 6494019608349008805910) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 9150593972437638709312) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108541542600) (lf 138001998348358) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 7969849213937586257956) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 425995) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 1116998268757737524) (lf 7046733833) (lf 7046733833)) (node (lf 647239) (lf 139646433312852) (lf 647239) (lf 647239)) (node (lf 958517) (lf 1044931877552914440) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 1026930675263766600) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 1558312547386998810) (lf 134705744510984) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9445881521099734106302) (lf 6125039689778361270292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85231410240267290920763402) (lf 7379562406379015110684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287689390) (lf 8412616119798322495546) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9003074083391570215076) (lf 1130496975696117792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 6272613645666841002010) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454623) (lf 7527172396562072010796) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 1026930672914825288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 1130534361910591562) (lf 893005) (lf 893005)) (node (lf 3457387) (lf 1071957877524906022) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 139646432870411) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 5772050484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 794641) (lf 1035947768177016922) (lf 794641) (lf 794641)) (node (lf 1693419988264583256) (lf 5534689831825006821388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422740499) (lf 136347495596043) (lf 3422740499) (lf 3422740499)) (node (lf 105564995960976) (lf 13690896460) (lf 105564995960976) (lf 105564995960976)) (node (lf 17114603739) (lf 1130514566540247052) (lf 17114603739) (lf 17114603739)) (node (lf 3178765) (lf 6494019607249497178132) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 1130512369127571492) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 6494001599448057430048) (lf 3211591) (lf 3211591))) (node (node (lf 6644097059) (lf 1116987273641623596) (lf 6644097059) (lf 6644097059)) (node (lf 4899512329) (lf 8486511190180933402696) (lf 4899512329) (lf 4899512329)) (node (lf 110621361574202983892762670) (lf 792714901499052040) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539321) (lf 8781695110963702595632) (lf 3539321) (lf 3539321)))) (node (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1144034160575987764) (lf 130304007577771) (lf 130304007577771)) (node (lf 65426780905495) (lf 9371981942711529554020) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 6272568601973985820684) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 1144037459715145824) (lf 5704687637) (lf 5704687637)) (node (lf 16644571321) (lf 17046683732) (lf 16644571321) (lf 16644571321)) (node (lf 15101304993) (lf 1130534358286712852) (lf 15101304993) (lf 15101304993)) (node (lf 3408153) (lf 6051252714582900473878) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682645) (lf 981879282806980652) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 860263) (lf 1130507971483648042) (lf 860263) (lf 860263)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133))) (node (node (lf 3557138469) (lf 9371954890327439704108) (lf 3557138469) (lf 3557138469)) (node (lf 58829979607107) (lf 981896876067078220) (lf 58829979607107) (lf 58829979607107)) (node (lf 958563) (lf 972859988789870600) (lf 958563) (lf 958563)) (node (lf 3539327) (lf 8560181070686570725444) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 85765396856843) (lf 8781623067663315697738) (lf 286725)) (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1008918473831350348) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 747685501624123400) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 15436144742) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 1144037459110920244) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 137998105485324) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411))) (node (node (lf 10470203538) (lf 136347495776267) (lf 10470203538) (lf 10470203538)) (node (lf 11585104751532957909034) (lf 868438) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214430691488) (lf 1130494776001740822) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3293467) (lf 8560009908611962896406) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084556) (lf 1116987273641361452) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 1116998268757901376) (lf 1613893) (lf 1613893)) (node (lf 860261) (lf 101166881923120) (lf 860261) (lf 860261)) (node (lf 3490135) (lf 7969759141945038684196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 94561490010123) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 900822184887795764) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886871693) (lf 119853881704532) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 101166210138120) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 900825487650652224) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 138000118136840) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884832141422) (lf 8781559983183671934988) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972959255) (lf 109961632350236) (lf 5972959255) (lf 5972959255)) (node (lf 69823216705583) (lf 136354743648356) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304034852) (lf 1130500273828397082) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325))) (node (node (lf 1302683) (lf 8412553061706957799468) (lf 1302683) (lf 1302683)) (node (lf 1026932878649893058) (lf 1144019866924957760) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 9060384820) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 981894675969933364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1026943867054456918) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 118759604551688) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 112155958018059) (lf 139273) (lf 139273)) (node (lf 401453) (lf 139650862661696) (lf 401453) (lf 401453)) (node (lf 14698504347) (lf 1130484879725854732) (lf 14698504347) (lf 14698504347)) (node (lf 17249018049) (lf 6272631656766815633428) (lf 17249018049) (lf 17249018049))) (node (node (lf 102815008792731) (lf 900805693153017884) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 981886979388637242) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 1130511269347491872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745649808) (lf 918828887621337132) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 1008916274136924232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 765688905285599240) (lf 15906676941) (lf 15906676941)) (node (lf 3408241) (lf 7969786166841337839658) (lf 3408241) (lf 3408241)))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 7114227764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 9372063002007264231514) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 6272559594774731063308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 136348502523990) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 126457528238156) (lf 12550824083) (lf 12550824083)) (node (lf 17114554527) (lf 1130491477332590612) (lf 17114554527) (lf 17114554527)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 9150593952646429409308) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231119008) (lf 7527172407557188288576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143297191) (lf 1130496976098770982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 828759099197227040) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 1035922479141011500) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 9371972920119112007752) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407076245678) (lf 909808493555515400) (lf 131407076245678) (lf 131407076245678)) (node (lf 3416479) (lf 891820490707484740) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 12885426228) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1026932872340865100) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 972865486348091400) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 868363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 126450951569460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288983) (lf 138001460928574) (lf 6510288983) (lf 6510288983)) (node (lf 2105595) (lf 828753600296828940) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 125358956118106) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 138001058545686) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 828752501456273430) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 109962706092076) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 8412697187890150195264) (lf 55531042054213) (lf 55531042054213)) (node (lf 991337) (lf 1130514568956166192) (lf 991337) (lf 991337)) (node (lf 3473755) (lf 7969786163542802956324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 918839882200645684) (lf 2617548809) (lf 2617548809)) (node (lf 990904631520952460) (lf 1117015860944044116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 1071947978161569800) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 1026926274868150283) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 16644776136) (lf 16845832200) (lf 16644776136) (lf 16644776136)) (node (lf 17249067255) (lf 6272568606372032331796) (lf 17249067255) (lf 17249067255))) (node (node (lf 5972860937) (lf 123155772080156) (lf 5972860937) (lf 5972860937)) (node (lf 106115691405471) (lf 139653412798566) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132933) (lf 1130512368456482842) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 1071957876451164182) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 8043645201829859950636) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 8412634141893413404744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288167125515646877738) (lf 1103512763743715396) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 8781442903887011250214) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 119852807651339) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 1144024264971190324) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 126450951569494) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 909834881834975240) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 112157300195339) (lf 10805715085) (lf 10805715085)) (node (lf 401425) (lf 119860189937736) (lf 401425) (lf 401425)) (node (lf 14832853197) (lf 1130491476795719692) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 981870486714220572) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047604256) (lf 1008908577555529786) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1130534359092019232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 972878684917268506) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079184) (lf 918828889097732140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973286983) (lf 1117002666804428872) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 972854491231649800) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 891813893100847152) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1269899) (lf 688139) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 123151745466420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623812) (lf 9371972933313251541088) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 119853881704459) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 704596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1144037465285836958) (lf 1130496974890811412) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3260687) (lf 7453367392674450538516) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 11543150636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 8412616123096857378880) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 138001058676774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 972878685319921696) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 981879283881033772) (lf 15235080355) (lf 15235080355)) (node (lf 127556839325892) (lf 981896874993287244) (lf 127556839325892) (lf 127556839325892)) (node (lf 909421) (lf 720658405899026440) (lf 909421) (lf 909421)) (node (lf 3539325) (lf 972886383511928902) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 85771235786780) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 704564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167996997) (lf 123151745466452) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 792723697592205320) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 864793387331960843) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 139646433312820) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 137998641561608) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 7969759128750899150860) (lf 2105581) (lf 2105581))) (node (node (lf 86871553228934) (lf 10469408796) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078634) (lf 139652607492186) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007331) (lf 1130522263792844822) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 9371927879724791709760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 1103512762401538096) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 891813892295540772) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 94565113888779) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 1026926274868150324) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097415308) (lf 126450951569492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 991349) (lf 891809487940616200) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 109960223162440) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 12885590080) (lf 12819226795) (lf 12819226795)) (node (lf 50033349713947) (lf 138002265882632) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783983) (lf 7969669061156398088212) (lf 17114783983) (lf 17114783983))) (node (node (lf 50029725442067) (lf 136349911810076) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200551866543) (lf 864793390150582330) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 1130534358689366042) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 8560262110191096102934) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 864785693569187884) (lf 6510092321) (lf 6510092321)) (node (lf 56630687883331) (lf 9371864833728054919240) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 9060565044) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1008918473160097844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 630857) (lf 1008926170412744794) (lf 630857) (lf 630857)) (node (lf 2039929) (lf 1044943972181000200) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 5772050443) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 13422641224) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 7305658332095684329492) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 1144000075715477532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691323553) (lf 9371927876426256826426) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 1103478676735262756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 7305649331493499338784) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 1008900880974118956) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 9150566955237920948296) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 720657306387382280) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 7969876242132420296752) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217805837) (lf 1138774) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 1026940568519524404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308436063486509076) (lf 1117015860944126048) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9187586568371679461560) (lf 8559955859918876213260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801122323) (lf 123154362876000) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644571321) (lf 15435874388) (lf 16644571321) (lf 16644571321)) (node (lf 6510288929) (lf 1130511268542185492) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 7969903248337021779988) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230805) (lf 918828887084269612) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 8043699256020504772672) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 1130534359494672422) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 8560181050895361425440) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 8486511174787770613804) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1117004865827668044) (lf 50032947060803) (lf 50032947060803)) (node (lf 860209) (lf 101165136265224) (lf 860209) (lf 860209)) (node (lf 3441023) (lf 1071975470918910040) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 85769020735499) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 15435874356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 136347495612500) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 972867685371379720) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 102261695397895) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 134701180551176) (lf 5973385289) (lf 5973385289)) (node (lf 1941725) (lf 909828289194442764) (lf 1941725) (lf 1941725))) (node (node (lf 2214780949) (lf 1026906483658752028) (lf 2214780949) (lf 2214780949)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1130494776270176282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 7969759134248457289750) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 11543593004) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093896) (lf 138002266783818) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 1138740) (lf 2483134469) (lf 2483134469)) (node (lf 7046832137) (lf 1144019866924613684) (lf 7046832137) (lf 7046832137)) (node (lf 909391) (lf 1144050653250650196) (lf 909391) (lf 909391)) (node (lf 2040053) (lf 1071953475719790600) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1035937874518523976) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (node (lf 12765696388194831515674) (lf 138004279394312) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067257) (lf 828750302298767380) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590831888008332066826) (lf 8043645193033766928412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287689374) (lf 8486421110491804434490) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9003074085041038983332) (lf 1130500274231050272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 7969732114849716273178) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893777) (lf 900814489246040108) (lf 106113677893777) (lf 106113677893777)) (node (lf 927851487757353094) (lf 1035937872303784008) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 892973) (lf 1103512766159634536) (lf 892973) (lf 892973)) (node (lf 3539307) (lf 8560181054193896308774) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73733) (lf 12482723851) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 119852807913524) (lf 1417261) (lf 1417261)) (node (lf 12396644405983100600336) (lf 9150621008329054142554) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1693419988130267224) (lf 5682263784414951669772) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570224147) (lf 139646433132555) (lf 5570224147) (lf 5570224147)) (node (lf 105564995944592) (lf 13690912844) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101288607) (lf 1103512759985618956) (lf 15101288607) (lf 15101288607)) (node (lf 3195149) (lf 7969759133148945661972) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 1035930175990972474) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288199) (lf 1130514568150859812) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 1144008871808499756) (lf 3422904355) (lf 3422904355)) (node (lf 7047159881) (lf 1008916274808094792) (lf 7047159881) (lf 7047159881)) (node (lf 140203773452495) (lf 101165002031112) (lf 140203773452495) (lf 140203773452495)) (node (lf 3187075) (lf 891817192172601406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1026943867054456884) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788998) (lf 1117018059967381604) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007723) (lf 6493929530858903093260) (lf 1007723) (lf 1007723))) (node (node (lf 46732801187861) (lf 1144037459110920203) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 14630469718) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 1130488178931875862) (lf 15101272225) (lf 15101272225)) (node (lf 3522841) (lf 6125039690877872898070) (lf 3522841) (lf 3522841))) (node (node (lf 121506840682637) (lf 1008900880973856812) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 981890277923520576) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 1130512369530224682) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 7969741127546529169444) (lf 3539285) (lf 3539285))) (node (node (lf 6778363941) (lf 1026915280154820652) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 1044917583901540360) (lf 958547) (lf 958547)) (node (lf 1105931) (lf 8560262135479863541828) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 155659) (lf 85771235524636) (lf 8781695132953935151192) (lf 155659)) (node (lf 55528357404677) (lf 1144008871808679980) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007715) (lf 792721498568917000) (lf 1007715) (lf 1007715))) (node (node (lf 112711552835717) (lf 15435874315) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 125351439925300) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 137999716098084) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 7453178237092054122508) (lf 2056379) (lf 2056379))) (node (node (lf 10000416900) (lf 139646433312779) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909018) (lf 16643981398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 6125057705276382412822) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 1144008871808237612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021443) (lf 1144019866924777536) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 828759099465662500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 126455515504774) (lf 1008908577555300404) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793800333) (lf 1117012562409111636) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 891803990382395400) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 918839882200645643) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930377) (lf 134701985955848) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529086) (lf 5903633724897170210836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972877321) (lf 10469670940) (lf 5972877321) (lf 5972877321)) (node (lf 11732417495893935505438) (lf 139653278580836) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474425541) (lf 138001058578458) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522861) (lf 882806692101259286) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 9150422824656682041388) (lf 12819095703) (lf 12819095703)) (node (lf 918844288368394372) (lf 9372062987713613070400) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133265261609034) (lf 1130522266477199422) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 7305703377987562766374) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 5637570571) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1008916274136809524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 123152416637014) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 127555697704968) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 981896874993221643) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 112163608428616) (lf 4362477613) (lf 4362477613)) (node (lf 120410684874907) (lf 1130485979237498892) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 6493992585651732906004) (lf 17248821441) (lf 17248821441))) (node (node (lf 102814874558611) (lf 8412616103305648078876) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 102261695610938) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 1130512368859136032) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 7305676349792728727578) (lf 3375425) (lf 3375425))) (node (node (lf 1008894837821505680) (lf 8043699245025388494892) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 1026930672914841672) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 792710503452475400) (lf 15906676909) (lf 15906676909)) (node (lf 3457393) (lf 909828291207708714) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 13690830855) (lf 352267) (lf 352267)) (node (lf 59926672416781) (lf 136347495596084) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185305) (lf 6493920523659648335884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403111059) (lf 139647037456470) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 13691076684) (lf 102266595197074) (lf 102266595197074)) (node (lf 139653010899150) (lf 1130493676355878932) (lf 139653010899150) (lf 139653010899150)) (node (lf 3162383) (lf 972878684514615316) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 9371954881531346681884) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231053472) (lf 900825484362317888) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 7969786161343779700768) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 94565114232876) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 1035937872572366920) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654017433774) (lf 972858889278226440) (lf 139654017433774) (lf 139654017433774)) (node (lf 3441021) (lf 909834889216999492) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 918820090991050763) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 13422362676) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 9150611993433217990732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 1044923081459761160) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1138794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 1117019159478976564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882121) (lf 137998104625160) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 7453232280287582666764) (lf 2056429) (lf 2056429))) (node (node (lf 5838659603) (lf 774704903452196892) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276699) (lf 126458467762266) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1130507970141470742) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 7969732112650693017622) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 8486484164185122619456) (lf 55531042086981) (lf 55531042086981)) (node (lf 860233) (lf 972874284790382640) (lf 860233) (lf 860233)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 7046750245) (lf 105558753935412) (lf 7046750245) (lf 7046750245)) (node (lf 1062962225558880396) (lf 1144037459110920276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 792726996127137800) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 105560230330379) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007624) (lf 138001460477960) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358953151) (lf 6493929535256949604372) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972959241) (lf 125354795368476) (lf 5972959241) (lf 5972959241)) (node (lf 140200686117051) (lf 16643981418) (lf 140200686117051) (lf 140200686117051)) (node (lf 130307766132901) (lf 1130514567479771162) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473717) (lf 7453367393773962166294) (lf 3473717) (lf 3473717))) (node (node (lf 4362346525) (lf 8265006130714777223212) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878649892996) (lf 8486421118188385828936) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 1130534361507938372) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 855785095410728998) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 123154362794036) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 112155823800372) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958095) (lf 136347495776342) (lf 1958095) (lf 1958095)) (node (lf 17114800375) (lf 972885277557686280) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456909) (lf 1117004865827602439) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 1130493675819008012) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 1026906483659014172) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1116994970223034426) (lf 175926222913568) (lf 175926222913568)) (node (lf 65427854647335) (lf 1103473179177041956) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506497) (lf 6125057710773940551712) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453062800) (lf 9150503889449974857772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047028807) (lf 1144024264971305032) (lf 7047028807) (lf 7047028807)) (node (lf 7449960551) (lf 1044912086343319560) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 972878686393663536) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 1138772) (lf 1400971) (lf 1400971)) (node (lf 90673421184014633310388236) (lf 7114244148) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308436063486623764) (lf 1035951066711900256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445854497302812360920) (lf 7305577262904345001996) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161240211) (lf 1117012562409111563) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 14630469716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 139653010800798) (lf 1130500273425743892) (lf 139653010800798) (lf 139653010800798)) (node (lf 3293455) (lf 8560172037099036901396) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 837764092583641132) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 900825485704495168) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 1044936279357980704) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 127557845983430) (lf 1008918473160163404) (lf 127557845983430) (lf 127557845983430)) (node (lf 909417) (lf 738672804676943880) (lf 909417) (lf 909417)) (node (lf 3359103) (lf 1044943977549987910) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 14630469684) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167996941) (lf 125351037157460) (lf 5167996941) (lf 5167996941)) (node (lf 2056437) (lf 101166075904008) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 918836583665713163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1144050653250650164) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 137998775795720) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 828759097855049740) (lf 2105565) (lf 2105565))) (node (node (lf 86871553228934) (lf 900805692213329948) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078618) (lf 125359358771296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1035953273856082082) (lf 1130534358420930582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408169) (lf 7969741119849947774998) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 8486511185782886891584) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835899593) (lf 1130534360165761072) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 1144008871808172043) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 1035933474257109044) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 1144040757645852756) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 909823886718533640) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 109960223178824) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 12885606464) (lf 16040452267) (lf 16040452267)) (node (lf 1558312547387064394) (lf 134704670638088) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783935) (lf 8559964871516177481748) (lf 17114783935) (lf 17114783935))) (node (node (lf 50031738724379) (lf 837755298235498524) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866527) (lf 9150449853951027707962) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229092) (lf 1130493677161185312) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 8781623039076013375510) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 9150449846254446313516) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 109956934828104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 1103512763877933126) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 972878685722574886) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 7113965579) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 112157300195380) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 794701) (lf 9371954915616207143002) (lf 794701) (lf 794701)) (node (lf 13872496543863466164312) (lf 1044953867785797640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 123154631229524) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 136352864600136) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008927827197264028) (lf 1130511268005314572) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 981870486714236956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 9150593969139103825978) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 1130500274499485732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 7969732118148251156512) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 1026915279752036396) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 9371927884122838220872) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324303) (lf 738671705165299720) (lf 69826438324303) (lf 69826438324303)) (node (lf 3449251) (lf 8560181059691454447664) (lf 3449251) (lf 3449251)))) (node (node (node (lf 80999653353768227677749252) (lf 14630838362) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 119853881704500) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1144037459111002208) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854496202495295672) (lf 8781316788803793485836) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3557007381) (lf 123152416636939) (lf 3557007381) (lf 3557007381)) (node (lf 2031801) (lf 868436) (lf 2031801) (lf 2031801)) (node (lf 193520556769312) (lf 1130512368053829652) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277079) (lf 8560262109091584475156) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 94563637559340) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 8412634137495366893632) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 1130500274902138922) (lf 8121032807) (lf 8121032807)) (node (lf 3424597) (lf 6494001601647080685604) (lf 3424597) (lf 3424597))) (node (node (lf 3557072931) (lf 1008900881645305900) (lf 3557072931) (lf 3557072931)) (node (lf 58829979623499) (lf 1117004865827684428) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657385143260479536) (lf 882787994900283400) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3473791) (lf 1071984267011932264) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 868404) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849541) (lf 139646433149012) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 1044925280483049480) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 102261695397899) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 12482936890) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 137999715434504) (lf 8120901717) (lf 8120901717)) (node (lf 1153058959936815324) (lf 972878683977744396) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1543675913) (lf 1035913683047710748) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 765696606900404250) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 828759098526138390) (lf 3375405) (lf 3375405))) (node (node (lf 1319071) (lf 136350985551916) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 9371972915721065496640) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080077512) (lf 134704671424600) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539297) (lf 8560181053094384680996) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 105557411659787) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667527831560) (lf 918844280247222324) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5302214727) (lf 1008926169741606998) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 104465953177608) (lf 2007269) (lf 2007269))) (node (node (lf 139277) (lf 109960223342664) (lf 139277) (lf 139277)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 14832853147) (lf 134706147213320) (lf 14832853147) (lf 14832853147)) (node (lf 17249067233) (lf 7969714097152671875092) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590957989897477251082) (lf 8486367050803601473564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9371810785588751483038) (lf 918836585679126586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 134702523744288) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 6272640667264605274138) (lf 3162431) (lf 3162431))) (node (node (lf 123705863938193) (lf 8043681230626878980140) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 109958277005384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 666609712007053320) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 8781695105466144456742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598025) (lf 12483387450) (lf 598025) (lf 598025)) (node (lf 26941055131685) (lf 123151745450036) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9371981937213971415130) (lf 5839167571) (lf 5839167571)) (node (lf 141303956300009) (lf 5903624713299868942348) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10134659219) (lf 123154362794070) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 17114603727) (lf 1130534357749841932) (lf 17114603727) (lf 17114603727)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 9150566931048665137180) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 9371981919621785370682) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 1103509463061299236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 7305658338692754096160) (lf 3260743) (lf 3260743))) (node (node (lf 6644129827) (lf 981879282807259180) (lf 6644129827) (lf 6644129827)) (node (lf 5973286921) (lf 9150593976835685220424) (lf 5973286921) (lf 5973286921)) (node (lf 140203773452463) (lf 855765297221763080) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 972881985465417790) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112710479126669) (lf 15033171979) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 1035951066443415604) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104419557713788950) (lf 1117019159479009382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007707) (lf 7231799293808627335180) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 125351439925259) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115739) (lf 15033172054) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248821409) (lf 1130491477466808342) (lf 17248821409) (lf 17248821409)) (node (lf 3162395) (lf 6493974572352735019030) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 1026915279751774252) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 1008911876090396736) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 1130514568553513002) (lf 7047274569) (lf 7047274569)) (node (lf 3359063) (lf 8560036937906308562980) (lf 3359063) (lf 3359063))) (node (node (lf 3557072901) (lf 9150611975841031946284) (lf 3557072901) (lf 3557072901)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 747682203089190920) (lf 1007735) (lf 1007735)) (node (lf 9060401163) (lf 8781623064364780814404) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286731) (lf 10470088732) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 9372062976718496792620) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 9371954907919625748556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007699) (lf 101165807435784) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 868359) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1117018059967332404) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 137999850315814) (lf 5973401685) (lf 5973401685)) (node (lf 1007725) (lf 828752500785184780) (lf 1007725) (lf 1007725))) (node (node (lf 85771907383428) (lf 1144050653250650123) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 17046683734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 6272631657866327261206) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489035404) (lf 102266124582956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412161093) (lf 981890277923536960) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032805) (lf 1130511270421233712) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 7305703376888051138596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1116994970222805044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 1026943867054456916) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 972868784883023880) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 105558888153099) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (node (lf 15034163400) (lf 138000520839176) (lf 15034163400) (lf 15034163400)) (node (lf 1720444884832141374) (lf 6051207677487115059220) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214764553) (lf 10469687324) (lf 2214764553) (lf 2214764553)) (node (lf 11732696719070832476190) (lf 15435907174) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307497681093) (lf 1130507970409906202) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375413) (lf 972878684648833046) (lf 3375413) (lf 3375413))) (node (node (lf 1302679) (lf 7527136367765052981292) (lf 1302679) (lf 1302679)) (node (lf 8412634141899923931268) (lf 918844280784126024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609002) (lf 1130534361105285182) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 7969786164642314584102) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 9328820276) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1026930672914726964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1117015860944044118) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 130854232637448) (lf 8523800679) (lf 8523800679))) (node (node (lf 270353) (lf 1008918473160097803) (lf 270353) (lf 270353)) (node (lf 4362477585) (lf 13422461000) (lf 4362477585) (lf 4362477585)) (node (lf 9224362949183415074970) (lf 693631316683603980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1157564758855778496) (lf 828752501322055700) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 1116994970223018042) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1130514567882424352) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 7453250302382673575962) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453079196) (lf 8265060173910305767468) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899528773) (lf 1035937872303800392) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 882782497342062600) (lf 15906480301) (lf 15906480301)) (node (lf 3482023) (lf 855785096081817648) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 13690830859) (lf 614411) (lf 614411)) (node (lf 59926403915789) (lf 139646433132596) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860928987282) (lf 1026943867457142880) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956185273) (lf 828743704692031500) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 139646433148939) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 136353133035596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123159933730974) (lf 1103473178103300116) (lf 123159933730974) (lf 123159933730974)) (node (lf 3211535) (lf 1071957876316946452) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 1116978477548781596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027619828400288) (lf 8043681241621995257920) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394278) (lf 1130500274633703462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8560081971703559094304) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 1116987273641639980) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 9371981927318366765128) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712428351662) (lf 1044916484389896200) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473789) (lf 972885284000301124) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967351324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 13690830900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1117004865827848268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 747687700647411720) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 16644104312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 1144040757645852724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401673) (lf 81371712356360) (lf 5973401673) (lf 5973401673)) (node (lf 2056413) (lf 828755799320117260) (lf 2056413) (lf 2056413))) (node (node (lf 5838725143) (lf 8264916049926136627228) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 14630600794) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1130512368188047382) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 8560027923010472411158) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 11543412780) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 981890278997311552) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 1103509463866605616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 8781442902787499622436) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 981890277923356724) (lf 3288653833) (lf 3288653833)) (node (lf 1062970472097464460) (lf 1117018059967332436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 972870983906312200) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007624) (lf 138001863180296) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358887615) (lf 828744804740546580) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261056276323008520) (lf 126454307012636) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 140200686117039) (lf 17046683754) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108474179749) (lf 1130522264061280282) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 8560172038198548529174) (lf 3506485) (lf 3506485))) (node (node (lf 6509830173) (lf 8412580083304722071596) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 918844282260521032) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 1130514570432561222) (lf 893035) (lf 893035)) (node (lf 3424615) (lf 882806693175001126) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 123151745187851) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 112155958018100) (lf 102816082649251) (lf 102816082649251)) (node (lf 794703) (lf 1144050653250650198) (lf 794703) (lf 794703)) (node (lf 16712130791) (lf 1044942872669356040) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 125357748158536) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 6494001592850987663380) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 1035913683047972892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 8486484160886587736122) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 1130494776941264932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 6493992592248802672672) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 94563772039212) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 8412697192288196706376) (lf 4899528713) (lf 4899528713)) (node (lf 8523735147) (lf 675621309442588680) (lf 8523735147) (lf 8523735147)) (node (lf 3375481) (lf 1044936280431722544) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1663115) (lf 1106006) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292748) (lf 136347495612468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974708232082422267924) (lf 9150621011627589025888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360888) (lf 7453151215494289850380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 1026943867054456843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1573049) (lf 15033172052) (lf 1573049) (lf 1573049)) (node (lf 139652608147614) (lf 134702523645972) (lf 139652608147614) (lf 139652608147614)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 864785690750517292) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 9371846814931498893376) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 1130512369261789222) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 7305793446681575456800) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 9371927868729675431980) (lf 15235113123) (lf 15235113123)) (node (lf 127557845983428) (lf 1035940071327039564) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449944113) (lf 747680004065902600) (lf 7449944113) (lf 7449944113)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 1335429) (lf 1335429)) (node (lf 6912532515) (lf 15033172020) (lf 6912532515) (lf 6912532515)) (node (lf 7315497029) (lf 126450683002964) (lf 7315497029) (lf 7315497029)) (node (lf 2007267) (lf 891802890870751240) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 918836587893719098) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 137999044263944) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 7969786150348663422988) (lf 2007277) (lf 2007277))) (node (node (lf 10134634630) (lf 85767678754844) (lf 10134634630) (lf 10134634630)) (node (lf 1126004372998013082) (lf 126458870415456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 1130491477735243802) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 8560036930209727168534) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 1008911876761583680) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093924) (lf 138001461477438) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440993) (lf 1044936279626416164) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 1105972) (lf 4630585349) (lf 4630585349)) (node (lf 7046832165) (lf 105560230330420) (lf 7046832165) (lf 7046832165)) (node (lf 647243) (lf 136347495776340) (lf 647243) (lf 647243)) (node (lf 958549) (lf 972874282441244680) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 1008916276754251848) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (node (lf 1558312547387064346) (lf 138003205521416) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114718399) (lf 8781325800401094754324) (lf 17114718399) (lf 17114718399))) (node (node (lf 50031738740763) (lf 9150422815860589019164) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 9371810782835944980538) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003056068993060733092) (lf 1130494776672829472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 8781695096670051434518) (lf 3440955) (lf 3440955))) (node (node (lf 123705863954589) (lf 9371810775139363586092) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1008916274136907848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893029) (lf 1130534361642156102) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 1044936279760633894) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 136347495333899) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 1117004865827602484) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 794697) (lf 1026940568922259546) (lf 794697) (lf 794697)) (node (lf 1693419988264583272) (lf 1071984262045827080) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 7114227723) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 139651399532616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101288655) (lf 1130512367516958732) (lf 15101288655) (lf 15101288655)) (node (lf 3383707) (lf 8560036929110215540756) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1116978477548617756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744801) (lf 1026922976736215098) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 1130507971080994852) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 8560027928508030550048) (lf 3162439) (lf 3162439))) (node (node (lf 3422871587) (lf 94565114216492) (lf 3422871587) (lf 3422871587)) (node (lf 7047028805) (lf 8412724213885960978504) (lf 7047028805) (lf 7047028805)) (node (lf 69826438291535) (lf 747678904554258440) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 8781623053369664536624) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000833945388945089052676) (lf 14630469643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1117012562409111604) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 9150621013826612281444) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 6051207673089068548108) (lf 2056315) (lf 2056315))) (node (node (lf 5704491029) (lf 1117015860944044043) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 16643981396) (lf 16644571321) (lf 16644571321)) (node (lf 15101305049) (lf 1130514567077117972) (lf 15101305049) (lf 15101305049)) (node (lf 3293463) (lf 8781623037976501747732) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 94563771777068) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 918839884214009920) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 138001058709546) (lf 7047274569) (lf 7047274569)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))) (node (node (lf 29140078338083) (lf 9150593961442522431532) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 8486484170782192386124) (lf 58829979639883) (lf 58829979639883)) (node (lf 974965) (lf 891795194289242120) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 7969885260326791331908) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 1144000075715018763) (lf 1335431) (lf 1335431)) (node (lf 95668720124038) (lf 16643981364) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886871749) (lf 1008926169741606996) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1071946878649925640) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 102263910383674) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 12482953274) (lf 4228243499) (lf 4228243499)) (node (lf 6510288969) (lf 134701314785288) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 1044936278015803404) (lf 2089087) (lf 2089087))) (node (node (lf 5972877333) (lf 1116978477548339228) (lf 5972877333) (lf 5972877333)) (node (lf 35738356244527) (lf 126459138850916) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678058756990325784612) (lf 765696607303057434) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391789) (lf 7969786155846221561878) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 139649520484396) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 9371981922920320254016) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084363) (lf 138004682702958) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 8781695104366632828964) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 109960223064116) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 109956800512052) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 119853881704534) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 107764488110088) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 109958276907019) (lf 2214731785) (lf 2214731785)) (node (lf 4362477615) (lf 12885770304) (lf 4362477615) (lf 4362477615)) (node (lf 14698569931) (lf 138004682096648) (lf 14698569931) (lf 14698569931)) (node (lf 17249067201) (lf 8560009907512451268628) (lf 17249067201) (lf 17249067201))) (node (node (lf 85232590957989897410068490) (lf 9150449837458353291292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287591070) (lf 9150503897146556252218) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616135) (lf 138001058627616) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 828753601236353050) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454621) (lf 900814490588217388) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 1117002666804412488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 738667307118723080) (lf 7315693613) (lf 7315693613)) (node (lf 3309935) (lf 828759099868315690) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 125351037141044) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1117012562409242714) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 6051198665889813790732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 123154631229526) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 17114603679) (lf 1130485979774369812) (lf 17114603679) (lf 17114603679)) (node (lf 3260685) (lf 7969786154746709934100) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 8486511165991677591580) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1144016568390074426) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 1103512761596231716) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 7969741125347505913888) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 1008900880974135340) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 1026930673317609544) (lf 7047028745) (lf 7047028745)) (node (lf 139654017630414) (lf 882786895388639240) (lf 139654017630414) (lf 139654017630414)) (node (lf 3375485) (lf 1044939579503476798) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112711552868493) (lf 15033524320) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 123152416636980) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 9372063008604333998182) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7453160222693544607756) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 1117018060974129252) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 15301640278) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 1130493676490096662) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 1035922479140732972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 1035933474257272896) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 1130534359763107882) (lf 8121032805) (lf 8121032805)) (node (lf 3408215) (lf 8781397866791225835556) (lf 3408215) (lf 3408215))) (node (node (lf 6778429477) (lf 9371972904725949218860) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 792718200033984520) (lf 974947) (lf 974947)) (node (lf 774704900767711243) (lf 8560262136579375169606) (lf 774704900767711243) (lf 774704900767711243)))))))
set_option maxRecDepth 524288 in
private def p31714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d415d917099171ccc3a28abf0d021a146858d2522c6068469f8341016243ea399cd97143a322c8b38681165e185431286770d1a0b7c18287330fde1c9c3e782e705d207cc0ff8b210a6a15b48b98b2d0cd6047c6d251738c82195a8b8d12d1a4545be03586830d0a055c0a9868f0052005406f820b22db0a040c3516b8fe21e1e3f187868e8b19dc50e82df060a1ccc3f7874522d30b241a347d38faa1f4a376c6ed0129459e69390b71a19342e68590b71a4945963c1879b0fed1dce3f18772a2c7046c692914719e1458631c82df05d145761a1868522ba2aa28afc685166645763408b2f06422afa8adc1bf06c91a9e32486a6a2b30b7c17351579b4610fc6d3515580d61a1412b8255005202b485450b7833e42da877c0cb21dd454e090811d19c6438466151519a42168c696514f8d02453622685e4a287450c1a0514b83420d026a7c2351a9d452634085e4a28f037c86250bb8136028485d415f82be451c661815b1991451e0b0815d19c1057e6718d1702be332a8a2c6850681450631c9140834b44b415d86810d0a0d0415d86812285044e02a81a50225450e05785e4a2830b7c8935123a24633ec0c58cfc8e23062469c818b031a348485b8d048baf01443758711012a175c10d513f815e02c41a0513d83aa152c10d513b8f9a1c3a89ccd0519d604746515137818202ec6465135845208bc64e5133834a44c602a8118a25f1a0c659906b196144b62f88d9ea257168c6b846f3809e02543798110a253032404a512785ce424c18251258fde1cca891c18d0322345a87dc6830d02349487d90d0a24335c42a58daea23f1f7436d50298c221a2481487c8a23b1b5c35350a18c661b5c850511ba02a1e7a88cc0410111445e3ee8718a22b06fc1b3511388924402888c18b02ba025403b910f8dca1f6c36c510d8d0a1a045ae85cf16b5442e21f84411b5d1b463af80950da21bba884c6e90129441e04a83b70dd244163e6875aa20701440298d6ea2031a0c87fc68109dd43f60148258a1f706fc27550f99b1641ac6c450b780d642da87bc6850d02066c1a050f58d0a1a040d483408de71bcc3e686e8a1e7168c68850f180c6019469050ef80d205dc85d50ed856e43ae02b821ea1d306a486447018f7a1c02864c2b72191439e3428681069e0ce2872c2ad2191438e15b8340a1c305c486850df8fba1bfa86ec29121b7078412c50d9888a13ba3abc7db0ead435e37f90d58fba1b9a869c19b0d0a1a041568353067943463428683219f01ac0a950bda17a05740348cdca19b1a2c342868106720d041568366a1971a14340819b06a20cf2864c685218f1a041a050c5834242a2389c0dd02251bd637a87bd0e21085603682148d9f1b3c38950c38fe21ed63f187b4a1830ab406682d4a17f1c4c04a86cf0dd942de3428683217d08561598254841b083400b82149b3f42dc6cf50bf81ca055a85ec15902b6057467c8cdd217700fc04450b99b6e41ac6dc50b78d0a1a0405380a90681367e6cf82b7055a35cc6ca822f197d367e3428681067232fc6cf834f1b2a08bc11a8d73216b3584859c1df043d42c61178d948f8b17d4369c6d30f89405e32086a5202e1952857c05906e20efa856c019005a082a855c6470fdb1a9436bc7ed0dae1f7e3ef8688a1531a1434190a780d6055a80cc44909dd0cee320901886730cec0568338a127424c399507d83d207ac31847d789a641f232cc46d0ef2196436ac6d50fad42960d784f4a14701f42194167826a059a850c64121291ca63f18728a13f18dc22e846ca13b192c1d8847aa13702c4276509983660d2284bc7730fc61e5284ac6790d4d424e3f78726a0ab0ba4395c68920aa1caa848c6330cb1423e38387758faa1dd2846c6810c9a1ae2845c7710f0b1fbc3c25089837e140a3bec7ef0ef9421e3428315062e0b8412950858e0e420e3ea872aa103134c03e81bd030541fe0f782b504a541f60dd807d0305185e3128617205d41ee1598250a0f30ac412947978fa61f543cb50778d7619ba83ac01500560e92839c1e303c20c62838c315063201b40f082b304a541be1968314a0db038407f506b80de110c1bc840ea0d3417c1e68e508ceb1b0433a506781fe00a410843198d0a0c62832c09b013e139a39ec7db0e79418e34086bf0d39418604f80af0389417e1ed83cb1ca50eee02c83ba8ebb1d743de86f4a0bb154c2ad8630a0b70294055802ea0b316dc31a852320af1a243d190558faa1f92829c1e303ca18c2828c05908860eea827c06f209b1114207504b8c9a1392824c0590cda193c1e150478cd612ba822c44d0165410e0718466a083133c217503f833a139a81ec64f0ce540ee0158106839b133c21941c7839a026c0e350398c7619d281bc63b0c9a19c281ac0cf06b20b62819c2af0bcd13a60ce81c3038a1b1427c869c89cb13a405784e4a0631a241a387e10fc61d1a817c4d30d3940b633e83f50b6612d4815c6890f0a40a63f787dea04f0ad412a50258cfa16cc1fa85a8a04718cc32b851d0fa21e863f187a0a04309ac80fc6890e461f1c3f3501d899e1a7280dc67d07ea12ea80cc6570d4a405e3e790158fde1fb2809c6330c8a124432c501181da0542807c2b9043d403631986590c060b9a113c1e70562089a805c67d08c212d2804c2c50b7609aa32ac6330ca9401e22984571809) (ReplayFast.packedGroup 6 0x42d466a515fa3360c928aec09b221702b416a4d9783460c948bc90f10872062402691a70f7a025437487cd0eb602b40538d96a16b013404a86e90f9a1d6c1e4836b1b2f0edc6a8c53d0449352600b82209a870c948bc81a31a7f04648a88d3287ff168c1ff4d17864a45e44d0cd39034e048468247bd853e467a1b4c6e90f9a1d6c1b4802d009a0f248ce83b68e831a048d043f9853e0bfc005800d027e0fe412446eb8dd6067469d81a70242341a375c0af015a1a042f289a1236e1bac192917921d234fc4d081a321e2062402686810d161a143de85d7012a06743748d171a720d943e682ff166e2ccc3ad85a30e811ef6192823521691bae4d086eb033a352a375c04d03460c944d090e922f234fc8db90f1031245746a485a30bae025437487cd0eb61d0437591ac8e83175c05780a1009a1a0c2e9819d1a8e41ac2078d4506d20dcc1db83c91a85175e0ce85d68dd70bfc0d1832522f243c40c4804d012a1bac3de8741064d35260ce8d3893430b2419280af0d0202b42f290e90d1606ac1b282c322f2068c34686851a9235446998d7f13420a2c0ef8325015a029c10f4d51864a02bc05680a701421a0c11a821f1aa2457c01681df0b46463a6a4c325046a35226c8d10b1b6e10f46dc4d57834e34326aac6e5012926861a282ff134135268cd8d569a7f468c14c8d789a6f36442ab8d889a07340c15282a71ad9340e6b982a31b4d33ee1158d5496bb346c1178d228e7f45dc1158d18864b0c940d186810d0a06a40d38d0d19f6340c117822b1a0e33fc8bb8d0505fe469c68a873f155a174c554473f864a069c681822f1a0e469c0d18cfb035234341158cff22ee341417f873f00c60a8c0ce8cfd017e062402686810d0a352469b8d3f16b9352668a86830c4a1874342824916b61c642b587dd20d61b9c688843f012934fe0d38325234e173c68a4d378d06189430e8d150ad6168c8358d108e7f02b40508685039e075412c8d04864b048469b91af064a34fa2ebc683087e11048cb4325834646b4115822f0546062405780ad009a1a043428063033a34ec6a4919503aa0bfc55683250e7e1d043e687bd0e1e175c10d91a51a9534fe69b81211a7e35041178d971b0a0d648da50f7815a179269fc0ad024234dc87b809b015a08bc69f91891a7546de0ce81a91a8146d604d80ad05b236128d7c3431a6e04848d751b383aa0bfc8d8c25b048546be0ce809b015a08bc16c8d3aa35b067468b4d378242067469b51ab8d062ada8d4c3710749469e05780ad2291469629e85e89ac335fc8bb8d60a3470a7c14a8d84a343158c2f4519f854e35fa6a8d1791aa2466e05680a7216542d605680a7216936ce2b1919b1ab208e46d9519d8a7a08828cdc0af015a1a042ac85e8a3331a0c340868516260c8455051979a8e41ac6a251959a7245dc69a4d49813602b405f80b71a6a35246655193815a0b628c8c25b05a1436e156914aa1ab003c04a90d50d951c6e3c8871a9aab1a146aa8d7500da436a8c6d18d1a6545de0f09176a31f103c6ad518d85fe35fa8c5c05501ba1d7a3aac7cd0ea9045e02a81168ebf066408a47438e861d7a8c4c34f05b1461e034868504ee09528c2c0dd0209460e15785e4a21f443c04a5181808209ec8bfc1e1041545f63738094a1af0bfc04a90d7027145ee6ba82ff1b0945e60368152a2ef1a14036827504ad344e6978d12a2eb0bfc09c517385fe090a8b8c461096d322e02b8c8a99c302b4670516f80ca090a8b3c63322e5458e156828aa2a742a406f8186a2830b041a6512780d61a3c3418685002a0114020815502ae065c0c3511986420d1a87dc2a904b1054e34281529a4b1fc439ac7e30e69338604d82d8910f19ac17c476f819e0b62371c76f0e861b8a3a2c04502091b8638d87910dc11cce066828105a11b3615582d8864701a406682812231054e0f382b104b1046608c81ab0d1e34940a9818119c207d687d893082a71ccc08c81ab1a4a1d1434786830d0a01ac0fa81a302a6061c038832322a6324a191c7330e8a349408c811b03e907f627884e483eb1a045978323035607d40d1868b22ba457c18e81ab22de0d920fac683161e222c44390b700d61a2c8ae915f063a0d94347868519fe28740fa81fd03f2266c0d181532152061c043802b01a609dc572840d1a0a344412283f30e36003c3c886cc9a930a0416a4d0b8556087a676c65719d31a243e887e30fc11c5e3e3871682333524893888d0d061a046928733111245748af8685023233840cb90a902a600a40df8cf106b233b411784eb19d202c410f41198e66449c444915d22be04746858359228233ec0cc8118a283223434186810d0a42dc0cb90a91a0e054c014822f037e340c10f80b109d5449e3998681111a1a0c8ae915f0d0a325c0cb8153037e139287dca1d01f62bd26a4cd251a2e338c85b8cfd023a3262692cd2501be34c60d190a89a5f34bc67e812d192934be09281231931344e6898d49024232da692c73322ba457c6d28cfb192e04840928d251a2e34bc1ac8d23047634c433582f49b4b015406e81168cb318cc22f849d0cb11b5636a877899170aac85947978f2e13d23a2c68515511cce3428aa90cee1ccc0f9914114391cce39986810d0a1d146458da503420d041598abf069e19dc346828b143a266c31c82df03f2449a6d2cabf069e)) (q (ReplayFast.packedGroup 6 0x96c350813902b201cc8148c83190a01040484c87999a172c1d783f3053e018c0c9804d012a1b9c3ee87630e321bfc17f86250c3a15ac6438d5ba2424432643c5cb0c3a0ebc312856b05fe0a7c0c980630cee1a1425983f90b460ff41248b5b048e17040ea81dd03b615246439028999b1a046ad8ccd1b7242c62268d4985721792666c0d50d061a046668d489ab742c46ad8cd4a1631a0485882ab1a9245346dc4d4980ae0fcc14f80630326013404a86e90f9a1d6c37387dd0e321b943ed876b05fe035434186810d0a33f40fe853d08220fd420a8d49113e091c277825b013e11340468cdca1631a046ad8db91b2311348c14d5b87e60a7c0318193009a025437387dd0e321b943ed876b05fe0354341868103fa0fd412484ef03aa11346b941fd8d061a041e781fd08b50fce1f986830d02035486c43f381aa36cc6c890b1054e064c03180d5009a1a0c34080950dd21f343ad83f322f235f485c8ce3a2f2338c69a4d5181aa4402671c2ab00ae354467e43f3a1620a9c0c990bb006a0fcc6714d4fa03236ba671cce301aa1a0c34090191add338e06a86830d02406467143f3854e064c099ccd500c6035434186810266359c1f98ccd816213ba1f9c06d0d0a09640f08d4e8267013404a86e90f9a1d6c85a403580da018c026809501aa1a1415491771b32095412c825b039e04cc8898daf0dce1f7436586e50fb61b64031804d1ab2335c01a83f28267018c02680950dce1f7436586e50fb61b646668035045635c4667836f0265333637387dd0d961b943ed86d900c601346ad8ccd06de00cc099c13300e942ee15380630326013404a86e90f9a1d6c06a86830d0235f46b190b5217340646bd50b58a9633f2858cdb3216136468898d90a16335fc03681531ae642c46b0cd7f00da054c6b9822b1ac136ce341868101aa369e22684ee99ff354467f4d998552461a1f9cd2900ea0fcc099c133001d365e8748d578be236126a5c6770d0217342f590290c6e30e26a2cda1067a0d3c6cc45d58baa103a6a1c22f1b0935066cf8da69a7342c46b94d358be235d2112c057044934a601980789a2f027c16c4d0f8be2362a67ec437009a0dbc67e4cff809a33f61e783b699eb14f42f04cf39aea08bc6b14ce3845e362266acd8b198b08bc6b846ef8682368a375c04d039e00340ea83b7233a35c22eac02101650da622385e4864b0aec2f2415f8d0a01b415a8259005a1a0c223840e82b708ac6ad40d581860c940d180af015a1a0c06a815b1a5641ac3a08d4282b706740ad80d503460c948bc90f1031202bc056804d0d061a0434281a9034e057c8d38369198a41ac68b86eb0dfe1f74373809519aa455c17f8b5316a204842ea8d4a8dd704ec09e80d705fe34321b4d1a70352056c06a86830d021a1468b86eb0dde41ac8ab82ff16a62d442ea83688ddf10ec6db46eb9a2e469c05680af064a03540d4815f034e056c37581a322f243c40c4809b009a1a0c04a86e70fba1bfc38c87630dde338c8358cf301ae04fc17f81211a8133ce6868d1107f20ffa671cda105fe338a66fd0e71aed1bbe6a58da7217a0bfc12d813f0012090a2ebc6ef0129056e0ce80d5064a02bc05686830352069c0af815b198a41ac3a08cd50242175a66acd15087e3442662c1a701aa35140908d0e82bf057c14f82a11b421d046d3415fa2f235e46bd87410f79056e0ad81a7035203540d1832522f243c40c480af015a013434180950dce1f7437f8719198a41ac3a08d1702be04e400480d7049243cc68a415f9a2e06a417f815f1a8133166878d7b1b42035c8ba415b82b6469c66245d78bae352a662c0d508760da621b89a082b706a4192917919aa056c0aec7bd06d1056e66a813502b2035437581a3064a45e48788189013602840268683012a1b9c3ee86ff0e321d8c68b8ce320d6056c6a591b71a8e0fe42d183fd048e1044039825b011e332a0adc13502b2069c37581a3064a45e4878815b02ba048466f8cc5064633fa671c1591a8a056c0ae8cf519ae0c8c85d918f1ab133560ac80d50dd60c9405780ad0d0217a43a08d4502ba335c1918db293431a0c85c43699af20a846d340d581aa06a48db815f8242355a06ac439234e068c192917921e2062402687bd012a057c0ce80d482bf10e48d38325034602bc05680a701421a0c6a1840f06d20dcc69440d5864a45e44d080d503460c948bc90f10872062402691a70f7a025437387dd0e321bfc375809b015a0bfc09c80090486096c16a40d583460c948bc90f10872062402691a70f7a025437387dd0e321bfc04d80ad014e02840ac8cd519c6057c67e82ff216a04fc00480d5048633cc12d8043011133f669c815b19d5338e66a81a3064a45e48788439031201348d387bd012a1b9c3ee86ff19c60bfc09f800b079e365a671c15903460c948bc90f10872062402691a70f7a025437287db0ed6026c0508d39079e0574668803f011610440d7845a99ab069c66a8d3519fa04746714d3582b6048466f4cd5a32a069c278832522f2068c87891a70f7a10e40c4804d012a1b9c3ee8719026a457c69a81590dca1f6c3b5809b0142335467f812119960f3c045841108b54656341868109c933fe6828cc519fe42ec8c7c1d3236134d60ae8d391a6a074c130824299ab0c948bc91a70f7a10e40d190f1031202b40538047007e) (ReplayFast.packedGroup 6 0x47467c4719818610d40ad86ff9a22047467b46e59afe152c6b146d1806a046469986d122f21b92368c0351a66046468d86d10dcb11148a846d1806a1cfa2d0c6811b21167e0ab80291a15090e01a80d50d061a146938d7900d6090a123c03501aa1a0c3428d2b1af6090e87e815682b7013403386d119f900d6061803482a746648d5413da25635ca01ac6e5006904de34190f8806b056c09e85a1006a367c09b80d5222500d601a85f10b42090c8bc815d00c6013401a85450326025437387dd0e321bfc0988152848700d42d0859e82a735fc8c68242806b04f42d08035048e354409e806d02a6359c11f80b119f516862d0875b889a32122d0c15b0b420354341868109de112c388c22f1add168609e86811b12112c3a08d671906177a2cfc5f10eb5056e6a8813d006a056c8bc844d21d2091c2cf81930a89167e01a813d02b645e422690e9048e0574031804d012a1b9c3ee86ff0e32167c12182ff0a8b17c46a04243806a018c09f80090586090a123c6830d021a148bd87111b29056e09e844d048e064c6a085f102b63612123c0b101aa1a043428341027a113414d8545047e018c0268095075e1874312856b006a16841178d6d1ae6111417f82471ab516861d7861d0c4a15ac34186851ace45ec6ca854b169d0a6e681829b1b3d151609e80b1089a16842a2475b845e35ca2d0c5f11a71167e69a8d7e8a8b33ec6b3415b81aa1a040589144827b03540ad813d086a1a0c3408439087610dc4d084eb0e8233346d743f98b42167c814413d9aa2056c15580d50d021a141a083f9027a064c2a2413d87f204f42a2c4491b4104f60ad9179089a0574031804d012a0fe401a86830d021a1409e854505fe1c465a885cf16a515162248d7a87f3056c06a83f9032606442a28d0c87f3056c8bc844d02ba00d4031804d012a1b9c3ee87630e2235042228da306de0fe2388c15b22f211340ae8063009a025437487cd0eb61b9c3ee86ff0556015c01a871105fe04fc0058cfe8e23111437487cd0eb645e46b08ce31af9040602381008a8b015c2a28d0a82b7056c377c0d521c91bae3408cf482b7056c372c4351aa1056e0ad8d6d01aa1a0c34084ef006a018c224844d088a36846a08da30a960dbc67e83f90eb215263ee876282b7056c21a8439087610dc37589a082b70354341868102b613ba205c06d055202ca0fec06f0815056e0c9803500c60134224844d088a340c04a86e50dce1f6c3ee876b0ec6056c6b78d711ae60dbc2a481fc82b7018c0c9804d012a1b9c3ee87630e321bfc30e844d0c4a11242b58445015600d40ad8daf0e221bbc1fd415b80c6064c02680950dce1f7437f803501aa1a0c342815b05fe04fc5a780d301ae152c08a8d1482b7018c0c9804d012a1ba43e6875b1ac242ec2a5917719fa056a59ec0cd01650ffe06781c487f30ffc1fd8d79082a3664669413d8dce1f7438c86ff0326018c4d08d6107f21b9c3ee87630dfe064c21a809f014a00d403189a11ac20fec17f84110826105409e8dad19ba0564021808a9677173c62947118546027c05280630822104c20a8da919ae36640218d7b23660232377c19300c60fe46bd822b22ee35622a4c3ff082a358c6cc8cce8a8b00a408a403581861a0c34080d5006a13ba1f9c0cd1a6d0c06341813380de103a01ac3f3089211346a08035026604de2f88d888267035434080b10d0a0fcc2248d45006b0fcc2268d410266365c226813307e6350401a82a1088a112421a8063009a189430e86810d0a15ac66a85a3048e025409b910d0ba22d7a123c6e90f9a1d6c3888cfc82670fcc22281331b46439c6cd413382660fcc2268d41006a0a8404f80b100c61a0434285a316be091c2e88b5a848f14f467e875905aa1f7412d8719048d04ce22280b107e6035434086850dde10d403183f3089a350401a82a1009a04dc04a86e90f9a1d6c18084b319fa15142a485d11a9500d61f9803522f243a46bc4035889a00d41f98d41088a112421a86250c3a15ac69a8133026e4434388c54b0be2359a099c13305370a6c1528d66806b0fcc01a917919be35e201ac3f3089a35042228449086a018c02686250c3a15ac6688d5b167600d46cc8d791ac6434c15290b50e221b4201ac3f319a600d4869818b19952cee347868d00e2105421786810d0a2cf45a085d3167533461f984350162018c06a86810d0a04dc09a8db71a9e00d46cc8d79067a0d3c6bb403587e611346a08445086a334401a8cce9b6f0fcc2268d41088a10d46be8d71006b0a9401a4d4f8066105403b86db0fba1db40fe43f381860fca6a4c5a3155134de02b82ab0165076e37f87190ec6076a1f9c6830d02035486c83f29a1f0f6422d4ccd80de1a0c20783730042102c34682ab016603340e643f381aa1a0c34083f3086a13ba3a0c2b90e81321e1a28b328dd71a048c143f387e60a7c0c9806301aa01343418681012a1b9c3ee86ff0e321d8c3758c8703b6353a643c6eb01aa1a0c340889f09dd32163408d48990708bc1198d36913f11242268db68dd70354341868109de0fcc14f80630326013404a86e70fba1bfc38c8763199a076c64380570dd21f343ad82ff01620f3c375824304b6343c124c09f03bb02c416a41db85fe0a7c0c980630cee1a0434284b307f2168c1fe8249113e091c5af84110b8200240e981dd03b6))) (q (q (ReplayFast.packedGroup 6 0x101a048c06901210236034808c8a6b18f429a440980de1022206c06f0819088e02b82228443015c110425980da0962128c06d04a1094e036825284af01b412b46b98d021ae218ac685062919b631d866c898f1a0c26343bd80b20ef2045c069011502260348088811f01a4047411580aa0452299c63d0a6514ee31e853a8a6f18f429b45398c7a14e2337c63b0cdd19ce31d86728ce318ec338431b8d0a0c6a18bc685062d0c4e3428312991b01ac808415180d605420a7c06b029d05560358154877f01641df43c180b20f0217ec06d05f9322601a912e990f0de4828422780ae089a642c035196d320e01a8cb096bf00d46574b5d806a32825adc03519312d4e01a8c9496a300d46494b4f806a32ea5a0c6bd0d392cde2e1869c8e2701543894b338e5a1c8e3e3872293430d7434e85c3041d1f360cc91308ebf01543af47638b8e0a2a3adc5c708511d060bb803f02111bf60ce84fb03890f0e02c83c28dcf13ec36dc19d09d9167e83084ec87f31a541b0421f812a0ab487a415d8db21f6c37e4095812a1c3a08cc0610176098c01d8074812b02540ae8035023232cc6568067032e43440b7815921c242dc01a8ca7192a44dc6468c930532013c0ca8039043e01d436d87dd0dce0fe210fc03504b6097c8aa8ca282af015c014821e82331a2c04a836505dd025604a805702ba01ac34186850232065c2cf4119812a05740ab8da30262015c8bc8d790232342c2d180291a8242a40578c848d430a3c06682d882af05740988119012a45e40ae80351966328c0ab85a3197d17a601583aa82af00d464c818f00ce0aac8bc805700d61a0c34086850e821a843b1853d0bd20884057802902ad0bf634290fa812b057404a8035195a065c870813102320bf4387c03519550bf61ac8153006a1a3c3468cb307ea10bc17e40958cee02540ae42fd85fa2ac2375c1ff20450256098811900d600d43428ca119663264151818f012a32fc2d18ca305520964374c0291a6102560338051006a1a141578137086e025437487cd0e1e1bac10d81cf03aa096465146eb855e1baa0c4c0572165057638c815d03121d6c388489f83be226e15c90ea82bb05740c480cf05560b64377c03506b232aa350c2ab0d0215642f0415d8dde06240ae875b0d411bbe345815d06ca06248bc86810d0a1bbc6c58d471afa0d1417f8b3716661d6c2e78db88f7b077c10846ef83120574345836522f200d4653875b0ddd057633b815d03b700d4659415d8f7a06248bc90f1032645e40ae80350d061a1465f8ca3087e168c17f8b511136076c3ee86e7026e02523dec1890556453a3b1c035194604dc6588cbb053e10dc029836f079a441a3a0c44b0e811cfe03690268e3300d464b46a19aae350217ec6810d420c84574418983120bf4388c5a10dff17c4372425580da1a3434290dd04a91bbe01a8685197e328c64c85a305fe321a372c035194d151601a913519410bf634082fd096702bc87b43f9886e44a217ec6830d02369a0c4c68505fa0284056818907f2349c6968d1b00ce014415191a71a7e34cc8bb8d9904aa10fc68c8cc904b612ca1fcc035195a00d4659868505fa02b405083f904aa096c6cc91770dca018c0c4854487f30fe4372d1a705f91a86341868515522a841fa8a9a8cef00d465643f9806a0fe465145a1806a32fa17ec035192e00d465680630b421a1417e806d0552095412d8d9922ee064c01a8cb30a8b00d465f843f194201442a245a185fa113415491488a8b00d46508c9d191a0a8c259c03b082a02f4207d10f00f10bf68898035195a18742d086250ad60bf469f868505fe103c6dc9121154d103e17e85a11a7e0fe617f80350d0a352465f42fd8b4234fc34186811af235f480c8d7f19121a0c312861d0cee1a043428d7b0ad61b945538b0d16562c9c17e84b30d420fe2123c035194504de01a80c71931035615782d8806b04dc01a80d5219100d601a806f01aa1a0c342824702ae00ac20780b10ddd00d609b80d50d021a1487180350232151409b86ef05660aec44f8d9f19e6168c66246ef8d0a03548638136848f091c2a2c6ef026d090e1568340826f00d406a86830d0a090c09b8d271b0a01ac0ab802b0dfe368c20784470a891bfe01a81371a4e1a0c342806b01aa055c00e802902321bfc6b691791af2168c8078d408dff090c6a1813784861bfc09b813d0d0601bc06a86850e22055c015904c8e2300d469985f11a4504f62238c84826f090c34186ff20d60fc409e8711026d1bfe6d9876322f21ef4341868500d603540ab80df216e1bfc6d9876322f21ef4341868500d603540ab80df216e00d408c91790e321cfc2d1811d19d51c6638c8d14913f362c6ba85a31b2904f66d98243048e04f46a84763848636cc12386830d0a01ac06a815701be00a485b868109de1a1405882590ec5091e01a8b5c848700d408c80d50d061a142d082471a4e350403581570056090c2d1904d1b45090e1238243055235e2123c2471aa11ef601a8d3e8da3019437942478da202c405280350232035444f9113088a091c2d18dae8ec700d408c91390ec6168c37f46d18b421b4409e80ab0d061a1405280d50b3d04f634280b1014a1a0c06a81570052096406f90b7006a0464222813d032a345468887198b46341209ec7bd006a046438c86e5027a152c3b1cd150e7f) (ReplayFast.packedGroup 6 0x5fa8c6c7c50f95461e3e587a50a35460e75085a6a2f719fc3cd516b8cfe45aa8bbc2df20a945d636987caa06f40dc3e45173a0ee11aa8b8c0430119099e31c87290f36099c17650ab8cf216d42e990aaa2d716d412087df224a0c0a0f6c1ed03de18c28afc6910d160b8431881ef0631456603282950dd935261b88d48a2af08ec7db51518c8e1a928a7c0cf229b066c059441f899e107c34e514b819e45260ce80b2a28b112c1e0513d85520b5289cc1e104a11d261a487470e921ca43e9900ca26f16dc86c4f3588be12da77bc5090a413ade20a84131cd53aae16290309aaf355c755811d02563cd42d18f1a9d573bdc0928eab0b463ada77bcedb0b463bda89ace71024a3962897d16b096d44ae1778670a25300cc20a80768dc3097c03a86e122dd44862b18220a23b064406b8138a2271e643f2511180da0acc059510d81d6429a880c52f042143f629c85c30b8a024287dc19f01ca0452859c443216543e62d390f7863a08fc18950f58f1a1fdc3c587b90b9e16942ff86a2a1e70a1416dc0cd01190b4e16d809d05a543c68418748a1cb0d8c0bc869ca1c7134c0438186a1c3162c2c18a86a1bb15e42fa4da1863a368286cc5070a39435e22e848108d91eae3d5879ea1a313d43cc87f6a1931b0c34e41038212005408150c78b9e1a9285ec5b70fbd42ee159833ea17318dc3e550b5889a179a859c37907794286386816aa0ff0bac3068520875b18e43e543a3874600641d6507b8f761c9480450798cda187c29a50778ef21f92828c5af20a141c61908306a0df01840328ef2a0db05240c250698b6a1f7c3d985a8a0cf1dd4235505f8f961ee42d547378e6e420c8b050518b9e16a2826c1bf06c54126288802ea08b17b4351503d80c6019c6ca845f0f1240de3ba846ca04f0acc19e50198fa2424280bc7d308da180484850118bfe146a807c5110a1e00ba798c1bd036e02ca779c2c504dd3ac607d816a9d4712146d34ea18f721f2a6dcc6890bfa42426dbc7df05be44941844db399d219526d7c2df061136b60f082529b53019c0328d989b4f33a48484da380c601840d881689b37328c6cd87889b4306ac1b14d9b8fa642426ccc5090b55365e362869c9b2b117c25d4d9185660c3c8a54d8b80d2032c0594d85802a082a6bfc4cb098d35f61b883e1077535ee021808a839b07f40998373039935e602282109aef447c3ac4d7589a2061a6b9cea30a963a826b8c0e50ebd35be2e38430991b13046464d6d855a0b526b1c0bd007a106403c4d61807e04126adc09b05a9158625884e68abf157c2b086309ab31a7c2774d579aae04740958f309aaf3ac40928ef29aab464c0e1437d86fa0dec3184d5180ca0a7c86b4d4f86ea0e926a5c35f0d39350e0678d429a930f8c1de4d47855e0b526a2c353055a1dba6a1c35305b135060d483369a7f0d3c69cc2ad05b134d619580b29a2b06a468a4d3186d60ed2694c0490749349e08a802b0775346622483c29a2b0aec8224d1188920f02687c4490775343601481049a170b7c1814d05883201da681c3a90b86410267fc02d042133ee143869c99f344943ef4cf786e20eea1d3c02d074d33d62e1842899e719ac2554ceb8576179a671d0730415337e1b883c299bb007c1054cd78a7a0f0a66ac3710779334e1b583b699a31dac22d46178736170c30b8532999f14bc1d44ccd8f0a12d2083c029020d0dde344874f06910dd61bb83750c611abe15d86af067d332e35d90368daf1b5c3514cc988be0e1c2354cc5807e461265fc0192075103e030840e997719e488e4cb7817244420adc43d02b532ce03291729963030c6874caf80a644f23f7c67921410cee33c833a8fd718ec82447e98ada41a23f3c04520cd1f8e34290708fc3018469447dd808a082a3edc679202d1f561ee905e8f8f1a1483747bf8d06413a2d4c67b0b5116ae33d85aa8b4f19ec2d345a58cf6169225cc67d097112d633e84b48a3f18d428f45218c6a148209cc063027101e60308078848b0194122413b80c604ea09fc063027d0ede02983b680eb018403a43fd80ce0ff21dac05307690ee602983b88437014410d4111809e04421fdc06707f501de030807685d718e417542e98c720ba2176c63905d911be31b846e88e718dc23944718c6e11c2236c63708d90b9e31c82e68caf18cc32b46a38cf21a8a181c67f060512ee33e84ba896f19f425b43098cfe0c22183c67f060d0c1633f83048cb718cc32d446b8c6e11aa352c6790d491aa633c86a88a4718d4291451b8c6a146a28ec6350a391ebe3ea87ae8f031f543c047a38faa1e8a3cdc7e30fc11c7e3f1871e8ec31f6c6aa46c98fb61b223a8c7db0ec11d3e3a8874e8e771d4439d47318ea21cc2392c7510e491c363a8870c8df71d4437d47998f361e623c6c79b0f191e0e3cd87828ef31e6c3bc47698f361da2385c79b0e151ee63e387b88f631f1c3d847678f8e1d9a3d2c7c70f491b2e3f786ca8f671fbc3d947ab8fde1eaa3c8c7910f7d003e3ee800e8d131fac34447e58fd21a223f0c7e10d111f2e3f386888f931f9434446118f961842365c7c90c21003e365800e8d931b240074cad808a03fa655c0571a15329e31c9158994719f48b846a78cf21a9a650c06d20fd32760369078993301b483d4c978c7641da33ac63b0ce9325631d903c99270114836440780de)) (q (ReplayFast.packedGroup 6 0x45b477f84a7247a3bfc335859307ce21bc434887b08b2113c44087fb1106086410b8055009637cc71f810f021a0e3c1c290d4a2db14c4790923d1dfe15b423f84a70b2621bc434845d110208bc11585b71106192c89b879f0f421df43e1847b0a9617d27f1c3cf07b23f8a790ceff0a6219ac790805700aa00740088f13023a04147684f2180ae388a6bbcd7700ed3c5e2db91128a631b0c77f863b0156029c02c805700aa0074008921707d6486433181051e42139c298916d0476488478b516d80ae01548b68ea91e22049c1ac8efaa2db015c090811d1d720d64767453180ae2d7400e8011020a015400f8e291bae37bc08d88011c0613341ac869d1c4208dc707853104213c8677f86c32432198c31d8f21245608c4116801d0022041402c801f22da37846ea8543042247d4441516da2da02ac0538011003e046c40091f91c2613b4273820b0422133491bc5c520c547e605580a70022007c1ac8e0109da139c10584cd23f145b600e8011020a02ac0538055003e373c6f88ded1002139c1ac820b099a45b2915c055244237ea790c01d0022041402a8233045e48847908eb506b2049c7815221803a0044082805924564884778811d1ca548ae02b8ed7023a38a2910c01d0022041400f922123ea08449158de71c3a046c1148e0d06b238e2915c11d04563b32910c439003a0044082804b10de20dc087810d0ff621a444180f90432085c1d98de70186016c86a5219a43219ba90fc05900ba16347295217894e3bfa7bdc5c50d393bfe02c92491dfe0fb44314effa492218c2ca923b246e485c02b8011003e3bfc108922b2442487c7bd522b845608bc91583591f15492e07c8472a4770bbc77f5237a492485c90c922d0d7619b4008801f2476084491b8e1aa493485c02c802100220f1490c922d0d7619b402e8e51078e393491e83a8a48f0b2471b524588ba11aa921c59307d949063a3923f85920d3291ed23b08ae21ea782c4751e093e9602c80571c4a3de67bc82351f49228e16488a2a477165443152398592217a91bc83703fe220291ac229045638da919d1372463469c173522f813202a416c8057243b389c90e8f7aa45b02ac05384eca4570154914cf0d1c3604847aa52279baa047c6f65225845e04ac76252239be2047c6ec522180ae01547138f5f9e2a04847af521f86b2487611a8fa6a437015c02a921b1bde04ac754521b80ae049408f8dd691bb015c02a8e0f024a3c1245bc8b711ba127c45a48b78916123c45b52198156029c90c521790de122c43d4f6b88ea22d277fc0ab014e026402a92171ed60494096921b1dfd3dae90b80ab014e026402a8f270242486c7b552178156029c04c92172437072c36186712433193427652179c0e015472181231be5484e90892131bb6015490ac11b1be5484e02a8e072423484409081271d5d484675d811d1dfd1bd610d86f50221483e00e8011020948362e886a28ff30d1c3a787f8a41708a471c5209899a05240c052078d3a134c1d252059c0608c470252038152026416c5201846608ec7ac51ff865a0d928fec4cd0d393ae602b8ebf1d7208cc6e94ee19dc237641198ecea3f7464c8b051f98506418a8fbc22f04563e128fac05900ae47ce2868568a3e308bc7e551ef8022007c1084f6781f2435a3b2d08d0c9a0d3c64b47038eaa1d92380c44b07791b867b3822f1ec11b7e057809f0395101e2108373080d04e626090a6800741f4875400185fe097c00181390002002437040038e061c0438d86df1966000c03a46e1852a1b828f6c3810c6147ae04c809706e6011c01751e9853a086a165c0670b4607541618245222e0b2c8be51e7808a14e24a6c7cb0f72169248dc7b90f15203e40780f501f22532407c91b01ee297a400d1e7100203e440751e781ee03d442151e59d923b2c23a8ea6a3c71f443d0851aa0ff1a1434e45218c861952237c38b20fe11bc305860f0a42469c174507f8eee1dec3d2873120fd478630682eaa3bf0e2c8eec5090a35476e300860323314766349915aa3af16bc87a860b0c0247562d291d3a1861a8a87ac5af21ea12d28e8c5b703fe0bac396872f0f4a1de428e860b08d9473e3208654a39b1a6c0c18181007e02328dcc50d2371472e2e6850b0b4947262e380870519471e1cb839f005d17a600a85e8a38b010c04851c386c20af42fa51a38c72468a8e0c64f237f1b0c33751bd8f92420c1734d0380de01a401380131a0610aa8ddc0f7233546e62c885329d1f098c7474e7d882a104c73e50678706419a8dbc02521d5444e88984f4a36b1de423551b380d2008c009806b236304140c251af89a610ba8d6c2e90e621f64848481381e2204a8d5c51d234f1e94396487f80d201ac43f51a581e20612850d0a10d11468e3958ca6a3431f443948ca6a33f142428e519d8c6633a480bc58b0cad21fe26881bf0305204e31984950fca1f243bc9016900b20148c781bf102521e61fa85a490e7160c28e486d81f20ba48c9884690bb0fd425a4847892e20ee22f846c902701a4011801300d6217441d887f05be204c174872f0ef204144368185092e1334236845f10f1204e07c886c900b201442e883b10da0b7c174872f0ef2466c4394805900a03dc07a8846900b201407c8812a3371174243846ca33311b48cbc2e923271cc43bd518f80d2008c009806b020a) (q (ReplayFast.packedGroup 6 0x1a4c34685ad00c6019c03285a9239641446d485ab0b96221442c88510a0a163c32787650d72159c0d4832d065e14c4875907d1e8200a409c4ddd8b5a171442888551b52160c3da87c30be93736155822499e700a400a8210999f077c1114c9d889a06a435b84ea97cb07548f449a1871a3bda4a2c5af0b7216dc60548ff8b76275a471c3cf1ea51fa63f48be70b9a2fa23f4c5d10b9e2f9206dc0db0fd122de18c82750fc51f5606d87d51ca91fee5238bb901f6251206dc3cf01b51c062c6858b17c103b607681388cd318c41ba8513005d17861b6841307f5177e2ab87008a63079c64e44079ef208bc203451f8ab20892280c445098613aa257c5df0162178223bc04301110f46243848b092230aa087c36b0872106401e8d63081e1b74087910507690ee62de851a821b190c28391e30cad002e086800b08ee0f3c02a83cb1bf1075e1148dec821b002c0868477078a075c1e790470ff50766269818683af002c45b810d08ee0f443fd83c50772076402a8b5303ae333c6f684af11fe37c2257c05500ae10761148dee87a30f3c6ee400b88ee0f3c00583d1021a11dc471866b1be9036622f846a8017002c08d80d886bb16dc29140d988ee0f3c1e283d1021a107406c835d208e14c21aec0a7013200840088f69038a0d741d283590a3e076402b8011003e134c34e84270b8e37046e289a11edd036620e8477079a0f3c1e281d907a204341dc84af0a3e140406c86691b9a3d7421381bf1d9119a60ec866b0cd214ac2ce46698a3e1a72257c3cf078a33cc298441d88ee0f4420e810c86bb0d747b4441d878a33cc1e281d9079e075c01080ab00e23dcc1808011074a107425784fb0a6112be1e284af0cd21a727b9c3c503ae008400883a5014e02647b9904109a612bc0e2866b0a613dce0108011074a075c2174f6f845236fa771c4c302a13b4e10585389c1345bc38d9158996b119c31843d188ee0f3c005811f07a112b63cc874c87a311dc1e883c71c990f46005811b1c1632d4642810d078a029c04c802100220f440e281cb06ba481c1e281d687a30f141dc800b0236382c0eb8cb5190a13f434e410d801604341e8811d023e390a1e8c10d08ee01546f983d11e4d043600580f104320f14053809909f6072c08684ac91cb13ec64b48b7879e11de02c88b708ee3f8c45b805908ee23941ef8fec91cb016423b88b700ae3ec4008801f045644047c9447791ca22dc7048ed31dc647e423b4f5d814e026400881c3038a022c27f84271b2d3b8e769805900ae0f7c7dd822f1fa9239645b80591ea622dc02c88e51dc53d4e1ec83df1ff13b8e1ee83d91fed3b4e1ac92029d933da427f85010d39382645b8e0900b2015c7ae83c5045608cc7a98f73199e0f647b74e09916e049c005447788ee01642038fa499bb004466e416182c202e403b48b78016016402a8df7116e047c72848b780b222dc00580551bee046c27d8e08916f01647208059078a22dc72884ad0cd6487a6fac3cd1bd30f1c7274de3878e38fa6eec055078e37d203cc26300f137462868532992308bc11a8ec0991f08ac76248ffa4060d6e1ad869c91cb19ac471c3c50955153e2e8854e91031cc417647fd9bb60f3c77147cf8c8a42422a6c22f1f99147e05580a900420c04865809488f33c7c1178f1488ef0af41178fa4880f08ac7c343b98042004426783a4870b08a4719433b8c9a19b20ecc021002218f41d4400ba41e002a0ebc02100220ea42e183a483a3180c17440db87ba0f7c7ff400b801601646f083df1de20e1402b8ed3078a333c1158ec881b30f1401080110749002e1e783c500161ccc45b84ad1bc9002e02b8dd700aa373c6ed80ab009623946e9818d024637941c2888108720f341e380c70cd6002c1d8847708f203640e880db00c2019c0318dbd1bc63744261840683a3015c6eb80a901320a8c14b8ddd2312376206dc18d0dda1b3c10d40d99bca376c3358c9100ae375c64781d103b203646ea879f0f9e14bc28f865511fd03660ec81d70d95002e64880571bae01546e78c8f00961ff4471922b06760a8c88486f3220a002c06c80db077215342a39220867737a4647833aa457152c1529109220a0ee400586f2a443195436587ce91cb13ec1e58de48677377419d86b711c9486628485b10a39482e28685349c53482c71452178b3a166c2868538996f018c65b52138e520bb27b4c0a70132072a792cf2502423da2667c0210022333a8fcc52f23dd45b6212869ca1ab19043514f218b5a1e6a77fc5c7010e10ca77dc7d11dd31ca41734eb983fe329a64bc0a70132072c10c48839fc63902399ceff0e6619ac08680a70132007400881cb020a0862440c0591bce0f346f0473391021ccc08e8121014e043404c81cb003a00440828eb891031ccc053810d0132072c02b805511023c0c1198efa9103015c02a801d0022049c0828eb504663aa2399c0a7021a02640e580ab0152015c02a801d002222046fd8def09ce04146e78231045a20046f88ded099a1ccc0c34881814e043404c81cb110202a404c82d924723812440c10d013202a402b801d0022046c0828de71bae08c416c8dd88ff7016402a8dfb079a37da298c0591c1a0f3470444598c9a325a227c45d21390e3e1d88ee2870b01641c283cf07b23ba21c2c0591bc20f1c6ef421980aa484a086c5311e42) (ReplayFast.packedGroup 6 0x2c40995221815a02bc91044ad895a0d326d7c1311b5d477e2db91dea49f00ac926c019020948e60109238a49318ec360869ca47b122460a465981f219626ccc5b11b3148ee0a18182a47302ac0995233870204ca849d0931a1545de33f863922ed48ae3bc87a69ee7111c15a9220905b20b42fc85fb0b56246c25d482d8fbe3dcc3c2882c83df07bc0f08534a44309640168132a3c7296c8f18a62a43f121462245218aea1482906c39b2371481e84892018fa247e639487731aa147a6307846ca33311fc8cc4efb9df6196a8f1ccc714cd477e2bf8ce883a31e6c3e487d12106074432b51d78b1e14348a851878a0e15bc2db91869ba3163c6e851cfa0ee11c28e5c64724194626284871ca2b322642fa82290aa145463278564a29f420c1765137a4261f42890c46b078e11ea3eacdf5090629aa06dc0db0fa9422e22f8d95211611aa880d0f106991bae2c386eaa1ff006410850dd8c261a72864c63b2191432e05681caa14336bc8498ca6a11b078429c506f8ad6159c2c983baa0d3115c5f4505f815200ba823c39b0a711f6e2e787daa02f1ee43fa86a49fff0e8410485389d4319e47504fd5a1060ba27ddc6330c6e29927d2c5d122a13e261d084329ef307fc2c190589ee719ec82f4f6f8cf21e6c3e891ce9ed3002c41f4f5d8cf23bfe320919c9d4341442d78ea09def0aa416c4ee388e63b268c982ec9167002c4594e358c6a34aa6fac493090229026eec1e7056209626dbc493092a12045e54da9832e0722695c67b0b6234aa6a8c46d1a67183c1744d2d8cfe36da695c50920bd348631b80fb2141347e33c86411b4d346e2db8c7a99d333a432d4d058cf219ec5494d03871620fa4d0c56f2465000614c80008ae3064c6a8410d8ae204322a7c6470a9d1b8690086e082b7030c0ad471d8b6e1c7203cc5b1134100ee01d8078998f173c8eb4cb3899e340a657c5b123bd323605e8d0491df0ab48a748eb853e32ca474c2a1195d23860f482228bc310dc2f0451f8556147a280c1a30a0105860d18ee2807300e40b048d789a63bfa464c5b11ded22fe2d791ca913315bc89b47e185724482184c0b70fc1057e031868300ce34b48358d2b00ca34848bc8d1b02be34cc312861d06110556341868502aa00ac86780af0266068404a4873814e1a0c05590fe81db068c076433b8d760cea428c1a31919213e35d908c8f6f1edc0468833802e006412980b1081120b630584ba9053018c0328dae8f6f027404f8253005a10223c7c44d056a02ca3b3c7671c3208bc7c44767845208ac71a43098a9615ac442427f889235f2136c1390612018c033827f0ece12e4475826d0c721a6c34985ad00c2115447a882909b2140c48281ab037e19e440d86890e1a05a23b3c30904da1a6c349806300c21e3c386845511ea20a428181ab037e20b213fc27f10e60c24136881b0ece19e433e890511d613644274767861218e434d86930b5a018c03086890e1a05a46d181ab11ea20a4281427f861209b431c85ad00ce018441987b704fe1f2c3b3841b071a235a13fc06300c2019433e867f11d622740a48d1f04fe331a419c873061209b431c85ad106641bc39287230d12214422a867911ea13644824873861222b242ac6790f95214631c88eb0cfa1f2a427c45511e920be31c867f0f9520b60b4881a90530c2413688d708a622fc252890311c2210436a90128f6f171447e43098b5a09b4184863900ce01943db8da920a216ac3058829105a40b4474845509b223ba416c5c5205a20b422a84d9105d20c62c7866d0ace159415b84491afa062429b4829906a171448047b78b5a19ec31c8ea0861319ec31c806700ca41a40308065203e17c4137426d8c721a4c2d6806700c2019418485c50b86232c414867b1d4216a482891cb0b56172c46888850c1a194435c826d0e43407c137426d863a0b14452916b04d90c2639086390d2616b403080651192171c41888fd0cf61edc13782c511563a8433d806300ce01942d49051239616ac2e58901110a18343ef8651224a1ae4184832d11311ede33d901e8e4316b4390884f0b8e1edc46547218b5a0194030820304e21c8484187250c720b9c3048688909f16b441987b79b5214243db87a30e39210607c919a8e3b07fc439426d912a0cb446841399bba21442d6806700c204e44208455109e09b43b3871c827304e42f8863500ce01942e3882310aa1e2e33d906884db1fd409c85f10f1609b26eec1390b8a0b0c411478b89b2216442487658c921a8a38ec765083509b642588450b5a018c0338d950f161ee4136806300ce36543c587b9027201942f8902510a909b642085c310a236a442a413990aa37d43dd87251bea1ed43e1871d10ae1a4c2d68ec9110a193c13688590b9e37742fa88230ada04e43374ec99bea1ed43e185ad0b9a4372136cdf50f6e1e8c2d6826d104617142e38851108214242c187650a3509b638e88570b5a0184032813904da11640fd858f10a137d638e88570b5a019c03291cb20a236a4442885910a2163c2e284590272208a3b2c38d10891c7642a871d0f6e1f4c80b864510911c762d6806700c201946d485ab10a217fc2e290170eca208a09cc5ad00ce0184032813910ae09bc390871d0fa61ecc80b85ff0b551d963e8871f04dd04e612d85ad00c2019417781390f761c9413741398d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2633e867b18453e2626985c301063e228bfd17f0416479e1708312a11b4b2461c505f8c5a1444957505b96fe174c5c25043862a0c5c00d82e126853da626985c30c7a1a14318930705c6416c099842f00d24cac0538db781520cfa45ac10526791aae16083468cd34b9c26985c30cd2052435586b1062a0c5c317862d05c601b4263905f01060e848f381848d5719a40a486ad09a6170c27680a50156100c224844d0d5635fc1cc839b07421884315862f08ca00bc18c853103de15ac2cd46ad81424ba2355c403085119a697384d30b8618f4342908d07320e6c1d084e50d56410c46088b526564cc4356802903de19a42cd48c180d201bc21748b5891a22f47b4800b0cf622d441388c10c8a16d493046ab8d564b9c27286bf05e1325e22e91728d5b4cac99883130d5a36da355c4e5211a4b9c35f8c9707320e84269932925ce4cc43558db6803701ac00d9336a6af07bc9a14db78052119c9834499a6560c4a0f8c01f03e2093c059448d891a36dc25083d118351236246849926ad4d0e9a19330891b304c615848d176d4d6e0358025255d423626985c309ca4d64846535797ba120c623454d9f6a1534721508d9da64b9c26985c308664d5c03480830c461ab48468312a6af134c2e1843326ae01a4041930726614d6691c8428a11b4234054824f26614d5e315862f08ce14e40a287e29da700b400c850f1da54d5622a845714794c5e196884f089a139c0509316a6a711140fe53518a1617342d3534f8cfa19ec53a534d8c8a284a9a5c45714854d260568335210d4d1e22284eca68b122c52050f587ea43d29a1c0a904a54d06250849114d54cfe9578181030a005c0dd808ca67b4c8c18a819b03014cee3198ce8a673170452a5337862a0c5c036932aa66b01ac0368316a667025c05081cb231d4cc6995802f265f0514957532d8922128c5e1532b85c20b8c017532980d601a40c25327862e0c5403686232625415631c9054a64b0cb41b153238302061406581caa6430b14501531f8cfa19ec62f531d96222b9c8168b2ca63719f433d8b0e9b731f646dc53198552094a98bc1a325d14c5635d912aa6271afc1969087062e4c4615a86b8a2bf191457e505f82924b9c20286ab0d62457c82f9086a61f02c4273530d86263284318530b8cf62c2456f93098fbe1e1480d53078c7a1a1417085110c614c16602845317b94c0e1fa8cc6a59716bc96553018cf63f5297fc6490b9e1a8a97ec5cf21a94bee2d785bb13d54b362d792cca5f34be42d985b513994be650185c1181d4a2e300831d0b4e12dc11f928aa5ef163c33952c18b5e4b0297ac1bb06c94bce0988314a5e31fe435252e18b9e0fd481292e10b4a08fc18e860b062e04c480d52858a664a1429d52ef83f20b9a976c5690ace4bae22583baa5d302b40d49086a41b170c90652e78c7a170c94d52e58cf61f7c3c287cb0f7212e425a81310c1618042d58cbb25c708fc95550f588c243d2970c5cf0b4a17fc352434b863a06ac1a552df8e5a1e9438e4c618cf219f463051b1a36202ca8d2c6390f921f2c841872305d64694138474b8e461d2c1a351a580e2469296ec0f125b706ac0c052938cfa4a4a96cc79b25af1d1c1a652b7a56e05b296ac5cb0be94b4e22a8ae497f319f422a8bf8a5a307cc28692cf8ada14da966c5bb14054b2e2dd8a04a593472c61946698ca219a2963c26305d94aee2bf864125754b160d79112a5870dcc20652c18b7216ec4e552bf8b7616dc4fd52bd8c822cba7eac64524c117f67ea85fd0c1246b295dd1671dd3408c3e8860d1dd14ae63019230a56f18e4383870d21061a2430482e8a56b469c86c52b3a1064782958c05d025d4abe18c83150566094a7eac6331fa936ce3198db2a55b04c4955c31d062d4aa63cb9090a54f07ec92f4fd5a4c21f243018fd4986318e4618928913b542368468252a54b11844e752a3a016306a93ac4611835312e93a90c32529190e3218645189546d68ee91b50f4d4a8622f845d1881428e26990a2a0af415c8ee529f81f211b2846c51121194a761c69172a5371a1481752998b6a1f9294bc131047e0c6294ac5d30c8e1a8a949c45f22e54a460fd9022a51f420c30182e6a51b03e4903528b82620c5a944c20324bd366611f8d9888e7465c239497d8b6216d44be50498a7614d41d09048a50f469c17651218cf2190493047838f061de4324845d22414a1631687e2a5071d3c8a0528183e614d293fc63715fa2c6422e85b5206d49f6253866c8933121424c8bc2a2e718dc8b9527b8c6e34ac3f251b180fa46c2695c779108132be8cb88408b0b16146574a7d9506174c53e4091808202423b4c4691191106e1c685b30c6e1f943e48d2b0ed21e8c20d826100f147b61bf91ec910322043445279890a1254621527784060bb24e4c5b1139149d628585d30b4949ce2da85b312e5302e22380b28b7b302c2df85bd1395302e4fd85c1181527262da85b3139149c607d9206a4df002c431526d8082022a935d1a705d5481e8ed9206a4d307cc173526783fe4362932c6230f8d498e39787310ef21a2430384709a6703ec6998470a4c318e46d3525f8cf614242d8925da0ae14724a6c67b0a1216c44a6525b8c9e15aa89bd137212149663248cbaa4af02bc19f52558c6618d454348bd801622f2929c2a904b14946014802b04b2) (ReplayFast.packedGroup 6 0x15b409888650c5a0b84105853907321ccc99548658b5e19ec31c8b7f0fca1e3443289bd9e6a115c4de48658cf618e43cd87c310ca2fb422b8b6e97db0b142fa84570fd1219633d87df0f661f943c6879b0f863cd443285cf17d92dfe33d86390f361f0c5bf89a913b6173c16485f496ff19ec3cd87c316fe30d45c285cd17d92dfe33d87df0f661e6c3e190ab0b9e2fb45bf48f38cd2163c2ca85010c7223cc9608c530cf241a24d9c017116b00a445a48f38cd20b4c2c785950a0218e497386650cce23cc6578c550b7626cc4df849305923f32657c679174628145f482c50926363262ac58f0b2a314e3cd87f120d230ce8e58b26980700a4016846694034b2c97d8f350f1a1fdc2dd91cb140123ce25782d31702275c61c8c33058a17447e845018cd214044798bd991aa052498b48f38cd21404479833b08fe2c6433d8aef132a03e493f4a6b81f232ba4e3c62f08ca4abc00b88b491f31d1429b48f38d764b9c4e386390ada16542c788f915be26b433d879b0f8617d422985cd17b1140658e86690a0223cc36192e7163219e44e3863914d523e647c8c0291e72c7447989c70a0218e433c8b1914d71e6c3ef87f10f66173c35186a90bfe0c745354c3d8cf2271c334856d0b1e173c3cd87c30fe24a545ca89f317db0b042fa48f98b2a114c5ed48f38a0218e433488f30cf616bc3cd87c317da2e6c47c89f913860b142b6858f0bea307e2e68c7097db19a431c850111e619ec2d7879b0fe21ccc94a89c30b1e2c5a5cbd28513860e6405380a9067e410a479c9f511e631d45cb82c5138619e42dd856d0b1e1e6c63687c30ba217d24e1c4d30b864a141d088c120e526b616182c913591406334813102924d7428086c325ce271c4e18bed02622c2431c936497db18e43f2878d17d9270e9ae8639138514060a4935d026218e428089c70fca1e3461e8bed161218e422f930a97db307c5f6901b08c2304a61ec63926ba271c4e1c7e50f1a30a479a8c528a0305249ae86390cd2140461e85af0f361a243f287c30e4a1e3462a8b090b9e18e40a4935d0b5e1f943c686890e4a1e6c3e18f89026201ac6ca83f11572134c43d899525d20b144e14c5582923e2426985c3026201ac5cd88f913f2315416292e91b2a0fc44e185cd0b4631c4804858f250123c62e784d321560b144e1850d11e24ba261ec14926ba04c431c8c5313ea117c2dd8b7d8fca1e3425b49c38b76170c2fa856d085e14d403881f304e514060a4935d0c72274c6148b7d185a140447f82c50b9e45d426985c30bea10a41cd858d176d19a633486431386295c22a8a80938719a43218c3d1385403604f84ec938719a43218a7f0cf629747dd92c11385190e334864317e34c4c58d48138b9e1b5a321c0f3201a19a4321814911aa18e496084cd17e21254969867b222606ac409818097e318e457a867b0f361fc497e8af88c8703cc0a4900d0c86235619693268c8719a496086430c72235433d879b0fe24bf458e48d58c7231d495e8679243e369a321c0f30292403431c86692582235461486430cf62fc4616500d8cd24034951931388aa2b9a97cc48116094b4619f9086a59f19e433d8c80a547403458d528d888a1022806c0f30cd24b048068833092a17f48af526581e206028afc455156120ce41990d589122baa419d2c11065403633480f32582457c577900d090a2bf2806c6391b4e17f433d8b9690672acc2fec639029213342fe8db901e21d3c9b08181002e06ac95783490c5e0c742638833062d29ae18b823f0b4d03ce33480f31f7649cc5358a7714b64d3c7518a6894d703cc5358a650cd2295c7dd845f205a2a42535c66901e63eec5358c3d88aa283a5f8c5cf0fbe405486a4a6b94ba49cc9a789c39d4629aa4d5c7e50fbe1e3480a87b325c1211e07c88468c87499498940f38cd203cc58886430c72117c98e4643a63e18e497c87e50f1a30dc5f983f5254503ce33480f32582190c5768495161e19ec930898d8c8a2bea432c9ab21562e323e9c1e12631190e9ae8c1f0c723a8c61e41f7893a4a32079c66917e2270c9aa849508be19f431c83c525821f943e492930ef21e3484187d3070611b407880f301fa07dc321813120be4ce416e865b259e0b9a321c49508be406c848865b201a4b4432146c98a1a14da0fbc383092a145c4c681f70262417c80692cf0cb507de4328867092a36541b683930ea61b240fb900ca6ab271c31c867d21f32bf4751c6451d4542ae85585d30a1643e24e1c9c315b22bd41fa86390cfa4cb63f2878d20162baa5f8cbf10cd24d5450b4bf18cd233245f8932d16224be4573848d25260e1c56a52cf83e64b3a996d305265a4b0424a863926362b2c3f283870ef211ac3009260a65b4c14960845f092a18e49498387205a2b4a982c45715892fc6982935d138e4cb45f84cc995de2b642288ac697e318e43f2877915be2b346648b089387270c2e085b313ad270e5f885b513854d968158f34a673417c3f192af0a72005c34d9360a4e749cc99c8980a6c7293452d91e394c60fd48f1536183020614065808ca6bf005c01683a4a6bb19f433d8c52a687417c3f1853498c319ec630533d9b721cc417386090c06369a4e3d33d0b6616d44e3533d980617044fa53078c120b9a974c5110a1e4cc2839d05f0b8614cc29a839920e64cc247fc5af11fd)) (q (ReplayFast.packedGroup 6 0xad412949c3984227445bd863511e126f600b80291379214e07c9196909b06046b081828fab03e477146698572000a280c685261903ce07985011421199e24f848b176903ce28080f3142d124e24d8487178503ce31b80f302921404249866910a626042dd866725ce270c35d8d0518a9199e2808a49092703cc0a485010cf619a452792e70d761b0c39989c30ada199c2c786650b2a12bc3ea82d3092621342e78ff2949f19a4079850114a6293c23f89731be9294e0a484cd0d5a2dbc33484cd0d0a432436181490d5a13b405280b1013e111484391cd098e0d44310866f0ce216542534a4f92d649cc33d8637099a052422891130ef206ac0c080f121ae115452749738b2a0cea228c67b253103ce228897325ce1aec079497388a21404334897314fe29c45298a5d16e7117c31b902c949b126c5224973a62e25cc22a8a4c9517115452848318a1a20c24b9c637269e4b0422a8a2b11e225ca53ec44d09cd29e607481169397272c4788b7694ab194435c4a018b960c74427465d823613d2228c5010cba29fc2288a010cba1404524c45514a9197632e8501142927164e288f116e51976228865d14030e6c7c485c301e61654942853300d632ba478c1b3107f4a0c344465d8a024d8c31b845f205a283a228c45101e5190e16185f488a3140422886c325ce1974529845314891146321858f0ada3184280845125ce199441f8a7f146229744bd85af14fa18dc43ac2c5231920fe50082d3107e21362578a93130a292c51d8a8f09260b142e68fd6907f0b4c257883f1302292451b8a8b09260b142e88fd6907f318422b87d58c6e25c451485b522ea2fb2228c6430b1e15b4280845114fe2974541863718791146960934b08a228ac5268a550c6e21d2321cc610a021f5432184d31f12170c4608d8d073220fc5418a7f146229744bd884d14e216bc31b89c326561f7c3cd868902621e143d987c30e4a36541f888f0907f140441f8a0188ae28fa41fc6430b86134c4608d8d07063184280934b08be20fc249846b0ee21e1479a87330262270a41fc6370a0220fc4b88a49138616d44d5c13126c91e0e3c284b68c87190c2808a0e8c8714042088c6124e6190c5418a7f14ba29c431b89aa8c8710449398c610f0611468f1841124e611443218a488f0729e452d8a430c6e124c3f2878314d11f5628086c325ce49cc32e8a83148a294c52e8a71070e1f5453f80d90eee1dc43dc90150f0a4b8232eca0f0cba11445259303149119762288a428c870fd431b92e508a2292a280c6430cba1b0c97385010292133450092af267e2ebe00b8d0c940313340a4862f05c6131c2228409003226f608293608a0326f422a8500937b190c32e8a010a024c5c36192e715ca1b0c9738baf137a04c456c92c10c7231843ef901515d2173c5ea91cb17ed2f5682f86390fbe4054619863f0d452ebe63086390d864b9c96087df0f0a14343278add15b23cd40988c32937b31849608add0c721f943c6879b0fe226f45744a018cd2197428086c325ce16544e3c45526091abe0a484cd138d1976334865d0d764b9c28086af13730bbc22c48f9a6c222d602181848d5f15b42ca858f25821abc31c915f10eb19ec3cd87c308aa21d422b89b890eb0b142fa84570b9a2eb2357c45508ae2eba32ec6690cba1abc266814920be1ab439989c310ca18bc17184c7088a102400c837311f24d82357c65d0a0219a450088750a1a193c35788b51626143432788b50c72318496087e50f1a2ba41fa900b160d2e5e1c39172916b318445a8b7f88aa2b7245ac63925821f943c68b7f25ca04c41fa8c3315b121d65008c610a0221d45ea8b9725822cac31c87df0f6622d45744bd58c72318496087df0f661e6c3f88bd5161a191c2e9850b0d4a169c18e823f062e04c462c4bd5a5ca0fd494a8ae2972f11545fe49bda5ca3cd41fa929517dd21d6500865d0a02170c7c48b9700d6050c43a839b1da614cc9ab862d25d236dc18948759f122e5c09885af00d631846c6838318a621d422b8bd490eb31847c48b97026216bc0358d8d0706314c1cc8aed137a21d499549bd98c218e43ef87b30fca1e344de90ab1619314e31c879b0fca1f0c3f8878d1ed2314c949849315ad314e61a8b8513b6314c5e04f699e6a4a545794d8d9f12134c2e1935925d214ca62cc6390fca1e343cd87f116fe4a545864b7fa5ca3cd41fa8ad89403318432e85010cd2280435792c10c721f943c6864f0a1a2bd45bf8131161e30ce31c87c90eea1a24398845f18661a4c34d866d08fe11b496e911298674d0c29a82dd24d11abe334864f23ea14342e184d325ce3e244e185350a6623040a18399266245fc0ef86af0acd2806630863914024b043cd87f118662cba500c5c31f122e5c0988a0100d6363462c4a01940223fa5cbc5c3172d36361cd8533195f1ccc9744c5998c21e6c3f287c30fe21e348468f3518b22e3c5e889eb18a715dc5f64b7f95ea3cd45874b6f90ca18bc479d347098d1976334865d11e6163c2ca856d0a0219ec31c92c10f361f0c22a845716c62fb44dc48b587ea22fa32ec5c309a6230432e814920be1ab49168f8919c614e41cc932b10cb0c6485d83148cbb21947c4866925ce19742e1905f19c614e41cc9043116a18bc7b448b589a622d495748658a023e2433484d30b2a170c46088f30b1e) (ReplayFast.packedGroup 6 0x30ca5fec13102922ff46124ccd8c6a369a62bd2972035312631a902a97f32cb44ce8b0517f22c4260fc7830e4d2ea697a80b295730e341c58ba8950b2a1419d45bd999a1e7a1cec5bd073a03cc58a4a318c6a46f22dec39d0b7a2c6220dc67b083525362d8867b0c6a42ec4a64a018f521e843a787c3068e28042fa45bd873a26541ce85bd15f91a9e96f82e68b7b0e742de86a70b624c5c58e86491462080c8f44a31873a16f43539317163a07ec2d8906923d126ce3b9919a8d4f0e742de86a713662c742e78b090c6a25341fa8ade93670e7435384d313652726014932e93672ae44ca82c5163a173c50b82030e3e1d9457e471f8a1216c43f887a10e3e1ed4464827321161692409c787096d1f5e62984e68d4f0e744ca839d0d4e1abe2b689b88d4f16c433d863525121abc51845d580de17522dec4cd029216c41ce863b01e616f436188d520fe35fc2e4862b0c5e1f5c9ad831506324abc18e832b065208fc298801f01661134224925b0d4e430c58e45bd8b7a3662353c5cf183d16f62de839d099a05244d9933305ba0b8c1859043109a0c5c07881ab063a0ba4394874706922ae22deca17073b36dc361839d0c7603cc353908d164a286431c881318ae31242de9196902703cc6db86a7211a0e745928a1920e6318431d86c3139218e440949c98b5a4a6c4e4508d8d4e0e7407990d116491a9e6db80f3245a478c35386c30c7642348d285bd8b5a4a6c2de51a5a11a19e431a87c90eea2c3c8cb88471831465e33c879b0fe246c418e87df0f0a1b0c65191a5026201b484382a906ca06ac57a84812225423631a86790b621e6c3f8919721191a9e0a4839d1afe18bc18a831d1b6e18ec36184cd20fe16b48f186790c6a1e6c3f886a71606052431a86790c761b0c266907f0b5a1f7c3d98319047e3b4a8f1d22d073a03cc8f18c611a1a18d43e48b130eea211c57c51e39b6e0e746bf86210c5e11940a484cd165e18d433d863b0d8641fc2d691e3109a19c40d5847f222548b6079922d20d219e431a8d0d0f361fc435192318b9e2872916c39d1441487e0988180a3a3160c8e851f58fae0b52868c0f31b6e41cc1ce8d7f0c4218bc2328149062a0c7426686c3109a478c0d5867108fe434484a51e98b9e160c351911b233d26160ff8984a3c70c549578351005221328d8c6a71605430e7b490c30d5146ae16e831488370fd420d460186260c6418e81311976180425b51a599464ab435351978c6a1e6c3ef87f10f0a1ecc28485cf0d524a2c351517f892e03e43e490550eea47a28afc2c90b0617d285dc3f1058a18d4344872504e601c43e587a5119242ae1c1842aa133047478f508d95f6192435185cf161d422e038838307e210aa839c64915fd41a63248a12a0bf080c8d24db7873a36dc272505783962132821c181264602b40cd9086a02f173c80b8f698a12169a769c5091beb173c2d34271840609c4657ccaf233d36de1ce8d99829235fc3178d8d8d5a21926bfc4cd0292131c35693469a1b16bc95f4d058cf6415a657c7250f51325e18e9042987b0b143904bd98846060a1cecbd907392dd633e867b13d5292610188f1a462467a357c2c51d561e6c18e87c325aa213a185c2e1061629221cec39d0d761934253912a873b23c435786bb0c764a6c5158b75073a052498d439d96ea1824303847f2666134c4d9839d0c5e0b8c6bf884d0846138c0d581cb030a13d404e80f10f2a421c3b9831d08da30f25bac47f0c7216b462a8b750fca1de462c845f253d31664208afa96eb2acc31c8b74873b4ccc26989b305c60e7262ac6390b5a134c0a489b305c621340d59112987b2acc84c90f105d123c64788a1c97fb40ac6514bf9994625de3c6845091e32ff40a486bb0c7603cc357929b0b5a19ec515847f17f218dc0988c3d18a60c7417784590ada23c44bb8a0a98a7113442749778cf6314c755897698a7328c3c6845112d52fe651681b317f130f60a1814909cd30ce26984e126b64abc18c8315002e007c01482b3066a46c25fec67b0d7618ec357929b145611fc5fb439da692134c4269323039604140bb809f00320e74099842a97f3297c31a911297ef134c4d982e3109a06ac2d68a110c6e444a4d9c9b3255d2fb622284e697ab111c8f68132978736545b9c91b0b492dc610191bc950b0b9c2b691aa93870e2c949446f97a227ac07c820308dd25161fa838d01b2422c3bb81310f72366418c46af97b21aba478ca73254e25e2357c94511e2270c33d86af184528ae3269314938723c44a280f30d761a144e5863b0b921a7426689c291e3251435d80f30d0a23c24e2c38d192d1abe0a484cd0d5e26f426392af09c2138c1718409249a4c8a478c637139618ec2e4869d099a27145c789eb17f223c24e2c6370cf611544e2494581e6251457a8ad90cfa272c1fa8a2b0c724cb2515ca5f14b218d4230902c934f18d494449458cfa272c31b8945067611fc4d38b7114564a4c3f2838d0ef23d9c6244a2b94562a125b8c9cb06762dcc4d34a2b871a4a4a4e5c9c90b79269e23f86370cfa2dd433e8b7124f628aa4a2c6bb0c9a15b44a282ef0ce211fc22a86370cfa272c4d386370cfa2dd60d99112934f2dd44d3928914552dde0d984f494e31a149578319005229c25b7c37d078529c6016846703d9294e31a925e949f48ac2914a49909e))) (q (q (ReplayFast.packedGroup 6 0xd2c0c0439d81e601e435e89c926b61a1431d8a711a1a04c40a18585184e18c41998505108626044ba882108be30cc62d897f0ade17348da839d1785210e03c86bd0c764d6c4e480f314e216146138333063a1a143188d0d0cfa210c51b439d87060fc41ce4843803e008402c88430a2a30b46819292946f050c34280791a1a18ec079935b0c6a30cc62d8eab146e2dd451a4c5b80f2050c289933101061374798923303b2011c1ce4c4388be49d2619c37507020e72616c4a5248525f607980790d7a27249ad84d114ee29d44be8a69269e296c31d864d08ba29c42c28c2d12f21af431a8a2f058a45cc96c838b0356140c2528a42985b0cb4613c5010d712ff63268651263e317c4f68c5b16eb15bc2e688329237413c1ce458582861af4342862108ce00841ba837f073a106e199931106250e76268842b00fa137405940f389b201e62c2841b01e601e41ce8c6924f2309a300c91b2035161620d80f300f2319c33d89f10b6a0e746348a7b1faa310a03cc0f308362c84079841b0c02161403c8b750b6a265a5bac6331a3e2c922c2d2792479106e2c2841a93f718d46dc873105ce080c4cd45858b0a18044fd849515e927ee300858500f2266c64b8b2e93bb080c93588c88b0b2ff44fd86010b62161416e89dd185a2dd46cc4c2d8b6230ae33d863516e12ff603c86010b6219ec31a8bfd1422347c61549fb93f61612549c67b26112a0e95c851c94ff173c162871f0d451fbe23087e524b21e3418e92f3096d161653f87ef0b0a27d410185bf0c0201e495d8c748dd7080c3e490830f463cd22c2c7ef14fe01e430085850b621baa2c2c5b10cf618d461689f90f92420c3d1858494ff1fbc53f87ef12f62a4c541864118652a0e3f7807915052a4e3f7839d150111f68b2847c8fdf18043f78ce9195e12246d38a9313ca190433e86350b7e366a6d3c601195e33a43f78a9316ea19042d8867d0c6a366e1018cbb0f921f9418e90830f1a0c5417381310c1e12da64bc635192d32be6578ce90fde1804079867d1b3627946868fd49b3718d42df89d29b3319f47ea89909aff08fc3da8f68986714242d88c3299d318045fe8a1d195f16c430086351a3e2a4a64bc5bf1a3d1fbe3008a930fde2c3c64b85b10c6a347a3f7c601152605243f783149947122424a8aea8dd7190428486ea8fdf03cc68687ee97fb122424b8a588fdf0c743f74b75891212544e747498e924b7489b49dd931a2ff45ba89dd091249825fecbfd192f122457d4a938c0201e45978633133e161c9448a20940b2a4c5024c338b0e4a42615c6330b621f2c3d286890e6228842c2899e9527274c5494601873a03cc5918601073a2672300c0790c020b741ce86e30c6a4b3c5b88c328c030e7403c8c2b165a0e743718b310c6a4b3c3ef8785192e08fc3008b10992f18d43ef87b31da530ce1ce8a1e98574b3c5988149063208fc18a831d099a1b8c31a8a1f0f36417c3f88603212927ee03c862f1afd2786161823c8ed3173c2c188328dc716fc2d88a0280f301e4079876913e21b8c6138c670b6a19ec3198ea318851da6371807901e62bc43b489fb0cf618cc61589e08ed31b8c079807915e212543b44c2b9a1a3a8a3b4cb210cf616d450c8fd515fd1b8e03c80f3073a2c8a2c2c6350b7e080c93b87692679081671a85bf0a1218d43ef87b30b4e10fc3e487a30b0a15fc6158c3d1a0a081405e8c8d071a1b8c22d4c2b8afe32bc8044bfd8b7e18d450a89d384064cf2419c5bf0c6a1e6c3ef925f0f861ecc2fa825d1ed117f60ea8295852a382203cc5fd15fa01e42fe88d50292274c5fe935d0c6a20cc58c4bfd873a2c6a4e9caef0bfb01e42fe89d317fa30ac58186351b322642615c49511aa052409886451b3630ac2df85b113d530ae9808b0e97fb125446a814902624d345fe8a6908be204c80c4bfd892a366c50a49d380f223540a48131073a03cc6868b05263e18d43f2878d19462c422fec07911aa052431a8efb1b4e23540a492c9073a2ff460d407980f2106e1ce841b13a617f2614d28f0f91274e58c867b0b6218d487c48338b623a8a2fec635073a31cc4fb8a810b064a2220dcc291856274c52e8c131df636da03cc0f31a1a408c419863500f2125420d85fd267a080c5fbcb7523bd17f6419902300f2106c24a8635073a03cc9a790e119d1106e24a86350292133420d85fd240e36e461980f10e9e18bc0c08185098e06ac0418405192e0d2220dc4952056287203cc8330c6a0e7403c931f08361f2484187a317ee120462689e704063cd6464846905d92fde1ce8bf697f314245964bf78c6a4c7c3f287791622117c23680f1263e2fe498e813109a64b6c889441ba63e18d44c18a6f14ee125c548845108361de43c691131e6a295c86b81ab0262134c9324079873a2cb41ce883325f20e7450f86350cf61f243d180790406267203cc67b073a20cc03c8bf715cd408e0798d0d1066408c24a9043131218d42bf9289157d410e51b902ba69a19ec6665023873a2b0277dc5bf0b62275a419c39d15ee20cc6d34db7840614242bf86452045369e964863518aa122452c8c19139e36662bf928898ab18d48ef4bf782921334619862f098e01bc27182e305c2415c821807d23d610cc62a8bf690670e7457b8635142220cc61982dd21aa15fc8ef8efb0cf6080c4eb4c338292) (ReplayFast.packedGroup 6 0xd9465586b48d4f20cc57a86a716ea1d2a127c45f049d1d2e5c789eb17a2080c162838b0b02280429146a7a69e29b422e824e85af01e436084d10d0a49242d682e305c218b431182dd05ae06fc4e78bfb02620c340a4836306ca32ac35a874b128a07fc28486a6928b285422f8c5b170a292a3a5ca111856263a35ac4d117f61b044278c53055e178c16a807d1aea140c082866b00324bb216bc07909a21a1492485ad0c460b743a589450d6a0b5c419894d137a080c33d82dd146120ce36084a522550b5e50a82d71066264a16bc2d713dd251603c84d10d0a49242d682dd09b2210c4a28977137b4a4c1c5898a92ef30ac4a6c9c3141925164c98a1510672b2c1c580f913b91d2e03c84d10d0a49242d6862305ba1c7c3a5898f15da284436088330ada19b42528581158d20ce10185090cf618d457c919f15d61e7c32484610d951d2e4c7850910661d2c5084833894a28445598ac704060b142c08a01233d1d2e1018a848e3f01e435ac6c109a21a1492486230c5e05242638423030613ec89546a5939201e426892af030a005c082447d8b02173c419424fa2e60e2c56941f183e2093c4e5839d259e11f435286b518864b3c31a871f128a271238fcc110fde2fd2352c1490a334abc03c84d1137911f69678635183630ec23e87ef184911f661b8c3b183619240a4831506320c7411f9016849f07c44bb824e88a3050c356424f849e309c96786e30c6a11446268c810fde317a228c24f00f206fc96786e3139218d42688b3108a2310c426813116f9114661383fb8ed227b21a5c64908fa1a8a127d2cf0dc618d41a58c4d174232043f78c5f2642280c371807909a2052418a92af06320c74127823f151a06dc0c180710e9609ba1a5c34b259e1b8c03c84d108a20fec3528c430b9e14643248c328a33279c28c8b888d4b1b8c03c84d1172227b462082c50c92173c53b82030e3e1a9418e8313047e41ec7b44519929a45cc28c883294eb1924582445180f2134460d89d9170619240fd8a7e8697313c61d845d140e2e9496786e30c6a01e426882c507f6318c228879b0ef21e343a3846d01e20d2c09884bb2176080c54a43fb80f2052418a83190566136c54642d78b9e13445fd819d09de11242268445086a12941e2841109e20b5c801900101920dbc22d83fb0a921db216bc4d1094a2fec0ce81bd09de02c422682d71fad27be4f78b93058a13442528bfb033a06f427780b1089a0b5c7eb85cd18ba27063278c3e92ef01e42688d0d14ea25dc0df8bfb13822bd45bac9c315a5270603c8a7512ee06fc2688bfb1381273e03c81bf09a221324e0cd0d1382273c5e6863f0c9e117c33e8c5b0b9e30cc4dd8b75178d2f364e784b10c7629c40988b8588be316c2e78bfd1591273e33e89cf0c7e193c60b49cf896218ec53881310cfa173c5fe89cf176a160441949c18cfa34344e0845f18b62f3493d8a4a93832f042c08c3114cd25de53a8d0d12ee18d403c8b8513822f9c4e18be897cf18d44e1867d0fde2f225c2c67d18321fbc61c49779a1a25dc53a49c188be12c42688bfb033a2194277813102e2111425b842b20ce1e224bbcb8508be19f403c8c5b12ee18fc32789c10b9e30cc4c88b7516012706268899f0c6a2dd45f38b9f17f60b140d592d892ef2e1422f8c5b0a1219f4258863b00f213445388131028631a44bb85cf17862ff45b289bb217620cc28c929292ef117c62d8977138131a636084d1094a2fec33684ef02e215b422290ab236925de22f863512ed316e1c58581236930fe36084a5185b164c3364b858cfa2e1431f864f185a305e2e78c33139e2dd460b4c3397fa1a8c09887f11afe0c62616c9db16ea30d25c2c67d096201e4360863b09a229c40988b850b9e2ff44e788330ada160433684a517692ff63248461225e1a8a5c2c67d0c6a276c5c28c1d08a211843c684bb03f642ea53acd0d17fa309c53a4bfb8d8212942814a7598c22fec61f8c2324f629d2613c149062a0ca41958a8c97fb28dc5878a3718c22fee4c9876916252a369ad807902924abc840801f09ae02ca51bc9c900f213440a48865036e213228ac0790d7a18ec3268c2706660cb434285150c610cd619a81430629246e1c58bb08a2b050c31d80f326b601e43428c3318b6210c28a80170752246a421c4a5145507c642181f1073a310c33e89cb138a2bdc4a28ae6938b30dc94e8c0e92ef25dc25b484383e2272c079839d263e309435acc41138a2fea1cec07909a21a142e4924883e303cc0f8864d17fa310c1ce46af837e0cb417a8362873b18d4079864d263e1b8c3ef878517fa208435a831483e303cc03c86bd13924d6c0f8839d10861abc33e86e30c6a1f7c3c28c43104201e418a92af0632420419a801f09ba4442357c68500f218ec686935b139203cc53885850c6214143578a3708be4a9251bc1310cfa25f631a8b7c8d5f19f431a82030f961e94357851c90870e740798b1101e601e458789930c6a4a242b6833b094a1604565439d81e601e435e89c926b625f433e8843073a07c60df88d5065a0d940a183130d72137429882a91942094c01681e103e2119c099807d184e1a5c82048438c9a1944548898316ea2a321cec97d0cfa01e431a84d1073a1b8c5328a911306310c51c84510ef21e343cd846d0e8e03c4162834b104304c425b434b862a)) (q (ReplayFast.packedGroup 6 0x3e0a4e7c321130d272e37281a50129272634e915303052716024853284af00f464641e183c2095a4e1c1a1214d26fe0148d84928b21cc0c1818700d6251406f9147008e02544dec373005d26a6206850f06e614e24c0c97d1d7a37940908eb292fb25dc6fc81271e0125de08d811d1c15253615982588e971d2c4c142458b4609124a2c02d00521a0c85390c5015e0c061808094923718e47dd48c9856e08820a0c1410302066407746a78d4e2b02459c3211531228e2e08272906707e485046b58d6a38548fb8f76904f0b7c8b5482183f2329a3f7cb8306422d1a3edc0e90c611d2e513824115211ad63a586b48f470ae411042cb854a0b2a3cfcfb51f2a08ac72147838642425469283068e9708d41148e228e9339147e7822f1f6d1cae04391ae8e3f18e469646eb86422a7a181c3210605199e24b86668d6b3e8c8fb8e308d5f0b941ba46ad808e0412353c32115551a96268924881c7038407186308ca70bbc33746418b1e193c2b4440188023e8c1198e308b7f134c6b7458585be2a8a28ac07b030511f600588a288df484c3e14401846208ec71143fb83520cfa1cec2c9231903ce1948d34806300c4079807909a211fc3629088861711241f64171893a05c2127c6a70936121c5e541bd837a4102101c42f037b0734200904e81e703cc018815d893a05720b8c491183105762488aea81e7343401880f302e2057410181bc82bb2cb428492cf0c6a2c440ae82dd16621fbc582420380f213440a486ad10ca13f41ce41bda59e11440de84ef0ca602940588c4325a204c44be41bda59e01e426886850292219431782dd0c36175450f869d08460614078905482e305c40188d0d01e606f44eb863513ca080c24189be837b093c0de80791066188c6c68131131e19ec31a93651325093e03c8a370c4620cc0de417181e634340188635049e05c4357820380f2343441986231b1a28dc0988c6126ca2c3a0b8c24f00f21b0423f817104060b74311866d0ada292424d8a0c8407093c0b88a370cf618d437582030936292c3f78a408407290c2418a6882e301e4268883317f6188c32781b71b1a28dc098817109de02c4222833f08560c4c1c1823f0616080c464879f0f521ecc3928f6904d60b142e785cd173d0c2e33d863526ca2852127c30b049e2bd4563848f08f90c2e57a807909a220cc5fd86230c9e06dc6c68a3702e213bc0588445067e10ac1898383047e284410188c90f3e1ea43d987251ed2402482d40f3806203cc35280f300f200c442181bd8d6a263a079cd0d006203cc596867b00f21af423f863509a2140c22884dd09b206f43298c43189212dc098830b05ba2dc450f430b862a4abc2df831881e701e4018884301e61abc57a40f3806211fc03c86bd067615b442184d11a1a145493780f305ba0b8c18584d914922854281845f0a120cec2b684d108de0fec199884f062e172c0988171178612dc1f8878908561e8c3204515806211fc03c833b0ada210c68688b301e60b745248a1081e7193431d80f30b0a145453846e3828613ba35ac49b090e26ea357c49b090e2f2223ec47d18391a9e60d848f177d1a964ec848713cd161607989c926b601e4310858514e1194e6128487188119061c191dc8c23002c41345d58292131a2dfc01f222114667e685f11fe5107e04e809b067d0fee35e84d104e3140c26e8f30840b111c2ea40319a1a09c403c82050d8a06fc01884d10d0a2bd428c92bd0afe19543e887730f0e0fec317861b0d3a17243538b0f08be11b4078841e87f74af42bf83fb18c236ca28cc031040a194c03c86c50d5d107e0df84d10d690fee0a48c270a310816018820504e20b7468689fb07f62602138c27100610fee31a85bf07f508161028d0d006218d45fb82710c6a0fee4e98a1c84e319ec62a420580f21344018814901e60c5418e8319047e1a9403883fb02b213c4686863504e2081420f8679224230f44c0441f8c6a2812102c57f0cf61f6c10289e90c8a36ca138c57f0c6a09c47b78ba284e315fc3ed8a3b04e226da1fdcd0d07f6107c53189d71872080c3208748883f15fc3ed8a6704e2276a1fdca2d170226a42bf8270849f19e433d8c3883e30e3448d403183e2093c371861b00f2134434280310b921a741fd8af716224a4c1c68ae687f701e436286bd0c5e13440a484c709b6135c27e806f0812060c9688019013a0232018c6e30c360b74317807909a21a1401881bf0d8a1a7450f8af7083e4b3c35383fb24f631321fdd2cf00f206fc31a84d10a122cc453a83fb18861b2c30887710f1a11b407886b590420602353c14917b2131a20fc07909b223540988b11188612dc3c48775253d0e761718149109900c637182dd073a4b3c0188bf902bb18d45888c432052020e53a8b3080630b8c30d862f00f213440ac868505f6052426384db00de101408a92d101524cac179884d0062020c27e84fb1d3a107c7938f4b1fce32340ae911c873b01e426c8a1f15ee4c7c1ce80f905d10e7637186350e55093e127839c88df004c082932885af017470d424f80f2134434292490b5a0b8c16b824f037e273c5fd813102922bd450e846f08be2b4c1c580d90f061dc2127c2d70d4e01e42688685249216b4311883315ea1c7c630824f161d1a9e03c86c109a21a1492485ad05c60b84316862309b21a9c0df832d06c6) (q (ReplayFast.packedGroup 6 0x33a60248cff075133360ff81f913e1148e0ff8522995f183417345238b6e148c3d48731260e41625d4c10d17511d5e03f82908ea71d5c3a94ca18b62341264bc95101f2247a5c0c32d18a6213c35f8b811119323620988be897f19fc818437f86fe12fc0994c77865a0d82634c24d06310e9e00b83a698c70adc001465783fe195a630c67d0f91317e2e2853488571aec215884e96fb11345be49d78346275a62ecc5d1c52387262ecc5d045e08ac7c64c5d9efa08d47d44c5b809a013c0298df6989b1a6c0c149a3899213440a8470386da0ff4381839292db268c0ff896c98930c041b980948b7b117c284838d07720fd42de4c41889a0c9261fc5c30a7530f622685e298730ad412c4c2b8b1630aa619c1f903f62a1a618cc31143207e44cb4c3183fe07ec4b54c2b8b0615e463b4c27a36e02ca60ecc1d025a048478f4c1d984e37c25c4cc1d025a2e22613c1231c6d307670d81231bd909460f6825098330f3c7784c1782aa1c62607c2a30ec12e4e0d3913094c72e4c5318dd892bf01940318e808d5f00b401586ae927b257c0d9893c97f714342c785348563079c15890ea97f30894056913097ef110c1bc83c28ff33e9416487f897d30abc68b903297cf0dcc9464a83857208920b3d08502cd195e32b85ff1505195e7748656842701241094bd98c56131c1c0928c8df71bec3bd4bcd8ba243645e687a117a30c743e191c2979b3e9488d8898840308046534bc78fe241125e1c54b0a823fb20bdc17b0d392e8e2e382d2876b41f4111436f878600b41114161887a0dbc1da40e581ca05825d0c3570d392e4e09381211d591cd639a87468e671ccc4374b8982423c325c2d16110f7464c86b47338e6621ec41b888f20261f443b98f6710d12c9e84887d90e9e48fa55fcfe10a963f6a51bc14906291cd639a830585be0c1223dc45d08f5125624a92a89357047408d8e0c8d9719fc16f86ca9263388c2a58e408c83143402c80570c811ebe28385b70fe21fcc3fa87a10f5e1b4c8ac488d8d7e4c922dfc0870b7d22262678bfa8bab13342ea48538b623da205dc5c71ffd00ee05d803a9063171451b46878c724952087c04f021d12de31a8f16885b08ac912442b8c9e20c2132c42d0d3610aa101c2650405099e880916084cb1a1c132826725ad080e3cd87c90e8e420c963834c821b0b3c16680b281b313645878b0301b22cb43228af50cb2287206cc0d9157e2bd458184d9161e04345548a1d02e3210416f8852821b11741968a1d108203e40b840d981b224c40d68b2681b303640868af5096e136458784a515a611fc44684df11121374059868104062b941c392490b5a4a4a101d31b161e18dc03e82030b5a26ac8404b2781b2043457a84b709b22c3c98d8b0308ba18dc23f80f708da1dc43bd87750f0a1c3425a816d00e22c9c10185ad0f912c9e20a8ae4896f036427b810d821a1af444688890a06132426884cf09be13745878af512622b9458180b308c2121c07b846d0ee21dec3c2870d096e12d409881351552204c55f81ad082a05b2409c32d06ca0b3c46a40d98c9a043435e80ad09b22c3c5818b850d6e0abc06c850309a203ac554836510262afa06ccb850bba2c9c58184d9161e118423f84a515a62bd406c877f21392e1635e8b0309b22c3c23080b1013a04344468889109e0c745ba8333157e2aa4409850308fe12945698af501b21d1c8b4481389a22bd44988487035a2e223c3d0750d5915d632885dd0d71148607d916085e7011c1d241718ee21dec3c28731096e4584174813123562aa206cc7730f0e05c426c8b0f01b212d41c1838707160fc45728cf5164105c6267846b070e2b92086c10d111a222426e82f302e22afc0e08b8482e314845968b030c8a05c41798521165a2c0c32284d9263613ec27c81ab0d7a1a043ec874f2282266c2488d9d0d3a16b42e28ccd16410bce290857505e505c60b890908aeb14845968b0309b22c3c23084dd09be043435e888d111207040df8351016624c4075901315521f4409a88128a43136458784fb09ba137c08681ab0d7a223444486710a422afc0e081bf06a202cc4988a1d01ea03ac554841b82ce42148b040eb8d720ad420d831701d60542290c34309f64c54086c64d165a148455f8651164e18fc30984f903561af434085750cae1f643a7914113361a742d685c50b8e2c84572810d071a2bd2290cb030c9a2cb424881bf12621944593863f0c2613e435e84d9263618cc2908b931e421f425c9d07f1552287416f80f523592e2622f80f708da423c0b34b858d7a2dd435c836317030d845bec2af22952dd6198832f01652dc635e832f0d720abc8ec4a91836213d2546c5af0b72303a542cee51c8604747934a7f85220a3c166825894eb01a4037843094e342cc214433f8c42188c077401b8142028c19f801a800302ec0004a6d8a7614d428783a494c7049c08d8df09497434c04a4a49837e35d219ec1a90679290e813819b0342060a51dc40d012928de28882070a6907be0f78258946302748654a2d832e429a502c1870306037c3a249fb815e07f404a49ef805e051499b426b848209aa4f6d2111c0e48546ed41a5834a1b924f5c23f1a152776035806d0631276e7df8e8f1f0126f603789bc93af06a418a49d393a63f0c74b82611f15274e4e9825d04c63a4a4e9ce8904be) (ReplayFast.packedGroup 6 0xf94738812d0019079e29e8f01059a3c9c736805908923664059414f8a7a37320a6cdbd046608e43798e60827f41f411040ef86a63972069ce651cbe0aa437a40c1888a39ba049c14f1cb5016e21c83c719a5003e1b885de801b3acc72e4009831239da002c02b03ce39b40778e5b000a10d421e86ce800b001473a80091cc20074011800d1cba2df464c400d8eba39ec72c40058eba396477080050be23994006875d1cb2002473080c3052e079c736854b0299001600680091cc2079c736875d1cb20a5c02d800f1cea152c0028e69055a3b4a02dc00d001239840f38e6d0eba396406980930182399415782a9022239d473186f70a963c5a007c00d0eba396414b80d305760ad47348e63032a1b42006c0c303ce39b43ae8e5908ea39c40048e6101de396c00e8023001a06340ca8e5d1cd213ec6de800f045e39948a583530dbd003e27d809d01621b9c81f832f028e36a2006c1e71cda1d7472c804f052e0cfc3a18e75027e45f400683b3001239843ae8e59009e034c10b800f00b636f2006c75d1cb20a5c0279109227644140048e6103ce00347364743801239840f38e6d0eba396402782970a961d0c8849105227600323a1c0ef1cb600ac0338e6f0bb311142ec46cf9cde17662618132867f0cfc73280090baf22dc730433f801239840f38e6d0eba39640278297055e0aa473a8e630a96086e03290bf17c9055e22686b70dcd0026014800921d505360028e691cce0d3c3b7413f81de396c015802900ca019c7318e6f088e09640a6813281df03bc7308c99027e39d43ae8e59003a008c78082af1dd20db409fc0c303ce39b4220875d1cb2064414b8063009e175c3a186ed0d9e03bc730854b001b086c00683b700ba36f2077c0ef0052088a077c02921da14f473480ef1ce615640f38e6d1cea11043ae8e590322018c027829701a600ac0148f011c52399406090eb056245f437680b11cc6437c3c882ff027e12c40998e6f0b4635642ec40ef8eba079c098856d01de0ae40ab40ef867e36342b2862b01dd079e224802b07761d7472c801d1b7a44d409083e51cba39cc0f38ea30eba3964027829700563cd415582ad055239847348e63032a019466b80c322113cd63ae8e59003a008c7808ee99dd202ca714c2ab02ad335e89d8cd717c9326673288b7845e36f23aecf0122610cde18a8258852f0a4c01490eb052d0586088875d02c10a5e0158015003a008c73082a3052e0a747348e651cc636f419b932b061e22dc1158e5e866f398414b8e651e02008c1498e29054639a400e80b3053a398c0148c99059e0cda714ce61054a0db62268e74854310ec7378e930542168c1b68e289ae335c473442a1818639bc749843708b5091615082449e4f14f47938dcd1cc13c9e29e854b1cea1134792c2af0bc53c860908e5c9e2f1b3c5f240c3818636f2780cf01034e3962698c3c71a613c060ce8ee083db07b412c40c1818236f2755d0eb1cc11bd613a82d48de7322c72f43fd886e0db41fe400985563994003c2b91d5500160ca804f000a4424379913b0012086a002c005000e1bd2165c43f05951f6e07387da9dd3033c770ce5d1cf704846de4d4382423b8228fc18f05321d8210ec065053e44220f3c439086e10ec7368e6f1cea01bc5fb8b7d1cf639920e7c21d03d2079c0ef82890626350c0f380291cba096c73182fb039e10e4063851f1cea0a84774451f83ce077c1448e5f0a3e39cc11c8dbc9df70d3c7334ee980a601948b7911722fa0634770c1151cb13b4e2f88e649d670d647334eab8be239d2752c4fb094d3a8e2f98e649ae3063c0ca81931cba39646b88e5a86ff11141bf4e7b8ac6155c73082311ce539de11a8e5e8e6f1cdc18245df87c6177a553c07b030d1aae35590f125dd2a961e383cf1c99273e55d83211549267e55e8321154d26264c489cf133d1a9e3538b3097070494095812d1d4925d64ba826104ba39ea4bace7704be3c22486cb83127e03ec51c490992ea243407c890892eb03d407b89749d3b134c2144e979e4a38fa749c419082639ba3f0c44b0fc11ef631e87bc8fc31f842b1802d07853a3e2548d9c9c5b01241d54e298eda15241fe4e0f88960f0a705c4851789382631d82f91951253e4a78f971f6e08ac722494f929e08cc1168e14929f3ddc11c8e22923b253c07c891c8e9310043a446e18dc24814706492181f203dc4904df9845a08cc70f4df79bee3d341198e009bef08e41168e029b6734d40594d7f9dc235fc6f3822f1dad35fe6d982311bad317662e8df91afe37dc62e8df91afe384a6fccc5d046e08e41168e209bef08c470744ad836612b427a4de9879e37a2109c3a9005a084a6e2c0472309370e19084be952716cc5494dbf81f641526dcc4d1168121b616f886c96e70fd42d98b73096936de0528027077536ce119823b1d9d369e130825f1d89366e2e3902e9b33009c1e14d8d8c4618b42b24d858b763aaa1e9c56d07a63d4a6bfc233047608e47ba48c18b862302696cd2d1afe36fc12e8dc49aff097c1308e129adf4cd44024d35814a02842764d2d9b8638441318e2c9a4b170c8244d1fa16610ba682c02d00560b9232bc5c30a65161e2c3865696831a045a04d03819a022a67fccff197133d667a8a6499ff0f3c6d84cf5871a295a543c1ff20b129ee54381fb130525ee53d81fb12f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc5264e038b721f7a52ec5df0ad50d260988348949b160c530449f893e293452e449f893e4d126fcc1a3219d074631981d096ef164490547358f2a2dda207c0bd081d0d2639a83489beb2e0c0948dcf8246373a533c0690511254e110822705560a22490c92112a603d45334de98b6e298260fc135183e458249ac9351411103e20a8437081d059e8b081ad02cd36f68fd883a992f325c07b80f514c92e961648ba49b5b3afc4d58f029b530b7c478c1ff11e124d607a80f912690bae8c982ea939f273c5924d99a66a421a698c3cd1bd116d62d78df484d716d413549458d0a2512018c517006100060c98000988308bc8ab43fd88260ff201bc4cf006d2cf621c8d3092bf1adc62043f380d20fca00dc0270035112e030895e864b1a0430e8625095e15a4225868320d60c9404a48efa152037c0aa868f10e601ac015830111de061c1568b3c81d70ccc075482d8cfa20b2087c3c7021d23c62d888f09aef16c48f447698cf21da26b8c63724c525de327906e859701441654667823e25da00dc0130035093e333824e954b032c6bd41d38986074a15ac2b51b59053e0a783cb1549053e0a783d507ba39220a7c14f1fed356626785c3073610a2150c2b70449034e28380d30ade48ac1504d499a8e01e2256c2c90959351e2e3929a90270b2496c44c18c5e13043e347cf8d7e204a3cbc7970f9d227e32791d723e6227c9054d4380f603426a0c5f1069934fe1f78cdf07d934de2c991c08b3f06742cf4cfd8a1a47cc858856499db17443d791ca99af1114669d24f0265108e211928c99871b1426885029983133c5a04c9d81e2487a134c63704d132062e3907e98ff16ec3e44c778c7a3dea28ec51d234e31da63ec5cf0ba231f2609cc7f0b9a3202218c4cb0b8610141cc8430976b01cc80f82728a2718d431b8bb884b3144c12c46678946124424e8bb48927199c2498bb7091e304a4bac04707511b4636889751cf1326606781ca86fb34141be4c7785be0baa613c1ff250e1c72605cf5b1e260484711460187ea18042d24be58c6e40da5cbc63319d92a1619686f694c307fc475491d8d7e31da475c6390f961a243d28731195e1472474c63922fd22de07c89d48f2312243e7475d8b9e474a069c48101a51d0e33c927a8e571cac0c186b703520aec226834189de05241a0472b899a134464e471b8ab22a0a381c39b187d1bde35f836306c21bd65be86b8852f111414b46f3882a392a376ce7d1e591bae023924f07511b4603889751e0e098c78c46cf817a00cc6bb8cfc8d9b01c412f89da8bbf0df41dd4107802e041a2ebc2b71a8113ce014802d26be34941d444a1923a03dc07a8a6088d7032c047443f8d8a41fa21ec183007e0602210c045008206121e8c24101dd0ee606f8150876700fc045436d8dd62ad201bc6130c3a00da1adc35b06da38141158f5886db08d41148e0286b73d3c700822f1e990cfe31c9030854b0a947de8f9f0456395a152cdf91c5608e47bf42a3865a314a150c38d0771099e0d680f504cd0a762db8586852f0dcc09942798b722e5a134c0f7206d0916122894b01ea296a122c0f701f224620eec3d103ba12742508c12843b01bc02b82b91815086e03784452291079e349836083bb0f4462383d1092e306a0e9c1a317d9073e54281cf1d5e04ac6f941cf824a047c6ed415b8d8a41320a7caa507b239420a6c26916660b9a077c5af26a103562e2853881a711741c6846a8187171c03c40c18b8e1caa049c2bb2299003608189ec801310849614007819a09dc89e40058eba39640028dbd000e39940678f20800f36f411a822f000e397c0ef8e60800f001404e8dbd045e3aaa002c0050bae00140038005001236f2002ce65029a39cc002800d1cc215746e6400d9cca001402c8f010182003421d84371cea39bc157806f01650036732800d0126398c14e80c31b7a013410d8e671cca34fc6b840c19cca112400240939b7a08ac06940378b8e365a002c0931cda003478080051cde0304731806d081634dc73080ef00aa39646de803702b60a8c0a74037831a065401b40c19cda003406a81cf018239820e7c0931e02015c1558c2681ab00147378e6d01aa1b3473040d5801a36f467e8759222e075414e815b01aa39d46b88245055a4642002ce6d087236f40618093009a3c040378d371cc200140778e6305b203541568e751cd235c410e913b11d103be78092030815030621c8dbd01860134733834f1cd235c410e913b17c900166de80051e02399c1ac8d431cb9024e73680b101260b6400680ef1cc203041b6414f9df639a2060cdbd054a399c1a78d7102b60302077c1dd0d3602fe1588c8b051d024e73680b105aa10d40588dbd009a0014780825b01de0b6413c82831cc6397c03281d3045639847339035069e39740c38e69017e063c14f86ed1b9a32ac38d81cf11d6024a077c0b105b2330c660835b1ccd00de0778e68801b003477b814d1ce6003406a8e75029e39842a58e6d0a7a079c8598e6f1b7a398c01b90af1cd500de2d1843f006e0f647498703042f145c2cc41e7878a0534739800d01aa39d41f283e31cd6112478080590816398c738853d17ee3c0415084f109e6072c72e400d829e398429e814d1ce6079c6a382d51cea02c4156854b1cda3524735800d0b36213c6de83d90fd100360a68e731b7a) (ReplayFast.packedGroup 6 0x6c402b881288d316dc23446f38b6e015c5268a448c2303fc025851300ae2f5c3fd86f30c221f22379c77521ae2f12129c1b1247d05b67648840809703fc0e886bb0c7610742898acf0096133c64080570b6e1f943bc870b04a6015c0d680f702da466c52082031375094e02b894324f62452025cacf0a26015c2db87e50ef22b141c6825300962f2207fc1d10c76107435d86f31a921f6c2db851300ae03fc2c184550e651f6e31d841d0d7635245eb845517551bce0e8841d0c76134435d86f30ece144c34086a50b5a2b1402b87e50ef20e340258ac88de71a0435285ad0de51ea65d8845517b909c600586bd04e11d9e6408030890b1f943bc8939145203ec86b8b64883b10742428ac68e672ae46508bda8de7015c5e2927b148d1bc62e39062868f0d1c11f82bd23911b862db80572675190602b8c548c2316bc5ef45bd8b8e4322242ca0d02e22b2223ecbb9147e11e62db8057149911a602b8a4d12290d6e1ad9218883b015c59c85b7149a288a204c0571bd10e465dc8bbf0b6e161c51f41d18e02074456a42c78b8e021c14741d18a260b1c02b81d123be121452041d18b6e1f2c3d281d120222e5a0e8c5b703a211a48ef42c797be1c0402b85af17c20b1c99d435b9cd61ea2163ce0b17c1094e2c18ca083e311545db41118b0616f207fca4d147901662db871e80af19ec50e867b177a18245358bc880ab2efc0f88be0804328b40c3401f819e3bda00ec7db022900463798dc680170b1c0088021003a04140058733003e01544c08253037e2004088400b801603fc7398862803f1ccc00f801101fe082c108864100160b1c43980571cee483c4008059117639cc2ca82531afd016607f8873003e0044108820b1cee200490782c700b2015c9378e730b2a3bbc76a85431de90b462b78bcc858f21a4243886e857f0dac1c84253804201540e783591301086622e8be483af0bd40b041c39fd63ed42a58ff282c31b1488a413b8b6621e208cc229193d03fe07f87328223015c08881191bae08a46ec4119845608d476740ff81fe201c01081bf05ea483c10c40ff85ea223c0ac8055003a004407f8837039e11fc93888688223015c7608dd5045e3b12054cecf191e3762025c4872489008647286e1110e008402540a7a1323b7a025c04b014e386c65792031c6d029e053822f240622f2053d22f009702a416880210ede012c45e822f046a2372025c0a905a200843b7805700aa012c6f8809983ae37ba025c0a905a2029c01082530ede02640e1817702de056442f805900ae012c0888e211c4a37f46e088dd058e0afc031819102321b6421c8760822302a416880a70042094c3b78099038605bc0ac805906b608a47198dff08ea035c0c880591c66002c08881610de21d9c86f813b096248e21adc0a905a200843b7885f0592384a129c0a900aa486c1ad876f04a608a4913435b825604941158ea684a701549114021803e008400882110dc2094c47242d180421b844728055003e0d6c1688df51cf90d6e901805700aa048e1ad8c1d025a048c20e8b8885a335e4129c59505f1008639992030016217c02c80550042094c1648df11ed638ca129c021248e217a010c02111ca21cc00e801f04a60b4408e847d117a3b7c6568d791cee0be2168c05700aa11e2129c02110be0b24092812d0256239402a801f117a3ab477e8d791d0e0be2010c85f0152026402a82d10c220b0460e80211c0a3bf40928f648043102442f86110582026405482d1014e007c0e180210fba05dc45e82531a5922f602b88bd024a3e2c1158fa6917b015c02a8f09117308ac788440990be1844160809901520b4400580550022007c10788b903f6384c78481251f15008605380990042070a055cd2d13a60494368402199ba2394308809901520b4443980ab00aa0084008801f05f2190435285c3011a102412985e3117a355c69646e1803e00443708057013202a41688e7894c737dc7ab8e0d04563d82370c0570152026416c88e510be01541648e8505f23a1c370920f14c53a1e43980a70132072c73b81c29d0b015c054809905b247bc62e4e7f9f5608ac71d4e7d80aa2e0c6f5811f1ba532be02b82350452389a3d0c7a10e5232bc38e4e7b810e171c1484e798416317273bc5c50d49295635e8a5491cb015400e8011020a073c47289ec9ceb193c3384e73894a1cca738c5070ade146a28ac1bb0a2922d602388b49b1b18d48c342518c620c441284a85865a4cd45424d3196ea1bda334c62d0c4618a431785690cd23632471c8e31a62394a737c39b0cad35c66b882e90c12183c8e74e6d8cda187c29b45118a22077c29a497b999a25ea735c72504d51c062c187009cd309747434053878e014a3a9c419007a0f1c1b5805b0ea60e4a25fc06100ce3a121fec5a307f911062dc84be80a70dac0298441220d399673284e69ccf1194231802e8ddb39f437684191cfd399627786bd0d71398e7e584751e3939860ce850296e7142c2e68b729cbf01041084c098cf219fc5b04bef8c7203ec440478f80da1e3a5d6cbad17de0e2c6044417882e104c2d24e5da342195272dc32d062526160fd898497873fd45e18fb689231244243849d16091246575849115ed369e6d3800498fb05fc0c384cd1385304e63e8c129cb31afc8ff4e4b8c4618b42b34e2b83fe3ae42b992b49c53)) (q (ReplayFast.packedGroup 6 0x31267228f6d02423ca25eec68f0d061a3404a8c4917b9063634086850f2e1b94471912c8317062c0c68719216e2d4a59ccef51672395266ec7e9095e0a92451c073114532b6914822b1ebd323e6d6812702423ad21edccad07b6323a661ce931d6e3baa657cdd50452375a656cc8f07aa0f7472743a980560ea2651cf711c9e04847974c8f991e0f5c1ec8e54935726ac6fd4c9f993e388a650c6c31ce9150e72684191b9515067da81251e2514fe29f85410a863fba29fcfb10a7e3ee264fc3cf1f612d8e5b18ae0991f3fec1ef8e4c98ab32ac8768364983b487491a8e1b045e3e2a5f1c5632289029e5f1822f014d2f8e76a811d1e292f861e78f9297bf099426a42138a5e084a5eec43303f9156e2ad85de97b7027405681c48fa709d43e94bd7a21607122d1ce191c3e168c70848e38576450a1e9c3d311c52f3e5af83c719052f2e5e583df07ae38fa5e5ce4507b23fa2441cbcb11052f362c791c097973f8c6f14bc9808e40ec4ba451b8c6e1f2c3d2838b0a36182c8b9424386ce0d8c12182ad1ab52f1e34184cd18ed2f160368069051d1d5e3ab80b2866f027419b48d591aa09925e0cbf707d12efe2d7879a92df170c90b8c3e82bb05744b78a1d03ee2bd24b7c58b0b5e25ba5dcc52f11ad2ede8718bb59cf6007c1634bb1851e494c1484bab845e3d8a5d4c22f1f8d2e2646b87fb018125be33d933a922b07fc0fd896e8ecf03dc07c89148297012c5e04141822e44c407381408047008c0a546cb8c721b2a367c4d30ecd191e32386ce89e7009427947338a1e1cca5c0c5b71ce12df6266906c928b1a3c4a2465780962f8a287c50f0cad12fe03184be82f305e40814b758316348c0c690b71a0d0bf6346829105fa0a3a101c63904052db633d918296d71b0432940eb815a03aa3d7c5830f5d043e05e810e913f163c44f46018b661802367c58319d91b3615e86cc8a3f105436744f3802e13ca062c0c50a3d2da633f91a281ff188407f4085810a011c2194b679fa617c47fe4b6583ba3fc25b1c38b15b12ce608e8f32957301f40ec4aa98d7e2a1619686d494fb06fc2688a4901be060a52ec67f0cf62aa2523c69305150b6e14082da833344c4899819906c529166518a44893318bc31180031c95052e015801509321f6c125814b0165267e4cf8b2a948b1274577485d88be2172520cbf707d5235600c80888dc31b14328832d11aa136435c81a30dc10f4e1e983cd07ae392251ec63d0b863302357c6af074928b60818004945302b498746578732195a4ddc2271375288e4df90ad0416119c82949ef821a07041b24045808201140c343718a1a47cc1b892ec93a713446cb49bd8b8a365a4a1d20b0d361a4c36489430a0526ee11082ab0515251e16980d0928709fc67e4939813e34fa472c09d011523760d6893c87df47141f748bd81f62f9245dc4c90d3922ce04d900c834b087c0d2488f89da068c263428d8516397c14648878b822ed2434cca721e244622eec5dd0bb602ca428d19b0ee62f1a3f6c6790fd90bae22e80fb05d611b20f8c1f1174d204e26785028f9f021c26981828f2f1b148ad4791837e330a3c7caaf11662b5a37ac4890f2d1b5661e86b884cf0b2413346a1808643ca334c1bb036a40fc0058149062d191635f81bb036a0d446298575016519065c486411eaa049477c464197123802289cd6d06c514062f88e46896f1afc1a986f4893f141c613447d81a2204a209c47d082a104c74c447d9fca106474d40118022104c20c8dc8883b0bd40ad4021804206121c8c2f506cd0cd6853818285471a8414542719a0a177a07fc62b0c5e2972025c47d066a144c02580ff159e0a8c24f8270854716dc07c8057054611fc19d856d1bd10a8e02b82a30c1e40da151c05720a909c602b8a45122a06bc25b404b883a012c1968335109e0a8c326863b266a1afc26c84df04e203ac05981c106ca043437087ce84e31074025832d066a137c26c933510d2213c151864d0c761afc34086a5037e2dc48ec8863016609c4066866b1492313492780df25d6119c28086690bc50cd619a8390891b022413243358c8a123419a461b865a1afc53e86b8866b107402586450f1e0cd402b861b0c822f2c4a385b704d31174134461b8daa2f8219ac32d0d7e3524061861b0c260c4c19a86b9001606ec03e90a30dd607623c7c6450f52190632086d58c8a2f5c5e28a471ece1b543c84645849e1912370c85102a20b8c280464595aa191438086e08c8b13645f08a47178a2f3c322865884e31344138400b80161e3a43cc00b1a6121ce0058e6690df002c54246f580161bd2434c00b17011bde00586f68437002c10d44f3801613ca049c00b0125218e0058ba890bf002c8074837801636ca24cc00b09310436005810c9027002c5ba480780162df2400c00b13dd1fee00589bc81e7002c07947dd80164caa3edc00b266d1cce0058d248de7002c8e3440b8016102a308c00b22951216005911088d3002c6c541d180163cc2088c00b1a2902ce00580b2805f002c017404b88fa144c02b804b16d616dc0888b69090a012c0888b6b03a21aec31d841d00ae35245b1838d1ef228a2088c04b16d6074420e811116d616dc289805720ee11a2088c63b0d7613443b38b6316da044426c8b6688d324e407b919b16c9012e07f804b0a2618442db84690de6) (ReplayFast.packedGroup 6 0x1c420f7c1b5010e143c3998a7d041220c4269863d0de2171413a81ef016203040998873028e23ca0f7c63d04aa07bc5d08800840706b410192b6860b18e433f85b91c060ddc344912503560c121a3c34901e245843938729224a1d1c1a38d0a8693134c04390e3030a06ac1a4465d8b76197253dc6371ae10c1639883048f9306bc71245c18b8218e43e44a5f8c7a14e4346863093fb203c14e8c96929b14bc1d14881910224ca114c2291839244652b81f91399238e252830a8e5718d452f46d18da200160028c8e8e33004c01383a48e23162c60945ef822201a4395456789621392259c91113050b2e0dd80b2808b011410542b985720b2a192c4bd09c90b2e61989fc857307fc53d411382260064341802b005a0b2c15c821e8597044c4e58683003200ac01682b9a0d61fec5e74113805a0ae4089871b19561c42089c6810d0a00ac016811311c630e42598677048e42a438c82ff1531044e5ae870f0d06189430e86810d0a00ac01685a10fd215ac1d783791912025410f8339129a270c1a881130dca091c89182ca8573189430e8681169e0ae419285a10ace1fa215cccab21d61b9415c85ef0b4118ce3198c29233939c631e86810d7e2cda735c1a90909399e32792f68c8716ec3214e4b849a3e245c44e2fa1264582713c6710c9e1662709c64f1c25389624b8e049c2f14342c7864f25da062405882b90776475a6fdc6571e491cd607c849723f21cd2135c2c104d52db62d78b6c9be318e48bd4deb858609aa599cd8521ee4082410c60d0e3909ae0fc826b1666208269cc42b0095107e20f8d38935f0b2416189ae85af123c16b4b958412081c0174b81942e28441a58a129467032c9364915922a28cc0fc89ae927b132427748dd927a23740d78b949673163c62f48698e362ce20f0c07903c11fde5c091ca8f330b24434427988ba120c13c465d83f22da21a5c48108ba1d941a587f10fee1dcc3cc865d233537a62e190469ba7321c85784289b9f1b1445c4b838b5e37a42d2498183e62da2138c271077522e631e8e4a910303ec57b475b8c722202333c2650eb6060404444078aae4512186c30d22190e166019052845322e4203866704520e1423a8dee8ccf385c23a8dec880f101c11a822f1e0910b6095842d024a3aa2094c9811706373c33381291bd5373e5c18dcf1ba522e671284751e1222e46f841238246307268bc4490bbd2ece76d8e2f023a3c6a59cc5d7109d195e0588d168297012c32b814b17651dbe64c80ad0edd08c66bf8b391bf6047c0958df1046237ba6fdc0a71c4e08c471b4b399672047c0958dfa9cab0ac46e68288875300541d44e4b8b864072719c2ad109d38961c28f869c430a84541884e802300445624e1999ee3faa479c4cd11e5248649085d10941209e31c88269c27163c3374e11a1f6462c6264e0d88fe1e440ee48c9888a13aa3d1c8c90f46213a1ffc3ff06c51cce418802f04121cca705c683099616f245ec5af1179381627a90971075380631d86810d76366a6acc483117929069068d59073629026fec5bb0af217446fe4dff8b7637f68ba86429b4f18dc31c8a3e9b43134c2e189c8966f134c59b413f8442300c09f4a5f8c6e18e452f442f8ff610ba488c9d901f624421ffc3ff06c125c60ff81fb12e1294e0ff8a529977192433c91131b4232ea4bfc1ff12fd00160028da704c63b626fbc679222537d634983669bd30fc43ad4de38c921b5a28dc5b70a352e0688d8b80975b2a0424b8a648713145c5d6838d0711327631a8c9c9bb3294c50e4dcb8fe2472a533c06d14cd372604384d321c62e5c0c14d079f8e3e4411a8e3c828b051418c4c9d8f924acc6834b9781be1ab22d8c6ad08650da61b480c08b0f187486e457f805a43fa182d161193a0c1214ec57f053a2e5c2d88586972f0a742d8867b172d0a7614e8a1c81b303645974dc7871a11c25ddc6790f910e261c48bba82db03e40b6414b8a2e052a334c44d0cd10b462db82d093df025c4f74251a2aa094246ec34311b909160ac82449b233644626414b871a0e240a54dc185ea0d826d9cd0523d92d1633f867b16891b2e22e86ca9b5b02541a7870e935318f429a86250d39250e4d48094866b06fc2688a7d066916462c889429b17188c5b8465581f6476c9008654972f4d345cb4d798b221b226b6c4df01651e3e1b6878f0762267a262c4c50181356e1618f8a870b101c1c28e249a630b246984d3f96aa2d1c2408b4c98df15e463742db80820b6a5ffc5b917fd15d635f832f0ae934c616189b496b3160c5ac46018a1604d43004d2d93ce01cc5fa4d1b9eae3c3c0908e1c88fb1afc23e83648a37160428d48758b7621d268ac5af1a3533b684791ba981b1e14805430b861634fa02acc0d00a920b61fa882c8e7f27645f9807312a1085639f82150d710ece1d9809f19d932d60908ea6991f369c761437586ea32d25b2c4a916c91546283855097832f0421449639a2a323c0d98962983330646f34c8f9a2a24fa376c48704d100466618011023a1bb2368c6d1023a34b24d5cc8f1356379a692c0b124ad348e34191fc86db0db458346d78cf21b5a617c5cf187530366918c0d185d2a7657c8ab306422a72606c38707163032691c38907162fca3d4d0070f5134560d781ad173122ee34188ba9a0f18d492e4cfda5422f92676c3c307d1))) (q (q (ReplayFast.packedGroup 6 0x3e8c01d87551c463e8c74580390077106436e8309007617c412d825f1eee0a3c7dc40399f46388c20c803d04ee3d6c8828c4104761ad401c8ed101d23ec48c5854107ca17c42038fb881d30dac21c83b7057e2cf41c9864b13661eb42f88550807309dc7ad8d691ad604ac08e8fb51e26055c7d883e500721d7c01580e920ba0efa0abc36b0726145c679875e821f1be409740cb887602d64038fb88073039c3af401d816a00e43168623013635a46b5801d181502d601c862d0c46027c04d8d691ad6388c05a8faf003a150437384fb0952129c1f38458816b02d479f809b013a027c2348e8b1c46025c3088fa3007218b43118d691ad600747898541023a064427d8ed10be23ee40ab8fad0532032c12d826304be3ddc7d081e11925032e02685f11f7235ac01c8623013618b46b4801d1e2600cc087840f1f623ecc5fb8557188102d604d809d013e11a47458419012e18447d18e23016a0c2436c821f0ea213ec83281d30962032a10fd0fb0a8102d601c862d0c4618bc04e8d6904b6097c05a40cb8bc23eca05ac2511f4100e671180391f6a026c2a0812b043d00e60658e8b00723ec4152809f013a025c71182771eb618447d182bb056a1ad405a83111f5d02d60f98097013e02747ad86111f460ad42b68033054a0dac05a86dd220a1d5459e805b072617c432585510f56226205ac097013e02743088fa309f600cc05a830900ee096c12f81591f42071c89c891d0dcd0c461f3852f00961b9a15dc41101963a2c20c8faf082a2f9c7d94277835609da065c0cb04ef3d6c13b8e228073027c6b48d6b06223edc01c8e8b019a17cc7d140399ad635a404f83111f6e09fc7d78419066e3e8c06780390bda3ee415d8b6f0d6640ca15dcfaf083201c47db82a5016a35a46b5855f06fe3ecc132843708b613c445984590b162b9a01ccf5b0eda447c15d8038866f35ac6b4809f056a0c461f2855b1a210bf62f88fb88577026c3898c0a856b310471142a5813e0f141528fb507aa0f2c7d78cf71f610a9664f809f053635f47d7429b87b2388a14ac52f19d10a3e15a8fa084ef302c0938da51da109d679f90fb1e2500e601c8ed0843f1c4c76842098a22226a103c6352179081631d86bb1a9107be31e8b3683db0b0c0fd858306b5075636185950c2d069e2578ff4834b061411f8dae831719ac2498c1c827b193c25541378c9e19b2099c767128203d451f40c985ea0ffa029c5c510620024060863d18be482c61f861f00a61a744dd8425051e2ec412580c9150a12bc49082a481c30a946fd8c5c80a703040818c5f0c3e30fc2e2920b1062002431e80c90d3a014c4dd8425059a29fc5428cdd0b1a3b346f3822b1dad032631e85c50012317c905861f0c560ed4177894e818f120c22740bb899e2e0a049c5cd039901fe242800b1cc9014e34e84250521002631285c50012143c299839b0d06189430e8681169e014c1f8906b0266322422383cd0aca1fa42d04053834a0252004c68f0b8a014c004852f04f610ca004c0530c52189430e86270b8a297c1cc800905221efc10f400980da1a0c004807f04ee025437285f102221682029c62501761a0c06085c500a60a3c87e87630012087a029c68f0b8a14bc219805300fe030419185c50d1e14bc53a825b0852031c070868320d6440c1f88c17048e1b9464480c916ba168421c81d5088e024c33b82ff03260a52063c0c1018d014e0c58052818b0574609405381820c8c2e280c500fe096c02986830d1e14bc214906b07e2031c07091030dca305c1238677026e32245ae82ff087217f2070c13d0b41031e19186fe80a71a0c347852f085241ac191815502be03846cf90e9053644b46c48d3b16ea361c6b3854b018e014a0c5c18b16b5038634182bb040903162e2868f0a5e1a0c05780c5005604cc21440c58b8a1a3c2978a7501822e540708323033a03140d48364818b14bc191819d0d1e05540af842907e20de48ca80ad0d021a1420884f1034e0cf464486e50cee316c5e78b5b026e10e40628cd081c314bc34785c50865030631e808701c2438c3e780df0182351c6cd8bc71b42270c0578bdc8183038487187cf01be03043a282c68183030434580e121c61f3c06f806b010e18f40f68b95073210c42df91ed0622488488641ed81c2438c3e780df00d607bc73d81ed1f12217c06a8399005e093410441ed9cf60aa407087cf01821a2c31e8149098a07b2060c0e10f9e187c10380d507321764060420999c2429a103c20701c2438c3e780df00d6021c5ca8399086216fc1049221214d082607090e30f9e037c72582078c3e02ec07090e30f9e037c1638207171107360ae8b2c81c3021c2e291af01c211142e2863d039a13f469140e183de021c269863d11821b7c06082090d022cdc17e813304ea20c4399814709c606143588c990396038419b91c885fb0e6446b427583de2ee45da420983de1b7c36d41ef83de2ee410442558d0a4884854420989a6021c73d820921c61f3c06f808709a617142d842098b8a18f46a586270c3a189431482fd0dd2297c01486ad030907be104808709a61714418850f0e6607bc00a8a7f0a7626a440083571b91082603780c083df143c39981ef21c6037c3e741ef89a618f437885c5036a07bc8e482cd1a960d7c1ac810d06d218743128b4f0b42292c33784430aca) (ReplayFast.packedGroup 6 0x288450d87910ba22e02262c59508ae2b1a25cc45b0972265c50c85bb05fd12e624084f10c76382c2e384e520ca1a0470084e90206203c75e81af1259116e22a8ae08227044c180442d8d0a064208fc4ff03210266054842d08b6047c04c445f9e3e047471b40a981523244657445b885a488a227c2af1c65110e2ca845888770e2c3ea416d95de05b457e44398a1e15fa21bc64f18590d3625286c10b2a0bbc81c40d78a1a163c2ba80d70a6e0d3427990ea886319ec5df433f8c720cfc5b48689057a07cc39d89eb051510a62d78efe884b134463b4419894a25ca203c595080d103e30f8e6e81ff186407f423793ba08da12ac68304a9101e4e088e284131c6c10443ff999e39521ccc6c507310ff60738116861b143459c426383420c32022c61502aa1a34347868b0dd2011414089c903421a0c893821104c627ea1f2c64910a10ede0df866881ff189c07f43b58b763bca109c04904250e6604d89ee872703ec22f8c1e86ef163c364436b86720a9634181131475035e2c78e170a1e035c85640098d1600220d3cad7159e069c1528ac50b7218e402b8f5d0f362b543f8858f23962b42152c56d159e18e415283770b1e2b442e8839313160dac55782c915a616bc3e288548727248c02b85bb03f22fbc563436b8d862b3c2e1800902122b341b58ac686ef0a94491856d15aa459c3e887290ee60ddc0f9896f070634cc563437792460ddc17642a58182262c0fc84d30b860e4c5578799153205741528ad4872703044c581f90b76015c1c9863315a90e4e361839286ef03ec56341a7834e0dce0ae8ad4834f015c1b98377034e0e4c49180f507320e5c4c543999c16002456588b9158e1f2456643978c7231fc0fc914e87270304973898b153237ac56941a786ee2b5c1778e1315a217442bc81a686ef015c3608acd06ee23a456343778b5e2b4a1b9cad715922b142dc8743158d0dae1a58ac88277142c09d43698bee4bc21afcbe11c290d6e8ae9130869b193c2c783710a6d069e22c81a686930e5c8dc43418d7e4bd41b2819d0bb90cf62db8bfe866f0fd409a91610e4e1e1425c43298c7a48da188c3d91dd90afe5128585057d0c2661386051c510bfe535860924f50bf6718866b1c7108f602e81ff059208f43d08714858f03e457742bf969629ac57742bb82da2bba15ccd2d12ad0ad64c180f913b10a9e1648dc2854b1a149248078826f163c09b429b899e320214cc7cd22660d9213ac50d241609d45114293926a0bb2147d19b24960e1c5644277984a126c5e94275938a14d2135c4831fd5098e0048c7684bf0cac1b24257975238f2128c53f178508ee4c289ff03f22a2211bc0f3062506e60e081b90aea137405941419b4a29e40a0421f88aa2b620f0c6370c7228420e2c45515d1069664b8a2c83370f5c6ef419781ee03d4508419383520d020c8c63d1379062e1258329062d055e2698087034a0b1a096cb2b0b9a2cba084c4cf24910406723822f1fa103a64988e468197160c06540e58cf238a206bc5c51ba22fec44f80492351032e2db82c91c522804302871c817b16dc0ff8a4d0c12268205ac3e3215d01be05a829d05a626bc03780bd05f23d8c718812502563c748c58edc817b01bc4d782d305e204b4718406f935e02f4169806f0b2e0bc47e7406f935e02d405e865b0fb21d3c0378915069a0b4c29e82f91f9e3f342ce83e707ca3f247e58e310ea63a5409381211dba331478e406f935e0834169806e817b162c05ac2d31a62083415c806f85e23e12036c8eb1bb101ae5cc8c7313ee2d541358a80809f0574698404d98ba1ad42c9818a800708943288002808f3c2c70a81211ea100f67078d0516dd00ee01d803d1cae08d47cf403d847608dc70f403b9fb238ec11c8f8e80731a4c2898df4803f223c272401da6822eb2007c44d0165002e00582771eb6003c3a08ed0801f09dc7ad8e23023a00f2005ce8b04ee3d6c00581971e7e00ec7898e23023a3b4406b819b1f5a003c05080cb009e02f40818159036a15c400f8fa0801700ec00585411c45002e00782771eb6002c27d8c98801709dc7ad80391f5e003c01d8f131c4604747688d45008e002c0ad81088017003c13b8f5b00763c4c00e80391f5e388c08e8ed11a8a3eb40ca804f1d1607140ac816f1e7e035c05e8061003a09fc7d884390ae23e84154800b04363ee47d982a7221e44a201dc2770f9a3d6a007c2771eb6388c01d82771eb6003c01ec7cd1e25003e01e815900723ebc711811d1da21d240268fa3001e0bf2026c3e71c463a2c7d8806b12ea16641b9853d0a3e3eca01ec0391f5e388c7d185f10be63ee47db800f193e00f41f3804d1e2604747688bc900d714bc35a404d87ce37140998ed0807b388c7da854102563b4406e810080773ed42a0812b23163b4201cc29b1d1610641c182771eb600e401e8d45007500f613b8f5b1c4601346a2803d04ee3d6c12d8d630db23eb4065806b054e02d2035cfad017a0184035403d84ee3d6c6a28fad0196388c02680bd00c2007401e815904ae1b6416a829300d71d840ca819304e900f613b8f5b1a8a3eb40658e23009a106405e8061003a00f43b6876b0a920b5414982a9055e1d847d08fb9032a064c1fe8f131e7e03947d9403d996213c45eb403b9f5a01ac036806f266a3cfc7d0826505fe225a01cce231d16)) (q (ReplayFast.packedGroup 6 0xac46e6828a8153065c054438f890e122c57742a59c1618ec37884e4803f05b401b86c30c76134c6a482a5003e438c705808706b200846798e7a803f00dc15286c3007605b4269863b1a92050400f838f041a03e4577848b12fa0d646ad898e871f07e40ff88b6803f083431d838f19ca3b2c8f2849308920fbc1bd837906fa193400f43ef889234642c987ea82db00dc081863b0d8605bc01d80f11a920a94207838f07de122c0b6440f8d8618ec6cd80871cf6235c1ac894487df040c26982a50c761b0c6a480f1007632141f785bd071d0fbe31d86c302de0004081438f83f207fc666896d170a2752152c21703aa124a0b7c1030e8a26fc67980091b35000601b8da51e1a056470d81211eaa0d441ac817702de3e6460e8f8b1d123cec15880011f050a662688141037e04a2135c20d18623b2a10bc6c3190a07ba01dc21704d600ec5818509071e309a01dc03b0d86193c336858f15fd09ae10b810304d600ec361864f0cda164c564805d14b2126c6f2426b842e09ac48b403b8076284a135c0f714b100ee10b803b16022bfc49381238a0e03d4613403b854a1b0c2ca866d0c3e0fbc62f803b2262457414c403b854a1b0c2ca866d0c3e0fbc4b984af006e317c10b81030246103c1ac80990076089c055826b13c5103e10b810302510fbe01b8ccf042e0a94081859507de0d643e6823087df085c0818301972604a20f2c595081e19b2091c2a5042e1b0c0f28123044e088c66782251b9a005c04e808b0ec602220f2c5950cda187c73783ef18be24e49364123842e048c3f3820d19e615fc19180410422045c0f181e506020ece5198128860300dc08b82170c76382c23382310cc2065c5a8863082470a9410b81230602085c01b81030133026409443018d8618ec899811722620054015809b015e02241e183010b8e45b41f44123842e1b0c287821707662a940218d0302450ece01b82a5042e0ecc28b809986b2026228bc3b30251143e08b8299002a340a1d9ccbf076501460288c0e89e302a41138223044a0ffc3b1801711c9065e0cb892501f2244a241c52d0b310a9610b82a5071f284c07a8926854b2b2402e82170206379424d8aea8133026460e4217842e1b0c1c782a5042e164c580438f8cda193c58042a58f22120a10bc53d054a2b2406d82170b31036e06d90af07b5085e1c782a5159218ec06085c5042e274c2a0438f854a2b24509805d0afa26441c784c583f20bb4396871713c10f8e11f8e5a85a319e46fe42918522364414442a5854a16542b68a1305a20e3e07c8aea85a3284c361863b15fe141c2db81ff0a3a1e440b68a9f1a92115456d42a58a7a0cec152869b028212bc58385790ba23cdc72b812520090a96361863b0cda187469186a5209509ae4f485d313c9085e01b868f054a32140a083511a5d031e71683e8806f00dc28786c32072332c5098a21042e28642ca8a0d23961fcc3c080c71421085e01b8ccb1442143c2e886c30ce218fc3d791ca825b33cc3a24037825a143c2e882170d8640e42b686711942332c01b859507c60b4428f91cb0fea1b4c32189970a7613cc25785f5001608bc0744037825a085c1c1850f0fee1b0c33884f10a1e085c65090af04d6332c0d3812d207215b43c885d10206131401b838f132207e423744c5a0ea045c0e7426b8a6e145c3618ca1042e42bc096850f2072120c665826b034d120e2a08ac884d70ec413584c4825b1b0c81c8ccb160e14fc28b8595034e120c28786c319962c1c81c85950a2e069c1d88ca1025914fe6658b250a3f143c278849e842f143c6658217160e147c59285070e3a1e9c3bc884115f1147e3618ccb042e2c1c2878ca12072145c2ca81a7076204b4241c48315f104b67f59145025a3fca10bc6390d8640e4665853f0a2e16540d38549042e115c28f45498d8640e429f85950a1e1744278856d0ce2332c28b81a70a92114c56d45498c3e170c29c81f308de264401b854188ae2bf2237c46f0c8514fe361850f05a215042e8863909e240e42b686710a920bb439686d30c8614fc4cb45498d86143c16886390ce230c429fc53b0a7d150631c85b70a7d0b4657f81ff05a114fe28785d10d8640e42b686710c7e150229dc5d10b6e16e4570803715e20d2c58a451f8a1e174436190390ada19c431f85410b5a16ec9608587099e265210bc6c30ce213c42878457042e14ec1d885d10c7240e42b6863f0c3e03540f9853f0a3e15042d78af48a8319e43f6879b17a114fe3bb877b0f621cc48f0854e8a7719e458a8af10906086413c85bb15c200dc4cb4217878a085a28fc483213d143e650851f162e115c36190391942143c2ca8ad08a1f143c27886c3207215b46508ccb16562c7c0ff86790b6e327229bc6c31c4e40e228fcca10a3e16e42dd8ae319421b0c33880371331147e3c8850f0d8640e46508ccb0a3e16545798b2b160219e422e892f1ab22b4228fcca119962cac33c850f09e21b0c81c856d0a3e07fc64e451f99422c7a289c2c3114514461c68a4f1b8d143e6508a1a89e70a846e68360842f32843618217207113c627880f909e6065c49244c595de191c2628af089e7143c27986c30ce2187481c863b0f22144457784c515e2087c1688d9b1861144607c84f08a1f13c465080f915e513c60cb84f089e7332c51080f915f113c66508ccb1226) (q (ReplayFast.packedGroup 6 0x40f414788150ef61c3475841f1899e16f20f5c06300c22034461817799da3ac20b6c86b000211fc0b6825b101205dc0d7c26d0d4905de032815f22aa091a0b6c16b0e0e420c3ba816d01f635420b6d1bb109105ae031806101ee05aa0b2ceb110ad04a66ca88d881a721f40698877025221aa0a5c4a7000104a641c806700c636543c48775108d034e44886c30c7621ac1368d2310fa20240318061035e03dc0b280a78e0e1dd486b8870813309b4691404d9dba3c7408e8e30807701e40df888c805f00bc3ee8c68806f325c75d401f9a2a2a3406092cc802306d41b2400f99de33c434e4005833a003a000c03b0d86193c33680110aaa157401b871b0002007c0028437026e0e8c249863b190a053c56783fd02520d640f88b67071a2b1201fc1df1cbd0046000803b003e00143618437092604dc327863b002233cc1068c85022e00fc14382db23020a341c28d23076500fe361803b026e00446798117086e000400f80050746124c05385431bca2b6407c8a0e80232e4c01b8005007601341ac812900030014361803b086e124c09b801f02063214096800102ee05f46b0803f219200a48798c551839000604c86c3007604dc0968437000a124c0818c85003e0e8c327866d0c760ac40088555029e038c5678001020a25c400b8289059a43aa04cc0370d8600ec09b812d086e369400f80050746124c0268359195a150c7268b63158900ee002801f00761b0c04c80d30b2a052c1148aef01f22b340b6924f05e607aa114c09901a6165400f89c6842f1154562414b942e115c50640d3842e284450c82170076007c00280990ada052c50780d31435085e01d80990ada08a4118826b0b6e085a135c03b000a007c04c856d043e052a118caf10076001400f80990ada12e40a542298076007c00280990ada052c22d803b003e02642b68af30b6e07fc22e80f90a222b8a10bd2671a561e9a0a5ca1715de0cf442087770f4a052c6328c0103fe0e341ae414ba4ce2c52053c03702520d640534099803e001404c830b09260e8c1ed8acf0b063fec0a586470711026618580988427133427240998d8619b430f801f0132333c10b85c50a6641d435681170425026601b801f0d8639b483a935f0d5a045c1118098842f333c4df81170e8a084e01b812906b208c20f5c137077e053a008c0ab0c9e157433640058f222e4c0cb8089000a1b0c09b864f0cda15b40818011159e1024506401182da00ea002c089003e00ec0028c87078242bc1df809f0032022c0818011032e05b602e848f1bc9001601b81030112007c01d800502da053c099812906b228cc278846a82db040c9af8d7b044603340b68228800b040c044801f000a4d7c1118037003e04a404c835902db253411840058112001401b81030076333c0a7812906b22b1c243851c800b00dc0818089029e026409982b11b9a0ffc002898a815303cc18a408981121344081830102da022426484d10d1e270401b863b0152088c47080ab03d6300c1f686610c6102a601b8359020602a20b6c01f0d8605b20f2c1971afd05b64e0830b0b2a15fc71683ef07d1022636180890a05031e6eb822d1ba902264e080370d860d6404485950cda187463b80c703ca02ac8568c5c818f02242ca83ec811307040df803b1726270400f80c702da02249248223002e022c1ff85c8811300dc01d8b9306b2031c0448228818f00dc06381bf06b2270405581e50afe02a20f2c6c307dd031e0df803706b21b0c01d8b93138232fc08387e704460fbc11440ab844a02c41b74089803e15fc063401f8d8600ec10b84cf1726007c09b84070b8622e46e9816c803f09ac01b801f0076085c5c9812903820d640f2821301320ac414c82a51382088c4b58017011202aa152cc3105ae2832135c103042e2e4c0f28213037e344c3208dcf1861085e01d80371726007c50b848b03ca18ec642821702520d441ac82a5219228742e1820d04d6026422f82b117660cec1ca86db12d61134222825d1aae168a1cac3511ade1914710433b97b6167c112833b0ab2213a152c69b09a6132c83284e8842f00ec00f8a1709160a9410b8102854b007c50b8b9303ca007c4b581e5041a00ec24582a503ca00dc1ac90ef183a0ac4055435b921207ec40742a5986219020f2c2a509a6040c34781e51c16171c23342a5854a079670585c70c76133c0848cc106b5007e31d801f099e079470586f10b7a0d6e01b86c30a0639842778351088a02520f2c03b003e2e4c10981e506b6143c4e08889038230c428b8bf71a3200641ca848c8a2f040c28b450f803e143c1ad81e5042600ec5c981031862145e0cb91e48a1f0d6c00f84cf0d86321c28184491a1e070467b88d486b71e4400f41e59726007c2e186c3099e101c01d813703c9084e267803b0d8608344df8137080e170c08b81e59ba6373c0b6cc8516a611d4641401f8d86143c109801f03ca083200fc6c30426143c00f816d06b600ec618838f0a3d0d6e2e1859520f1084e287801f02da124c109835b0a2e147e0cb8eca8a2f07e44848edf046a37921adc16d0a1e00dc1ac835b0251084e01b89bf022e145c85686c3041a04dc1df8ccf137e045c11882130a3d0ff653c83fd0c61147e249814f0a3b04cc0538de48a2f0d64094450f8b8e0a943478e0b003e05b4233c63b172641942748128881f) (ReplayFast.packedGroup 6 0xec26c86bf0c9a184c34081290d3a170c091412989b21934265812382ba2fc208fc03b09b21afc328864d0c26188c08f8a371a4616b42cb8123053a2c7c2bd8b6482472ca45918a1f1c562aaa08fc03b09b2193408f8b1b1646287c58281ff02ad047e26c8651053a2c5457f8b1f143224b4244857b0caa2bc201dc6bf0ca20d8c326863f007606fc08f8123053a2c2c50c865915e1048e5948b23143e048c499411f8d7e0d8401d8363037e033c0d5864d0c461a040ae8b11143e24cc08f80f505aa106c15483131555047e0df811f0922040c0cb8ee48077194432686bf09e600ec58d836303560d84094863f0272287c4ce81f902af287c57b80f902ab21ec176403b8d7e0d8c0d5863f0c9a04e437a86bf06c606ac1b0865109e604a431f864d027205542bd8a17132a07e450b863f15de291432a8e5d125600ec15f41558c9a194459486f5162d05360ae8b2882732c1457e849515d504a60ae86bf0c9a19443098681165204e42e28129036a43942549131039d04a63268651165204e40948329059a033c0a683230a5e086c5ef4129a07e112409441398272112481f414d8c9a194430f832918be166c6f484d482731934328859702531acc12840f79c3a0f3c7ce40d38cfe38a2061caef08aa2faa053c9670b9e25a204cc1bf09a2060c0d1833480cf021c524406581e2055a01bc2f70206071c4b1803680c718dc34440618e4210543c5405f884e31345cb81868053057401480d310c100a602f8065104600a40318061035a03d40b1870b0e9a48fa032c06503f220e2032c8390c720b140308065029a18240af40298052202202fc06300ce02643828785014e017c43b40998052026440440a79b2a12ec23088d2813305ac435405f8132017c42c805f0052034c26c8803107a030c50b405f8132029c06988b101ee017c47d8da30e0e236c3ba80fb21ae239a02fc05f0052055409c40a789b221f407b80d310c221ac6d180fb014d03de06980291016026440f84d9102e1cd440840c3908a368c386879d10921204548409980be00a40aa809901ee030c09488f50273132413692488253017c014815500ce01942d790510b9e1eec3da870d0f8604a440b86c1099231dc8af88188253018c03081ad02d1030e33c81290b5e1154061880c8253115446540c380ce01946d187090e1a1ee406140f78132034c45688a501a600a42d9805f02aa019c2e7845511521b042648c77114e22ac324850923a9026633c80d300ce019404c88ad0b5e41443dc83ad1079026604c805f099600a40aa85c7249200a4033806501ee1d7482840f7903623d40d88da30e0a1c2c80a874d1a821a8a04cc0650bee17fc44585cf16d9017e481805f01a622bc014881d00ce019433d85af01321f943ef870b0f66368c82888f709b2241a04cc63910ad017e47688d900522074031806102ca018c03387050f0a04a2014c89101a604e4014807900be00a404c885b00520194412806301ee19243c1817681ef229c01488250642018c03283070e721c8c03083b4818716ac2fc86888133018403288b1106a228407b885880bf030c04c844500521aec326863b00c601940b68175109e017c7a14177906620f202fc6811b66172c03180651a3a112c02f817709c6108c946817b00fa3ce405985dd043a0abc4428bf71e7a3d047a283450a8e2db4456417797aa3414827417580c601940618029013205b422586b71e9206a4222864d0d02017c27384cd02ea2f6403e80b3055a17c47a0417586fe18ec318806500c63d2468285d71e7a25dc4428bf70a963d120b6c6bb0c9a0852061c1d3013300a435d864d00c6019c0328099042a3d1a04cc02901321aec340863b02ea05b204cc6bb0c9a019c0308065042a3a4202cc5c51ba100a604c8059035e018c03080650052068c0d484bf1d023dcc42784e48053016404c81af17da412c31d806700c2336425f90a7221a03b4014863109ce018403380651d2202c4226844904b205dc442409980b206bc04c82050186232406184d3015e050c66981848187030c8d74099813201649a94099835e018404c805900ce019474884bf061e050c3eb81db0dbe0c940c341db835e12fc0a1805909d5026602c81af00ce018403280991d2212fc187814303b61f5c27541db835e12fc033806100b20194748830f18a613920bbcd7304423a3204cc059249e103202cc1af00b2052425f809916fa052425f924f2519026626681490306081420186da80b3026470080c10e5605dc04c80c103b6018c03288fd113a016450e41db80ce0194750417780ce01944808e351209026631d81770d7602620bbc4cd035e018c030806503b607c40bb8e8114863a0c22a81ea82ef076c0bb81f180c6019446388fb15462bbc2dc867920e218dc67c41af90fa021c0d741eb91a20c8444a41db80c6019445288930b721c7c41e41af88aa219a0bbc45500c6019c03288a511a2232c8288cc70f76231439d814920e222520b6c26d0d39057e0308065076a16ec80f40f790521ce439183b481a7034c44880f70273019c03281af0d0a1a0c0af824703b6494412a40f781a62244000847f10d605540b681391006432407b84c9207a212a0b6c15502da0004252847f0d8a05dc0f8822903d505de03180610ffe05dc415415582aa057a114c63b04da22ec031806101f2))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec6ce86990d221a5c092812b1a12462c00741218c760d640d340758c760bd403a812081bb0bd44f64075995234f434c86910d2e05ac093819f001e037403a41a7837e383474741a58c760bd2090cd3d024232a20b5c16b1a11048634c86910d2e049c090800f0e263422099c6990c7a1a4431d8697020604ca0b5cca9024234f2099c9fd001d00863a2802081df13440e04057836604a4920404b8096015c0d38e291419012e1b9804b0c9a06940778dd1113e10ac2c787e106e103be5688a0d01de2b4c10e81a681df04cc1b980571b4e03bc557898b0b7636143cd831d0f86213c2e5815681df04cc1b9804b14561a042bc8a0d155e2b1c39a8acd1cee03bc491413386e61a040d2863b00ae07844e98ac9026628345638171072e2a640b5898a83c3052c1b941c18d0a49220d2ca0d03821a7c0d241c188f22b3c2e181c1042e2b320e0c1a508f22b3c31c80570b5a170c26c8089159249ec2308bbd205a2e9a0d2c479034d06162c18da882f307e43ad416b89b209ac00a826c82ab00243628bc7084a1e5c16d8184827730641e6825481df03e45c98159035a040c27d8ebf0cd627b206cc2d31f09032657a8a1d03ea2c6458181ff02a9022e1d483a30d5a021c010402589a246ca00ac08b002a0324012864d02ba19445948623160a057434f884102e21ddc3dc80d915560f8c07740c98c9a02ee0ae8a1e804b057409d80150c9a194448d815d1646057459480250ade13640ae931f0d3e03645888ac10b9a21d40648d8d040e267457383830f6602ea09dc01509b2193498f86511652246c34f80d91622032451e8ae68193173409d87b31c05022e326803d82ba2bda00ac15d002900160028e588077001444640258a0e142c63d40158c9a287c3268b1b002a193498940158c9a005433d8b2c802b19343288b2912360054966879b133a024c3e18156802b00ec01280150c9a03045828b2d1266117445e403b8c9a2bda012c0250c9a2c8a012c64d0ca202f459440158c9a0772002c32d266a1afc01284d9037e070400a86b901d6001200ac025037e000c0ae84d9151a0cb40e0819d0c461f1c1dc8151002a00ac045840d192e069401e803b01920eac6618ae681931a040c882f507f100f60ae931f0e7e0ae42438cfc804b000c19686bf004a0edc35c803b1b810096196819d0d7e0322001c6810c760004326819d004a0cb4437884f06b213ec30d83b709822f6c001864d10de040c000866b03c9009600084fb004a067435f803d02d6110c1478351187a1f5c5ed8bc709f611fc0d592c114ba05e450b82bf15de05c44ef8deb188905e60f0911282d705ac22c80250c9a18ec35f86811c4220145c981f1001612dc24182590daa1adc5d0817905390966326809d016221e20f8c64d1c42201425b86b482d7000427d86bf0cd607c201ec025000200f4688804b0746041e0b583d2807b19343408025020e0d44427863b0002314c01e866b100a388412c857f1c5a0faa12cc64d096e3172083c0251c42193440284b717261afc1b086b7054900962ba864d0d7e0aa487580250d7210ac1a884591a6e157469c83a7110500962ba82a921d6009432684b70c761a040018a79000206246ee84fb08fe067435f85db0e361adc3f0834108d2041c14492c103e229741f5838304b20a24368890b03c24b12154c0010c9a0abc4278805096e0d04154866b02060792157c351055334dc7528000816f276c05b8e691d290a9635a800b19e61d1414ec04d045e140214cc20d0d690a3e427835108850a1e34086ae80770d6401d4279889a1ae2008c6bf06624574008426d8d7e03ac542426b89ba15d41969335073235b2130c4df0219096650b8aef0b0a03e423942559bc20f7c77842478c961b2a118cbab1c0d069e0d38a0c845307fc21d42218b1e193c5b5421d8ae6294a10dd0550c1e2f920f8c64d24f907ae2dd898683b7173c6114009899e00240c841d3a0ea4d7c17241af85860b244db407f89ba01fa0cacccf081d06162e28009128505ee33c827882ef07e4289416b8cd6220a0b4c169161605b40b541759ca219ac729416b962619345158b6b0b1e02241e2816a82db05b40b48b0a82db2c4c0008089078a035c0b5cd11161a2bec2c6805d0762394c3358e4082d328540448aed03fe126c21d4165800228aa0b1c17115410226589808902bf057458841578af2190a065c15d14ed022650a8acb0d76193404483430196057c0ab8c2082bf032c1a1873502be210c628415f8d7619341a181578b2a194a044cacb02ae2704252808908322e345bd8b8b01f2127a0abcb0915f62bb435d864d108205c43b98795156e055c2ba8aa10916193430d832d0346429422a8d9915ba38044944157954228a4542413985fa38da094c0f923f1047e2dd81b1107d02de4ed86cd04c23e1203ac84d020501461bc83810ad500a622c91c10052014436183671b9a002c11984af0bda391a028d1c10d8613cc3a486c3237e000416780510506187431d8d4b09fe18ec8258d230df9014636191c109e6253a019c0f907c900a68e086c3023e13cc01483530e9100a601486c3238213cc1b08281129d00a601486c3238213cc0058e45023e0664794800104b63a7c01980b70e920b3c16683531fbe35bc0ca86fd02b206d403a88630db210d4028411f8d860664624403b823e) (ReplayFast.packedGroup 6 0x129402580e1020e01261d180490752133c2e3842e81c3040c00984a50096041c297813b094215dc5c989aa8027004c03fc4cf0b8e072a009c165094a01fc00980cf059e027c04d80e10776349c92781e109a22a9a0f0c027137103860b284a5009601fc00980cd019e0b3c04d86810d82041c1d1935f20ea1ab4186842512a60454013813b094203842e681f4804f19ac006401380fe113c009800105b1004e03f84f709ba1294025844f03c2004c01383bb04c20e94083426183ee0b620f0c44f01660984670407f8c9a0784144826d09b2137c03f426d82ca13ec06881e182ca13dc0f0419b84da0f7c0cd426d8622379a0f2cd0f020d07860b2864d0d8207840f281f716d619ac43486b483c3299c0b2826d094a136436084dd03c2010c1d1935f0b8a0c3453687a30cd61ad20f0c04b0c9a1a0408381e101d608f20f0c04b020e3444340864d03c209c410e82758cd6157435a42718bc6155c3f08c5c84db129434086c1084a01ec70083a304cf1294025864d0d02137c13384dd0bba02cc427857506660bbc11e888284cf012c2cc8d1107a50196653916103e6019212dc4d9011104de33d8136801f003c143416f801e05ba12cc00f06f909560078274848b003c68b4243801e0e1211ec00f04e104fe007813e8467003c1ba4229801e36e210ec00f0931086600786e0842f003c4e94211801e1b3a103c00f198107de00786f083e3003c6a441e5801e32020f0c00f0bbd076e007843e8397003c5a041c1801e318a0d6c00f1b35069e0078d4e81c7003c07141a5801e365a0b6c00f20fd057e0078cfa82a7003c8314113801e1a72065c00f0c61030e2658088810b003c4e981bf00bd019e00784d1037e1b142e3817b00ce366c04387cf010a1ba41088bb081173fb41198e408113054c044808b0296057a045caed011602240258387142a057c06580f9000211fc925877b0e624584061899309a208a4585842d1541030e07c81f91dc5022e0618add001e057c06580890d8605b434f808b0d9e4b9c585408b8226022c0d381a4811713442e38087011610ca0d3d13f035213ba0d2c79722ba09242774113837e1b0c0f780c1031a090c1a78249022505d6441804a8187057c00084a701130f14044815f019605d40a981d50002129457d81a516120d2c06141a59676057c000847f034a1dfc3b980c310822a2a0d2c1a50ba22c320d2c5cb0c92057c8eb83af08f6076a0bac15f02ea1294000815382a62ada0baca15001e057c0ba86c31616032c5848afb15da05c455086cf16fd05d65858153145e054c5c383c5011219240a983c5011207fc6bb8b8e82a7054c50a41698aee012a0a9caed02a607e407c82ed0e5e1de462c415382ea264c0d281531616057c4e081690c8e2c320a9c00f02be1b0406581690d3e0d0c58581a71b361b3c0a983390ced069e025845315b9069600781690d3e0d0c0af80cb034a13443608993084a03042e2834d20fe0daa0d2c993019603045bf8b0882d3057c0b4817595da1cd4584416b86420cfa097c1f9058218e4599412b836a48ea092c453009503d61c5804a8197032c07a81f715d9032e06580f5131a246452d81ad093a2c9a065c1250196022407a867908522e3a07acb11142a04940d280cb009603d41a68b0a81eb032c0728088819703d4065812f048a03d41e2812502562e4413b8c25035a069a09bc5af043504ae251812a825f03d448c895d094605ac903894a81eb03d4097895b03820f144aa848f1a220ec47f5857700ba05d2097c12501ea24ec0e0812f034a1b0409b89590b0208f207ac103025e03d40e081a50d82049402e8de509362acc0d68267247e2d0c3a384530e522fac176817b03f227420e0c05d025e05ac0818ddb0b1a19ac6f341a782521be4958412f94d204945178919035a017452d812f0df646ea097ca5b048a126c09741a59252049450a8ab7161218e4129874708622c3a0cfc47f043505ee007829a82d703d407c894a824b04940af4163802a21ba095c92924e22bb2092c001024a012c23f816d0cf22bec0958aed0a362c2a095caed001e04ac0b68125009605ec000847f02d61b0c56e84cf0b8641fc0b1416b8cf2246452d8a690a361bb40bd8a730b76294400489788257052c092c3c50112065c5768afb000211fc22e846d0ee2405433c87650bd6086208cc2d31a620bc474a405b87aa012a007c05b001e072c08c81a51951046631e8cf3045e04b4673811d022e3402007c00f023205ac64d4119846a0462007c00f194a067c6a9405b801e18f431d805b0b2e30ac1138cb91b1e04ac007863d0d2e077c092405b8396069c0e081a703ca016c0e5863d041a07842ac812a83c318f410681e083cb072c0d3855d0ac617c46dd405b8396069c02d81c1997215642f88cbc80b7072c0d3805b1b6215642f88db480b7072c0d3805b0ab233fc02583eb038204aa02dc25b039614f431e81e503e236ac02d8759223e358c11a8cdb007e357a0f8c5f1039507960e081e18be208d46af41cb801e06946c041a7801e17cc65283df009615b42f68d930ac60fac00781a7038301243de41a78472354a0cfc22b1ac905ae1178d4c826730bc61b412b846a3572092c28d041904862bf83ba80eb0574353400f80ea003c0908359026504860678d54801f01d409080cf19c238240e5863b05f2)) (q (ReplayFast.packedGroup 6 0x1014044437189ae02221b7c4db01110dae270808886c3130c044435f897a02220a4c14901110d76231808886b311940444353899a02221a8c4c901110d3634180888023010c008421984d60862102c00f04090d2e31b8de2843b18a410e434597fa0a6a11cc5b521ee431a116c5c3073648345e041278b02012a08dcb5710da319a063ca631356031c093811b1bda08b46f740c7818e08e465a40db81b6012a0aec2df03b505161718144828f051c044405582ba0152099c15d02650d0e0ae8b228233057408c403782ba00da053c15d014d020e0ae80828573057415c42b582ba0ad21a0c15d12c501ae0ae806a867b0574259433b82ba220219ac15d12210cce0ae874a864b0574637432382ba2d62188c15d1a7d0c3e0ae87a8861b0574617430b82ba3022183c15d17490c060ae8c9685fb057448642f982ba1fba17bc15d18850b6e0ae92ce85af057496642c182ba233a157c15d18350aa60ae8b04854b05745a6429d82ba311a14dc15d14dd0a5e0ae8b34852705745cc428f82ba2fca145c15d15cd0a260ae89cc850f057452b428382ba2fd213fc15d16f109de0ae8c0484eb0574466427182ba2522136c15d1471099e0ae8a2684c70574532426182ba2b0212ac15d13b1090e0ae89f6847b05744da423382ba2c6a107c15d1821082e0ae8b60840f057462741f582ba2cc20f3c15d187507960ae8b3e83c305744d241db82ba2aaa0ecc15d168d075e0ae8a9483a705744ce41cb82ba24fa0dec15d126d069e0ae8968834b05744f3419b82ba260a0c8c15d123d05fe0ae895682cb0574499415f82ba25420aac15d1519054607c91768063057401892e71645053e17a816280770bd401d401f82ba007a09fc15d165a173c598413b82ba280c2e78a06824305743a18b30820f05749188a9481ef1afc36a40eb85922b0a06bc2b104460a848f340d1994e0a4a04cc2c3059226c2042c42119c5004e000804b0d361a340df80850025019e124913f03cd01162c6804a804300843468045051645e42a286e4808b008403386ef0089019e04380d0808b1a3c346868517621ba40c140218e1e019c04a80210d1e0d6414080450305008634186e5004207f422385f10b41008634786830d0a021c8e492510041019e1a8834f1a861b942f7912c8087134402181910b8a076c3628bc701320554387834f031901565a3917714c9010e02a804300b2075a021c0670086034634193531b59010e02a84d1034a0a14524828300b2019c70880d1149229f40df86ad008e010c74b40d180aa0bd402cc4a50001015602a8001037e012c033805880ab015417a84d102c21c3c14281a480ab019c02a8001037e012c02cc3a30025015603384d1037e05741d18183034629f4380859d00aa0454651404382ba2c8c0ff8cf4804f48240444013878a003c27b8043004e2f2c1e98663190e343c224837b249e066c02c823d0026065a02ccb4f07ae2d7a021c3c5022e00ac0f240278cd60f1401381071a1e32fc4f640278cbe19ac27b83c5001e041c6438d0f08920dec38782451a0a004e2ea924f0dc60602007c165094a012c0078107004e059425280131a1e00b400c837b00861934340820b18ba2f8c0e0884e808705942528d0f003200b46888027002619ac2c7855d041e1ad2013c00f02ca129402581071b6e113c26f84dd01660334007816509f612940258013020e3444687802d00560064927805902fe053c0af820b06ed003e00980f7004e45c404e800e804f009c07b8165094a1e1c83a84fb00b205fa007c16501ee12941d180270e321e1c27b84fb09ba137c00984d90c9a1a0436080b3001e0b4c0688043034e088432686d504c623e2007c16501ee12941d180270f0e19343608a4901ae2a14021800e804f059425280f720ea045c1d184fb0026136436080eb013a048409d90ad004d04ee8e28946824302748e283a31a52034416980278c9a1a0406b813f004e054422c40eb82ca129407b871909ba137c05980f702ca129483a83a309ee136432686810d8203ac0e5852703a608ca07bc16509f613742528013196603dc04e844f024206f413f847703b241042e1847d00960bbc09d41d9837a136414b41bd824203dc0b284a509ee13ec26e84d90d820274025864d01d637e40de81030096199c00c83bb020d048607b809d02ca1294659812103b2170c13341d982420594252804b1d3a06f664381068243059427b84fb00be081a07bc165094a32cc27b84fb09ba137c26c80b301ee01f4090805f0379048603e826519ae076207bc165094a32cc26f84dd0166048407b81650cd61374252804b0026083409d8d111afa321c13280cd04e904ee106810306be0d6c3fe40f78242059408184a50096004c106815f04fe04ec407835b0b1203da0afc20d0206066c407835b0b1238741ec8f9a8243170c090814f08b20e8400984d90c9a1a043608255027e0544121820a82a3317436a834f05a5053e0b284fb1726009a090c5c302ca12940258dd11a22041a070c6390739016626c81a31346061c0a8401380260592024c14f07d2012a009c4a50092344426e8cf700b2004c252804909ba0482024c4fb00261a04360804909a2057c502404980261a04360804909ee057a024c0130d0213643268243094a012c07081070092035c11040e180261a0426c864d0486) (q (ReplayFast.packedGroup 6 0x14120800704b60bec8b08e2f0e5a0c743dc83d1029a29542e5902500810216003825b000a05540cd8289010a45841fa872d0e4e1ee43c285a50c1612d2039c3530225001609181db000a0a2a01dc67b0399001601d800502aa01cc04680d5039a096c05d867b0c7217040fc87e521060b9c810878d0c1e0b7462b407385a60bc40378125011e01cc08c408f811e4714048809d1af2089435a4005857a0014027413f830629f41ba412382aa073409181e5027e099c31c867b04b60fd470187b3117e053435e82670d0238a41a181250b8a2ddc21281f3037a2fbc0ec413f88aa0afa097c3110435048e0aa81cd024619ec017825b046602ec31c87e50ef20cec01e90d7055104ae2e6814c824707340aa828b07ea02ec31c867b0fca1e3408ec2f70969041e06181f681ff158413c856681533854785811d1d8d025e04f809d012e02a455c40f3851a077c52340ed87160e1472240c7807a031c06ec5af0399031e16d802f0c6e1f7c3d9879b0fe202ec0b280fb0147415405181cc814b02941cb40c5851e03ec13840a581da079a051c60d05ba180c11c81f480e701cc0b2409b83f2074a049c3791c81021612d85cb010a001c049814d14aa0c740e683f505be38bc17482410e4e30340d2408584b610442e586bd0c720bec0e683f50b9a05343288a55042a031c18e82d3009e11047e0824104790206328814c80f706f407d81d880a3134c0aa84d106a619f448d87df0f0a014406e81e280a313441a9867d12361a24398874f0fbe449434d801b09a61a5414381e504fe2da40f98051041e005403d833f063a0c3c35c85cb1d7203841a1857916ee053203dc4d3050e1a6c00d81e5066a2da2028cb6905be1a6c181911902d60974144404185120a1c6f581e4804b006c0e680a112360094098814905160bdc549402580361a6c0178085008201ec169804f00f20094050809b039a19ec2d682f110ca3e1417182e107360cd437990b91af23f243dc8c8d02990106017801b00f2028404d81bf00a201046264051805e01e400381cd011a04c40a48051020e0d140eb40518cf60e5a00dc08103ea014400d81cd003e19f431b87df202a4bfc154401d83ae285c00e8df680f701ec06a409b813606dc0a191cc80f701ec050802f0b9101ee342821700f50286349802f0061023601781d2803702040f3802f04aa006c0a685d102ae1f0480a91ca8037006c022802f04aa0204028867d123604cc6ff401b8d0a035410b8ab3005e09542dd808100a219f400d806f069246e41cf87dd025e098a028c14900a1006e342801b042e01e2028c0810d0a014404b80a10146029400d8217106d014606a83710d0a0d4c089802f00a2022427e862f03060c5418c87e31cd603344af802f0a621a1410b806f0d0a085c040802f01fe03140278e7f1f1d014606a83710d0a085c1a98113010200bc22884fd030610f4079831900a21f7404e8373011903ce3db908106e612143ed40d5805e01e2054c1b505950206017822900f101ee037802f839a02ec01783430cf638a2017c123003e00bc06081cd010204fc05d85c503260fd431c867b18c21f943ef90830f1a1ecc2d290250c16183411f901b05ce04c40f9831722c60a8a028c3fb062d00be09180810036073400f868502920d4c63b86c706de0dc427e843d030601ec059824b028a0c6418b802f0c5e188c4af82ad056e02241f88051029a03141788c4b060e3f42040c1230d0a010c10e814906a631dc69a80a9088a0224317835d06b20c545ca802f06ae0d5404082908153010c1a981490316145469a80b3015203cc36d812b0c5e18b417182e1062e10f413d80890ff6035210ec1230086159a091c5c50452030409141e388aa2bba0e8c8530686007c2d3850b029a16a41f8850502920d4c044862f06ba0d644ee80ff0b8a00bc5ca88b50a7103fe0a4862f06320c5415989dd0c4201e43f1853104b60dc40e885e50b2203fa004c043000e00242578103018a0bd477341c18656068c12f87d3062d00260a3832904b600240a684f905ee032c5b981cc8327083c147834b050506361158ec6819702ec12d804304e20a3c065839303c9051e0a68343000e127c05d41118ed2079a039c1d300e60a2a07bc15d05d103b60eb80fb034d037642e81cc819700541358e59065a0b3407b4007800e065a020c1bf09a21b1417a815b219a00e2003c0f1037e13440c08a490d8a001c04e809f019a4bd4020800f032501060df86c501e2292400380cd0721001e07881bf09a20604003804121f60372063c44503f901060df8a4909a21b14020870f0071010602c879110fe04440218a49069e19ac331818d042e010462e82a103820adc10e862b048a4542020c20d0082170c046400781e21e440df84d10302068c0218a490d8a056c1b290fb000e092416a88ef0556085c1cc841d0cd6198c11b837701da051c06580c70a520832065c0f1037e032c17281e3018d0e6e13181f904a90e6600a8b70846f068c0a482371b160dda01cc367022603341428038872b0e2c641438d868607fc05d413d895604f4337404b878e012a1c5c3cd00950e261e5804a870f0f240254385879e012a1c0c3d900950dfe1ef804a80bb0174025437d87ae012a1bdc45700950de61ee804a86ef12c427741fd896207f21bac4b1214d0226263808886e7) (ReplayFast.packedGroup 6 0x14346e883e10ad208248a8403195de03e4580838f026e31b2012cdf31c8203a400fc4751601006e0768fec802b002c076808a802307cc2d7875a801302b484d40058176001406e8639003600c40088037002a01ec0f0801f004a420c0048c61020d007e0188015003601ec07b4015802208cc06e803b0c721f2c3d28005003e00440e6803d0012005435f832d0b8e041c07f9189015a06740e0834315522ddc1bd403d818e007e01d8037002218e406e824320ee007a01bc03d039a19ec00d80dd02f203ec0b24011802200dc16d8005000e18e406e879b0f961a243f887b90e62028c07b40118022037402081e70242081a020c679000a001c06e809b0eb500de03f80088063006c06e830122ed00be2e38bc5021a1d5a00fc01b04aa0cf486b81a48037001400f80091ce20d0c0e68185000a007c0048e7100361a0435f81ad03c207341a18323134d007e01b8031003e00bc07c81d8806f0014018801f008603745b4838d018203e45778455051d00c6002801f008600bc012c0dd22ee0154185812e803f001406e801f01aa009404682db000e01140fc82ed08de1cc40318132803f076c06e865d010100768a081f90c721a243988ca7003d001600280dd039a19ec00e826303221bb414d401d8022073401b801d000a19ec0e5826d05fa18dc06e86890e620e5c290823d018e0a5a00ec0dd000a00dc00e80bb0c6e073433d86890e6210c43f88031009e173c020404f8a42082a020c6370cf636fc30186d68063069c0de80a706421aa200ec1cd0cf60014063801d0b9e04ec05281d6803b00dc31b81cd000a10c43f8801d034e1d940bf401d806e18dc0e680c708621f0c3f880dd0082013c2fa80450ada00c400e820f0eca0a0a020c0c700dd007600281cd0cf60374520870303e62fbc00e40378062073433d800503ce2acc0af828f061a00dc063825502220d0c48d8875023e15b40228a4115dd00c60e68031156619ec0f3830d006e031c12a82c5000a057c48d839b110d00de55980dd03b20be41648369054d00c60e68031006e037400281bd0cf61bb41524037806e07d431b81cd0cf6031c21887f10082431c3248d850349010601b81cd01ba07d42e7863717761dd484180bb018e104433d800501ba0104098805108ba0ae4690817e80a319ec06e90b90f7203e423882e90c1a105a020c005018e03740e9831d0cf618dc1628061047e0c6c0b282dd1b7d00de01881cd01ba001433d82970396031c11e80630e4a05dc136403181ba00140fa86371776420c01881cb0a4209b2018c0dd054d007e0c787cb0e461d6c810827301fa0a7c05c8077064e1cf436c401b8142006a002c01f05f6006c05080050176037401e81f505f6006c05080050106073433d808d0c72173c01882c505160aa403090f50fda08fc0a492aa806307342e7867b0036028413f8ab5217243d43f687b902924b8c0e8401f817605740ed801f00ea00c401b86ab03a500de31c823d22d60732018c261003e01d40ed80bb00620d1c145403180a20c1200fc0bb0012076c33f863901ba1f7c34491250e62007c0188065047900c60ed865d0175007e05d863901ba076c33f87cb0e46073400f81d3048207e4804401f80120304035401d942e246c06e819103620072008c01f006e00c4020825b00220a9403882ae8063007c180803704b619f435e8011001200c40bd817f156a069416b82028063007c180803704b6004401882a504b601c61c9817e80630764559816702bd007e01b8011055e002435e8681035a00c400f4037802201c401b80d5003f007c0a882a4806f004414e807101f2125c01b814f0206071c1a084a91d7900de038849700220a9403880f9001236f40a882d7020e00da038c2af002300f400880f9026e0732020c009099e1af40b682190b86051a008c00908fe077412784870d7a204c0d580110012133c2db822d0685004612d867d0d7a18e4004801122ee07640bd839704a9004612d867d0d7a0024340800706022acc0d6868925060952004c28b08aa07340088041017608cc0048071058206e406540718086001c12d800500e20cdc0af407184b600141c9804302c901ae05d81cd030a0d0a020c0110082073403583430d0e0014038825b07ea19fc7018785023901c60028185050d01ae35e800502aa1a04212806b050e03148bb406b8d021af42128005039a0554035814d017617144c08b77024901ae12d83f5000a19fc0aa85cd117e1ee441787cb032217ec3004041800a00440aa8a1716d207cc020856d00d60d0c2e2920b064901ae50b80d30009010650b8155000a2da433f82930022073471481f304ee19fc1a185c5024a03845bb812a8023001417d801100d600140aa80710082020615a9176808301c412d86bd039a001412086390cfe05544178df10e3e209c34487230f721d1c18e8731008240942d4827504fe0fdc18f83b52282080465b407184da096c0e6828707ea001417d833303361af433f891b0f16361418e8040802307340028011142e37ac12140418b96173404086b8802300140e6815504b602141208041050e00440c88135105900460e680050482096c17d815509a206fc00882c3011e1eec392826f00e204fa047c25b039a010414383f5000a090435f82fb07a240940a685cb0ca2137452a821503fa3f141a78fc08083)))) (q (q (ReplayFast.packedGroup 6 0x14009800715de0004001866b00c6004401c86c303de087a008c0390026012c01a8ad9032e170c01780c30cfa0e5c4c7802100222bd201cc039009600f40ff85830086012c0cb8308808700142db8013000e1b0c0f88b4500d900f60098af08073004c56c80358026078c003c00500b2001c00080030cd600d4021810300c900d60028059000e004c025804500ba13144c740338eee1e9401e402f800a0004001866b00d5004e025801301f200143048607009646640004013809603e400985bb0b5e266c00285b70b7216bc2d68001000619ac03190c9000a012c000847f15ca030c41d877b0e620bb40f98b210043001400180010cd61b0c381805280270014000819f0095000e009819700420014009810300aa0164001810b0b3e0032010c0050026040c36181991d5d000e01980050042000c10680131a6e040c710819700e206340054003800a00840b18013172620140178003001900be002864d0dee0cc419781631726012c00780130c72041c01a8c61210603440f9802f20c2003201ac0050096058c00785b70b5e046c5784021800a0084221837a80670dec010c005001e004c49580050042003c0b182bf00962bbc326800108fe1b0c07d83930a42041c39780030ef20d9c23682cf08ba0dac46f8878804300140078163057e012c0098aef08b200840198bcd006a243c4fa89f30a161484393824713bd00d60028013001e058c15f804b05be2bbc000847f006a25840fc82eb188900d6002800f02c60afc6f5804a8067012c4f88deb18cd0086002804b05be15b400788f10191004e00280130042000c1028e010d861a040f784590ada00cc01a81bb0c9a134c8d988791a1a000423f929306d500d60258af1168a2a1a019c0050026008400184d32366193425b86c30d0207bc70080331a6e388414c4033800a004c010800309a646cc32681bb070600e443c4021800a004c0df8001094e001401086c3002606fc0f88033038a00cc00981bf163900ce0108013037e00cc01a85b915de012c17f8afc806b001400981bf0d8607c456f4033800a00840098d370d8606fc0f8800108fe06ac27a8793202a472c22a8ae2805318bc0444021802606fc025802108aa16e45778151057d0086014805f002606fc0d5800500961b0c0198aef057e0084028815080672b6400286790096000423f86c301f200cc702821b006a013a014c04b0052034c0148047169100a60148004808f012c07c8308805300a436180471649017e002801300021c3c26980752192019c37340478b2a1c3c0f7805d000a004c0df81ab0096000423f8033199100a60028063009600a40238aeb00be16b486484d32581017e0a88a9e808f00140148013037e06ac0258639000211fc0238aef11fe37dc57c4047800a00a40258171000a004c0df804b0c72000423f86c3057e2ab40f58cba80430014025800108fe01bc6de8aee8027001401080010026010c2534039889205d2009c0050042004c01c83a30d860d9c1248363218200040ba84a70776493c6ba4039800a1b0c1b1836700260084860803920ea1e1c6ba807918f900e60028bcd000a1b0c1b3824900c200860028021008e0164361836306ce0ab48ae824905aa03340c1856106a5008600280470d86008402f80390305017e002805f0052058c5c9869b0b2a27b45d7817d025a29fa02fc00500b2084a023c00500b2011c0b185670291011e00290fb0d860d9c02f844300e60b3c1068c31008d01ce002800100be11641f386c306c60d9c156918f034243ec09882d501661114039815302e627b2039c00500261b0c1b1831d06ce012c34d8285030e104c07887371535017e00286c306c6436c1b34013800a1b0c1b18367055a134c03a801300b207c403981a104920b54477809700fa432406f805f06ea0d841324073800a1b0c1b18367055a01d48fa4013800a004c0a5404b80e6283c002804b00b2115450b404b800a000425380070096040c03b866b00cb01740324077800a012c0818001094e001c02ac05d1bb5012e0028001094e01cc0df84d1009605840ad870f249206a403b81750f0e015203bc4491a1e349c92789ec809701140028001094e13440a0866b037e01cc4d5924f05e6343c0254073800a0004361807309a601d403b84a7037e004c3358063028207bc10680451862346a009c0050e1e004c084407780e601d44b5800500e6075450c800500b21b0c03981f1143a07b45044075800a1b0c01081ac80e728745098a111226001433d800108fe16bc1344071841a040c6ed835b1c2901be1638a1680d7001403190c880cb01146f34063800a0004340834d00c612942b3406380ca001430e91bf075e32241f8809521ce272a02bc0ed215e015a025c04b06fe0df41c58e488097018c727804b1ca501961ca8b4e80c70e041c28ff880c30f040ba40579c8203b41bf8fec80ab061c02f86a080a30d34027c5ad00e501060a48314807b20848e8403381f204a40874031800a15b42bc803108b200f4580848b006612b451a40338af201045598033173d010624584ac807b00142b680450b06116464a803708fe28642c1803d156a015c60a403d8b0600f45598033173900f60d9923f0e8e04a45784031800a15b450b85790b06011457780f90062325423f8037007704dc6334037800a193c3378693192a) (ReplayFast.packedGroup 6 0x362cc808880130014035800c800f00142538002800b001408180070006020402a4007832e00163878011000a001c00980d30006020403e852b074605ec108808d01860132002c011000602040ba800909f613440028027030211240d183768023000c04080090022004c14a8017019a0e8c0528c310151005e00280730006020485780171c82035471e40178006020402e40138006020403e813d00ad0046001808100fa05d4008813d1a210046001808102ea1c3c03d82591a1d0026001870f010201f4927800702ea0efc1dd8079027a1574058809f00da154c01886b4800f000c5d7808100fa1e1c375801302de028c111894e8007001c00180790106019c027805f0071000e06d8009000601641f64003800e083402f8003018630c47c24003800e017c001864701323e140fd897e8013001c02f80ab08920f0c85686b4800f001c0088017001202bc05d81150d6a1d2402c8cf28013006400b90fb000e00240478117226200ac07380ad01660f0c18a85e70016095c0748096803344cc00bc0110012001c0478017014233ac01e800b0a9a008c1e180e9004a2c041178e62802f005c004801d003e0f0c0158019020a073a011c7490d6a01642bf401f8892007600e80af013e00fc00380090022007c047844507da012402c80230ace011c020814906a600a2023c00b00e2011c11840238e1e01f40bd804f0c460c4c18a802300a2022a011c00700b5007601f80070012004400f870f011e007403e804f0c460c4c18a802306ee0d7c045805b84fa1ad2028c5e91345008e03e804f0c46275a00ec03f000e0024008801f0016023c459856709da1b6c01181a304620074023c0e901a100fe00380090022007c04780b3017600fc05d80b3011e033c023807d127a140a023c08f09d900fe20583130c46013c03e84ec803f002c001808f003e025c12880590c8e026a00fcf23157e3f6c00f8fdc802f0024076401181b600260418067008e02ec075805b19ee0382003c007056200240088079014e013c01f8a468023001c004806904460a8466780ab15062fe400b801100fe0144078407f9f963e4c11a8e4080a3000c04780511a0e174404b4051811e3f8407d8f2a801302cc05d83f2800f0ac41ff8079014e013c34980bf01e5000e003808f000602145838b1d09022be2001c00300b2023c07a8b2b144202f459240078012001c2b68084800f000c0478ff101ea2cac003800301ea023c6e68091017603bc0e140038006021402880928007023c0014051811e01e4027807d00070dec0014007800e011e03c808300ce013c01cc07d0169001e0478007008e00e416480e31f9900e601c856d011e001c547804700b231e416485b71b06298201cc08f000e021463880091602120461a4007811e03dc058803900fe0144349861f000e14cc29a8cdf199e12bc1284007807201fc3498007032a1d2201cc039011e027425780e88073037402c809d01ee02c401c86b481bb027407b80b101ca153204ec0f7056e02c406e808f1f8e3f3411181e9005a089c18983c317f2398c04e40fb88ea027207bc22501da153435a874901d2037407180590afe346206ec08f01b903a6005810101d2152c8f84007811e083411d800681eb019c04140b5816a036e04980da816b020c00480b50aae038c1bc8500816b0384004c0b50a3200240418067017603ae0758e1900b502d6004808300ce155c0758fea8013023c4598009016a01b428c40f181da1462077c3c1078601642bf879e81db023c25740b5801242d2049c05b01d602d40498fea80b703b402d83791c7d03b67f383811c8503ae1c483851c85039602d8379071238fc66a8e4081c70de471840e186f20e2472040df8b861662018c0e30e890006000803081bb000407540d9800226b2007c0010545001600780048133000404c40d580021e3a069c0ef0009034600088dc819b001400082208197110c00240c982720012063c001146103161028004818700044d740c180021dba05dc0010cad02e670080048167000467040a79cce0012052c001176d028e709800481430004692409d80020db204dc001139d025e000899e812b00044c4409180022fa2047cccb000902360008ba281174924002408988b20012042c6750009020e64a800481031294002407fa072001203ec6c1000901ee32f800480f3193c002407780022ac203ac001156501ce000833880e300040e4406d80020b62035c001038d019e2c9800480cb000455e40638002282a030c0011575017e00082d280b3165400240538cde0012028c6730009013e338800480970004561404780022e7a022c6650009010e0008a96807b000420f40398afe0f0a01ace21000900be00082ee8043000455a401d86a62132009c6ad0dd6001432f852501c5004601687dd049a0c4a003c001035e0362001c003000e2bbc50b8011024a301a008c01100022e6c06089f9058a104400981590c721a246c2874f0039004e2dd85b913f20304603400795de285c63580f5024e148a001ca1712ca000c07d8006802319ec63a400798ea16bc09b805b14f5000e0018a1100022acc577863904a61d1c2188af48007000c002800f15f1000e5088005000218e4559800f15d60394578822115e61fe454e800305a2263a001c0050d8217140bd816d15ea2b6487a83508003)) (q (ReplayFast.packedGroup 3 0x12c062845500ed0056002800d0026000c23f84ac8027000c23f8a1715de2bf458b80130252372a009c00300de285c577847f057607fc58e80cb0075004642080f900660182006c0050022003400480050006004c0f880d7008a253c00a8749087202ec1de40138012134c387800300e6004c1138dcd044a333c11191c90162341c01683bd012e02540ba8169016e109c00d80450225004e269870f0006004c0d680870b8e011468f80148027002c039800308fe017c12b84010e921ad404a859901be14bc53882c301923f2c1c38fc8801b00242698089001a00d405c80df00be1ad42978a7102e90046092837b15bd) (q (ReplayFast.packedGroup 2 0x8344bd80d91f0900060018005094e00140058067002200340608001189100360d980011eda031c00640118016000c23f806306f6019c0108075006e0042006ce450e923f3c11a81891f2d002e0048005001a004c00a802100ea000c23f806500c6192c0b8884100861dc406b90150efa002c23d854b0eca) (ReplayFast.packedGroup 1 0xbc5c980050012002c03c8001000e019c01b80530d2a000c0068749129e03041408a04801b1a4c15880f30556322c007400380be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31714 : (runProg 6 (evenMask 217) (s31714,get4 s31714 0) p31714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h94 h104 h106 h107 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31714 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u90 90),Z7829,(R u1 Z5 1)⟩,⟨Z881,(R Z5303 u117 117),Z881,Z881⟩,⟨Z1898,Z5733,Z1898,Z1898⟩,⟨(R u57 Z2940 57),(R Z6779 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R (R Z4346 u27 27) u91 91),Z290,Z290⟩,⟨Z1114,(R Z5401 u90 90),Z1114,Z1114⟩,⟨Z2243,(R Z5871 u117 117),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6920,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4691,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1464,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1464,Z1464⟩,⟨Z2499,Z6182,Z2499,Z2499⟩,⟨Z3446,Z7198,Z3446,Z3446⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5204 u90 90) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5613 u106 106) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2678 56),(R Z6494 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3719,(R Z7502 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4190 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5762 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6807 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4419,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5423 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2261 12),(R Z5980 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3229,Z7016,Z3229,Z3229⟩⟩,⟨⟨(R u12 Z551 12),(R Z4951 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1557,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1557,Z1557⟩,⟨Z2585,Z6248,Z2585,Z2585⟩,⟨Z3530,Z7246,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),Z5222,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5648 u117 117),Z1757,Z1757⟩,⟨Z2731,Z6576,Z2731,Z2731⟩,⟨Z3776,(R Z7568 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4271 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5354 u90 90) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5794 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4506,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),(R (R Z5441 u27 27) u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u111 Z2334 111),Z6030,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u126 Z3302 126),Z7082,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z626,(R Z4992 u106 106),Z626,Z626⟩,⟨(R Z1605 u91 91),Z5541,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2620,Z6316,Z2620,Z2620⟩,⟨Z3610,Z7332,Z3610,Z3610⟩⟩,⟨⟨Z804,Z5257,Z804,Z804⟩,⟨(R Z1816 u107 107),(R Z5671 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6718 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3826,Z7637,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4319 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5377 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5834 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3106,Z6888,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4607 u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5458 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2441 111),Z6108,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z5038 u117 117),Z663,Z663⟩,⟨(R Z1654 u94 94),Z5586,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2656,Z6400,Z2656,Z2656⟩,⟨Z3661,Z7421,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z5279 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z5696,Z1846,Z1846⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6741 u68 68),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3874,(R Z7740 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4063 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R (R Z5313 u27 27) u90 90) u91 91),Z909,Z909⟩,⟨(R Z1920 u117 117),Z5738,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2944 57),(R Z6786 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z294,(R (R (R Z4354 u27 27) u91 91) u117 117),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5407 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2248,Z5906,Z2248,Z2248⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6955,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4921 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R (R Z5481 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6194 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3455,Z7204,Z3455,Z3455⟩⟩,⟨⟨Z705,(R (R Z5209 u27 27) u91 91),Z705,Z705⟩,⟨Z1724,(R Z5623 u107 107),Z1724,Z1724⟩,⟨(R u20 Z2682 20),Z6508,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,Z7516,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z5340 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1971 u104 104),(R (R Z5770 u106 106) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2960 121),(R Z6816 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5990 u28 28) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7040,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4958 u27 27) u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1581,(R (R Z5501 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2593,Z6264,Z2593,Z2593⟩,⟨Z3564,(R Z7255 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5237 u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1762 u106 106),Z5656,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2743,Z6604,Z2743,Z2743⟩,⟨Z3783,Z7586,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4279 u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5359 u90 90) u117 117),Z1049,Z1049⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5803 u107 107) u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3030 57),(R Z6856 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4531,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u126 Z2377 126),Z6040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩,⟨⟨Z635,Z5010,Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5550 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z6336,Z2630,Z2630⟩,⟨Z3616,Z7342,Z3616,Z3616⟩⟩,⟨⟨Z808,Z5262,Z808,Z808⟩,⟨Z1822,(R (R Z5676 u107 107) u117 117),Z1822,Z1822⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6725 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3833,(R Z7689 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨Z3116,Z6892,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),Z4627,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5463 u27 27) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6120,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3385,Z7145,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5056,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5591,Z1659,Z1659⟩,⟨Z2663,(R Z6410 u28 28),Z2663,Z2663⟩,⟨Z3677,(R Z7445 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R Z5284 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5704 u117 117),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2877 u117 117),(R Z6747 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3878,(R Z7746 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4083 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R Z6794 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z298,(R (R Z4363 u27 27) u91 91),Z298,Z298⟩,⟨(R Z1128 u94 94),(R (R Z5413 u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2252 12),(R Z5959 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3200 126),Z6976,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4935,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1490,(R (R Z5486 u27 27) u91 91),Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z7216,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5630,Z1734,Z1734⟩,⟨Z2695,Z6528,Z2695,Z2695⟩,⟨Z3756,(R Z7522 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨(R u20 Z977 20),(R Z5345 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1975,(R Z5778 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4467,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5432 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z6004 u68 68),Z2295,Z2295⟩,⟨(R u111 Z3247 111),Z7047,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z599,(R (R (R Z4962 u27 27) u91 91) u117 117),Z599,Z599⟩,⟨Z1589,(R (R Z5508 u27 27) u91 91),Z1589,Z1589⟩,⟨Z2605,Z6288,Z2605,Z2605⟩,⟨Z3570,Z7279,Z3570,Z3570⟩⟩,⟨⟨Z774,Z5242,Z774,Z774⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R u62 Z2777 62),Z6646,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z7590 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R Z5365 u90 90),Z1070,Z1070⟩,⟨(R u40 Z2041 40),Z5817,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z3055 121),(R Z6865 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4551,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1229 u84 84),(R (R Z5449 u27 27) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,(R Z7097 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z647,(R Z5019 u106 106),Z647,Z647⟩,⟨Z1638,(R Z5562 u117 117),Z1638,Z1638⟩,⟨Z2635,Z6356,Z2635,Z2635⟩,⟨Z3620,(R Z7401 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z5269 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5683 u117 117),Z1827,Z1827⟩,⟨(R u56 Z2830 56),(R Z6732 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3859,(R Z7696 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4335 u27 27) u91 91) u107 107),Z247,Z247⟩,⟨(R Z1101 u30 30),(R Z5390 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u46 46),Z5846,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3120,Z6897,Z3120,Z3120⟩⟩,⟨⟨Z440,Z4654,Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5467 u27 27) u91 91) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2454,(R Z6132 u28 28),Z2454,Z2454⟩,⟨Z3424,Z7156,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z5196 u90 90),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5599 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3707,Z7466,Z3707,Z3707⟩⟩,⟨⟨Z859,Z5292,Z859,Z859⟩,⟨Z1871,(R (R Z5713 u106 106) u117 117),Z1871,Z1871⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6753 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3882,(R Z7764 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z924 20),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u40 Z1937 40),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2952 121),(R Z6800 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5419 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R Z5972 u68 68),Z2256,Z2256⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4944 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1498 u94 94),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3519,Z7227,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5217 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5636,Z1744,Z1744⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6544 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3762,Z7535,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),(R Z5350 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5785 u106 106) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6837 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4490,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5436 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6022 u68 68),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3259,Z7069,Z3259,Z3259⟩⟩,⟨⟨Z620,Z4979,Z620,Z620⟩,⟨(R Z1601 u91 91),Z5526,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2611,Z6304,Z2611,Z2611⟩,⟨Z3594,Z7295,Z3594,Z3594⟩⟩,⟨⟨Z794,Z5247,Z794,Z794⟩,⟨Z1791,(R Z5666 u106 106),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6672,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3806,(R Z7596 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5828 u117 117),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6884,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4583 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u111 Z2430 111),Z6080,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨Z1649,Z5575,Z1649,Z1649⟩,⟨Z2646,Z6376,Z2646,Z2646⟩,⟨Z3644,Z7412,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z827 1),(R Z5275 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1831 40),Z5688,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2851,(R Z6737 u68 68),Z2851,Z2851⟩,⟨Z3864,Z7732,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4340 u27 27) u91 91),Z270,Z270⟩,⟨Z1106,(R Z5396 u90 90),Z1106,Z1106⟩,⟨Z2209,Z5856,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6905,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z456 12),Z4670,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2484 111),Z6168,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3433,Z7188,Z3433,Z3433⟩⟩,⟨⟨Z691,(R Z5200 u90 90),Z691,Z691⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6460,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z875 20),Z5297,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1888,(R Z5728 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2935 57),(R Z6760 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3886,Z7801,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u90 90),Z7839,(R u1 Z6 1)⟩,⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1899,(R Z5734 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z6780 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R (R Z4350 u27 27) u91 91),Z291,Z291⟩,⟨Z1115,(R Z5402 u90 90),Z1115,Z1115⟩,⟨Z2244,Z5878,Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6923,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4715 u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2506 u104 104),Z6184,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3447,Z7200,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u94 94),(R Z5206 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R Z5615 u106 106),Z1712,Z1712⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6495 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3722,Z7508,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4191 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5328 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1960,(R (R Z5764 u106 106) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5424 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2262 12),(R Z5984 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7026,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4954 u27 27) u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1568,(R (R Z5497 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2586,Z6252,Z2586,Z2586⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5229,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1759 u106 106),(R Z5649 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4274 u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5355 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R Z5796 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4519 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5442 u27 27) u91 91),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u111 Z2336 111),Z6032,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u126 Z3303 126),Z7083,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z628,(R Z4993 u107 107),Z628,Z628⟩,⟨Z1606,(R Z5543 u106 106),Z1606,Z1606⟩,⟨Z2623,Z6320,Z2623,Z2623⟩,⟨Z3613,Z7334,Z3613,Z3613⟩⟩,⟨⟨(R Z805 u76 76),(R Z5258 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5673 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6719 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3827,Z7639,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4322 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5837,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z6889,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z422 65),(R Z4614 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5459 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2443 111),Z6112,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z673 u30 30),Z5040,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1655 u94 94),Z5587,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2658,Z6404,Z2658,Z2658⟩,⟨Z3663,(R Z7434 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R Z5280 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,Z5697,Z1847,Z1847⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6742 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3875,(R Z7741 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5314 u27 27) u90 90) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5739 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6789 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R (R (R Z4355 u27 27) u91 91) u117 117),Z295,Z295⟩,⟨(R Z1124 u94 94),(R (R Z5408 u90 90) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2249 12),Z5918,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3195 126),(R Z6961 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R (R Z4922 u27 27) u91 91),Z493,Z493⟩,⟨Z1484,(R (R Z5482 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u57 Z2518 57),(R Z6196 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z7205 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5210 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z5626,Z1726,Z1726⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6512,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3738,Z7518,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z5341 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1972 u104 104),(R Z5772 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6817 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4447,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5429 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5992 u28 28) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u111 Z3243 111),Z7041,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4959 u27 27) u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1582,(R (R Z5502 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2598,Z6268,Z2598,Z2598⟩,⟨Z3566,(R Z7256 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z758,Z5239,Z758,Z758⟩,⟨(R Z1763 u106 106),Z5657,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2744,Z6626,Z2744,Z2744⟩,⟨Z3784,Z7587,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4283 u90 90),Z88,Z88⟩,⟨Z1051,(R Z5362 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z6857 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4539 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5446 u27 27) u91 91),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u126 Z2382 126),Z6044,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨Z637,(R Z5013 u106 106),Z637,Z637⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5552 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z6348,Z2632,Z2632⟩,⟨Z3617,(R Z7358 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z809 u76 76),(R Z5264 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1823 40),(R Z5678 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2825,(R Z6727 u68 68),Z2825,Z2825⟩,⟨Z3840,(R Z7690 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2157 u46 46),Z5842,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3117,Z6893,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z430 65),(R Z4635 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u111 Z2451 111),Z6124,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3386,Z7146,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5193 u27 27) u90 90) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6412 u28 28),Z2665,Z2665⟩,⟨Z3689,(R Z7449 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z5288 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5709 u106 106),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6749 u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3879,(R Z7750 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1925 40),(R (R Z5754 u106 106) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2949 121),(R Z6795 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4371,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5414 u90 90) u117 117),Z1129,Z1129⟩,⟨Z2253,(R Z5960 u68 68),Z2253,Z2253⟩,⟨(R u126 Z3201 126),Z6978,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4937 u27 27) u90 90) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1495 u94 94),(R (R Z5487 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2548 121),Z6220,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5214 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z5631,Z1735,Z1735⟩,⟨Z2700,Z6530,Z2700,Z2700⟩,⟨Z3758,(R Z7524 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4239 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z5346 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1976 u104 104),(R (R Z5779 u106 106) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6832 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4474 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2313,(R Z6008 u68 68),Z2313,Z2313⟩,⟨(R u111 Z3254 111),Z7049,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z606,(R (R Z4964 u27 27) u91 91),Z606,Z606⟩,⟨Z1594,(R Z5517 u117 117),Z1594,Z1594⟩,⟨Z2607,Z6292,Z2607,Z2607⟩,⟨Z3589,Z7288,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z777 12),(R Z5243 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1779,Z5662,Z1779,Z1779⟩,⟨(R u62 Z2780 62),Z6648,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5366 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5819 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3071,(R Z6867 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4555 u106 106) u107 107),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5450 u27 27) u91 91) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3335,Z7100,Z3335,Z3335⟩⟩,⟨⟨Z649,(R Z5020 u106 106),Z649,Z649⟩,⟨Z1640,Z5565,Z1640,Z1640⟩,⟨Z2642,Z6358,Z2642,Z2642⟩,⟨Z3632,Z7404,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R Z5270 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z5685,Z1828,Z1828⟩,⟨Z2836,(R Z6733 u68 68),Z2836,Z2836⟩,⟨Z3860,Z7708,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4336 u27 27) u91 91) u107 107),Z267,Z267⟩,⟨(R Z1102 u30 30),(R Z5391 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u46 46),(R Z5848 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3121,Z6899,Z3121,Z3121⟩⟩,⟨⟨Z450,(R Z4658 u117 117),Z450,Z450⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u40 Z2472 40),Z6140,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3425,Z7159,Z3425,Z3425⟩⟩,⟨⟨Z685,(R Z5197 u90 90),Z685,Z685⟩,⟨(R u65 Z1692 65),Z5600,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2670 20),Z6448,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3708,Z7472,Z3708,Z3708⟩⟩,⟨⟨Z864,Z5293,Z864,Z864⟩,⟨Z1876,(R Z5715 u106 106),Z1876,Z1876⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z6754 u28 28) u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3883,(R Z7765 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4107 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5322 u27 27) u90 90) u91 91),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1949 u46 46),(R (R Z5759 u106 106) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),(R Z6802 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4405 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5420 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2257 12),(R Z5974 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3207 126),(R Z6995 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4946 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1499,(R (R Z5492 u27 27) u91 91),Z1499,Z1499⟩,⟨Z2581,Z6244,Z2581,Z2581⟩,⟨Z3524,Z7234,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z5637,Z1750,Z1750⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3763,Z7544,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4256 u27 27) u90 90) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z989 20),(R Z5351 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5788 u106 106),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6838 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4494,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5437 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2320 u46 46),(R Z6024 u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3291 126),(R Z7072 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨(R Z1602 u91 91),Z5537,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2612,Z6308,Z2612,Z2612⟩,⟨Z3596,Z7316,Z3596,Z3596⟩⟩,⟨⟨Z798,(R Z5249 u107 107),Z798,Z798⟩,⟨(R Z1813 u107 107),(R Z5667 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6710,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3809,Z7616,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z4315 u27 27) u91 91),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1076,(R (R Z5374 u90 90) u106 106),Z1076,Z1076⟩,⟨(R u40 Z2052 40),Z5830,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6885,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4587 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5455 u27 27) u91 91) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u111 Z2431 111),Z6098,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3373,Z7114,Z3373,Z3373⟩⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨Z1650,(R Z5577 u117 117),Z1650,Z1650⟩,⟨Z2647,Z6380,Z2647,Z2647⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R Z5276 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1835 40),(R Z5689 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2868,(R (R Z6738 u28 28) u68 68),Z2868,Z2868⟩,⟨Z3866,(R Z7734 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4342 u27 27) u91 91),Z287,Z287⟩,⟨Z1108,(R Z5397 u90 90),Z1108,Z1108⟩,⟨(R Z2210 u47 47),(R Z5858 u117 117),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6906,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z459,Z4671,Z459,Z459⟩,⟨Z1447,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u111 Z2487 111),Z6172,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3439,Z7189,Z3439,Z3439⟩⟩,⟨⟨Z693,(R Z5201 u90 90),Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5609 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2675 20),Z6468,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3715,Z7497,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z877 20),(R Z5299 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R u57 Z2936 57),(R Z6762 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z3915 u27 27) u91 91),Z7813,(R (R Z3915 u27 27) u91 91),(R (R Z3915 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u90 90),Z7851,(R u1 Z12 1)⟩,⟨Z883,(R Z5309 u117 117),Z883,Z883⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R u57 Z2942 57),(R Z6782 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z292,(R (R Z4351 u27 27) u91 91),Z292,Z292⟩,⟨Z1118,(R (R Z5404 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2245,Z5898,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6926,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4719 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3451,Z7202,Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R Z5207 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1720,(R Z5616 u106 106),Z1720,Z1720⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3733,(R Z7512 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4195 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5333 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1968,(R Z5766 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z6811 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4427,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5425 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2285,(R Z5986 u68 68),Z2285,Z2285⟩,⟨(R Z3233 u64 64),Z7038,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1574 u27 27),(R (R Z5498 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2589,(R Z6256 u28 28),Z2589,Z2589⟩,⟨Z3534,(R Z7249 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),Z5233,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u106 106),Z5652,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2740,Z6588,Z2740,Z2740⟩,⟨Z3780,Z7581,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4275 u90 90) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5356 u90 90),Z1046,Z1046⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5798 u107 107) u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3021 57),(R (R Z6846 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4523,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R (R Z5443 u27 27) u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨(R u126 Z3306 126),Z7084,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z631,Z4996,Z631,Z631⟩,⟨Z1614,(R (R Z5547 u106 106) u117 117),Z1614,Z1614⟩,⟨Z2625,Z6324,Z2625,Z2625⟩,⟨Z3614,Z7336,Z3614,Z3614⟩⟩,⟨⟨(R Z806 u76 76),Z5260,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1818,(R Z5674 u107 107),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6720 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3829,(R Z7646 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4325 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,(R (R Z5380 u90 90) u106 106),Z1092,Z1092⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3114,Z6890,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z424 65),(R Z4618 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5460 u27 27) u91 91) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6116,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3382,(R Z7133 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z674 u46 46),Z5041,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1656 u94 94),(R Z5589 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,⟨Z3665,Z7440,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5281 u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R Z5698 u117 117),Z1852,Z1852⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6744 u68 68),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3876,(R Z7742 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5315 u27 27) u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5741,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6791 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R (R (R Z4356 u27 27) u91 91) u117 117),Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z5410 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2250,(R Z5956 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3197 126),Z6965,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4927 u106 106),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1485,(R (R Z5483 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6200,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7211,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5211 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5627,Z1729,Z1729⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6519,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z974 20),(R (R Z5342 u90 90) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1973 u104 104),(R Z5773 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2962 121),(R Z6818 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4455 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5430 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5996 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3244,Z7042,Z3244,Z3244⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4960 u27 27) u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1583,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1583,Z1583⟩,⟨Z2599,Z6272,Z2599,Z2599⟩,⟨Z3568,Z7266,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z770 12),Z5240,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1764 u106 106),Z5658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2772,Z6628,Z2772,Z2772⟩,⟨Z3786,(R Z7588 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5363 u90 90) u106 106),Z1054,Z1054⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5812 u107 107) u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3045 121),(R Z6859 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4545,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5447 u27 27) u91 91),Z1210,Z1210⟩,⟨(R u126 Z2384 126),Z6048,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨Z644,(R Z5015 u106 106),Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6350,Z2633,Z2633⟩,⟨Z3618,Z7398,Z3618,Z3618⟩⟩,⟨⟨(R Z810 u76 76),Z5266,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z1824 40),(R Z5679 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2826 56),(R Z6729 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3854,(R Z7693 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1099,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1099,Z1099⟩,⟨(R Z2159 u46 46),(R Z5843 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3118,Z6894,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z431 65),Z4643,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5465 u27 27) u91 91) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6128,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3388,Z7150,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5194 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5594 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3690,(R Z7451 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5710 u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6750 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3880,(R Z7752 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5319 u27 27) u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1928 40),(R (R Z5755 u106 106) u107 107),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2950 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4379,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5417 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z5964 u68 68),Z2254,Z2254⟩,⟨(R u126 Z3202 126),(R Z6982 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4940 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1496 u94 94),(R (R Z5488 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2556 u117 117),Z6232,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3509,Z7223,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5215 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5633,Z1739,Z1739⟩,⟨Z2706,Z6532,Z2706,Z2706⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z982 20),(R Z5347 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,(R Z5782 u106 106),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6833 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4478 u107 107),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6014 u68 68),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u111 Z3256 111),Z7051,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z609,(R Z4969 u106 106),Z609,Z609⟩,⟨Z1595,Z5519,Z1595,Z1595⟩,⟨Z2608,Z6296,Z2608,Z2608⟩,⟨Z3591,Z7289,Z3591,Z3591⟩⟩,⟨⟨Z787,Z5245,Z787,Z787⟩,⟨Z1787,(R (R Z5663 u106 106) u107 107),Z1787,Z1787⟩,⟨(R u62 Z2781 62),Z6650,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z7593 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5369 u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5822,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z3092 u64 64),(R Z6879 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5452 u27 27) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2396 u106 106),Z6072,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩,⟨⟨Z650,(R Z5021 u107 107),Z650,Z650⟩,⟨Z1641,Z5570,Z1641,Z1641⟩,⟨Z2643,Z6360,Z2643,Z2643⟩,⟨Z3635,Z7407,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R Z5271 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1829 40),Z5686,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2839,(R Z6734 u68 68),Z2839,Z2839⟩,⟨Z3861,Z7716,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4338 u27 27) u91 91),Z268,Z268⟩,⟨Z1103,(R (R Z5393 u90 90) u117 117),Z1103,Z1103⟩,⟨Z2198,(R Z5849 u117 117),Z2198,Z2198⟩,⟨Z3123,Z6900,Z3123,Z3123⟩⟩,⟨⟨(R u12 Z452 12),(R Z4659 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6144,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3427,Z7168,Z3427,Z3427⟩⟩,⟨⟨Z687,(R (R Z5198 u90 90) u106 106),Z687,Z687⟩,⟨(R u65 Z1694 65),Z5602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),Z6452,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z866 20),(R Z5294 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1879,(R Z5723 u107 107),Z1879,Z1879⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6756 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3884,(R Z7768 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z956,Z956⟩,⟨Z1955,(R (R Z5760 u106 106) u107 107),Z1955,Z1955⟩,⟨(R u121 Z2954 121),(R Z6804 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4407 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2258 12),(R Z5976 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6997 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4947 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,(R (R Z5493 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2582,Z6245,Z2582,Z2582⟩,⟨Z3527,(R Z7238 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5220 u27 27) u91 91),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1751,Z5642,Z1751,Z1751⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6554 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3764,Z7550,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5352 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1990 7),(R Z5789 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6839 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4498 u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1182,(R (R Z5438 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u111 Z2325 111),(R Z6026 u68 68),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u126 Z3293 126),Z7078,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z623,Z4986,Z623,Z623⟩,⟨Z1603,(R Z5538 u117 117),Z1603,Z1603⟩,⟨Z2613,(R Z6310 u28 28),Z2613,Z2613⟩,⟨Z3606,Z7320,Z3606,Z3606⟩⟩,⟨⟨Z799,Z5250,Z799,Z799⟩,⟨Z1814,(R (R Z5668 u106 106) u117 117),Z1814,Z1814⟩,⟨(R u62 Z2789 62),(R Z6713 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3823,Z7632,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4316 u27 27) u91 91),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1077,(R (R Z5375 u90 90) u106 106),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3102,Z6886,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5456 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u111 Z2435 111),Z6100,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,Z5034,Z654,Z654⟩,⟨Z1651,Z5580,Z1651,Z1651⟩,⟨Z2649,Z6394,Z2649,Z2649⟩,⟨Z3647,Z7416,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z830 1),(R Z5277 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1836 40),Z5691,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2869,(R Z6739 u68 68),Z2869,Z2869⟩,⟨Z3868,(R Z7737 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4343 u27 27) u91 91),Z288,Z288⟩,⟨Z1109,(R Z5398 u90 90),Z1109,Z1109⟩,⟨(R Z2212 u47 47),(R Z5864 u117 117),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6909,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,(R Z4679 u117 117),Z460,Z460⟩,⟨Z1459,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1459,Z1459⟩,⟨(R u111 Z2490 111),Z6176,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3441,Z7191,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z5202 u90 90),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5610 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2676 20),Z6472,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3716,Z7499,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z878 20),Z5301,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨(R u57 Z2938 57),(R Z6766 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3939 u107 107),Z7814,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4062 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5312,Z897,Z897⟩,⟨Z1919,Z5737,Z1919,Z1919⟩,⟨(R u57 Z2943 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z293,(R (R (R Z4353 u27 27) u91 91) u117 117),Z293,Z293⟩,⟨Z1121,(R Z5406 u90 90),Z1121,Z1121⟩,⟨(R u12 Z2246 12),Z5902,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3181 62),(R Z6949 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4731,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R (R (R Z5480 u27 27) u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,Z7203,Z3454,Z3454⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5208 u27 27) u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1723,(R Z5617 u107 107),Z1723,Z1723⟩,⟨(R u20 Z2681 20),Z6504,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,Z7515,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5338 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,(R Z5768 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z6814 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4435 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5426 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5988 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7039,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1579 u27 27),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2592,Z6260,Z2592,Z2592⟩,⟨Z3563,(R Z7253 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5236,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1761,(R Z5653 u106 106),Z1761,Z1761⟩,⟨Z2741,Z6600,Z2741,Z2741⟩,⟨Z3782,Z7584,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R Z5357 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z5800 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R (R Z6847 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4527,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u20 Z1199 20),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2346,Z6039,Z2346,Z2346⟩,⟨(R Z3315 u120 120),(R Z7085 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z632,Z5000,Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5549 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6328,Z2629,Z2629⟩,⟨Z3615,Z7337,Z3615,Z3615⟩⟩,⟨⟨(R Z807 u76 76),Z5261,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u40 Z1819 40),(R Z5675 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2818 126),(R Z6723 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3830,(R Z7688 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4327 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R (R Z5381 u90 90) u106 106),Z1095,Z1095⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5839 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3115,(R Z6891 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),(R Z4619 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5462 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6118,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3384,(R Z7136 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5052 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1658 u94 94),Z5590,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,⟨Z3675,Z7442,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z5283 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R Z2876 u120 120),(R Z6746 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3877,(R Z7744 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5316 u27 27) u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5748 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6793 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R (R Z4362 u27 27) u91 91),Z297,Z297⟩,⟨(R Z1127 u94 94),(R Z5411 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2251 12),(R Z5957 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3198 126),(R Z6972 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4930,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6208,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z7213,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5628 u117 117),Z1732,Z1732⟩,⟨Z2694,Z6526,Z2694,Z2694⟩,⟨Z3741,Z7521,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z5344 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1974 u104 104),(R Z5777 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6825 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5431 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6000 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3246,(R Z7043 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4961 u27 27) u91 91),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1588,(R (R (R Z5505 u27 27) u91 91) u117 117),Z1588,Z1588⟩,⟨Z2602,Z6280,Z2602,Z2602⟩,⟨Z3569,Z7270,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z771 12),Z5241,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1765,(R Z5659 u117 117),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6632,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3787,(R Z7589 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4287 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R Z5364 u90 90) u107 107),Z1060,Z1060⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5816 u107 107),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u121 Z3046 121),(R Z6861 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R (R Z5448 u27 27) u91 91),Z1222,Z1222⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,Z7096,Z3326,Z3326⟩⟩,⟨⟨Z646,(R Z5016 u106 106),Z646,Z646⟩,⟨Z1637,Z5561,Z1637,Z1637⟩,⟨Z2634,Z6352,Z2634,Z2634⟩,⟨Z3619,Z7400,Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z5268 u106 106) u107 107),Z811,Z811⟩,⟨(R u40 Z1825 40),Z5681,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2827 56),(R Z6731 u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3858,(R Z7695 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5388 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2160,Z5845,Z2160,Z2160⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨Z436,Z4651,Z436,Z436⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R Z6130 u28 28),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩,⟨⟨Z679,(R Z5195 u90 90),Z679,Z679⟩,⟨(R u1 Z1672 1),Z5597,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2667 56),Z6424,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,Z7461,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),Z5291,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5712 u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u56 Z2885 56),(R Z6751 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3881,(R Z7753 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z921 20),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u40 Z1936 40),(R (R Z5756 u106 106) u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2951 121),(R Z6799 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4380,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5418 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2255 12),(R Z5968 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3204 126),Z6988,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4943 u90 90) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1497 u94 94),(R (R Z5489 u27 27) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,Z6236,Z2560,Z2560⟩,⟨Z3512,Z7225,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5216 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R Z5634 u117 117),Z1741,Z1741⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6536 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3760,(R Z7529 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4254 u27 27) u90 90) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z983 20),(R (R Z5348 u90 90) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5784 u106 106) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6835 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4486,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5435 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6016 u68 68),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u111 Z3257 111),Z7052,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨(R Z1600 u91 91),Z5520,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2610,Z6300,Z2610,Z2610⟩,⟨Z3593,Z7292,Z3593,Z3593⟩⟩,⟨⟨Z788,Z5246,Z788,Z788⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6652,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3805,(R Z7595 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5371 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5824 u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6883 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4575 u106 106) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R (R Z5453 u27 27) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u111 Z2429 111),Z6076,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3341,Z7105,Z3341,Z3341⟩⟩,⟨⟨Z651,(R Z5027 u107 107),Z651,Z651⟩,⟨Z1642,(R Z5573 u117 117),Z1642,Z1642⟩,⟨Z2645,Z6368,Z2645,Z2645⟩,⟨Z3642,Z7409,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5273 u106 106) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1830 40),Z5687,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2842,(R Z6735 u68 68),Z2842,Z2842⟩,⟨Z3863,Z7729,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4339 u27 27) u91 91),Z269,Z269⟩,⟨Z1105,(R Z5395 u90 90),Z1105,Z1105⟩,⟨Z2204,Z5855,Z2204,Z2204⟩,⟨Z3124,Z6903,Z3124,Z3124⟩⟩,⟨⟨(R u12 Z453 12),Z4667,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5471 u27 27) u91 91) u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u111 Z2481 111),Z6148,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3428,Z7169,Z3428,Z3428⟩⟩,⟨⟨Z689,(R (R Z5199 u90 90) u107 107),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5604 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),(R Z6456 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z869,Z5296,Z869,Z869⟩,⟨Z1885,Z5727,Z1885,Z1885⟩,⟨(R u57 Z2933 57),(R Z6757 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3885,Z7799,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5325 u27 27) u90 90) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1956,(R Z5761 u106 106),Z1956,Z1956⟩,⟨(R u121 Z2955 121),(R Z6805 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2260 12),(R Z5978 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3211,(R Z6999 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z550 12),(R Z4950 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1555,(R (R Z5494 u27 27) u91 91),Z1555,Z1555⟩,⟨Z2584,Z6247,Z2584,Z2584⟩,⟨Z3528,Z7244,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5221 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5646,Z1754,Z1754⟩,⟨Z2722,(R Z6568 u28 28),Z2722,Z2722⟩,⟨Z3775,Z7566,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4266 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5353 u90 90) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R (R Z6840 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4499 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u111 Z2332 111),(R Z6028 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u126 Z3294 126),Z7080,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z625,Z4989,Z625,Z625⟩,⟨(R Z1604 u91 91),Z5540,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2619,(R Z6312 u28 28),Z2619,Z2619⟩,⟨Z3609,(R Z7322 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z800,(R Z5254 u117 117),Z800,Z800⟩,⟨(R Z1815 u107 107),(R Z5670 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6717 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3824,(R Z7633 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4318 u27 27) u91 91),Z194,Z194⟩,⟨Z1079,(R (R Z5376 u90 90) u106 106),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5833 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,Z6887,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z418 65),(R Z4596 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z5457 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2437 111),Z6104,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3376,Z7124,Z3376,Z3376⟩⟩,⟨⟨Z657,Z5037,Z657,Z657⟩,⟨Z1652,(R Z5583 u117 117),Z1652,Z1652⟩,⟨Z2651,Z6398,Z2651,Z2651⟩,⟨Z3651,Z7419,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z5278 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1837 40),(R Z5694 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6740 u68 68),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3873,(R Z7739 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4344 u27 27) u91 91),Z289,Z289⟩,⟨Z1112,(R (R Z5399 u90 90) u117 117),Z1112,Z1112⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6911,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4686,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1461,Z1461⟩,⟨Z2493,Z6180,Z2493,Z2493⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),(R Z5203 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5612 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2677 56),Z6492,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3718,Z7500,Z3718,Z3718⟩⟩,⟨⟨(R u20 Z879 20),Z5302,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6768 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4055,Z7828,Z4055,Z4055⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31714 ok31714)
