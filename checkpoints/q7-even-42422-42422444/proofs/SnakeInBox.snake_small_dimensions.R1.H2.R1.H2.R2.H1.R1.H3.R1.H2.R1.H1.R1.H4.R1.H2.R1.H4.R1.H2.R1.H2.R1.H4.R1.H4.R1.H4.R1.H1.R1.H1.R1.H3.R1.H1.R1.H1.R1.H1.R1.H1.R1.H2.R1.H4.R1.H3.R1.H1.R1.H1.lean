import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s37462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7453376406470775062560) (lf 57349)) (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 909815093511405600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 909804097522712588) (lf 16175177957) (lf 16175177957))) (node (node (lf 106507) (lf 94567328563244) (lf 7305766428382346068006) (lf 106507)) (node (lf 103915460059301) (lf 125359358771296) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 8191029983444245594120) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1116994971498381370) (lf 936845486496284720) (lf 14026940553)) (node (lf 12550824099) (lf 918836583665827898) (lf 12550824099) (lf 12550824099)) (node (lf 16711950549) (lf 8191210127429340741640) (lf 16711950549) (lf 16711950549)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 7084387479601361141788) (lf 1071978764487688286) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 1080989262411497544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 8781343810401557757964) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7010528444612839030810) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138823) (lf 3309935) (lf 7453232293481722200100) (lf 1138823)) (node (lf 10847144907794593103878) (lf 12482838586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 134703328591940) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 7674521155976508391444) (lf 17114734831) (lf 17114734831))) (node (node (lf 95117487743109) (lf 12885426187) (lf 999890383721447462) (lf 95117487743109)) (node (lf 1433647) (lf 102259413696566) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 828750301493461000) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040503) (lf 7674728321559367811092) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 119856096297032) (lf 999907981276201030) (lf 14161207443)) (node (lf 1414164371814563866) (lf 918839882200711232) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060489244826) (lf 8781559980984648679432) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 909828289865531414) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638229) (lf 1144000075715379228) (lf 103914654638229) (lf 103914654638229)) (node (lf 869298094524989600) (lf 9150612001129799385178) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808365639) (lf 7674584201973245181964) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391811) (lf 7453340374375221149722) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7674638258362913259556) (lf 1409392645)) (node (lf 828759099600830600) (lf 136352327729216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 6272523563778688778248) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 693635713455046676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647179) (lf 15033524320) (lf 7453340383171314171946) (lf 647179)) (node (lf 12819226795) (lf 119852807815222) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 6272640657369000624136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3113076) (lf 6125012669280108625942) (lf 3113076) (lf 3113076))) (node (node (lf 116558702747780) (lf 1144037459983581280) (lf 7453376422963449479230) (lf 116558702747780)) (node (lf 855786745484361882) (lf 9150593972437638709312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 7674512144379207122956) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 8855473069064303984668) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1103464381204840456) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 765688909446594572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 828753601639006240) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 3506559) (lf 8191291207615796346916) (lf 73735)) (node (lf 11611234467) (lf 131955086458956) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 7453151213295266594824) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 7453223277486374420500) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 123154362794038) (lf 7453340386469849055280) (lf 1140957193)) (node (lf 16174686383) (lf 1144034160575987766) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 765686710423339016) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243140798) (lf 7674566193072293806102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 105563585773596) (lf 891820485338775620) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 1008922871206674504) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321377) (lf 8191029985643268849676) (lf 15101321377) (lf 15101321377)) (node (lf 3391789) (lf 6493974574551758274586) (lf 3391789) (lf 3391789))) (node (node (lf 123158188531868) (lf 954857684640120876) (lf 123158188531868) (lf 123158188531868)) (node (lf 954875284410613892) (lf 720658411603361814) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960203) (lf 7453340366678639755276) (lf 16040960203) (lf 16040960203)) (node (lf 3408215) (lf 882806692772347936) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548869) (lf 3424613) (lf 8781541979780278698016) (lf 548869)) (node (lf 10773348923200854310916) (lf 12885426230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 999876090070286348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 981879282806915083) (lf 7453367402570055188518) (lf 1155211)) (node (lf 130303739125901) (lf 139653010145376) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 6125012661583527231496) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 8781442893991406600212) (lf 991349) (lf 991349))) (node (node (lf 7674638256168252833928) (lf 918839882200645643) (lf 936853188446388286) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1026922976333332538) (lf 34638307581975) (lf 34638307581975)) (node (lf 2031828) (lf 7453367386077380771848) (lf 2031828) (lf 2031828)) (node (lf 3178765) (lf 7453250300183650320406) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 8486367050803601473564) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421857) (lf 1117024657037197384) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604253569890156580) (lf 7305631306099873546252) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211583) (lf 8191120065332397817882) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204363) (lf 3441009) (lf 7010528450110397169700) (lf 1204363)) (node (lf 15503515811) (lf 125356808634426) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500821782538) (lf 1103496271471706186) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192058031) (lf 5903651739295679725588) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 589835) (lf 7231916403891613597738) (lf 112711552868493)) (node (lf 7449485359) (lf 1026922976333217846) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 7453205256490795139080) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974903) (lf 8191246162823429537812) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 981896878281670732) (lf 999910180299456586) (lf 1220629)) (node (lf 105016045559979) (lf 1026926274868215872) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7231979443291280621590) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413228692) (lf 8855355975473992138780) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033746499) (lf 9150666047623862812768) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 828753600296828940) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 891813892295540772) (lf 4630814725)) (node (lf 101166882275464) (lf 14630469704) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104516) (lf 7305541231908302716936) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792662138960) (lf 7010483405318030360596) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81605370723245044590002182) (lf 16107044875) (lf 7453376411968333201450) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 136347495497782) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898653840) (lf 7453232278088559411208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16376496316) (lf 7305604289999667413014) (lf 16376496316) (lf 16376496316))) (node (node (lf 450583) (lf 1144040758518464614) (lf 8781541996272953114686) (lf 450583)) (node (lf 12953559213) (lf 9371972915721065496640) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940122) (lf 5682272791614206427148) (lf 139653010940122) (lf 139653010940122)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293663) (lf 112161729380396) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530505183301) (lf 909801899371872264) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 7305703363693911605260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539277) (lf 747685506053357600) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 10469212171) (lf 7453250308979743342630) (lf 1122439)) (node (lf 6862972516324592599178) (lf 123159530176596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 5682272789415183171592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 131948911968267) (lf 7453367408067613327408) (lf 2214731785)) (node (lf 16174686381) (lf 1080989262411497526) (lf 16174686381) (lf 16174686381)) (node (lf 1531287650685190164) (lf 855785093397463048) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195139) (lf 6272631657866327261206) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 119857237147676) (lf 936856481612562500) (lf 85232590957989897477251082)) (node (lf 140200686117039) (lf 1117009263874179144) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 6051225687487578062860) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7305631313796454940698) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 16040878251) (lf 7305793435686459179020) (lf 16040878251) (lf 16040878251)) (node (lf 3359067) (lf 999900283084193824) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 8781559994178788212768) (lf 286739)) (node (lf 125905692565667) (lf 14630469686) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1103492971191943216) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897103) (lf 6051207677487115059220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 891803992664358950) (lf 1155085)) (node (lf 103915460010125) (lf 139653278580836) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 7231817306008113594376) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 909828289731313684) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 891820490707484740) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1144016568389795898) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275530) (lf 7453376393276635529224) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7305703369191469744150) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 918820090991411228) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171377) (lf 8855419052257054507084) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260004) (lf 720652913172807692) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 7674638252865355120666) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7674611236765148987428) (lf 1597587)) (node (lf 12416508069) (lf 12885491776) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 122053643272286) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 6493947549655459119124) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552966797) (lf 14228185172) (lf 792726999885283370) (lf 112711552966797)) (node (lf 4228243495) (lf 918839882200645686) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 6272631650169745866760) (lf 123709085573325) (lf 123709085573325)) (node (lf 139654621749478) (lf 8191264177221939052564) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10182981046450943836164) (lf 1035947770391609434) (lf 1071971072872398928) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 8412634137495366893632) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 6124985642184786214924) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 8781397853597086302220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 936833391868379162) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 7674701308757696561188) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 16107044936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 5534689829625983565832) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107185) (lf 7674566191972782178324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695889) (lf 17046790270) (lf 8781559999676346351658) (lf 1695889)) (node (lf 62126769446957) (lf 1035940071326974006) (lf 62126769446957) (lf 62126769446957)) (node (lf 745555) (lf 8781397851398063046664) (lf 745555) (lf 745555)) (node (lf 1720444884563640382) (lf 6125039690877872898070) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214780949) (lf 94568469331996) (lf 8781560010671462629438) (lf 2214780949)) (node (lf 1564735) (lf 954875276826345544) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191291199919214952470) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 125355869110316) (lf 6510092321) (lf 6510092321)) (node (lf 117111747289283) (lf 675616917771436044) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 8781442889593360089100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260753) (lf 8191120068630932701216) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 85771235688476) (lf 882806693175001126) (lf 1122313)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 6272568599774962565128) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 7674593213570546450452) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 139646432886795) (lf 7453376415266868084784) (lf 5436088337)) (node (lf 12953460881) (lf 1144046255204073526) (lf 12953460881) (lf 12953460881)) (node (lf 1098995421161226388) (lf 936849886690279432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 131951865233436) (lf 8781587036667273412678) (lf 120409073885339)) (node (lf 1144019871287689390) (lf 1080983764853276744) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1876195) (lf 828747003226963980) (lf 1876195) (lf 1876195)) (node (lf 3359031) (lf 6272631660065350516762) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 936831193717538838) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857723248810) (lf 882782499758440460) (lf 130857723248810) (lf 130857723248810)) (node (lf 3539291) (lf 7674701306558673305632) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 999887085186564128) (lf 1138821)) (node (lf 125905692565637) (lf 16107044918) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 114361558278224) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143398363182) (lf 828744804740546580) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 80999653353768227677749252) (lf 1138742) (lf 8781559997477323096102) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 136355548954736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 8191047997842755108872) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 1071957876316946452) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 107764488405060) (lf 12013707411)) (node (lf 34638576115739) (lf 9150611983537613340730) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 8781541966586139164680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8781442895090918227990) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1026906483658915868) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 8855464092651374805076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 828752500785184780) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 909828290133966874) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7010555471708161441828) (lf 872488965)) (node (lf 12416589989) (lf 123158187999296) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 5682227753418909384712) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452495) (lf 7305604288900155785236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7527046286980976582794) (lf 14630871130) (lf 909828291207708714) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1035933474257109046) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 7305649318299359805448) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 936830093333495828) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 7453367415764194721854) (lf 954848892909928580)) (node (lf 855787295844221098) (lf 9150566950839874437184) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8523604047) (lf 7010429357724455305228) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 7674728322658879438870) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9372026979807314968678) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 7305676342096147333132) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244363) (lf 7305649331493499338784) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 882795693897973796) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 119860458373196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 828743704423596040) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 6493992585651732906004) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695879) (lf 105557411676171) (lf 909828291610361904) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1008926169741606966) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 7231889363602151653384) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 7010483406417541988374) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 153933775552532) (lf 8264916049926136627228) (lf 999903577860980798) (lf 153933775552532)) (node (lf 34638576148527) (lf 1035940071326974024) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457250336) (lf 7231799293808627335180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 1071939182069088278) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 139649520484396) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 936825696159399948) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 909828289194442764) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 8191147090228696973344) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658555403) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 1351106279510409228) (lf 126458467762266) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 7231799291609604079624) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7453250299084138692628) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 102263910105146) (lf 8191264192615101841456) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 7822284280641524072506) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1540295950055653446) (lf 7231979435594699227144) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795))) (node (node (lf 981886983818403978) (lf 864776894657511452) (lf 936859780147445834) (lf 981886983818403978)) (node (lf 35738356162593) (lf 1080987063388209224) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 7453178237092054122508) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 828753601236353050) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 1144008871808401452) (lf 11476983971) (lf 11476983971)) (node (lf 6912860231) (lf 1103492969715548186) (lf 6912860231) (lf 6912860231)) (node (lf 1974509) (lf 891789699013197836) (lf 1974509) (lf 1974509)) (node (lf 3408225) (lf 7453367399271520305184) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 7674737335355692335136) (lf 90117)) (node (lf 8338730055520019054755) (lf 8855464070661142249516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 1103492970118201376) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177933) (lf 8191291194421656813580) (lf 16175177933) (lf 16175177933))) (node (node (lf 221195) (lf 837764092583575563) (lf 7453340380972290916390) (lf 221195)) (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 675614717875765256) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7453277320681902964756) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1144016568389681163) (lf 882809992917844030) (lf 11879587985)) (node (lf 12550824083) (lf 954865381221662778) (lf 12550824083) (lf 12550824083)) (node (lf 16644833492) (lf 855758702970912776) (lf 16644833492) (lf 16644833492)) (node (lf 3227913) (lf 747680008495218710) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 9371783744745506291740) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1117018059967332424) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 6272613637970259607564) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7674593222366639472676) (lf 1204359)) (node (lf 10847144912193109417990) (lf 116560715481146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081294923) (lf 999907976779907142) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 8191029990041315360788) (lf 16175194319) (lf 16175194319))) (node (node (lf 112709673787525) (lf 12886040640) (lf 8781650069469870669862) (lf 112709673787525)) (node (lf 3288719403) (lf 918836583665713206) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 7010483398720960593928) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 882786897804951572) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 123154362794056) (lf 108864000032838) (lf 12013756563)) (node (lf 1414162721943142426) (lf 954868679756546112) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489179290) (lf 8191291192222633558024) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408153) (lf 936849887629803542) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 8265060165114212745244) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 9371981937213971415130) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 738667311682322444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 8191210137324945391642) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 792723701350400036) (lf 2483134469)) (node (lf 101166882275492) (lf 139650862661696) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 6493884492663606050824) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 6272613642368306118676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385055) (lf 15301640203) (lf 8191210146121038413866) (lf 385055)) (node (lf 16040452267) (lf 125351037042742) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 828753600028393480) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007277) (lf 6272586621870053474326) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1035953267949748324) (lf 7674737351848366751806) (lf 1237015)) (node (lf 12953559227) (lf 9371954901322555981888) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862863) (lf 8191020978444014092300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 9372062967922403770396) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 747672312786239496) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454243941) (lf 8781415867995595816972) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391821) (lf 7305658338692754096160) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3539327) (lf 936838889426518052) (lf 188423)) (node (lf 12550774955) (lf 136353133035596) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697860) (lf 7674512142180183867400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 7674584206371291693076) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 125353654517814) (lf 7674701315354766327856) (lf 2214731789)) (node (lf 132504104607919) (lf 1035951066443415606) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 7305703361494888349704) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140203706269886) (lf 8191075027137100775446) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738740763) (lf 10469572636) (lf 7674755369545411149892) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 1026937269984591944) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025113761) (lf 675616916899020812) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 828750302701420570) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453062800) (lf 981879282806997036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878448541828) (lf 747680009367633942) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960171) (lf 7674701295563557027852) (lf 16040960171) (lf 16040960171)) (node (lf 3424599) (lf 891813892027105312) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 7674755349754201849888) (lf 548871)) (node (lf 1315106069256880132) (lf 589878) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 909818392046288934) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 1071933684510949388) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 981879286095626284) (lf 882796793409601574) (lf 1269899)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 6272586614173472079880) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 855785094202769428) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 981890277923356683) (lf 999903583229689918) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1035930175722291258) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2031840) (lf 7674728314962298044424) (lf 2031840) (lf 2031840)) (node (lf 3195149) (lf 8191120063133374562326) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 8855301932278463594524) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 1144046255204073544) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 7453205258689818394636) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 765696606027989018) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3457393) (lf 7231889378995314442276) (lf 1335435)) (node (lf 15503581351) (lf 131953878499386) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500754599946) (lf 134703731245130) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203907735759) (lf 6051225691885624573972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95118293049477) (lf 1138760) (lf 7305703380186586021930) (lf 95118293049477)) (node (lf 3154468903) (lf 1035930175722176566) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 7674566185375712411656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 891794097059708948) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704425491) (lf 1035940073810214988) (lf 111063023288394) (lf 5704425491)) (node (lf 105016045559963) (lf 1080969471201968192) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338139) (lf 5682263784414951669772) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 7305766419586253045782) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228684) (lf 8043735265026314502172) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97322144410151951708749891) (lf 9372063005305799114848) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 7305658327697637818380) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 7674755346455666966554) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 909828290805055524) (lf 9463472261)) (node (lf 101166882259080) (lf 15033172040) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920104460) (lf 7453115184498247565320) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138928) (lf 7231844334202947633172) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187979) (lf 16643981323) (lf 7674755355251759988778) (lf 1187979)) (node (lf 1450033) (lf 139646433034294) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7453178242589612261398) (lf 2089087) (lf 2089087))) (node (node (lf 10134634630) (lf 1117024658312331376) (lf 7674755366246876266558) (lf 10134634630)) (node (lf 12953559197) (lf 8855473088855513284672) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479630) (lf 5903633720499123699724) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227941) (lf 8191264178321450680342) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 116559775957036) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 1103492968507588616) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 7453277316283856453644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178833) (lf 7010528447911373914144) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 10470121500) (lf 828759099599880230) (lf 1237127)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 5903633718300100444168) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 131950724382774) (lf 7674728336952530599984) (lf 3288473609)) (node (lf 106114751766673) (lf 1144039658134208566) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 882806691161735176) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 6493992586751244533782) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 999906876395864132) (lf 85232590957989897410068490)) (node (lf 140200551866543) (lf 1008926169741606984) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 7453205266386399789082) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 9371783753541599313964) (lf 2885984291) (lf 2885984291)) (node (lf 43435608825923) (lf 891795197443751958) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040681643) (lf 7453367388276404027404) (lf 16040681643) (lf 16040681643)) (node (lf 3391835) (lf 101165808025632) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 8191291205416773091360) (lf 548899)) (node (lf 11611185285) (lf 15033172022) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 936845487368699952) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 6124994653782087483412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740957921293) (lf 1144008871808172043) (lf 7674755353052736733222) (lf 24740957921293)) (node (lf 130303739076749) (lf 131956831289446) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 7305604282303086018568) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 936849887495585812) (lf 2007253) (lf 2007253))) (node (node (lf 5570256915) (lf 1035933476740448320) (lf 909834889216999492) (lf 5570256915)) (node (lf 16711688377) (lf 8043699252721969889338) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275482) (lf 7674737322161552801800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7453277321781414592534) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 954848888547246108) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171361) (lf 9150593979034708475980) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099004218327990436) (lf 6125057699778824273932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 8191147086930162090010) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3391859) (lf 765702103586127908) (lf 1597603)) (node (lf 12416589991) (lf 112163071557696) (lf 12416589991) (lf 12416589991)) (node (lf 13758980291) (lf 134705073422430) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 828747003763834900) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 14227767307) (lf 8781442906086034505770) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 954868679756480566) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 6493992579054663139336) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 909808495569223700) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1117012563684425818) (lf 122058139566174) (lf 117108525670547)) (node (lf 105015911276699) (lf 9371864829330008408128) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701855) (lf 6272559594774731063308) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 855766399552307222) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9372026978707803340900) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 6494019602851450667020) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490121) (lf 8781587012478017601562) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 855774096133701668) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 16643981384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323595) (lf 5682263782215928414216) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191877809) (lf 720657311219318804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 102258474139659) (lf 8191291210914331230250) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1117004865827602486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 6494019600652427411464) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 6272613643467817746454) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1543675913) (lf 774704901438930972) (lf 8191291221909447508030) (lf 1543675913)) (node (lf 35738356244535) (lf 981896874993221704) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 6493929530858903093260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 936831192845123606) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 126455380754476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311491) (lf 720652914045222924) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 855785093665898508) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 7305703374689027883040) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1140924421) (lf 918820090991050763) (lf 891813892429758502) (lf 1140924421)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8781397857995132813332) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 139647305891894) (lf 7674737344151785357360) (lf 5436219409)) (node (lf 16174817457) (lf 1144050653250650166) (lf 16174817457) (lf 16174817457)) (node (lf 6376022087) (lf 999900281473581064) (lf 6376022087) (lf 6376022087)) (node (lf 3416479) (lf 738672809240461334) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 136349911810076) (lf 999907975907491910) (lf 120409073868947)) (node (lf 139650863194286) (lf 1117012562409111624) (lf 139650863194286) (lf 139650863194286)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 6493992588950267789338) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 9371810775139363586092) (lf 11476967587) (lf 11476967587)) (node (lf 6912811079) (lf 82471224672278) (lf 6912811079) (lf 6912811079)) (node (lf 130857723052202) (lf 7453376395475658784780) (lf 130857723052202) (lf 130857723052202)) (node (lf 3162463) (lf 8191210140623480274976) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1071944679627227168) (lf 1204357)) (node (lf 1026915284114751620) (lf 16643981366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 909831586185822270) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332299202606) (lf 7010438369321756573716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 8191291208715307974694) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 139654083887216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 693629116385280008) (lf 62127843434573) (lf 62127843434573)) (node (lf 991351) (lf 7453340371076686266388) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 1144019867797536832) (lf 1071964475802632260) (lf 14161191059)) (node (lf 34638576050203) (lf 9371972912422530613306) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 1035913683047874588) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118368) (lf 8486511200076538052698) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 7010501415318493364236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 936849887898239002) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 11879620745) (lf 125357211287616) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 5903588682303826657288) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452463) (lf 7453178241490100633620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 15033171975) (lf 936849888971980842) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 1116998268757737526) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 7453223270889304653832) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307144808) (lf 8781587009179482718228) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 116558702747794) (lf 1080987063388209163) (lf 7674728344649111994430) (lf 116558702747794)) (node (lf 855787295844221082) (lf 8412724209487914467392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523603999) (lf 7231790286609372577804) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 8191237156723686408214) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 9371954881531346681884) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9372063014101892137072) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7453250294686092181516) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260747) (lf 7453223284083444187168) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 7674737337554715590692) (lf 13221666949)) (node (lf 102816082665643) (lf 123158993305676) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 7010429355525432049672) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919390896) (lf 828752501322055700) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695919) (lf 105562444922934) (lf 936849889374634032) (lf 1695919)) (node (lf 106114751783085) (lf 1035947767908483126) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 7231844335302459260950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 153933775552520) (lf 8855211860285916020764) (lf 1071961172301643838) (lf 153933775552520)) (node (lf 69823216705591) (lf 1080976068271767624) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7305586270103599759372) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 6051252716781923729434) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 837764092583657516) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 999876090942701580) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044872) (lf 936849886958714892) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490133) (lf 792721502327144480) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9731907717) (lf 1026906486276390940) (lf 101166210678822) (lf 9731907717)) (node (lf 97318390292645) (lf 131956025983066) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7305586267904576503816) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674611227969055965204) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 981886982677020730) (lf 909823888732012592) (lf 14026940557)) (node (lf 1466419) (lf 8412580091001303466042) (lf 1466419) (lf 1466419)) (node (lf 1540295950055653398) (lf 7305766411889671651336) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 85766739247132) (lf 999910174930747466) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 1117015860944044104) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 7674539165976971395084) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7305658335394219212826) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 936833392740794394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 8781541968785162420236) (lf 1941733) (lf 1941733)) (node (lf 3440993) (lf 7674728328156437577760) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 8191246169420499304480) (lf 155653)) (node (lf 1351717) (lf 8855473077860397006892) (lf 1351717) (lf 1351717)) (node (lf 126457663250566) (lf 936836691275677728) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177901) (lf 936825695286984716) (lf 16175177901) (lf 16175177901))) (node (node (lf 352267) (lf 918828887084204043) (lf 855775195645329446) (lf 352267)) (node (lf 130303739125925) (lf 131956428636256) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 8781325793804024987656) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7674638249566820237332) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1144016569262653498) (lf 891817192172601406) (lf 14027071633)) (node (lf 102266595197074) (lf 981886979388538938) (lf 102266595197074) (lf 102266595197074)) (node (lf 1835220) (lf 8781505937789120135176) (lf 1835220) (lf 1835220)) (node (lf 3293449) (lf 8781397859094644441110) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 864776895194464284) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 1080990361923141704) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604255219359170628) (lf 7010483400919983849484) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3375473) (lf 6494019616045590200356) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 119859250413626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 134703462809670) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 675621314945531924) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 589831) (lf 828759099868315690) (lf 95118293082253)) (node (lf 3288719399) (lf 954865381221548086) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 7231844327605877866504) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 7453376399873705295892) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 126452897726536) (lf 1071965575314260038) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 981890277923422272) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120410617757850) (lf 936823496263729160) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424537) (lf 999900282413105174) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 8412634117704157593628) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 6272640659568023879692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 7674728324857902694426) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 855785095276511268) (lf 4630618117)) (node (lf 96768164659336) (lf 13690830920) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 828739306377019400) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 6493974571253223391252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647199) (lf 15436144742) (lf 855777394668585002) (lf 647199)) (node (lf 12819226791) (lf 126450682888246) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 7010510420318724866056) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007229) (lf 7010456384819777716246) (lf 2007229) (lf 2007229))) (node (node (lf 3691241495) (lf 1117018061242564708) (lf 8191246185913173721150) (lf 3691241495)) (node (lf 12685107373) (lf 8855464081656258527296) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 666609717644263436) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 891795196571336726) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 11543167020) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 134702523547656) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755045) (lf 828759097855049740) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 7453232291282698944544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 6494019617145101828134) (lf 319495)) (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 8191020976244990836744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 8781388850795878055956) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 126452897726518) (lf 855780693203468336) (lf 3288473613)) (node (lf 12953460909) (lf 1144037459110920246) (lf 12953460909) (lf 12953460909)) (node (lf 1531287650685304852) (lf 7453277314084833198088) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1148553160883421374) (lf 720658410730946582) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 909834883848290372) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 1035944469373550664) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101206689) (lf 8781325796003048243212) (lf 15101206689) (lf 15101206689)) (node (lf 3178801) (lf 7010483408616565243930) (lf 3178801) (lf 3178801))) (node (node (lf 123158188531856) (lf 1144008871808253996) (lf 123158188531856) (lf 123158188531856)) (node (lf 1026937276495052932) (lf 101165137043478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906463915) (lf 8191210129628363997196) (lf 15906463915) (lf 15906463915)) (node (lf 3473751) (lf 909828290536620064) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 8191264183819008819232) (lf 286731)) (node (lf 11611185315) (lf 13690830902) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1103492970520854566) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 5682272796012252938260) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 7674737338654227218470) (lf 1400971)) (node (lf 103915728511117) (lf 131956697071716) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 828747002958528520) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 882806691967041556) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 104465953521726) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1080966172667084858) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8191237149027105013768) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 765694407004733462) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 9150449837458353291292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 1144050653250650184) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307497435301) (lf 7674566187574735667212) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 8781415875692177211418) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7305676355290286866468) (lf 1597579)) (node (lf 1035923583015338118) (lf 136351925076026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 999913474338046032) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735727) (lf 6125012668180596998164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112710479093893) (lf 13690830859) (lf 7453277332776530870314) (lf 112710479093893)) (node (lf 4228243499) (lf 1116994970222805046) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 8191075019440519381000) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 8781541973183208931348) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 981901276328181844) (lf 999913478834339920) (lf 5704491029)) (node (lf 103916399648923) (lf 1116998268757803072) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 5903624713299868942348) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7453340372176197894166) (lf 3195163) (lf 3195163))) (node (node (lf 846763051944411276) (lf 8486457122796149047324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 8855473108646722584676) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 909811794104107034) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 101166076461092) (lf 10000343173)) (node (lf 1400875) (lf 15301640264) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8190984947447971807240) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792259289136) (lf 7305631310497920057364) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187975) (lf 16644137080) (lf 8191264189316566958122) (lf 1187975)) (node (lf 35737416622125) (lf 981896874993221686) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 8191102041038283653128) (lf 696403) (lf 696403)) (node (lf 69826438225983) (lf 7674539171474529533974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134634630) (lf 1144046255204073483) (lf 8191264200311683235902) (lf 10134634630)) (node (lf 12684992669) (lf 9371981922920320254016) (lf 12684992669) (lf 12684992669)) (node (lf 139653010940110) (lf 6051207673089068548108) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162407) (lf 909809595080851478) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 119858310889516) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 666609718516678668) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 7674638245168773726220) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211601) (lf 7305676353091263610912) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 837755296490422283) (lf 7453277330577507614758) (lf 1368199)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 6051207670890045292552) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7305658332095684329492) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 136348770959414) (lf 8191237171017337569328) (lf 5435957257)) (node (lf 132504104607917) (lf 1080990361923141686) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916693) (lf 891813890416492552) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 7305649325995941199894) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 125354795368476) (lf 8191291226307494019142) (lf 102814874558611)) (node (lf 105565935583406) (lf 1026940568519524424) (lf 105565935583406) (lf 105565935583406)) (node (lf 6913024067) (lf 6272586616372495335436) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7674566195271317061658) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 864785691287486508) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 909809595953266710) (lf 56629748359235) (lf 56629748359235)) (node (lf 15235375275) (lf 7674728317161321299980) (lf 15235375275) (lf 15235375275)) (node (lf 3440987) (lf 7305766425083811184672) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 936836690403262496) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 15301640246) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 111063023394890) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 6272568606372032331796) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217707533) (lf 1105974) (lf 8191264187117543702566) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 7453178234893030866952) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 999900282278887444) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1080969471201902603) (lf 936856486981271620) (lf 10134659219)) (node (lf 16644571321) (lf 9371864826031473524794) (lf 16644571321) (lf 16644571321)) (node (lf 1558295504352788506) (lf 8191246156226359771144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 981870486714122268) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557105825) (lf 9150666036628746534988) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 6272631652368769122316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 882806692369694746) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 8781415881189735350308) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 116561118134336) (lf 11879637129) (lf 11879637129)) (node (lf 14698520779) (lf 5460866824533992112136) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 7010456383720266088468) (lf 17114718415) (lf 17114718415))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 882806693443436586) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 981890277923356726) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 828752500516749320) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693419988264583272) (lf 8781559987581718446100) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 1144034161448697946) (lf 130854232637544) (lf 117108525670533)) (node (lf 105015911211163) (lf 8043735284817523802176) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 6493920523659648335884) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9372063007504822370404) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162443) (lf 8781650062872800903194) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 10994520702001000833034) (lf 17046683720) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082829) (lf 5903624711100845686792) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 6125057704176870785044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 102263909990454) (lf 855785096081817648) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1144026463994478646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 828755799051681800) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388959) (lf 6493974572352735019030) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214780937) (lf 6862963500321660567580) (lf 936853183077679166) (lf 2214780937)) (node (lf 69823350956091) (lf 1008918473160097864) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818512) (lf 828744804203675660) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 8781587010278994346006) (lf 3326247) (lf 3326247))) (node (node (lf 106113677893777) (lf 131952938975276) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 792710508083281932) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642313) (lf 882806691430170636) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375445) (lf 7453277327278972731424) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899020805) (lf 954848892238331932) (lf 909828290939273254) (lf 4899020805)) (node (lf 1351106279510458404) (lf 123159932829786) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 6494019607249497178132) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 864793387331960843) (lf 891809490222497840) (lf 9731940489)) (node (lf 16174686353) (lf 864793387868880954) (lf 16174686353) (lf 16174686353)) (node (lf 7986733127) (lf 101164197412872) (lf 7986733127) (lf 7986733127)) (node (lf 3449251) (lf 8781388851895389683734) (lf 3449251) (lf 3449251))) (node (node (lf 837755303000948874) (lf 139648446742556) (lf 8781650087062056714310) (lf 837755303000948874)) (node (lf 139650796044462) (lf 1144034160575987784) (lf 139650796044462) (lf 139650796044462)) (node (lf 15369789603) (lf 7231817308207136849932) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7453223280784909303834) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 1008900880974020652) (lf 12013838499) (lf 12013838499)) (node (lf 5302181955) (lf 765696606900404250) (lf 5302181955) (lf 5302181955)) (node (lf 129757540335786) (lf 7674737324360576057356) (lf 129757540335786) (lf 129757540335786)) (node (lf 3318163) (lf 855771897110446112) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 6272640672762163413028) (lf 1335429)) (node (lf 1368103) (lf 17046683702) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023300) (lf 1103492972131467326) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503584176538181550126) (lf 7305586274501646270484) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 936839988938145830) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 6125039683181291503624) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 7674701299961603538964) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 112159514787912) (lf 909835988728627270) (lf 10403111059)) (node (lf 1414164371814629418) (lf 9371981919621785370682) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410684874907) (lf 8191264170624869285896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 1080949679992668188) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305052832) (lf 8855446081551400173658) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 7305649320498383061004) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 999900282681540634) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 12416491657) (lf 126456722931776) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 6051162634893771505672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762097385646) (lf 7674539170375017906196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 253969) (lf 15033491552) (lf 101166479114282) (lf 253969)) (node (lf 16040468655) (lf 112155286896694) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 8191093033839028895752) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130745) (lf 999880488116797460) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558232961156) (lf 1117015861950873696) (lf 8191237178713918963774) (lf 116558232961156)) (node (lf 855787295844155546) (lf 8486511185782886891584) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658228184424664121374) (lf 7305577262904345001996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 882787997316579350) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 7674611223571009454092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293515) (lf 7674584212968361459744) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 891802893152731172) (lf 13221798021)) (node (lf 11745468587) (lf 125358016593996) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 7231790284410349322248) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 7010501419716539875348) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 927837190414745734) (lf 9060286518) (lf 101166881767472) (lf 927837190414745734)) (node (lf 132503030849709) (lf 1080983764853276726) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 7453250292487068925960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204243271902) (lf 7305631311597431685142) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 153933775536136) (lf 10469425180) (lf 7674737355146901635140) (lf 153933775536136)) (node (lf 96111964126363120197550110) (lf 1117004865827602504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556703776) (lf 7453160222693544607756) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260715) (lf 6125039693076896153626) (lf 3260715) (lf 3260715))) (node (node (lf 105563922071696) (lf 864785690750533676) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377182341) (lf 1103489670777962516) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860028488) (lf 999900281742016524) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3539285) (lf 8781442900588476366880) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 1080949679992307723) (lf 1071957877524906022) (lf 79174032212100)) (node (lf 103915728511147) (lf 136354072559706) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 7453160220494521352200) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1035930178205564986) (lf 8781560002974881234992) (lf 10805715081)) (node (lf 3959873587) (lf 8486367067296275890234) (lf 3959873587) (lf 3959873587)) (node (lf 1540295949250248726) (lf 7453340364479616499720) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 981886983751221386) (lf 954848888547098652) (lf 999913473465630800) (lf 981886983751221386)) (node (lf 175926223028256) (lf 1144037459110920264) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859779) (lf 8191048000041778364428) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 7453232287984164061210) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 8043735273822407524396) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 134700510019610) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941709) (lf 7674755338759085572108) (lf 1941709) (lf 1941709)) (node (lf 3473761) (lf 8191237162221244547104) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 891800694129475616) (lf 286725)) (node (lf 1315075282931302404) (lf 12482723894) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035941177349128326) (lf 909817292534661156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 8781587004781436207116) (lf 15906676941) (lf 15906676941))) (node (node (lf 614411) (lf 954857688331354156) (lf 8781505954281794551846) (lf 614411)) (node (lf 103915460059277) (lf 136354475212896) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 5903651732698609958920) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 792714905257377812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 105562176553024) (lf 909831590682116158) (lf 14027202705)) (node (lf 34638307680279) (lf 1008908577555415098) (lf 34638307680279) (lf 34638307680279)) (node (lf 16644833492) (lf 7305793433487435923464) (lf 16644833492) (lf 16644833492)) (node (lf 3326217) (lf 6494019608349008805910) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 1117019159478976584) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604255219359170596) (lf 7231844329804901122060) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162431) (lf 7674611231267590848538) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597575) (lf 3408241) (lf 828755800930730020) (lf 1597575)) (node (lf 11745419427) (lf 123157785346106) (lf 11745419427) (lf 11745419427)) (node (lf 12175202411205714526218) (lf 936859781019861066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203907735783) (lf 8781325800401094754324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479126669) (lf 1105992) (lf 7010555475006696325162) (lf 112710479126669)) (node (lf 4228259887) (lf 981886979388424246) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 7305631303900850290696) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 7674737328758622568468) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 136348770959432) (lf 936859785516154954) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 1008911876090298432) (lf 105016045559987) (lf 105016045559987)) (node (lf 999919527894007962) (lf 999873891047030792) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 101165136936982) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 8486421093999130017820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 9371981940512506298464) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 6494001588452941152268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 882790196339834906) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 882806693040783396) (lf 2483200005)) (node (lf 101166211170440) (lf 14227767368) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 7010393326728413020168) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 828750302298767380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647215) (lf 15435874315) (lf 7453367404769078444074) (lf 647215)) (node (lf 16040452263) (lf 131948912115766) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 7305658325498614562824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941693) (lf 7231817313704694988822) (lf 1941693) (lf 1941693))) (node (node (lf 253975) (lf 1080990363735162982) (lf 891817186803892286) (lf 253975)) (node (lf 12685107357) (lf 9150611986836148224064) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 8781316788803793485836) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326241) (lf 8781541974282720559126) (lf 3326241) (lf 3326241))) (node (node (lf 2214846493) (lf 11543314476) (lf 2214846493) (lf 2214846493)) (node (lf 46734412161093) (lf 1103490769484300296) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 7010555458514021908492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 7674593220167616217120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 10470088732) (lf 828755801064947750) (lf 581639)) (node (lf 12550758563) (lf 119860995244116) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 666607518621007880) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 6272640663966070390804) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 126453166161974) (lf 7305793455477668479024) (lf 5435957261)) (node (lf 11879686289) (lf 1035953265466703926) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 792708308187611144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 8781370837496880168982) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 8191291225207982391364) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 1080980466318344264) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709957996704) (lf 5903651734897633214476) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211569) (lf 7231844337501482516506) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839556) (lf 134702523662358) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040878283) (lf 855760901994168332) (lf 16040878283) (lf 16040878283)) (node (lf 3490135) (lf 936849888300892192) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 909815092638990368) (lf 548875)) (node (lf 15369281699) (lf 14227767350) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1103492970789290026) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574823) (lf 5903633724897170210836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 1035922481624170540) (lf 8191246172719034187814) (lf 1663115)) (node (lf 130304007577741) (lf 136354743648356) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 7010456377123196321800) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 891813891221798932) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1026926277217255488) (lf 1071961177267748926) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1116994970222919738) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 882780300735184904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 9371810766343270563868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 8265123241897275113548) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260036) (lf 8191075021639542636556) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 7453277323980437848090) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3539313) (lf 7453250307880231714852) (lf 1335443)) (node (lf 11879637157) (lf 139650460008506) (lf 11879637157) (lf 11879637157)) (node (lf 13893214411) (lf 114357061877840) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 6272586620770541846548) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 13691347020) (lf 7674638261661448142890) (lf 112711552835717)) (node (lf 7449468971) (lf 105557948629046) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 720650714149552136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783975) (lf 7674755343157132083220) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704425477) (lf 1008926172627337306) (lf 114361558171728) (lf 5704425477)) (node (lf 103916399583387) (lf 1144019866924679232) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620447) (lf 6051198665889813790732) (lf 8523620447) (lf 8523620447)) (node (lf 3244315) (lf 7674701301061115166742) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413179532) (lf 8855392004271011168284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 9150621013826612281444) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 747674510937079820) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 8191291202118238208026) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 7453340379872779288612) (lf 11074084997)) (node (lf 32438747504683) (lf 15435874376) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 630578721601978376) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192107217) (lf 7453205263087864905748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433745) (lf 17046683659) (lf 909820590197129258) (lf 1433745)) (node (lf 62126769446959) (lf 1026932871938015286) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 747672311913824264) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 8191048005539336503318) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237126) (lf 1144050654123114616) (lf 909831585313407038) (lf 1237126)) (node (lf 864795044787617948) (lf 9372062987713613070400) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139652943790286) (lf 6124994649384040972300) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211559) (lf 8781559988681230073878) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 123156845821996) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1103463281961631756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 792710507210866700) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244369) (lf 7453250305681208459296) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 864776894657298443) (lf 855785095410728998) (lf 1630343)) (node (lf 26941055131661) (lf 131955623329876) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 6124994647185017716744) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7453232284685629177876) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 139647037456438) (lf 882802290967740464) (lf 3288604689)) (node (lf 132503030833297) (lf 1144040757645852726) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295802005) (lf 909828288926007304) (lf 14295802005) (lf 14295802005)) (node (lf 3293443) (lf 7453223278585886048278) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 126454307012636) (lf 936857581124190278) (lf 120407060603027)) (node (lf 139650863194298) (lf 1035947767908483144) (lf 139650863194298) (lf 139650863194298)) (node (lf 15504023779) (lf 6493947545257412608012) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 720660609754202138) (lf 3326257) (lf 3326257))) (node (node (lf 6644097059) (lf 8265006130714777223212) (lf 6644097059) (lf 6644097059)) (node (lf 5302198343) (lf 1103492969447112726) (lf 5302198343) (lf 5302198343)) (node (lf 130857723248842) (lf 8191237151226128269324) (lf 130857723248842) (lf 130857723248842)) (node (lf 3490139) (lf 7453340377673756033056) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 8781587015776552484896) (lf 1106053)) (node (lf 15369281669) (lf 15435874358) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 134703731900490) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 6493929535256949604372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 442379) (lf 909818391173873702) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 7674539163777948139528) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 101165002719252) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 999906881764573252) (lf 10403094675)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 891787499989942280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 792716004769005590) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 1008892084880998428) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288670369) (lf 9372026965513663807564) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820014244) (lf 6493992581253686394892) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539315) (lf 828759099465662500) (lf 1089541)) (node (lf 12416508041) (lf 119859653066816) (lf 12416508041) (lf 12416508041)) (node (lf 13893198019) (lf 5534653800828964536328) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7231817312605183361044) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 14630469643) (lf 891813892698193962) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1026926274868150326) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 7231862342004387381256) (lf 132506252353741) (lf 132506252353741)) (node (lf 1693419988264583272) (lf 8191291198819703324692) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 1026943867054456843) (lf 7305793463174249873470) (lf 85771907383428)) (node (lf 102816351084699) (lf 9371900858127027437632) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 828743704692031500) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 7453367393773962166294) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 8855446047466539712540) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9150666050922397696102) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 7010528436916257636364) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195211) (lf 6272631663363885400096) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 7674728330355460833316) (lf 13221601413)) (node (lf 10994520700901422022666) (lf 116561923440716) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 6493920521460625080328) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990160) (lf 6272631656766815633428) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1433735) (lf 105562176487478) (lf 891813893100847152) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 1144030862041055286) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 7010528434717234380808) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388927) (lf 828750302432985110) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214764553) (lf 7084324429206577840156) (lf 8781587032269226901566) (lf 2214764553)) (node (lf 69823350956087) (lf 1026932871938015304) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818464) (lf 7010438364923710062604) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162411) (lf 999881587628425238) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 136350985551916) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 891789699885613068) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044900) (lf 891813890684928012) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391829) (lf 7674638256163890004000) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 1008892087498440732) (lf 936849888703545382) (lf 4899086345)) (node (lf 1351106279510458380) (lf 125358956118106) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7010528441314304147476) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 864793392365174842) (lf 7674755358550294872112) (lf 10805715085)) (node (lf 132504104607889) (lf 7527136375461634375738) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375923735) (lf 1071957875511640072) (lf 6375923735) (lf 6375923735)) (node (lf 3482023) (lf 6272640665065582018582) (lf 3482023) (lf 3482023))) (node (node (lf 981870491076804746) (lf 837755296490635292) (lf 1071965570348154950) (lf 981870491076804746)) (node (lf 1581121) (lf 1026943867054456904) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 7305604284502109274124) (lf 1892579) (lf 1892579)) (node (lf 3506487) (lf 6272640667264605274138) (lf 3506487) (lf 3506487))) (node (node (lf 15235063971) (lf 1116987273641525292) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 891797396467007514) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857051963562) (lf 8191246158425383026700) (lf 130857051963562) (lf 130857051963562)) (node (lf 3375457) (lf 7305793446681575456800) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 828753601907441700) (lf 1597573)) (node (lf 10846928735012479320070) (lf 105565599039546) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532530700077023240) (lf 1103490773510832196) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175194343) (lf 7453160227091591118868) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136398098442) (lf 12886007872) (lf 8781587019075087368230) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 864793387331960886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 6493974564656153624584) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7453367392674450538516) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 116557561364552) (lf 936857586492899398) (lf 12013723795)) (node (lf 1414164371814629402) (lf 9372062984415078187066) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489244874) (lf 909801898499457032) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 1116978477548503068) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194036617376) (lf 8486529214475047567450) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 7453223273088327909388) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 101165405372442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 12416589961) (lf 131954281152576) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 6124949611188743929864) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8191048004439824875540) (lf 1974385) (lf 1974385))) (node (node (lf 385035) (lf 15033171979) (lf 7305766430581369323562) (lf 385035)) (node (lf 11745452199) (lf 116553870278710) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 738665112659066888) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905708437688) (lf 5903651740395191353366) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954848892909928580) (lf 1144037459110920203) (lf 882809987549134910) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 8855446067257749012544) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7453376400973216923670) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 8855464061865049227292) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 675614718748180488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 8191120057635816423436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342667) (lf 738678306798600224) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3473791) (lf 7674755351953225105444) (lf 1105927)) (node (lf 102815948431523) (lf 126457528238156) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 7305577260705321746440) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506990543024) (lf 7305649324896429572116) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1187857) (lf 112159514787894) (lf 7305766433879904206896) (lf 1187857)) (node (lf 12953460911) (lf 1117012562409111606) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 8191120055436793167880) (lf 1744981) (lf 1744981)) (node (lf 140204243271870) (lf 7453205264187376533526) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 102265050841116) (lf 8191246189211708604484) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 981901273039798344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321425) (lf 7674521151578461880332) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 6272613645666841002010) (lf 3309867) (lf 3309867))) (node (node (lf 123156108116112) (lf 94562832269356) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276964839618) (lf 1103492969312894996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960227) (lf 101164465848332) (lf 16040960227) (lf 16040960227)) (node (lf 3359063) (lf 855785095008075808) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 11543085067) (lf 7231979452087373643814) (lf 1138699)) (node (lf 97318390292621) (lf 139652607492186) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7674521149379438624776) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7010555462912068419604) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1080966172666970123) (lf 8191291214212866113584) (lf 11879456905)) (node (lf 3691405347) (lf 9150449853951027707962) (lf 3691405347) (lf 3691405347)) (node (lf 1540295950055555094) (lf 7674701293364533772296) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1144000075715231772) (lf 1071971067906293840) (lf 1286173)) (node (lf 1441187619047604256) (lf 1035953265466703944) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859747) (lf 693631315408535564) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 6494019610548032061466) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 8855446056262632734764) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 792721503199559712) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941677) (lf 8191264172823892541452) (lf 1941677) (lf 1941677)) (node (lf 3490145) (lf 882793494874718240) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p37462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c064532b820e121406e5329820e4c9e24380dca64b49f404e497792ee0d5c4c0532385be0372990c2e101b94c7e15d8374a63b1914255531b81f606ba98cc7a90dfd20be417879f0f3a0e0a98bc17f03b94c5606487b70e2d4c4e1d4842aa4d349a4064531185564932987c10726191ede42387b6a61b023415b80dca61701840648715108a1bfc03c8007249d0bbe17780dca613040c0ef5307872e0772982c06d05720372981c41709514c0601c809ca5ff4a743ad52fd81d611dc37652f988de01841d492f8a5f7018497cc41107f54bde075847d0b3e1bb297ac7cb09554a8615592a0a5e703e432f471f8e3e0322978c6cd06c54bbe0648715108a1bfc03c51bf8aa646fa976d29d0f9d1bb620980610dd927ce38a80c893cf279c4f9835b13b9491e92382d8a49f493c11052e3a5c60322419c84d106619c2572c52b15c94bae02c8136a5d30c6c1ae52e7a53a1da2972c37905b149a69348222a5c71c6c3c6c81f0f194b863fa875ea5bf036c26347a790721e9a08ac11525594b763c792db8fea1cca93ed27d01914b6638b80c8a4bb0c6c064925d02c946fe06484af237e1c5296bc2bd0cad4b5694e870c84a30c6c12852d389a214ac28952d185760dc2967c08504a14b361aa837aa597216c3bec84d0ef94b2640f875ca58f1f4c3c88712a58b1d7c3fa8710a587022407c828b25194b0641f8796a57f1fd437746b78d6e212e360883d109a212a95ec85b0fd721343f5483f908220fa95dc71d0191479e3f3880110c11f5e42687d68eaf1d5c8f382d2a57307b4944d28924994ade0ec839ca56b1a8429786d2a33f17148cf52b385fa0d6c18f52b181ee4912957c48901b91eb607a87aca55b01ac0a552ab871a4752954c25324b7032492d8758a54f21143ab52a586ee0b62951c1ed0b460892950c0c924d2493294fc8390ea14a7641c8702a53715440e952998eca0b623bdc8590ef54a5e08292958aca0792937c75924de0b52949c04d23951c2e423870aa493492416a51a38ce21b048d18830a5231bf436951ad8d1246b2947d1951009494e338925310094a3602a80b2a517021403281ed24ee4a2612992878e9e4a164238758a4d349a43a8528383b20e82940c06524ed49fe0d881830192026c93ec715108a1c22933c0e504e60b523d6c089009602ca378c04b009a06b2373c74d0ea61b9c37886ff0f5e499a38cc71901911bb606487150e321b9c37686ff0f5a499e9338078a4f720e43d652798ea61fd43d7527783da08820a7c06b029d49d60cf81dc829b0374014814ca4e7026416992718e1649be4238766a4db023c935c48301b949a641c87188edb1bc43b6526780120fea922c089033e4912932c81f0e61495692a874ca4c721143a65261908e1cb292fc48d0a9d1ea642287a8a4bb1cb492dc8470e2d4966398881f0f7505e60458178a4af0dd415d83a0a4ab211437f525390b220c2928c6f10ea5493e3a980c90de21c720bec08b02f949360f6821e82fb04740be524b85a6492606492478eca211438a524580a602ca921c0cf06e94906277813c9057217c32586f78dee20aa91fc6fd0da148f624b8462a477022c0be47798c4e1b7a37dc6fb0ef148e60fd81fd0d0d48de91585549e8f3d1c77e859d1e8948d635586bf8d1e0c4c35f5233839a155a8d6c6fd235948c6053846aa45f05840c551ad8d2e1b4a379c6f3109646b2916c10503c5487e34684cd09c9215e06d854c8ab31b042ac921f10951bf642b86fd10932124360522ba4261fe2914c68f0d7d489e0fb80348df31ffc37c879b06f9489635186d2a44707441be47d98f261dc642c87708deb1f6437a884f909e1b02910c7d7243f21343fc521d8cde0c3a90dc4d10a2548660e7921786fa48563ca92138de6212c3605211892e195a35cc6890d71483e0a4830e906b20d4338520d8e72482e42087d8a4131aac36f47278df21c9a903c7d50fd321643f452058dea1dd418752038faa1f7e42c87de85c70bdc17180dca4031aa48ffc14909f547f61608268a3f7181c1eb8462a3f317f421a8462904b1b3c324885710b220928fbc555099320fc42087fa897f12fc06884c8a3eb1a3426684e2a3e7006c01883e0a3e307cc1408268a3df12442a351ed86ce0cea8f5c119026d46ee1da91baa3d30b543a691e7908a1d928f2c345067d478e0688546a3c30d2436451df81a2077a1ffc06f07fd477606a80d90069476e36088091082213a0fbc1f503ee1a1a8ecc06f09160ffa8ebc069020a01f28eac0fd03b9474e32b865f057a474624a80dca39f046c26e51cd8a5a15628e5c0fd239301a403e47f3908a1fca8e3c563238b121c26351c3872a470608182f8a37f21143e551bd857a18f28ddc08f091610f28d9c08f075e46ca8dcc485080301bc1d68400a36f158c243854aa36b01a4080807ca3671144241843ca36312141ff51af8d820dec425884d0f2946b634486c0a3570d3436451a986961b228d3c511234b1b043f491a390b221228d0c1f904d1467e34486b70b0e20f4403c84d100d09d613a919d8d821d8c4168850a337182c36451998b66461a8cbc83b232b216442b51938d121a6c35c5191824a05da8c7c6890d3a1ae28c6c4d509ae00d28c5c2d10c99462617e83530639461e0fc82bf04594616295918389a2144235ac6890d692e4e25184a71725) (ReplayFast.packedGroup 6 0x3e3c83690ad1e26020c0dd831b02220ac40f6830904b21d643af88470fea1e2439992e902ca0ddc0e5817f23aa3f521fac2a700fa278c38a8f851e1236ec04181bb02220c241fa902f047a42e21fac0e500ca01a40f482730086087c3a9874d0fea211438e86ef0e221d940648015013a0b541d183f5093643248d890ca8e2b0a9c04281ed0e2a3b2c6ae831b04b21d6c3ac8839108e1d2c3a887671e4209bc07281ed00ca08f4777804324ee0b5410485c31e991c5618481ed010a019415387151af209bc9444715861207b40428065054e0c6c38a49e3854e41a47be8eff1b5a02140dd831b022209bc12a875f0fea1ccc0b28183030a3f149498e6e91df182c231478f80964722395d021078708f483a407d809601a407a807c84430f0c110908321c23e848608cfd1e5a0194152808303da03ac0dc815502a63fbc74d80f70e551e1e364834903b91cae0cf924507d609ac8a682530eb2211c38b8767265a0b4c8a583770e0715940f0449981061e1a110c3c3044241b48348cc91efa3bfc042831b0376044424c816b02ca1cac38147318d961522395c17f010a0a9c07b872b0e620fac84a47318eb2211c38b89e28e570214044825904aa07ac135928d2041126618d8085054e1262381c1551f89184e29b853525c60d8a24cc731103e1d7412a815502a609ac7e292b11cdd08861e1808900ca0ac424c83091d963c4c63e8f09010606ec075831b03da09643ad87590ebe20e442387f50e061d4438b87410ece1e24399822101921664236872b0a1a1e3c7a588ef1dbe0de4972835f05a618fc30986cb04d609b47a78eef0c7a015406780b30a9605fc94d48ef837603dc477837703ba2a9e041817f033e05940878e1e91df0ac41af86cb0ac2152a3c7c0eb01924cb423e8f491e7e46e479b803f00f210647a6478b8aca131a395c08302d605a4085810f02fe387c029813689330ac40328499192a3e14765808503da05549268f6b0ea2054c41c8e3b0eb64ac4135825289330ac4032808311de02248568f0919ba05540758fcf01ee054c73c819f00a64ac405a860b07d61cac3c781e10aca118c277814087d715840ef43c38786126428683eb0f1641b48348cc91efa36b415380850636018407581bb007209bc12a87590ebe211c3fa87170ece1e2438880c9260202640bf81831f8a278c84a8aa706ee0fda553c2a706be0b5c365849b236e424a4f1c0eb00c20a9c4f1478b86124d1476543eb87861e2c1e18499010606ec1f5906d20d2332477f8dad054e0c6c075803904de09543ac875f108e1fd43c4871125d20d8c04c81550a6e0ddc0bf8fc5212a0fde2b081e087d706ec041806505620fac67290ad1e26372c18d81ed0222038401c82590eb61d6441c88470dd61d4438b8015044a03241d183f70b3211b44eed0f1080f01bc20343eb8562019404183eb11df0c6c0f6871584b21d6c41c875124990fae15881bb010614347848cdd1b7605540758fcf0f1e277485c8039219a0fac37086ab06290fae075853703760ac40aa8fcf00ca020c1f588ef0aca432c99684730e2a49a442284f70b321bfc8648079082e100c1d690c68f1f0ac40dd80830a1a0ddc3c790cd13bb15844ee85468f1f0ac403281bb010614dc1b0878f0fea1c744f1c53501910fae29b8ae48787420c8708fa1218233f47968de100ca0a9404181ed01d606e4088803904de094c945875b0eb21d7c2cc8839108e1fd437587030e2e1d9c388801500f2032416a809d07860fac24e9139228246e48a54499a69212643c5cf7d1f1e35e47c280650562020413792b889334d2404181bb268e06ec04182b1093242b4789831b03da04443c3c16b0a4f4b2412c4499856201940dd808309320ddc29380eb267e278c6dd815500723f3c39589dd153e1b2c1b0878b0f0e20e442287030ea21d9403c822305b2172c8674a9f8ac215324eec06508da124424a92692192168c868472da3be1532395c5231421149e0dd808319ba31f418d92e902224b740b54499856206ec041852709321cac99f89e3022205547e7856103c207940bf80d102ce153439686cb108e1e241b0472b99ba312c18d826f153e27741a2833c89330ac403281bb01060de44f18111154e33746dd8fcf01d600e42b081e103ca05fc082816721961cbc396872b1072211c42287030e2e1c2403c80c90932026a553c2b100ca06ec041831b25b5278e158806501063c246ae831b249a09bc94382548a4f2a9c2938ab526962b7416889e30bfe17d433d86e0a69718843715349a6923df41848ecaa693020c0dd9345268f41b48348eff1b5a0a9c18d811104de05ac12a92c9a5921cc29a2c1bb0106019415883091e2631f47848d5d01d60c6c0f6803904de09643ad87590ebe20e442387f50e061c5c3b3871100f2032416a82d3013202740e5846d0c7e127421f8edf1e924d0e08284c2a6831fd43c7533f856201940dd92e9267e493296dd24d02d64b6c3a9533f8ea220e43c545278a4e2b8633e86e0954f148c55a8ae106aa2a9c19e83410d8e1a0c2fa533da0ea4cee1848f208f7f1e443df5339908a1caa99bc08101ca09cc0218098a66b20e4423874b0ea21d9c10482212667170c16a52bf802a4afc3a9525ba4b609628dac0512369491e0648645248d4cc613980e524954cbe0328220a65b03cc23980c88e37)) (q (ReplayFast.packedGroup 6 0x1c5403e8ca8a3e3167c8f892808e2b032497b80f30e2a346c67780f7071a4a529a3c2c90db94bde07b80c904aa1c545e5875918c24cfc65d8055268e09ac05b8cef087e0a445e580f7071a079456e8d1b25ee4d260a78c7ca5ef154403282a3010a06e42b08d1d08e620043e592f709594d1e1488055179603dc0f6926f25ee346c3648add268b0a4c05b533f83da0a8c136804704a61d6c3a58206a66b0e941fd533195ba02d2996c0db06d94cae22f80b6a64b30046c5931784de4a6a989c2c90e57124c06e429983da1cac04283c30eae09bc6cf429585321b1c14a53118bfe0a5a981d2b1033e09ac3ab837703b949be151926f04a54c06236861101ba0b2480852ff8ea2403a97ec7cb09510a4602a80f70522068c05952fb8db6153297bc6471a3d4ba62fe86c8a5cb1b6c1648372a5c700bc10d52dd97de2b747a44c1585920372395c37d182a485212ac2551f8a1cac6648eff82ae39bc08a81551dfd4b6e37d8670a57303ec22e80b6a12f106c84b51fb80a6050409b80b3017600bc07d91fb04351cae12a8fc501de0a8c03e8dad04de060c605872a93e709bc151808513e6001c3ab52a38bfe0a6a605c04303d61d9e04c92c504a50f0e042826d03d61d5a12ac0c90ece36b41a88c0b2042095473783c32282332212ad07506a236b4605902101ca09bc151838d022a08f477f8cc9037200e495180cf020a424c84b836d062e106c12a92ff00f14a8e01c806301ca09bc151808503ba07940bf80990e1a1c24388929d10021db403c82d5093a15948494c0b81ca09bc0e28c0b010a07ac94dd2170ead4a363ce837ca5170ecc1d88686a51301541498461016d4a1e0de88008ecf1d9c6648c0d22821d64737514182a6053c77f4767819230348a08e6f0ece41d284cc2930d9142263a5875a8ecf01a407b8089054608f4810909704da07ac023909904a61d6c942874b0ece082416a858301e642248da9092a4ff061492252778ffe1552939c2a524d30394021827313e5493e08284c0a19311241f7c7c710610056032821f24a21c1495d846d00f200541f783a3219149362b08565219a11cc86550c987fe43223acc0530eb11e2612c92850f11491608783f4a3fb4a7c10f51f1a4f20fea309c1c30c251d5e151875693e70204939485981024cc242ac0812649214e032924e90a30194934484d81c649fa423c08725f9211615292f68dcf019c37343f5855a0fd2128c08504a12106076930290730a9c9724837810e4c4a41ac067254520b6037932a904711c497d482181024c0240fc2ab251501e603080788b131a2c2c441658106059210fc065043d0276040809c84af021412b4253810a094a0b3c08302cd05ae041816a87f7019c1fd409981020262213c087084d05a60418168844b0194112422380ca088a212c087084910a604384288137020404d409f8102027a274c68d09d1139e34684e689cb1a342724259810a0962215c08708551aee34486ba89c71a342714255810a09522c2c68b0b09161e34585869037210441a48139082204a3f1c8410fc51dd642087748e4b21043924809908220221d5c84d07551f0e42687c28ec321343b046eb90721baa3a5c8390e951c8641c8720900321144f947b5908a206a3cfc8450f691e763cf879c8f0b1e7c3c2473d8f3e1cf2394c79f0e511ffe40087fe8fdf20043f747e790021f9a3edc8010fb51f1e40087c68f6720043d9473b90021cea3e2c82d0f891ec641687b0901720b440546ef90b21bba407c859101d1e463c8882290331e4440c47d38f221f4a3fac7f51041205e3fa88168e8b207c3a246e9908e1ba23d2c8470f491d2642387488d832154360483190a61b023d0c8510d8119c641b86708ddf20c433843ab8f420eaa00ac6ef00291bae37580148dd31ba400a51ef863606ec156835ca3d7019498850838362420a8ecc08d23f947562b091eea38f01648f551b7811a47c28d8c105238d10f6047843c8177022405d40b7811202da2c8c6910b2146660369198845b01b41164269811a09a28d0c08d234102d604480b48167022405940b9811202e22c7c6910b1d165e34885968b271a442c945958d221652278c69309e14646045919082ef022c0bb4175811605d20bdc08b02f5100e0378402880b01bc202519b876a47628c3c0512395453e0369186a283012c3acc19f0eb1426632186472132424c863c2c9255d1d5e3ab8252a12b181c36450838106043c0c08164829701ac0a5801b0216278a572c57d00691d8e416876295bb117c3644ab58d92181c10d475981ee022405a80b303ba1d643058349052d278e07b808907ea05fc05a80b303ba182c3afc3490d9219d42fa475981ee022405a80b30c161d4e14886c88193053c064475180ca1d6c99a87588e9b1d340c181811a7d1d366c581851c9d1c7611e8d9e8e2f0a9c077837905a5149e12987590ebe211c3fa87670e220b4c04c8377262d0fe6137826d1b3d0fd604281bb0636149c0b242218692466a064c22107ea420c87090c11e5a441c7d0871d1fde06e404183f901de03221fcc26d047a413a064c1ed054a0194034825325161d642cc88470e2e03241fc846d080a450238ec7151bc21c74827823d220d1c76152808303da09bc1298759108e1d9c3ad88390e960394021928b05aa08242e1914e8e2b012c8e543f587ea) (q (ReplayFast.packedGroup 6 0x153a74fc41b219d2fe60a781531e1115b603e8bf9254e127624e8bf901de3a7c2b690fd022a05547a6811500a603ec24b8f3704d602cc05b81a525b93cde0f682a304a6207c937875b0b32167c2e5929d1e7e01e48dc803f1e6d127694480f700fa4b2424e92a6a5ff0bf490ec31f23f71dec424449da51203dc9648e9f019212742b64bef875a0ffa24ec1b101be07b403290fd00a604540aa8bef1e92127477792ff04d647ec0d293011e6e00fc7a680df019e0a8c20d8647243a01e2980c4ef027a00bc10d858d0d914bfe0f6926f0c8e3d3297ac03307c5487637f921d0e094b261488f6aa51301f45fc9289254f3254952c1571c7604540aa8ecaa5132fe474f80c90ada4a2400d8053255a055c0aa8e1e893b0a8c042826d007a094c937875b250a4a7496c849d00f14a2687e8115251205547a65289822a06c407781ed00ca0a8c042808902aa3d2420d864724de09ac05b843f0ea611b423884751e7e4b247a751e98d1e1b2287ec15702aa053c70f4bf980fa0a445fc8c951ed61d6471d90f1829e054c7655099854a167432191e9265d3a7e12a8f7c95bb16742cf90fd262643c23a9c80125e91846164863c8adb0a4412a80c90ada184406780f501f6346c08a8c7d0222014c07781b103da0194151808515ba4aec40092e10eda1cfc129825904d609b418b875319760db41bb91fb05b205fc32281d31a42154c9524add822a31f408881b103da0a8c23984751a3a348436d875386ea0dcc18b8343067e2f7c181817f026d18460648255052215b49538bcb00a603bc0d881ed00ca0a8c04292891a36184495d92e104a609ac05980b7034a2b72308d2891a36045463e81111796014c3088cbb0ea606945e590991d3d184623681ed00ca0a8c042826d103e094c93785990eb618fc3088d21059218f436d8d1d08fa34448dc8d09080e01241d186eaa5132f2c029808903da0194151808525ee4aec40092e10f96094c135826d016602dc65d81a5087e1b249448d091a3e191c20a84aaa5ef11b423884751a223484964c06f18294a9e02991c8984f157c2a383ff076e14922b6cc2701ea15b2952c6db1a3948763b692a520bd37fe9a3836c984f1e3c2b6cc6102a24d2214ccd210b3a347a148c25503da02140648351053203ac148932505220a6412a80c90ada033c08280eb03da0a8c61391271bb209bc01c825324de1d6c970929d0e2201e42518820984f487407581ed054602141a8838d022a417c38486ff1bfe09bc01c88210eae49bc03c84a306fa309c90a4dff83da01946fe8d5d03720444600808504b21d74942926525b20594239817f07ee37fa90ec1ed05464b246ec826f243a4a9c12952c983da0a8c1c6905f243a34fc0a9929b829e357290ec6ff0e1203ac1378039104202649378079030a128c757505f83da4a9c60bc25918030c5c1b6456d85220a6412a80c90ada03ac0f682a30a4e37640f68065010a0e3408a81e51aba06e42b285611bfa37fc23992bb24a22f260a4821e8adb09540f682990192149c148856d1bb1149e07582a3010a09bc01c85268adb0e340f281dd035a0d1c1b7836d062a0b241d5c6ab0ac21b72148c29901d6095406482911802393c60b80cf01f6402c08a8edf022206e40f68065054602141d5826b04da3eec8fd817f20be096418b837506da0ddc2b692bb0eda2f2416c505f8eba4a1493292d902ca11cc23a8317201a40446f5c6db06e90eae0f6806505460214129875724de4a141bb864525b20eac1b94c178522032412a82991802393c08a8edf00a6300c04480eb182e05fc0d28deb04d63a7e97480b69bd704440dc81ed00ca0a8c042881f04a61d5c937875d250a0ddc93292d902ca4c0418b80d706d9305e0298c0301d607b415180b30ea609ac7dd8253007a4bfa600c153029e3b7a5efc165259209625e4c647201d1d4e8fd829385261d4a40ad00b0adb11d41d5c47320221b6c8064291853203ac12a81ed010a032407b83ab260603dc07581ed00ca0a8c0428e9102a63c8460b933f20960154148881503ca15442b28561224e44a436481bd08e60a4c9448801016e15b4889481580aa0a4407b808506ee1d5c364826b016e181c97192ac902307dc10d456d8f9610fc42043ab81ee03ac03282a3010a0e340f281dd033e068c1d5814f102201542b6481181ee00ec0a98bef0aca15847a48f4b0d9206f423992891e6e1c6420b8715a53a01e22b6c0f717be387c2b28eaf0d924d1421f8bdf0aa206e42b08eb10d9211cc23088011d3e1f2c42043ab81ee0e340ee819f03da0a8c1d586ff254e094c1368e6102a615b21d5c0f7071a07740cf81e50aca03ac1a88715021e00ec0a980791792105c1d5826d0adb053c77743ab83da01941518085103e094c937875b0b964a7c375821f0ada0fb435386450b4a204440a83ab0df648725e4d33f20bd1c5607581ed1cc23abc136803d103e49bc03c85990c8a105c2088eb51d3e3a94249840087f31b243478314853309540f6808501920d4438a82991802362c13780e525350a6614c80f301ca312c6fe91b51bd637640f682a3047a0fe46cf825300921d6c3a582090b06380214cc1ed010a0d4414c8c4b17924c5a14cc35101fa4bdc14c934d809e472297bc0fd03da0a8c11e92ab07f205fc12992e10e22472401b804d013234fc99f8d9e8e2b) (ReplayFast.packedGroup 6 0x167c0de8ce48e9b032412a80ff0e9a425e02691c8a097060c375474da59208ec07f82ab047e1e3c3a6904a9cdf095415581ed0192040c84b90e91cdd470e15d82f89fab04441848613093139be08181ed1faa3254737817f248a0e3c94a4e6f9cde33ba7ead2c902063f540bf823f25360aec1c7878f26d53f56081823f1fa9425e064810304aa0aac0f6909721d34a4c64a90e903ba05fc0cf8c4b0dd632ec11c8ceea1d30e3c67e878986361e24874504b9bb21bac82550978192095484b8cef0192095484b8f990192095484b937b24fe4d9c15d838f06e606b4363834d2386188432b527fa4fe03229bdc1031fab49fc7ea9366a4ff040c3c75097a12e450611f8c94a12f0e5c77f810303da08fc0ee81e502fe491415d814f18fa06e42b08d1d08e6305a827cde10dd6413a7e2c3f524fe043c3758d3e9dff346c11f9126981b180c17c425584aa33246068eff1f89424e1dc83b70d0d303612a8cc9019230340769093020641d4810c3972529303683a80c902060e5c6069295212539be1cb8702981b095466480c9228239bc6068dad072e040c0ee817f204200e413880990e1a4a7484b8078981b3034765cecb2561497604282ad24b9496e04282ad0636496a9bcd255265d4dde14686c8a6eb09ac2cc881e87f30e5c1fc4c0182fe30029b9d28b07c10e561ca86c8829707b40a5537183461b229b7c485080d4cae147932aa6db37640718fe4a6d706b41a3836ca6d33f940789126a6cf441c0f6934ea6cb08fc922ccfd248a31829b1cc61030232a29b0c62b0db94d7e2678510a6bb0e2c0bf81831f9e040c0ee535b8cf648a29acc23f21714d5e2398800a6ab0aec1b64f4d88363d329a9c3910d914d3e9a78dd8a4ff367c93f8e60a1130af484453518bfa17d29a7d27f1d214d2631a86dc97bf31f46778115267e318418b810f17bd4d1e0c186eb047232ea998d331051a02ca9a2c5710b1d4cfe15d838b06d94cf62fc93338c4217ca992c1b103723b7a60bc2ab03da021403292bb25c2305a98bc1bd22514c0e0f6930183720444600cc0117bd4bee9648c94a5bb0e5c7cc52c9847e3e6294dd10703da47461fa810f1d2143f603580dca1f706ec0d88feea1f3036c26050f78caa1b22874c377072e47bc08a933ca1b30694364508985f241b630186c8a04308e4810503f863606ec0b24fd5871e077212ac25520e93eae15d93289e2707ac129908904113b2e146828f0d913a0e31e85770be9372e31180dc84ab08fc064c0c904aa4362672c47d10a530463c88754981701ac8634add80620ffa12ac0c904aa42e24eed28b07c90fb624a83ec8ecf12442034759854a167432186188e3b0b248e846118922101224ec5710be9126e2bb85bc852317e42fa425581923e6412a81ed054a1274137825325c21c44072808500ca032414881b103063eac95d8759013e01146779113236a449c24d926e893b03247cc80c9093a37622b6c3ad0a4f12441ff43ed8db61842064c0c90ada149c83690ad07da3f5438e90fd19c91c766e5906d05563e3c7ea818301c61bac11e903e8dd709c460543eda15a07b47c780830556372c608838d0e3a339407080390ece3a0c08a8f13037204441f6817f03421d641358271207e016498090e921f60aac20c80790dfe498c82f928101a6035c0678adc87db07b4155806503c207742b28561019e034487b90f920be11cc37f871910a601e4375859907da0e8c4ee476782a6053c7894759807203843b3471d871a42b41558dcb01fa08f495581e5207e05fc1388c0b01ce159487b45278ada032412a82a50a4e1c747c28d7903da1d6471d81151d964a6c0aa8c94a53703bc7c281ed054a35e41378253047a3dd402187511f591d66077818700821d6238ec71d25364a9e0ab81551cf23c2608a8f08a5370a940f6929b00723eaa94dc1571a7e04540aa8d5c980f12145f7471d81de1c746dd8cdd030608f46038043205d3806223809a980f0a9411e90cf205e07a413980990e1a1c443a5929f0eda0824999932e8e3b06c404180ef054a01940f6929b006e0014603871d1c01301e94d803703da03bc1528151180e312c630826f030601141298d0925c213bc388813d013e00c421f83e0980f001401b81ed0362020c07782a500ca1c7638e826f03060114129928525b203bc13781ed054a094c9708711013e302c937849b08921f143d0823d180d4a6e0f682a51f56312c94d82a503da3eac0a88d3f009a044438ec71d03da06c407782a507860ddc0e58bdf23920c5c866c0cf06d938066258c7d008204546304df39be6167c7004fab81de060c3acc26f0ecd149e12a82a50ada03243ac8f851af23dac0f6826f01ca094c3ad92e1253a1c448668c95007201e4410926f0946149c0828faaa19b08f49558f7502fe302a3acc255054a01942b680c9052236ec7e780e50eb233749538e9f871a020c0dc92971b7600e486590cd10021bfc74f8078a49b0f943038466a19b11b4926847508e6434497d90cca54f053c784475981ca0a9411e92ab205e05fc0f482730086026438687110e964a7c3b68209265e0b542e190ce84ab3df412a90688adb01f42b68ce50eb243f47ea5289890a0ffa87ec15702aa3a0c08a8f128eb330440a787591e26054c741456d80fa15b46078cdd17f239e408a8f090eb205547e74f378a4a)))) (q (q (ReplayFast.packedGroup 6 0x43c18d83f504b205fc3ad92c30e963eec103826b0166006c9564299853240847cc90210c263764958819f00a60a3c14681410e9b1a4c3644613a0421d346ec8613220e278c94a4613811201ac15d838f181643f47d581dd03ca12d40d1837305f21b7414783f98ce61b221afd2b1051e0a341fc42999bfa30a40a78f4902a63b2c757414b81924bec0a5811304aa032414c835f0c2633bc08980df212d184e06f823f1952038c6258053265608fc5e590d926610d7e15581ed17be08fc06f91c900964db214cc14b022603249b48299047e03c468d414b82960d7c309414b86be3e641af811301be0954064814b0aca1e3c1c781e48f1f33bc8eb804b26cd0d7e06491410296044c06f90210191052e08980c9029603c477f414b819221040a581130192184c06f823f072e346c07392751895052e064884102260954064814b19de037c3c7881482970d7c0878397017a037c15581ed0296077415d8c0090830a647f24815a24e039c6ec4613a52633ba1afc23f18c10a6611f8ca88297037c0f6839703ba05fc9b241138532052c08992a51ed5044e0a5829904aa0324553811306be184c08a93250576041c155881502aa3c847a5838b20be305c384846d090211f47a78f3f0ca620b417c84c3011209ac21f88211ab9205699282bb020e0aac0f68085201a3f941c58c1719ca11b4240882d202200b4329840726ea0be2309c115090e0aec992881502aa3c841c58c170c261b6c7a7847f184e3cfa40acc0d0abe121c2a686db202211fc613900086bf032412a82990296044c553835f022a43ec08382ab03da019474d831b24b6096423692e10e2220540aa8f4b090211f47a78f3f057a194c41680890986357421f80390306026a40ac31b055607b403280851dbe3f54806435f8296032412a829902260d7c553475d893618f21b1c57f15c90d7e08a848721f60aac0f68e9b063609643ae92650f1a0d8c2af86130d960d7c0e581690e6314342a346138abe1266243854c86c707b4155831b04b21d743c68edf02220c2424c83630a1a157c398411382262a9c309811505764c9442081551e42348440a4841857621045f64613954e045408982bb055607b49928613181a055440a8f20981b0aec5f6cfe5102b0e2c60b46138576184c0aa8f21181a0e2c36d83728c2711b499282bb1dbe20540888fe507160dc42a783171839044e0898aa68b5316a42d786868227045487d82ab03da01940428e9b0636496c0898d210222055418484990c264032089c1ed05563a6c18d82590eba499487d806524b614a47488eb102aa072c5f683f502d2044c8d34eb183da0aac18d82590eba1e342368edf02220c2424c83630a1a1b2c2a74e9b9fde05547964e91855607b4032831b24b60964236875d24ca1e348f7835f06121b2c76f854f0a1a05ac0b48525021605fc0c184d30272014c6ae4c1d8a1a1262553c14f0dd52106805847320191bae3758edf02ae387a375c15302aa393a0a5c29904aa0aac064814b21e238ec96e8f99020607740bf819f047235e43758f748f1307b4155831b04b21d6c94f88408297032412a829902960aac0f68789154e307408a8f209cdf194417c4c1d82060e3c0ee817f05764c02553c14b071e0aec155810303ba05fc0cf8115260630723c4c1030f122a9c0ee817f220e07b41fa810b02224ab47904aa782060aac0ee817f033e2a9c15581ed07ea044408a8c1d9aba1bac11c8eee981b3d2423a8f4e8f130aac0f683970f12441a0a5c1031cde052c15d838f03ba07941b98c1d26d5052e737814b220e30344f1c1ed13c64d3a737c14b19770e5c606c1032529052e08182ab0296303415d838f03ca0dcc60e8dd90072417c37f8079224e106c8954c1d8e9a0aec04490fd08da150c98b82bb182d1d363a68f20981b052c0f69107269e052c88389e303da040c0ee817f23a1278e0f682ab063609643ae878d03760ddc1ae933b1d224ab4087801b13c51d360a98e908297040c1cb814b03ca0aec155814f0e9a3d2470f803b20be1bfc7a680788e9b06e40a98eaf0ac2305c2398eb082970aac0f6814b0e9a3a6c6f08185154f08e4827474d82064c1c0bf82391f89052e1cb81030e9a006c0a58e9b02a64ab4796414b855607b418d81bb04b21d6c3ae81dd253e4994420814b154d1d361cb8103055607b4032874d1976307498381a30d920a3c60680b699770aac0f68065063606ec92d825908da1d6c3ae929f24ca210465d4d219e9211cc7a54cbb8112077406e806b154d210618491ea8e9b040c04282bd03ba07940d185510e9a452c60e915108ea1584364914d051e06f405b8801087e11843e5884122711d360dd925b13c6043c75784751d690a6612a82ab03da0324737874d192a32a45ef8cef192a0a641558cbb036243a467e904b0716347c0838bcb055607b4042932b248a214c2ce90891a4149165e5846d21123484240847f1a3a309c68850898576041c329937705f10a666778d1b21d233f4155829901f2412a14cc2ab197606c414c904ba68e312a14cc38b17960aac0f68065010a022497b92d925764a14928825304d602cc05b81a521120a649974cbb80a60164625904b197543a6874811518f943a60f682ab063609643ae878d02220c241fa81cb23dd2f7e65481b118c24d8c0a88bdf248933968079001201a) (q (ReplayFast.packedGroup 6 0xa400c81370112058418d8e771a7209bc73f4e67871a0e5c44c8029003204dc044808d01163b0c0b0939d1cee34cc1398e669cef4e4c9c288b89ccf4e3c73b8e57061208c47334ec39ada3b0c7bf8f81061209cc7bb82311ee13d6e135808f003202340158d85a0724e1c7b94d6790d600a400c813726ee0224045891b1b0a4e7c7ad8d4902a2359a6c2c029003204dc48d80d301120c6c0b08d8506ea0e2c1c288b91b064e6a7adc26f04e2061c7b082391eb54e7e044808b1a5609bc1388e31047238aa716c089011638b49b1539d811202346d981851ce9371e138826d1b8d4e6e06a808f011a022c29285230d0215342fb86db073940e6044808b04e209b46b74d9b9b3609bc81c5399811e022425b84669b07023c04585410a45246e046891b1b06060c0c28e429b07246c044808d1a6606046c1539783b206aa80ed0291dd20c2480e5395899e13929c2c08f01164e129c7d38f27220e3470d539390d604b445a53919c1a34a40c18e0ea71f385418d8e0ca71b0bf43b8920f8d52483a9c5c6a9029204b427d920309c94e26044808b03553dce044808d011635a47b8826f1ee54e1e0a5821aa70b134c2924e2d9c5a0c247068ebf030e3522716c08901163d7471681871ad54e0e3d086f70c911d7e047808d0bfe1d7a9c0c60505354d963d0880b0b09246e044808d011635b47af81871c5d236e48d88f306aa236a48dc35306b6246a420c4771081487617e921ca667023c0469332a6c702240458e49a6ca36169b18e49030a36129bfc77d0ee54816902885ca6cb4d947b251a5899e3d8e8d285129ae302240458f631ae2061c719521d82c248729bec4c708cd4dee1a99216a6ef00a49565375830e06046bd536d8dee1e829b5c6f509c54da6310865aa6cf1a2435b53659c6a061c6b953638302060c69c535d80ae02da9acc1ff04021a1a9a7c52b268f1fac3fc8556a67f3f141a680b4898b041c262533b810e11e440053318562070c38c532b8d3e1b42993c4570d914c9629091b2a633040c06e531789de1594282530789261012981c2b704f64c060f98268a5f70aec1c7836ca1bf0e5c1c690dea5ef174c2e78b84a5db17242e685c517014b7602e89dca59f491406e808b067d4b2622184411a754b0e344884b231d4b0616891aea57b3a7c8c752a7a57a144a334c5f70bfa10f2188c10501ee3502185c30b0cd20c42952c26d259d4a6e01c844301354a562878424a4eb09bc93a527f80b204f293ac099258a4b3a938c641170949be0dc811102c944e60219138a4b74bb42555245811a0b0406e51d18bfa17c28a8c123247545360f58271259d452e15181eb04da094a8a0c47f0b360fea89cc44304e6027416ad27105a944ae32282d8a20f047495643b589160ed287dc33505820db2878c33523b143a614790d981f202da868c0b1035d161e2b58586901f203c40246ef8ad61bba867c52f21974ad42ab90b98ffe21820a0c11702e904ee0a0801b02754226340858ea0d307442ab505f86aa413e36087850641412e1608372a0430b0c8db50118d1e3a42806c0fb09890ed61da8406a0171a347fcc6f509c93fbe3468fe58dea47d27eac6f509d10f9e300865e87bf0f7c00f83e69f9f1e8437b864c9f8b03ec05b4f09875e0f82226c52d0aad0fbe1f7844c8de71bcc41e8f089f77134c2784fa386aa0c827ccc081010a09da7bac17103593d3e17986589e9b1a042c8858f00ba0ec41f04f4b87ae16527a4c26323c93cfe2b885ee9e5b07641cd4f2182e21482789c57500693c2634b86b89dff0bcc1d04eef83a21572767c5750ae600d2765c4970ab93ad625283ef08953ac6269851e85df19f428f42dd85ba0bba316c3450d9118ae316862b01ba3a6c25e85669d5f188436e4e9fa5820df274dc1d701b93a462fc86c884ef0b4413b4e4f8ec61e026fec4350a3d362e26885149abb0d441be4d218cea17ba672c2630be1312e39e86c0985315c42c84c278d36173c35b4c1d8d16212260bc7c70d1620c2607c84b0d713036172839898171b6419d4c03810602040e7818c9803121c25e80dc97f3133c28a4bed85820cd41ba4bdf80ca1ebc93d92510e3200349974bcb810e11ec4004ae5811203dc06e4aa780ae02d24f1caa70372278a553caa71d8a07047d14aa7837e06ec0e18ece93c706f40dd8f3090830ea4209881587f64c6403c429989220a6428c81d70a8d1e3e08293268eb73c5c2098f108dd7061c04c4651807e03ac20c80788c2715dc2f7435d854e0de495d934106b9127602580b487eb022c2a1854101ba008c0bb435f8c1611a214cc51923210956320859b0c31052e2fd849c819305d40bc81250a3d01ce13681eb24dd0056064807320d24d6466e8015254e3f3a089c0db0985005685c935919ba044c00a8c0f01c23b2c6dd401582263c249ac8cdd1f0a044c1af8dbb00720e5c081808300ca303c0dc81110296005486082bb1d3e4d740ee81e50566068486886c90ca20be4867826b01321c3494e856500f2106c8654015856200520a5c1e9047240ba00ac3090029044e9ac8cdd17f239e2039c0c904aa044c06f814b01d203b403980e10532402c6c58fe5055607b41fa80532656300c1558239201e3eec86c80b3016a09ac22e8f130b063fe21facf6b0dd6393c1fa8fef255a4cfc00d811f23ca0cfc1a380b287eb) (ReplayFast.packedGroup 6 0x349c656918109de343409b840b0696241a9ead3df06264f529efc06f02aa4064802841327bb052446e53d78d1e01ac89693d90d924f6c9eb8f251fd305547f453db819a07941a581dea7b3036406684c70c0613029ebc06919e54f56037806b1eae3d0c7718413120d46060358069214732048518caca2eb0c4c0f250a382a23192850ccf31e4a054c74a508fa2ea4284847859b214545d68c091730b3a45d28c0c59f0b4646029e8c06f22414f0e36990d1a4ee2182709c37b11c31e7443148bd869a434244fc17103511d6e3ad889f03a222f244fc6ab0d7e227a46bc8e103a2235a3adc75b019a1aac35f81e501b201bc0368069193a32bc6558ca70b3e384c47293d3098d384e35580cd0d7e07943ad806900d605246354925a7864802491c06f00da01ac0aa81571c2638742cf8e24920f248c0e889068eb71d6c282491182aa055c710475b819a1aac35f81e501b201bc03593d1098e4f4c492875b1272244447281d102923b942098edc8eb7249406c80cd0982131c037806b0eb64f541f98f44a7ab249406681e502aa01bc1f990068eb703340f2806f082610643ad81551fee13bc487c1531c991d6e20c84130b8e01bc036806b1e863b747a38f350ca61b6c1eb875b1e560de44874925819a0794037806d00d6248c48388dd124a07440a48ed11dca167c76e53d380de01b431385bea7a303340f2806b27a64f44491890711ba07440a48ee0a7a701ac7a9815520294f4606681e500de01ac2098f41279f055480153cd86ce4f2e1a1839ca79313ec90184e2a78f01bc03693c58ade16f29e1c7df0fed4f062f585ed0b6d4efe1528852a77b1b9c99753bb8fb20df29dcc123023206a29dbc34506754ed60f493b385664cba9d8c4a9275f1c543e753ad8926101a9d5c5770bed4ea606881e4a74f18c49d2c5770b6d116622c9275875e10f2399c10f030a059a28cc5192475059618d826f0e660594002801124e91cce399926525c21c3c128800701314e8e05993a1868e1b229cfc50f02d54bc60e182b525e149d61519274a73b018c0e092baa7370ef43434225855608929ccc12125594e5e0cc8140a71f1e4430c4dc79b8e18629c3c19b02814e069058796a6f3076c25c8566a6c73a6c2b348b192da04b4535486790ce04b4458414d80d60532999c3430d914ade31392998d5e1b72926c6990d69162636392b689c319ac2708588a1671b1c0d581a900a602da810c571029640842f750ad886a11a27cec56f0b1d3c2e2e3856b0b0a11243e3880c9e1316442c7805d1e11387e04b8d858f421f142274d71869a182c058829a925f0d5c1be492d80ae02ea494c8091051246e047808d0295222e357862f0dbd21ee9bc8078827304e443d890125862352443d0bd1bbe09bc86e487b86b221d6494922890e31f54432c7df09f504e69bb8899125e2f2c832887110ca023c01480190116140409c8887099a04b40a4938b1c1a387c294850f0a46222a438c35917964ddc48d808f005a0064046814b10f6140443a887107ca05241e58f1c92370d647858bcb26ee246c2868161011600a400c8501027235c42b28561125a3e7249ac08f011200b400c924d08c924b606580192392023c016808d0116052c6c2801507ca052449a491b86b23c2c5e585011b0a246a494c0d501a6023c046867b0d5a1aac73f491ba6ee022401480190272246c4968929012e04b40a48d2892374ddc069808f0116360c29183750ac2246a853c12d243d41966e188cc925f370c49788cc8ef31abc3bc4db584e636d281cc2f3206b17e432f4d598d8e3562272c12909c93b3625186489d8f15ac34591a29ab30dd41cc49358112022c6ac8929123a143c6348ecd082e3b1a497c359126a14a48179029125d40be047808b0a4535668178d5f08823562817c443088a3ce249ac359113224d4814c6ab245124d61ac937701aa034c1ba854d12693c2e069802b045a25063569228926b02340458f9d22160c6c0a48f0a925f2504497852f1269250629585371281409625292369eef48ac2ab46f58dea487a7b9c6c70be93616047808d0296022401680190bfa36127b8c5f926653d861e685849eb718043644ec382c24b4a73fc5f50bee17e431e4e778a8e1b8a716c60d0da1370e3448db7a42620f48c9475f8c3e19621acc313119a0d643af92c31101303e3448c0e9b37180c9cc4d8587ca11a248dc91b26c60c6c7164d678692022404682ed27012276044808b03590d661ac889c97970d2c044808b272d0d6618988cd26ee0224046808b1ace0d2c9c48397071a361444c8ec306964e241cb838d1b0a034c047808900fe02340158d9b17960d646db82731aa20c246d24db79e0e0c248324359845a08dc1ac4bcb8112023485382731b6d0d662cc81bb06b20d6c5e58dbb1aa236cc6e08c4100c6211c0758db90b66370c3218e769797166413980431e0e334c85890ad00c6038442090ab0b6642cc5e58e770dfe175403c4e7788f6399e30d8dc78fea4aea6cdc34b27120e5c1c68d8506ee034c0478089011a00ac6cd9029203a3ba46ca902f204a06ec1ac822d046e018c07290330b3232c4423902d0b6640d43218bcb2531366e047808d04d6006401593869b0b09ac0478089003202340158f5b0636371c9c38d9a9acf09ac9bb808f003202340158d67072e0e344358e671b0a))) (q (ReplayFast.packedGroup 6 0x1e3443b4bbd819a008c00b819d280202ca49ec5bf02ae14d23c6c5531dcd1d6e0c3875a8dd302140f686e88eb7038c04d45bf80d201bc2df8d130eb614d40358c7b021a33b45e38027002e05240a88147194e158468a8473127a1b243c6860b0c120f8c9f1478d88e601b40378069198e035c0668bbd0f1a0a9415882b319c6437c7378d188f1b342c036806f00d2331c06b805f004a1c6c38c92650f1a4a7c8f58cdb04d20c5c2f285e31a2234649cf92f119260cd467d4d0b80de01a4042808719b617946884bbd81ae03340378069002e039c0798c4919c602dc301839705f124f6036806f00d2331c06b80cd00be00941c981dd03460d1c1a68c4904d2020407392a119b516fe3ad806900de01ac63d85350aca16fa426c3d7211213c23adc06900de14d4676806900de01ac63d80cd0a1605448ba8ca68b7f0544653453581b2035c066806f00da01ac034805f0046005c01285bf127a4f743ad943109824f6421f8bbd285a341c63d8cc718be0704a018ca70d924f3c6858137189205fc1a3819b0102038c022809b04d2324c3848cdb02224ce415581670a6a2132a18c93d27ba4f8e0378069285e4f8c683542fa81a343c2048d24a7c7344c20a8d168eb74f7449e806f00d24f8c3ad8ceca7c74f7449e806f00d22ef4a178d0718be4f8c68b53cf9a164f3a9f1c06900de1054689943127c61b22a18c5f901b203342fe84c2a81b103ca064bbd80d2008c00b8693027a2ef2a17c5bf127a4f74a16c4f7283301ac034941198f24fce2058c82a7c750bc9f1834b0a020c529eed3dd08325064a1693f30aca5042a17c023002e04daa07c1551e3d4fce9f993dd08325064037940f184a500c803540fa7ba1064a0c940ea85b4f7420c8417283201bc8b753f3a7ba106420b941900de01ac7a2916f28524fcaa15c273013950a62b293d8a7bb506449e806f27ba3cee79d915ca7bb01bc49e941900d63cd460f93dd27b20554a018ff6a7bb01bc49e941900d63cd42b293dca84f18047ce542582aa3cf2a0cc413081a16fc49e806b09ee3cf249ec93d2831508e0358069036e0704635541980d250642df806b09ee508662884131c49507e2078c66a83301bc0349419127a248e753892318bd50760f4821ea837183c2d25419a83624f403780690aca01ac62f94191c39506e49e893918aa01bc0358e1d00d2317c36493db2833055472654178c160be2685c023002e342aa0ac1ed10a5504e155914ca5030aac940541180de401ca07c06b00de05547a24c5581b2033422d8c55098550061a28174a7f7181436443f1854a07a413983f0a79f033400b93fa87e3215404e83f10e1a4a7c997515f86da33ea685c34d026d24e601380170d261a441f245bf9dce16fc03780691272342c2af8d151a4e102c49e8d0c9a1716fc49c915f1a164f3c2048069127a343a9e7c5bf1272457c68580691a49342e034840f081624f4685515f927216fc03780691a26457c20a893d1a0d457e49c806900de345a49ccee71272103420c841700de457c2af9172a2bf01bc035916d1e8215849e749398b7e24e47734f3b883645825eed1670aca3ff249ec4ef27c524e60118017248201bc03589390822457c79a856127b924e649c91671e7215840aa8ffa9273157c2b28f3b02aa3ff23adccf5081633aa2dfc06f00d21d6c62f85bf1d4e248e20d8eaa8b7f1d6ca07806f1d5203640668eab0abe1b9c49e84c70b9a16fc49c475ba81e0364066875b082210342098bdd1d723af42af84c727b2500449c89230d911d6e0348c651dce01a42af875b18c5503e2a88ee6a81b102c685540b8ff61c940ae54098ade1642a03c083109950163db874ea8074f6c364492392464f6c729540181b216fe61d854c8b7716fc33d85baa7ff03340f24bdd804e005c349869107ca2f727aec1b31eb94ff678e81551fc14fee0d280b2a7f343dc12450d7a16e09bc86b53f5a7ea3da40c28d88a7eb061c0c08d76a7bb05547fb490f80de01ac4878edca7a710d42f7531583d24efa773c6e70a15315601380170c0618041f14c3b8d5e4f4a483d315084923761a3837091af0ea42124895912a315461a818318a5225644a8c3b030a321a44ac187030230e2438c06f00d233b42078cf48eb701bc0348c67081e317a373c8d727ba225446b88dd019a07943ad89070dcd139e35484cd10e2139a373c0ed01b201bc036806b1dc63b9476e8ed10a9a11c42cf86e7102a3b9c99748158026001c40a4ee785660ac477386db1db1225646b88dd019a07940358069112a241c63548958292225246bc8dd019a07943ad93f527e24fdc0a488d6a7ef01bc03580691906103c63d53f580de01ac20d84111e8a4fce0aa9006a7e301bc0348caf081e329a44fc347113d4fbe300858ea7db15ac2c253e586920bb41d053d580d601a49f253d18d424a4246ec8dd06261d6c034922927aa4f449f4c411081e349a46ec8dd02924fa29f5c6090d914fa603586bf06263c949eac0d927a9209634f860f10494f56355854c8eb703643ad854d27a94f9672393e518b201ac03493e782a231d29f2c06b1c8e01a465053e38046005c09e4e479c8e05540ab8e189c8f391c0a98ed6a7bf31fc0a88c62a7af054c79153d5819a4f5c8ba850527ae4f7c034868f27aa348c9f0d3d90d914f7e03780690046005c9ed93d51a2a) (q (ReplayFast.packedGroup 6 0x1df48c448a7802e229aa01c2150b2d500610a8590a7ff17ac37153fb8d561b827f2c68d07823f929fbc2e90cbd4fce1ad92b327e34b2c36853b181da4ec20b2c2a702c949760dd925c8eaf02143ab53e98d3e506a785c3c91e1544ae079912aa6630194998425588fe09524f9c0e513e52fa624b8be8977b02245de45358bfe14d29f1c04328551ba603286e8a7c3104ca0650218d8e40829cfc1bd273d4bde2e292f69c03039c70053dd85764c629c5c4cd27151bae02086ea84a30ab4128483981de20e29edc477106d20d615788348f1b11bc3c641ef81f207ba3adc0410eb5161e2e18586a7b30d5c912533f81f64cfa9ebc601185120860708820a3db0d0c8f64f3f8bf63cfa8bac2c122e9468615f91a0a7ab015410d53c7847e19729dec5a310294ece0b88522a5db05c492cc5210d0a0cfa8fec495058603728cec4a50aa93e668ce8f98a32f19fc19c51818d364d9a86fc1d90acd422691485b90b6e12445f782310b2539f60e282cb0741305e73e88a90bf223242fd88c3010e02042518c1708953dee35086ce9cfb17f44564e6f8d5a1afa72dc3670dbd333e34185bc98db15c42fd85908cd319a42f84c6b81f602e262ac26d0e2d205640a93bc844b07b41124baf8ba2172c2ea8bae97d310446854bc18b8617442e78b86977f2e0c9768b7e8a33049428c4bbd80d203d438e4ab583d20ac410f449d81ea127249cc06500ce3dea43bc4d30a4121c6343928b10cf15ec01a478d874e110421243cf86ea0dcc1a1833e8093012420a8583079d152e246851b0a9519c62fe857d086617ba2dfc34d27f5169e0f8822c8a6b098c14b44f58c1e1b4442e877510260c3433685a684ff39f462c823b1cb507be13f805f80ae02ca013c5a32765005e0358069004e16fc00b805f178231ac737908880bf103427a841300d62ad47378ee4802f017c00b806b004e16fc0f7840d0822104c27a93e11ea507be29a802700d601a40f78c37030e071402f8017025206bc3c68c7f27b201a40358bc10d9107be034802700d616fc844806900d621dca08405f804e16fc035806900be10349f9405f802e4f6c0358069004e16fc29a80d9019a017c6358c7903de31fc2608877087e114461b8c7d008211dc1d4875b0e121e7c21341ef804e4fda02fc06b0822104c7a984130d8a01ac737805e802f009c2df8535199e07bc00b44f580d624e45f441ef88261594035805f82ae3b9200bcccf0abe15940358069004e16fc29a8bc118d63204a118c550d92005c86f805f186d005e23e806b00d2033400b8877267e2ef463c843f08aa31a41d28c7d021e0604287842524b2059a02fc06b00d2009c6678bc10b7e315436485650abe3204a118c6b0aa214d4011804101c6061c641840b18f2017c135834d068a1bac43381750e1213ac6349339264a1ccc06bc50f18f9017e034802700d601b463785bf0b3e11f45e0887101ae033402f8c6d03d24c544298c7305664d4c17c86531909017e034802700d601b463785bf0b3e11f45df887100be08e463982a5277e13d4279871b10a20bfc0f786710e8a1bec0e98379061d315662a9418999f01ac0348027199e42269fb8c7e9e771c343a58208999f16fc0138ab580d610442098f52804f16fc55a840d0822104c01391690b7e333c55a85bf08261034013855f21112ad62df8ab5199f3cec2854ab5804e16fc034942f0abe13dc686840b1a4d231626784e2804f2ad443885bf0a6a333c0a98027232e01a44628c551956142c2b084f71a45231649c8153004e1b248cb81290a164f540348cab0abe13dc8c040279272009c00b83e5118a4f1c35e8508918b01b403491fd118a167c6658e6f193947f60348d251cde32ba8cbc5011e7713dc3734ccf82a214d260fc6cf232e1ae255ac53502a216fc2078411156a307c9f88939019a01a4013801727b6333c1f186c90c1202dc6274ccf927201a43648461189d307e55a85bf081e104449c806927c6333c6278f3b08c2076460f4ccf8b7e103c208893900d2009c00b83e3189e033400b8f3b016e07643048c1e997f1d3c9974ab58b7e104429a887100824f749eb8939004e005c01293e327fe4f6c1cb86c927d20f8c21f860b156a039c207841100da01a402f8ccf19ce47f465f53e981ce103c208806d00d2017c2c68ccf1a3e339c65f844323f94f8e20893f0a7bb4f8c9ee85bf12721b2420893db27e14f8e013801708ae17ec1f153dd8b7e10449ebc06927e2158427b93e8a3fb07a4152942b07e21c340a291fca7ab0e4c18a53cfa4561572978c55f0e614a8630f85baa36f146c0bb5175865246da86fc0830102021406b80690046009486f8c3918820cbc134834d02e9437e0418087019a01a400b8bbd267e115464a508989ee45aa43bc93910ed2f9e3ff855c978b0e0c2ae893d8ffe1e6a438c53502524f5403485bf00d621c463a8be7082239bc9eb487180d214d40a98bc502524f54737887119e121de62a80cd002e117443b490f82a63c7a43bd33f0d9116fe49e89390a6a16fc4878e6f10ed3cee066801703ba02cc05a846123c121de0a9806f00d621da49ec90f0b7e01bc49e8e6f1a153b9e16883829cdf50a42b294029a173cec20b841922dd309611c8590983f03349b881dc927b01bc49c8c250832307a487c535127a04a448785be90ef3d0420d8f448f1b) (ReplayFast.packedGroup 6 0x4782adbc055016d5676014959cab6b114c36455b382922abaad8c1710a4956be067837284830b1412055ad819e0aec16295a6877f0efca7f55ab875a100aad4ca990ba2294aad3c249269a090a5dbc5c7176d47fe29b91feab4b0aec1b955a386ae0deaad0c68b184d47fe26891feab230f34ac8559f86665542acec019027a22729ffc6a110ca1b3a272c4cd0d5205249ff84fb02be1f840d487d709c9566e47086d0a51b0d5c946944eab3313449ff52a78d4214dc26892a70d9d565e068854e8dfb0d5c37e9418ab2b0d5c96055938a52159aac8c3cb16b956361e6958cab1f150c371558d87962d4a315c62b0db953de1b594f70671562e25c84b101b956263458f76aa4b1a0426a94e890cf15e4433457b8af65492ac3c3d109e1479e350814927b221968f384fa9077219441d558586e60b2416285baab07180c23547618ec21e52ac0d2c7095155fe31392b70cb23eac32b557d8f3e1c22abdc0f30c8a0aa492455798c064e82abbc68b1b6d55d60e89216a7ff1aa40a493feaae713449ffd3ff0a2555c635084d10a6e4a9c369556f8d164b023d9c7b3101946169a391848ccf199c289556d83a255ae25293ceaad3216cab3c68b2425549e25392130ff2209c324860d2a4e51eaaadd2131eee1e54aad482f905e1932ab2c7fb0fc654e2a6fc2d12582484c1a8882729be4822ab1c2c324115586904849527f54ffe9ff84fa8e5701bc395555f80661372aaed2130f2a07447bb955b8a5235749fd555982e2541aaabc7e7106155562958556aaa7424c2035551835206acaa7c053027955360a4921f03a251f2aa5c52909f555262528eee898b131408380db05f142262b79088a91b1a34a465547924a1552aa2c6af0dbd550e9ff9184a47b108491e52118ff2216c9085541803a00bc09e52118d4214bc9085535a81254d4914553f8a520d449fd553daa3a54ee02b81acaa7313442959200aa6f0f1c9b5553580ba15bc1f083ad046216f2a99c273235d412e19f904b067554c6168864aaa5f183c325552d856e0ce2a95c0d10a9954a624b95278a521552a92c2290b79548e29486e0aa431804a04551f8c02165a1c1c1d1070547de29492b68d7347dc35c551d835206b407b80b6aa37007401983e0aa3301441225517842e165a27ac6a309e954562d193bea6fb022404780cb01aa4df2a89c08b00425412a88d4ff0671543e25284a714895436246848f28f5542e34e9366aa1317542e58a94aa0f0d1ca7d550586760cf404694feaa07022c046833caa03032c0f29388a9ff0c041818034a8d751aca7954fd86ce0e6aa7dc1a9035a03dc0f254f988d203ec26354f785861b7aa7ac5e90d0d53ce1b386e0a9e308c491454ef894a12845b85277906214bc93b54ed8dfa1b3a894c3471eb71a447ad4ddda252445c2228ddc9c27384c36854eb909246547bdc5371ef553a62de85b929cf124c1ff543b89a250eaa72c60707ae3e72a71c3c123e9538634886072741537e306864aa9bb14bca1b54db806a0c0443852338a5e48caa6cc8490d3e183c8ca9490a7ff1f8c3f6519786864ffc8cb54d780a602caa6ac3d729a7181c2c754d1839e155aa67c6050c5953361598852a99708d42dd54c98af61a1aa63c683067153161d794c380b60f8aa60c575041e1642a5fd19b0b7552f62978554a9770f0409484f0a973134ca5bc05d296b016427854b38c0250faa58c2cb295f0d5c8d754ad8c02195aa3bc69928ed52ae34686b6a953180c8f454a78d1a484aa52c7f50f5d528e09e81aea4231b3c9088554a9430f349b5549f80ba0f92a4ec4cf26d5526e0a489e4a93303dc05954978cfe1a0c2db549589ee350a8cbc367232d524e40b87ae9fab1a347ea54918a5e1b3a8cfc56b0d32467aa47c2f50cbd3c4e2cb859107b63c4a96bd2d70cbd52360e893cea9171a8c1ab852f25214dae346936aa9130d1c8f4548786ae4ad2a42c2f501b951d61a3817128e9520e25b856682bb1f74394815ca9031a3c999547f829251f63ee872902b14c8617a9320a8f71aac36e54798d1651de2e286b6a5db0d1c976539b87764e6aa3ac52128e719dc36454718cfa14821f7c09707dd51be1ab9216a49b171492652118c1a484235dc4830d7551b626d81730a4151ae33f91eca8d30f348fa5467899a0f349b554658a5e3dda946d28d10c550461d79410a32f465c37051a389a2468a906d20d243d1bd61a486f4a8c709f432d54618b9e174c528545f8d4214dc9484bb9811e2ee401a545d839a261a5dcc3af1771516e1a491e8a8b3045c09b54578d121a2c54743f181ca0fc2a2ac1cf06a64af2a29c35725792ee609b84f097672e2c5dc85c717655146174829ea89f1a8c1ab86d0a89b00c400f813ca89712dc32b544985ba196aa23c7db1019511635785c0a87f0ef4a1f54438b924932a20c105098d50fe1d7858ea7ff0d9c9ff543d8ade50caa1dc5370a21312e6258190a87315ac2e19364a86f1a7c30786cea86b1a3c31654338d5a16daa18ca3106ae282a903c4cf17f2481c271542f81e61d4a35dc48f0cb50dfe90a837e8993157426486ba96330d5458c50cb8a5e0d540e790caa85b0f2c8fa46f585ca0a7a377c68d0de91a9635286eea85712dc32f542980ba11aaa11c2190b293a667458e990d9a3a52a0dc6890d1a29c2a0cc60f2655504610a8594a81b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e241c2928b18521b546f583e3087e119c2f58d691aee06c40c181d30e824984385809b2cde001472b903f1cb935de7188e2f078638aa6b4c1870eb61c3c3a281d302a206d40d88ec492731b1c1ce86db2b2e17842924789838a59b40808051177208dc2b3856d047a03d4277960909d6140407f83770d264ccc364865f070a4a2c36a8deb18520f8c23385eb0c5e1e24b358d7b127235246b78d771ad235b40d984712ce159ae0c081511abe356c6b18d4f2cd6103c5df47899a7234a46958d310f1234ca6f5c033006237aa945c0d1019e565c31e8525281210ecaea83e29bd70c149454bb9acda040407f81c50ace0e841a1839f019e37acb36810101ea03fc0e284eb09de01442b396752cf20e841a183490d8e0e7cb0480cf00d21a4c5dc91d926b21b641ba4bb98be21a0c2bf8127177159e60e283a106860d24363839f0ace033c29295970db659de10085f2aceb07141d08343073e582406781792c2a0dd2b39c1511a6d59c604282a304da492ab37c1830086026ab36c051239126d61a685ff23d126264da81d1131159ae2cf9669933617444e05667809a04f2b32c0fd03c9598e00d91c897bf16749da8755103217625a1cbdf07f6003c0098852937726ec5a181cd131d26ee0e881cb137559063008f4e997f17ecb2046e98dd232fab30c6c70cbd597e2a08520acbb11bc255565b80ba086ab2cc6ab0ee21f7c187952309f5595e2fc8f4e82bb05742745655891a10f2b29c5fd23d124a625183c90c9224a42c2565181fa077ab27c4c7085e11a235dc6bb0c4617bab26c05d2bc9403622a900cac97168c2ce9122a40b1a8c9029224ac9317f49d0526b81160414935531d81e64c72977c06125dd591e2208048ac8b043c0d88166840309a410085eeac8704042af8c1e9c2f055c0aa8e169fb33f647e984f71da959062b885f0ac7f188432c563d8c4217c2a91c3512a4558ee0758078ac7315dc6724ee382a6055c77156378d42481495a4f218d0a0cea605c67f0cfa05c4790834718153fa67928fe919e5464e1a3833a89f3133427c483b9076464ab1ac40d22d158ce0a98151195d58c666185a319d958be17e8353061958b63108f3ea57f1814176865899cb17fc6724ab583d24afc55a512b855244aaaf1c5f92bc558ae058835ea8071824a014f4b8c0e3d2a29ac3450a694f8e07293e2a15b17f485646eb81c61baa1f8c06707e11d46152875086bb06d41ae50898d5a422216dc2eb05b603727fcc12d1ff115e62bc83feac531aac36e82c927f5589e10a9408ac4b1a4c28456238d5e18ec36f562180b60f82b0fc105255d510e0ed96189d3f3a7c35a484b8d12212ca21561d8732586e15e9318ac330da406e561786d21b7c15e8588ac2b15042b354fd868653f2b09c52d244917062f891a10b81036606c9611ac220f5c28456118c024d12b07c089011e11a2b06c08b011e1492af3c19d0d91575621a8524ab93022c04480cb2b91545e33e867f024d0f6e30083db2a2d544e1a380d306e6544a06cc6010d2246ac06c54b381ea02da99fc57307aa163a0b2c0e502c944a62cb85910ae60f8285bc0cb157531ce0ab815118e50366af380d92c1e180432f84bd096a196489494c10ae2574c312960d216d0366af395d52c1e44a430094c12966196432f8abb0ae2574c99f80d9020a163c8d995e509de05bc0d354b3a2521a4430095e723525404a5955d58c020f74a8b54b38c0215c42c7859107aa0f7410794b3114e00d427795d4ac1f0b8417a95e7225218042b885912966577c21c960d914e4e1406e55e7a252579ab05c5b10d0d58261a581d9035d581e1aa91aeac0b18049d0560382020922b00c4d309ae48eaae8d5d1006957fe06781e4abfb06bc0d5811724fd57ee02d813c963f2c7c5a740d9819a036426055f9806a05b4a8255f7894249da9f3c6252bd6196a723d04d1bbe09c485e4ca19c8e32849f38c58abeb0f5c23555e38c3e17c2a59d5df296642dc0f995e2abe74684a5f50a58116023419f50278c0216426dad0a51b6a409aaf8d103222e1b3488d55ef9e7e114478455e5811e57924edc35706aa276aaf6c353143956f60b795bcabd70adc15e85f0abcf579c9eb55e9856e09a2822d0d51ba609cc8224e01808a3802af3c6010ae23c24aef55e5875e00d2af1c0db04d152ce2b886010be217d431190b7a96610f21ddc3bb087942d685a8cd5081a42da1dfc6850d060efa58fcb1f06a62bcaaf0c35506f9577e2b886011e7e17d40f995d2a6df4dbc9d6865caba304cc0b695069577197cae88658955b2ab455d55dd86aa2a82aedc1210d0d57660678370abaf103c20d8cecabab05bca8e55d38bea189413452b980ae4ae2ae8c4890981307e24384c08d2f1a5c60f4aff858e08b255dcaff06b62aeaae7c3550da64b2c19053f186aa4fc41904b9786aa0c7257cc6b10d0d2ace57c835b15652ab61ab835515592e2e5c584a1172d57363ba885cab97046408d8686ab9307940d355c786ae2832a00c5710bfe5002ae2c3552831029605281aaab7f128c22555bd89b61482a08ca0906b6287a92cc34d0ae217fc13185f12b7a50440b8925925ca0cf2a08d5bf2821570e53084a114a1570625394ef16a556fe2ff8263069a02c410a829cab7b1a44adc541184c615c42ff85f50be2123ca08843cab770d9406e55b98bfe) (q (ReplayFast.packedGroup 6 0x5e2778016895b074c3a2876a884700bc09b4391805a0f8a12bc5fb0d9104c62b885fb0261093eae58136838f04440b34131abd64ca206bc34b0355011e9ac8268802f095c0718047038e054438a869301ae157c2b6814f01c602440e283770aa231fc63d8ca108e204c40da81b118ee31a41c2838b01160424639824f18fa110c3ad87130fa612a425680170c8a1c74642424fa64e123428d92748263010407181d30e824984385809b087e110c63e848d24ea143428d873318d1035e275825701c6011c0e380912c1201042a8837702a21c540e280810d26159c6038131190231ec65081b700ce11f40e987410e7e498438587f31002026406b8c69049e108c638853d18ee0ad41538c850ede12241c8453d866a0322211c2ad04de31dc1c5876e849f06dc24191b307221434639853d054e09bc3658c7717da31c206bcc8102be591499280d6826307142b38c0709d6095c0718047038e01042a883770e2a02048839325026206c40e987410e7e498438596452106026c04c842309be019c127880089bf34542878d108847108c68e847d1a21093e13583170542093c26f8cdf0a1e337226fc269005e4ab2098c0e3008e441c12b87150082071c1bb855109be32640db81d30e861c846d081308e2b055c12bc0e3008e071c4d885010e2a095c0e285670ada053c61447479d721044755425781c6011c0e381c51362140438a85670ada095a38ac1c50ace14a4048960906ee15444cf871518c61d1c628814912f51d1e2b68c5f08e2038c88392ad18a6042c0d881d30e821d1c93087d302ce12a4286843f0886318441dc48d24e91c5607185510072055438a869b038a06d48d689a12c2a2654268883a9363157c4d881b1036e36548838e3e9363038c02381c7012258244d88bb900720ddc2a8871583a61c543a14bb98abe31942758c0718be13dc628910718a621dc9928d9f132926c607180471362441c2af8bb91b262ee42099107180e35966bb8e249773441c6038bb89363301c0718047012258240e383770aa235940d881d30e7e1fcc6cb855f10ee3aa428091b31d4a11e44d84d9786ee038c0e38551008e35940d881d30e8249846d394210222059c28691b30abe365a6d3c37701c6071c2a880471aca06c40e9874124c2157c43b91b31b2e059c6d0c10b2559365e6cb841318ca367e2878c609b2f3af42878eb29363143c4d886f30a7935966038d649b2b06dc0d98e229aef3af427b8eaa9ad314340bb4d4fa6b24762169d2e705a5071e6a780e3008e071c48384ef180e35a488381871aee2ee65dc8c5e9aef35dc6c9cc5109ee31926bbc4131adb05547124d698306061c6b2cc531c72104c7204d4f8abe071a62dc1b51d890e461c886c908b643dc62bc1070985241e28087899b86294a0e3c0e3008e1a4c28084ef1b86071c3c485ff13ee025c2fe8b5c8f13038c02381c50ace15b42778183030e1e248838c2904af317ca0f8c62838f061c0e285670ada060c0bf80e301024ccc3648a530f12441c0bc850d0a36071c12b8c2907220e1462f8c6318c2315c62d806708e20ea422182a7120d30a60aa8911082238725dcc1551c3927060ba8859803624e23c4ce391c7a1044629431f85fa0c7a12bc257220e38ca3b7ce1718e6315a374ce0d02aa314a12bc1c51941011e0a78046821b02140418d6c808f0714b36810101ea13bcb0485670ada03fc1bb8551177208dc11e8047278e16ec08682570dd21dbc0d98f171e2a3c4477c859f081e49c23b7c0810ede3a1472c8e871cd23a0423881e90b3e53323b7c18702a2074c78b8f111dd63be43a1859f253e4ed2374cf1902a23a2212bc2570ede019415286e910b21e247564859830e05449398ef48f133aec732847110b11ba6152806501021e2423f86e910b23bc40a88e628f130a940328789030e05449398eec8f13397c753847510b11dbe3b787891cda054477e478985520204033847f10b21ba4811476f9e0a054473946e98552491a12bc5bb018a06cc3c486e9225619143b789c10fa6095c257840f1e0527062dd8e1d1e8e061c4e046e98366030c77886e91c411e260d980c31dea389c374c18724d1095e2d18645038e2702086c5bb021a1e2415286e904ae06cc6af8d651ac6191420785a317091e2669881511a9d095e12b847108fe381a374cd5b02a234f212bc2571a8a05446b142578b3e231c5a19315081e3682086cd531b9237346e88dcf1b4e06cc238840f0b360acc5a14047838a59b40808051177208f411b80f509de58242b3856d01fe0ddc349878918520e1436d86c92b2e2fb428d82950bfa095c2fc85fd07da16642fd83e307461bac0238d4d1b3e36546d08d971b2606cc0438d68808f011c6bb8d531b66369c08681eb05561ba26bbc3c31b7a36e46a88dbb1b4a11c40d9808726291bae69a8d2f078634ca12bc0cf0db60dd418b83770bf20fb42cc8d77030e054437582571dee49cc78346eb9dd227cc775425783d609c412b92c50dd535de0408e111c5635dc1e18271103e39a2715ce7b088639e2708ce111cae39d413989c89c2302046bb8271139135de7088e551cc6398472c81b31ad307b423793be9853014411e839d0d8e0d0c614817902ea146c233893980620f8a3c4c1c52cda04040288bb90ace08f427784eb01fe03d41bb85510d2624e499986c90cbe) (ReplayFast.packedGroup 6 0xdb204ac67f199d024e00c80cb2391008669785831a750056047808b0cfa1492008c011004205a404a859f129200542cf88e70d46250c345808f011a022c2f985f70d8e1a04341960d067e24c447e853706b64a4200ac94911ce1a8c069802b045a0354047808900fe0234045860d0c7a024c00a868308ee0f3c4768341122623f41ab8ef9188e323c66b81b101c60aaca0a409581a600ac11680d5011a022c6608c89012a18f40498683079e33144768341063623dc46a835712090256069802b045a023c6648477011230fc0458c89011a33040338cd10b3617cc2fb85ff0bfa1a0c447892b079e094404b809524ba33120b4c0d3005608b4047808d0d9605a43d58cc11992334423b83a90b360abc30e8943103a4cf493d89470ba20fea3d5c6cb011e00a4046859f1286239c95687ab029231c463e8c85055611dc1d4861d294a45020b4c1690b3e250c2cf88e7011e00a404692ad0f5605246388c7d08ee0ea463083fa8f5717447b8894684a3022c6448029022209420b4c02901a600ac116816904a34ab4637416981a600ac116808f19920ea423b8089187e022c644808d1982019c06a8111037213dc66686db198a0c6c0b485470a1a05ac39a87bf085505a62af856119963274073818324b9024e06a80d3011e023473f401180220d7cac28e6f119900461af802100ce023c044807f011a022c4719377122e23ac4f187ab18d230dc6388c8118fa143c23e83a908560ab4287831b0f7a1eec3df92e124ca1c7c9cf81690126004412848eba6ee245c06a88df270a2474475854d011a023c66e8089188200b400c83e50abe240466c48eb91be4e140478089005a0064045831b1872325447583e50abe3244480c46527c2240248ec8df01aa15349c2808f005a0064046808b07ca14942af868527c20d0447c47aba6ee245c2cc80890052023404584f7189a326466f831b055a24743d5928524c245349378cbd02fe06149758c64923b023c68e83a908ee022c64c8089189a019c06a80cb005a00641fd840b081e343469183e307ca10fc28084ef098e3194476804103ca501c6564917922e31dc27b8d00922f023c67e8089188e00b400c88eb0a020f942af93e119f21194480c445123923ae06a854c91c7238c1af88eb129d23b643a8ebc91d723b41ac891706ae23b49bb814918ed238e1af894f11da238c448891691c70d5c674489190ea220409c4875811a022c43a4881869230321acc08d01160d6443ac3430679137e6208cb104e6334a1afc6af0aee3892010c35f10ea022c649808d19b62f1c06980cb09be220435793a50db6189c67d802112960c6c3638901266618b448b82f911220b44671488189be2204b0688df81aa153a440c0d3011a022c33e8685274a220436d83ce9103022c649808d19b633ec1a0888089bf022c649808f09bd00860458c93011a336c010802d003233eca8288818636240243ac6ad24521ab473788750b32022c649808d19b6034c00c802b198e16f40f692810d061d3c94288811972086c13591e504a2457a440c08d19b607b40458c930112312406982712826094418b915e90eb00a49568c7b011a336c04482330462338c14a8cb904da0524440435f819600b401480192046249c43a835f11be0c4c9568c7b11c6329c0f28d9b07c5238e014801902a2490462f48df8052238c01485c3255a24cc475435f811231240478d11003200ac683844511be25142c18cb906be086a4a2c02911c74ab449988e291bf00a495688df1267052463d4927928a171c49344df8a46137c499502380524ab463d814911cd3c4e3038f129f171b1c31094632c793d9e019803106093c6635794c89e2300d40b995049e0b15c40188263060633940a591e5091e05cc21e4f038c120f74a114efd84c60d1429a829d01f202d2494c5d112513be61aa959b2bc13bde350814906ae0dec4ca87968b0f476c2c34ef5ab2229c2776c0fd26993af66b381389d671a3cb124ead891e147a754c51b0a8d3a9692985849d3f07a4744c2a5265d3a1e22e8aa69d0307ccb264e7b88864ec273cc69d1d3d39ce351835b247d39b62ff8e698aee17c2732c5f90c42195c6d986589cc341ec79383092219397e1b3956124120d0cb0e94fc9cbb15dc72ac62f0be11ade34586b69ba339bc35785770c5e37442f886df04560ca41b64e4186a646ba71fc693235538ce28b85469c6318bc2bb86af0b7138ae1b383989c4f05042924e258c5e16da711c01d25e9387602980ba9c2f4224a3d4e11892a586a706c62f28f5381e21a93b29ba31abc31785b89b9b154c0e94dbd8d8e06aa6d9d47b1f564822432c6a110ca1b4a6d3c4cd0d424ad429788648097012ca594da180aa3f126cfc35b05fa0c726cbc6092c4d36562ff8263067a0ce43418123236e17d26c9c5772bc5361e22a80531f89046e08b811b0a4120962e188249aef187c3094d758d8a06a2639c2b104452d0e2cf8b4298c349e49404c53810a020c7c54afd969a2bf41ad8ab898a311fc9de4c2981c201e25dcc4850809199e29691950fd2199c36749b1ac321b824d0c3c90b0926563ba87e30fe70c3c33784fc8ed7238449747438e8606140c08d868e8735d40c38f668e7f1cfc69e47419c6e060c725473f9c9a060c71c47339ca635140c18e408e43061c0c28f6e8e2b010c1398f3b27c5))) (q (ReplayFast.packedGroup 6 0xfee11b8d36804300841fd8cd11a790fee6388d43230e34ec0108d311a8a004407e80690b3e102c1d2847d07f61ebc93d92510f9e4a0469982c30bae34a487e961f091e350469f8c691a6a03cc323894e8baf31c4a4a4021a30e351c66c8d3b1a8a34c42ce8eed1a5e00845ef93b5082a1d546a088190aca175c359850a99b335143218c6e97bf34bc0108bde99af1064669c407075a34ea668d1cb003e539a667c0110b3e167469e93131a8d3336322942e99974ab408f95da9993055461a4cc787164b92662c1550a61330627b8530997b11cc8df4cb98db617ac79b4cb3981a34ba658c06901fe037264ec1b5054e200264cc47108de11cc23a8d3d1a7e350c6a3808f076a38443b28d34992b0a941558d35261e34ca647c4890db6157c2a64c7180d203f48c3856107d634ecb32834b191e325469e8d41074a11c42048d45002231c424a80dd05420b0c1638d3323e234c264ad643238a52a42854c8f8c2239bc2854c89881e3512642c3fb18fb167c6a24717838206f438b8d2898e703b403c4c71a30e34ec1d28d470392190469a823b0bb131be69a8c69847e34da632c0f30c8e12ba630c59f265d31460e48d448bb3166c69d802108164504a4985d89893466c69e4c47810a5052621cd3321f634aa620c0f3056610446284c3f84da207a61ec0111a8930e6321859d054a3044006932f271e1d52608c2a500ca371a606c23d1a6d21ee001800d10f51d96248806f1a8a0044319876501b92f36043846f26151d966a280fd186a16cc6988599179e2f3469c87651a5215b41848d3b18e649543284bcd89222f1e36d8a9e969311bc5a3d19b1a7d1d969569399023e16a2298d2ad1a510956608932e83931d94895859b081e0aa423881c907f61ebc3fa82548393003c32282a901e6103c2388067179a09543c887b50e3e1f2c25781c90a623dda3b2c2a90eca1ed412a4b199a6a0aa4079841118a234c458c8b1b846234da58ccd351a8a166c208864501e634bc01e80790e0a205c6e185da95fb11fc2f38d468e2f441c69544ad8e2e0de40da84ac95f70ca41a691d8956f0bd432f810104952aae58c8b4695532bf458e835315dd27ae5758b4906a62c6a4f3c9e7156e0d6c57d49e786ae0d5455449e595fa0d5c1aa8aaa93b7279c4ed89e506a627aa58fc5a704952ab65568b1e966f2cdc138826d1aa52cde6a6826f1dd525464a8812d13952c5e9fe8cea95af03b49d7894e93c7150c9b0413f80b604fa4a7c4412cb92346468829c92970ebc1f24949877610f47b38686928f04b44ba4945aace1fe248fc40d1ffd2416482855f123e14124a1c55f020a0e4c0f24931824605d2495c101212d249e1ab95dc92432b5c58b8353166d247e48286e7090e24c2489c5f92bd6189432c4905924217e432b861f0c46183432f92d7114e24149a289130a0224ac49385290d9e216c4a1891f2909250e26693ff0292559c561492b8dce2952493c69f0d462b12482c92b1209248645385f9124224ac8e985f9291d24862fc86570c3e1844490892727c224cc8b4840d1a4924ce20884091a1d249e2fc865f0cae187c3088921047e249c89784092231249e205840f2229248649088a70bf2195c31192d70cbe249c68b8d0b12565212498c5010a9924ae00c802d123620741f24927924217e432f823f224524860088904923b17ac233491782a231ea482c5f90cbe229c48249138bf21b9c32b86230a99241617a91d292033c241ef48fd82ae3a9a47dc01d00660f92373c5f91ee21884732947b0cae14a42af86e691e708b412248eda1724732475c08f011a0a42473c4a50ab90d06047808d01160d04342852491c7181c1eb960e8023370c00848d1803200ac46848df871a0d623b5c76b27b123562ff86c891a30ba410d48b98a5648da008c01101aa00b41ff48a384e209bc72c48918c0a0ba432c488f8c1646aa374c08f011a4eaa2eec0390bba30a440c87068c3b025c227413986920d0c09c40d39d0617ca008c01101a623321e7cfdf02aa3c6a0a6c1531d15034e1e7814d01a6187444883472711187601492ad01960064045813703ba01c4374815302ae3afa069c8a300524ab40a683cf01a6032c00c808b06da187409b81dd111e4e4c47188d11172054c762488f811e022403f808b111e34ac71d8e351c7238a40708039055a06d4209847725dd187606983cf06da228c01492ad029a022400c808b1122069c09e938511c6237c30e890511e60d4c0a48ec491470f3c45146e98dd238a245cc35506ae23520a6c3cf01a602240148019011605344489389034e0d1c09e836d270a238c46f88a311a2187645c8029255a235447d83570c3922e601492ad11320d5430e88b891c720749fd4891879e00b400c80cb03ca140494b893507c222ac435c4131a1505361e780cb03ba05321e7c0d3011a022c35f82510cfe1aac1e7414d81aa034c065886b272605349c2881d011e054c0ab8ee31dbe3b74287889090d70064014813710d60224014808b255a4e440a488989123104c490488f811a390c0aa8e14903b03549c285010a8d004648d80108f7b435c6eb473fa7ea1cfa26fc4df0f7a30f41368c428f7b09bc1388cb28f7715bc35685bd29e250223d5c4f7220918760a485371e610abe11e859084a30d644484011812600420b4c36705ca04e2071c0d30272) (q (ReplayFast.packedGroup 6 0x351c16191eb1a65088e3fa8d3d018e168c11143618856350c1c282bf1a66021406382b91a6a33740a78d2900c60b1469c81bf0e3e1efc41a92bb2682036c2eb8d2d06f206fc2a786cb02920d8241ac10b1a561fd469e850d0a364f6c69f45d7870a0afc6998085018e0ae469a8cdd029e34a403182c51a7206fc38f87bf01b610ac6a1810b1a561fd469e85610b5a151c69f850d27b50e160858d2b024a048c0178bcf106a0e142eb8c350fea34f46388b18906b32146a345d78fea175c69e4819892a2f1a2d6c48d1d510e162158d43029e34a401180291a82121c71c435d804600a406f8cdb01ba121c6a0416b810a021c66f8d32824f13dc69e410b8fea34f40a78d29292a2bfc1c28127029e057ca8b87f51a7a042c23b8d3f15fa16f2085c5ad1a8e0d7469c86db00522bfc69a88350046337440c80dd029e34a40dc808300c6031c08592d924c20dd418b816b0a1a565a1aecaff1a6a049c698814f1a520c241ae4aff8b5a351c0a78d29004600a415e8d4d103316b46a3814f1a521fd440c8d3c870b16b46a3814f1a521fd469e838510331254a4a442b8fea34f40a784f71a510e163fa8d3d029e34a40af85ad1a8e34d441a842b024e34c41848d391a6e525401480230062006c36d92e506ea0e14a7f8c95067d10ae69a835d1a7216b46a3814f1a521fd469e84f71a860fb4647903486bb20d466e85ad1a8e053c69481b901061fd469e8063018e008c0148aff25b24aec1ae87b7268213dc6998d43103203742f58d3f075210ac28695970a8e1b2c2b0836106f234b257fc7f51a7a053c6948023005238ea41accdd0b5a351c0938d31029e34a40dc87f51a7a031c08580db05920b0c69c8d3306120c6c667835d02d611f42868d430c6e153a2d6c1271a62053c69481b90fea34f406385a308fe16b441a8d3519ba2bfc1848e351a7120d62d680db0fea34f40938d31029e34a40dc810b056e0aec6998d3906360c2427b883515fe350c3a78cdb24c23504978816a8b5b16b40a78d2902922bfe3fa8d3d08fe053c69481b9018e020c0938d310b4621422d6c7f51a7a053c69480230052037c66d80dd1a82121ca4a4127805e049c2d68cdd1a6a1bb615c822c8b5b049c2d6814f1a5206e404187f51a7a031c57f8d471a6e08dc6a28c350b361bb257fc127005e2bfa2d6c7f51a7a00bc23f8aff1a8d0fde36d9596824f049c6a2435d8fea34f40a78d29010606e408580c709ee350c03192bb26824b64930903f063647bc0bf835d06ee0fdc696412782be1fd469e814f1a52008c0148127058e16b471dc46d08e238e666480dc8b5b053c3fa815f024e0b1c2d68599029e34a40dc80830fea34f40638d37046e1bb461a4127aa2e525c2db8681024d38d615d82c11a6a34cc66e8c4687f70fec6984e299a7249146994add829e34a401180291f56041c69c9305061234c23fac03108062b742488d43029e34a423681c1090a350466d80c7091634fc04380630e3e1f4c95d87f50926351c068801b0b32472461a8d4508361904257852f0c353896b1d8007043d31466288d469c2b21ec4284dc7883635126a9cc711a61333e397929f03da3226184821e98a331446a248379a7e16641da481988da124c24a848f1a7a350c69f850f106d16b6011802901be336c06e84891a8104862d685b50d0d031e0178bcf0542031c6448d47045a2064694811f024216aa40cc0290542008c6448d47005e031c116863101ba18bc40c8d3d199e13dc6a1854d0ac2157c6388108999f008411b96731a5933266a08311020232e66648d2c9033031c40c8c891a8d206601888189913031c1548cce990b08b42d5c5ab2c15031e69882ab1a660ac469c8c89066a32141598d47018e350c64ac6db1972136c2a740c79a620aac69982b31a8e17ac69f82b11a72322419a8d2b062e32140118c951a82031c085850f273e1cd43df842b08520ea466c92c8991334c41528d3500520a8464282b11a72008c06e82ab1a6600bc8ec82eb06d9321669882b11a720a846a983750566351c2478d3f092634f41d484951a86008c64a8d41055634cc1588d39018e042c18b83351a564e7c397927b191232126a9c2b30c6a351a64ac2b31a8e122464a4cbd8dae53d2411c6dd0cf617ba3d2c1b7197914ce2ce82b3265e1d543e987910a65009601785310b3200941148d30804b1e940158025104602140438d331a7e0adc2458d4d9962037461a8b4782063342411c2b308ea336c0f388528f4b00ac01281c1036606fc6a18d2d1a7212449ee47a38b3216cc4118d3c87470a940108d2d01de124c0d980650f4a166420383b50c220e8c1d68d3f1a8634ec99d92c90f4601246a247a5854a03bc0f4932f0e9e49443d28d4d1a8611cc9ce8087168d3536249919b0ada0ffc69f8d3b0746591c6a24d1d857a4aba685cd33010a09b49244cfd803e472266dc0ed01e2336a671c653098d337e2f58d3e99bb03bc0758cdb9a5a008461a4cd997de34f223dc47f08f62d1c69e4cd182aa34b2667cd3518e308cc69b4c6982aa34a2628c06f0022037492282a1058a0aec6998d311a6a07b4667932f0eaa1e443ac4533856611b424884850916186c6a18d411a7e106c0768bcd0a6612ba5efc0ed25dd20662d993ac8f5f040c87e45d988de0e9c21343a59a760e942ec45d7846a314469a40218042) (ReplayFast.packedGroup 6 0x351400880dd0592031c69c4163818a34f415f81c91a7e351c0628d3d090a01bc1508225248a34cc0368d3103da03a401282a500464a043a78755250a1edc3c882590c320c5c31f84c3087e10a4286816302d50a860e48d3f010e031469e848501d201bc012806d1a620a9466e8361188e0a847144361818a34f415fc59917710a86074802500da34c41528cdd0046175c42842259a7212140e181b51a8634b430891b10ac61de42a641c9818a3122074c14f1a5211b40628d3d00de008461a847b1a8e03a46a1847308f2350469f926d076a0554314878b1a5903a623d8d47029e34a40628d3d004a008465c8765260d031601181c9018a4ab407441458046051429841c9804230d40128cdd00da34c41528c7d074635120a3c023028e14c2074c02500da34c41528021186a33746948d37039216646a283a3108e11f469f8d43197203a46a085630b5a250c0d683ea839334a4012806d1a620a9466e81c91a8e168c23f88c7029221420e4cd2901d23504012806d1a620a940108c351a8a12242cf88c7108e211469f8d431972158c2f58d332502498c37f86511a76114426040e9804a01b469882a5004230d466e841108e231f440a4073963234f2036c06d057e34cc1638d47004a33746a28643163601cc697406d80da03a46a0926d1a7e08940e48d3c844b03a46a0806d090a08920e4c0e91a8201b40e48d43090e089661e80dc839303a46a0806d1a8a00940108c35002203742448d470b360aa438b884681d301b401282cb1a8a004406e8385004230d46a2802519ba008c0e48d3d0b6612442458d471a8634fc11492ad01d20d820e4c025039218c46a340e9838234a2012c0251a6901ae22884c280d310446394025804a3512013ccc51a5900966a98025002216742cf8d471a7a0af43954025804230d4012806b00da01bc69480e91a6234f4209806911ca0c2469c8d37047234bc01e80790dfe009c1128d4680d334dc012806900de01b42dd8d3d00d634a4112ccc7292901a60108c3500da34c40378d3d01d2008c69c82b1074611c46628d371a8232ec696402580d2351c0088021186a0e940128d310b760acc150930d01ba34cc11282bb010a4a0469c929f07f6053c69481bf061211ec70a43fb804230d420c8d3b0ada11ec9988d42804b0e940348d470022008461a9305004a34f41178d2f01d20fea012c46d05720044011882d07fa35043758037004a4772375c021186a0ae4008882d1a82106c3208cdb18e61c1438388170fa6176c25786b30a67154428543a5874a354a1fdc021186a00f401188411a7e12346608d42874b01a46a38021186a0acc150930d1a66089494092630dfe0e9469e847f07450e960108c3519ae008461a8079007e334a150c2b30022008461a80db08da0a841d18d3d105a12442458d411a8634fc320841b179a14cc0de81c303da34ac69c8d33066a4c0c0f48d2e8747104c40a42a180420892034c011004230d401482bd1a82037466d846d0926123c24a8d3d1a7e350c97c808724f6210401e8d2f045e34c431a8021186a008c9988d39198a0dcc1c78d2c804331bc6068d450dd6351c00880690746350408083a5090a037469783fb1a8a190c1508cdd004234b42ce81e9265e426494f826d0ed234cc41c82c11a711bae6a2801100d20e8c6a08101074a121406e8cdd0596008469682c3059234e41bc8c0d0dd5175e1848530874b0e8c6a081011a8a00440108d2d00d234f42eb83a51a8e122406e82c705860b246988d331a724a0494f876918aa32ca1d2cd3d074635046a28643181a46d41d245d78202351400880690b3e166c6988d47058e4aba1d1c3fb004614c41528cdd1a8a008469681b3074634f4238840f16850e8e0108d2d0366351466e8b491a6e30e411e8d47074634ba2a3c3b709e110ae238840926690e1669a864719ba08b40f881f91a5e01cc69943618836018404382a908da333497792c9006e0eb48ee435d8ada371c69d83b5007e34fc6a28c711a6a191c56b4027a4c61ea401380132281089661a80e981d234b466e8d3519b6350465d8d36844717fc14f416ba47634aa085c1b72675031e0df814f1a5100a60838d1c80472f3c3fa8d3d021634ac0918125004611fc23e847708e2351c6a18d3f1a82179c34386d50abe152a011c3611a6210ac6a187f51a7a008c66d8cdd06ba350469a80db0abe2b7415e82b70a8e351c69985a3044a501441a40238fea34f40a78d2906c234c42158d43021634ac0118029018e06cc0df8d2d1a7200842b08819186a351c0b5878f1a82310469a9319071e4ea20b5c561019e036c54f854706d205bc0f140c786c234c43fa8d3d044634e406382bb05820b2469a8d331a8e02140f69514818f031c0b583851a8d031e1b08d31044634e43fa8d3d18fa0d84698810b1a56053c6948063018e00bc62388531a6607a419a90f121f634bc981826b06ee492c69a42238fea34f40a78d2906c234c418482231a8e05ac63e80c706c22144698422384460d8469887f51a7a031c2d18851070b1fd469e83611a62168c306842b1a86042c69580230052021404388c71a6634fc246851b01ba565c2f6944484470d84698842b1a86042c69587f51a7a036c1118085010e34cc69f82c30a36351c2a785ed0b465114463422386c234c40a78d2900c6031c38c929f0446)))) (q (q (ReplayFast.packedGroup 6 0x205e40b8b371aa12cbe08181e496373d9c849420384ce080a58cc05b09de47cc09e4aff8a5e562257ecfc11df605546614add858a08b256bc3532ae92776117865892df15ac7b047d98fb20c3241ac367106a53ca4a1c4a51f9d24762fd859691cb0d0c715483385fa20ca46ec471095519962b486651c5a17c243dc0c70d025752428c3552569211e0d781a7068e58022d8c2e300d90a461b182908b5716c42d592390609211616486db108a1b6c16484950a9e05c41ba48458356035c46e483989a610d471384f0816715c406386070b2e42b402a8283016520de35785430c721b7241ac39b0732384436f481980b651341f2481781222cdc77482731e0d2056048826f1b691fd601c8043008a32da3dfd09307fd1ed6162836c8f53033c0ee47a3805e00cca8d8f1307c91e46526878b948a0f34523476580b627723aac6ad2452140411b944d0aee53a212cc25904e609bc7db901d06f22ac239ac96f025a29b2395c0f701711c7e02b89dc8e2f1abc37047059bfe1b8237fcb0703a22bd2375c35306b62cba333c4830879194623c92948c5306ac02981a88c37016402a81ac8c3317fca2d45db8c0a1d322ebc11702ed02d607b80530169174e84984028a2714b49a385128b6714b433387f70aad158eae094ef17210a762fa829d091e116223ec5f90bfe0be2012c025175e11f42e985cd175911f65d7847d176114c62fe93d288fb16045d78bb688f700cc13482c30ce111b62bf80c688533b3c2c943fb8bfe098c1a2829c874b17e49eb805d26890e8e302821328a10e1631086de85db1814176865e86c318946e5435d87b213c218dc1cb242d0c4688690bd06363e7a16cc60b123a0a5215fc031003e04da150ca6f025a25c214cca67025a25a2142c08f091a037212cc25904de09c481d84472081096612c82732152111c8574259a056111c818403f807e373c6d1826d1b8108963638398843f3c8c749815319e107262978b9a82d70d2c796414785da0e620a2cbd31895049e302860b098503a60779248819b17fc13185f4818f10d49a840b3816603ec8fc40c581f602ca03ac3470e9901ce34691a480df11cc0e1880080db0d2c1ce400988e6039c221850f02ce1cd493287bf0e1e1094004809a807f00fc8588271208500fe139826f206500de15e865305f1009e0789356804b2efc97b8bc11711008e31e848f0be9008627b8eb6801f10bc003c5fd0c25000e0a78d29004230d46688003004a040c69a82a71a720aa46a3814f1a52001c69e84f71032350a003c003054634cc1548d47054a46646984003804a0334001800719320c42003c14f1a52008465c4003829e34a40118d43024e008c00180071a62003c012814f1a52008461a81551a5a040c69a8d37071a56bc1188d2f0622037c030831528f635148cc86471a15008e0018025029e34a40108c3502aa34b40818d37019e0e341b683110ac24b940f08d47163255648ea8d3c801f008461a814f1a5234dc01280cf02aa34b41c6836d02060c440dc81c11a56350c19992e5001e01cc6a3400f804a0c440a78d290382350c0dc8d2b004230d45e7835d05320482003c14f1a52001c69781e900461bfc931821f1a6e000c01280df004230d40308155028a34b4400838d001d008e0038d2f004230d401e814f1a52009406881551a5a0c440b1806919b234ea003c14f1a5200940668021186a008c0aa8d2d0622009c37f81631a76001c94f8037010a021c6998e811a7d00de0108c35004a037c03081470e31001e012814f1a52008461a81551a5a0c4401386ff02c634ec02e8bc9004230d40b18d3b004a0334065802303ce001c01a8069075a34f2013c003004230d40a78d291a6e0554696838d004a037c0308bcf24c6003c40081450372087c8f58d2b03ce34cc8789175050a1b22007c0850106310a001c14f1a5200940108c3500062d1c69a4003804a037c0108c3500c2053c6948d39037e000c38c929f10021bfc068800f1a76009c698830910a2389401f859900ea01a42008d3c804f053c6948d39037e008461a8061004a037c00188010dfe003c69d8027006e00f469781f1004a033c06680cb004230d4011822d0b3200d4af283ad1a7e34f44238d44804f053c6948d39037e008461a8061004a037c00188010dfe008c6628d2d00da0c42001cd39029e34a401280cd00460214043800d1a6634fc0018d2f03e6593469d800f0dfe498c6448b1b1a61003e0128021186a008c0b18311004d000e1658021040a0914012806f1a5a0c440828021186a0214699800f00060b2c06f914f0b323514323841b00f21bfc38287a90f6a1db440b87a305b2176c6a3865d0c36514c474406f804230d40a78c6880db008461a802501be371c03c403f829e34a46648025818a34f4012803f09221c5c6a1403f818a34f4012814f1a5206fc69c80e9037234ac045806f0382350c38e8c50804b031c6a080e9018a34f4012806d1a620a940108c3519ba05ac69d803f082e4bbc43d8087106d05ae0628d3d075a031469e83ff018e350407480c51a7a00940368d3119ba124c2458d471a7e191404384030b3230420b1c03f082e31ca063c0e9018a34f4037802500da34c41528021186a3374030848502c6351400880dd058634cc04280c70e32311c94e85990ca246e469d40c782c6031469e806f090a) (q (ReplayFast.packedGroup 6 0x1b6c3178cbd0d1e308257dc26124961a3c3648afb12c5492e1ef924b0cea17bc36d862f184300946158bfd186630842878b6d2b1a2d7a925c6c91c4b370c7125247914e57540b98dfd086a17e419a82910be61c7425d80a38146119a920c263298e033205dc0bb125a014c278523d817624b402a891ca46f57ac913c0f905f10fb61f683352ba90fb62fe8435018e17cc2bb83ec9c0f37f470386810a7b10d4063853d0a45488e5b49591170547fe2a086810cf6147c2f391e4a3fb4ecca3a85e525d93dd61a38f74a3e30d8c34351ef860604da1b1c8a706c547ae3179638a3cb150436e51db8b5a17ba8eac36b0c6e1b7a8e9c62f06be466c30951cd8afa59528dfc5f92c7d465ea79867d232e147a8d8c6212cad1be637c855c8853229c21451ad8c5e4a628d5c60708d546960c981dca3230cd40bc4e7f914e17fc73f8263005217ca8afc10726094536301874ca2830d2c94151398bfe17c212bc69104ad443e088910ea257143421e510f8a1a059a87ec6091c7d435e0e8855aa18f17fc71f5087a2b6421c2cf9148a1630d5c8674381927a0e02857c3c119a542a629886811bf942262b585c30b0902960ea80a4a107099c19f504380b654ea820c68b287140fe2699190a0771a1c19b8046906b0d0c1b39503106934968de85f0926724cc692963522dd2fa62f785f50586011a499cbe91266345a819c2fd1425385e3178e16909b181c4265031a3363cfa815c1252a3913fea9f84fea047110c410501da266448c80bc4f71e4d4036363846a830306040c281831ca1060600181811b193fe647787ac9fbb022c06e4fb78f2229ac1e38a5c92db258c4b885d112d905960c181649ec740540a88eb89b3309b46cc4f618dba0dd27aec3ad01a20ffa79bc0f31e6d35e604080871af1145e28b848d07753cde0788fd28217154c0854f2d82c255c2783c34506713bae5a7853716710276237844309524b1c04e4ee9a31a13c2771c3cd1b092cd62688b349dbf136c26c80349c1f072c7074ed18dbe153a257c4750c8a12ba762c103071e0be2760c5711a9b35345a44ce5819a123c6724ebf897a196a75ec0cf0a823aa61b686e29d0f2cac4ce81cf16f13a0e277813a83733a0c0d881b91da13a0e7ae8ec098b717fc2bf82610be106ee0dd81b9036606fc7b241bb98b606c40dd8ed898b7316c75f4e818abe12fa0a6c14d19d139fe1a282632545399e04691fc9307020c943410b88de03c408592fc92ff0ccc498497792ee25fc4c14e65a3f254a46fe4e5986ce390e1a183389c7717e432c43c381ca0f0a451c8a3000538e636f8e110dc11c6604282a30e3138d604280811b7138b61b3806c9c57197c23380f91c4d38a633f86830b71389e233805f08c538961a689729c2b03440ee4dff891e49d24d0c5c70ad626826e8c435000d373e30685308da71a7c29686d28fb31f641be464d894a1932588c9271621372e31786128e431c846c881811afd0e4600c83909b8f484c3fc879503a2488ca918556899317542644da3a36617ba69fc1611a7d365604482949aef0d5490b4947928e29ca6a6c6330c2525de4bf8976841b0834109803492ff25fc6a6898e827f47cc09f4d53a4720c140904d4d86b625e26a3c12d144535164b9812d14e1350e1ab8355140d3506af68a2e9a7f47ec9594d3d86a60c7a69dd4612b5125fe1aa835312fd34e672996331dc934de69b8fd70c86405a69bc6470c823f7269ac68d146934ce88490d50c8a443a158ce8b1fbe054478d42ad85620ab48334d31930a07444cb49eba29e08b41638cbe93cf279c4f54d2f823e4ab2696c35b256934ae1ad92249a531a843548af29a3b036c06a94ff06d92e6e2bb8b9a9a17041486342518d4252420b4c16904a124ce207893299c70d146ca4cdf8d8e374261dc47526391aee2fc86ba91af30ec3bc41658376059223bc47711ad31f61c38c7c990b19d46424baf820e2eba01bc107006d30a601c8c2899bb120c8064cdb8302591266cc5f92c7932e60168cb8816b067c05a4cd78326175a669c5fb268933462fc8d76821b02040864ccf81f63a1a666c3472bf133262fc95d2998f11d4abd4cc58d5a16e2660c0e5227132ee35091fe987730ecabf484181d6210265cc0192a252dd62fc93e68a8f0eb42a34b37890a2cda5b5cb750a5e2daa65bd19b180e119a659cb1f0491326602c9226992b0a94630406b890601aa647c3870d910b5607282d5013132260e186cd1ccd321633d86830ba5219e09a813310cd2f1e2b585c5178d31f619592d098e7155491e8510978b073c5e24c718ad651a42e194471ec131be29793c298d30d4c61e4c558eea0c323b5c52f0ed531461a582f103aa0e82625c69928f131060a48c40989315149b04c478d5a502411893c4978f2f1c8fa4c4386961d32620c35b05fa58da3b5c1cf0ed530f617e920e91c31a841aa92cd11c21b4a61cc1611ec530d6afe829e98231ab42b7940929e253a2606c60b0c592f4e34893ea979f13345e6c68d1ff12f261e69469178f511c2c24429841e10a25dfc2c704912ede3459216828f0d240a34bb187be0f9402b8466879f0f3c6744baf8912338a103c1e904e6010c3a78749040d2eb606e854526912e6e31786130bee17fc8d04b918d161a345b14b498bea17bc161863c968f13bc40c4b43810a4aa259bc565249d) (ReplayFast.packedGroup 6 0xd645380349607229c8c64abf8c42098c55f4ac18c4251ea55fc3bd0db92af61a38e908217291c0858b9110621f6c550d0a712c5042e284810b0d1e2934b248b9128ce291246bc31b133119560e7956a85ef15046fe410b82161b9c5c88db714a50296453834b0c4217e47b88e910ce619d462483850dba17bcb0c851b05ee07546ba80a501ae361c32d462b914e0d2c2a08d8321be18ac3648655097a12d4b0c8588918b18849a586dd0cfa19ec29090fb19b10bbe17791e48c57229c6c185410ce618aa41fc6210a8247948ff934b0cfa336487d965e8217291c41f92350a0a294441f810b118a2e4435585410dc20d4446b84cd179a258a46bc68f111e28c496089c6918b231491a883e8193032429148c59722231455088d716cd2a860858b91154214a42a092130ff22af45a8919d16c12af65c888c5109e482c55e946916412af6462810b154215042948b91109e482c90987f928d241a45aa4aa1918a20fc5108b9127f60d4455088490ee230f455f4aa1a7f60d44427920b24261dcca348c3d1579231641f8a2102162e445c08b5724261fe446285290a8246745bb48c590921dc49fd8351187a2b0a41fca2102162e4457d883f118a2da455085290a822dec266921326d61fe41e08555092e47e2550cac905fa2da426686a91d8e46b45c3497b9a7a46240af824d10f52316abb8afa907f2bec41f88c516cd20fe57d8b91107e235ea338b5a907f2bec5c8883f1722519c5ae483f8b9e542c427920b28d22af241ec8a70d5e20dc4d845b181f2119a18cc5f911ad0b8e4538d9b096e180c16e936882170b8c373810a85c7291c5c882e316e6213c41f918f15810b8e5298b91021625ec17184cf107a2932171ca490632042c5508b9114a629342678b031b36229c301834b0d9219cc25b89e303b2437c17185b10db6196a550caa11b862da2550ca490632042c5508b91149a294c2678b03a93a2124427883107821fa441f87ff249a180c5258a4f23ee31ca550c10b15420c6257dcdc317052a864538d9b096e180c310865b1542150c99045c18aee1702550d355269520f64b194a7187220f4294924d256e293a4bdcb0f25862a824b6c34b2ca522962fe8e54821725ec91a8a4712f60c640858a2114a22e44524868f114a223c51889c725820d4c50548a5899e25b44528a0a821725ec18c8b911442042c5288a3129be271a4a4c5fd1b95042e5248a510d1e2e4444784cf0216258c452c161109230e43bd8afa821710fc5c8894902c2133c3d0884918721bdc3f4877b0a522fe4a3d93fb0c1a0d449c1864b06420a8c51888a50216485a4a4c68f12912beea9f831e92f70c644bd8025158f17f48e949939612173c586497b94a62e443c88c2714a12526447897a918b56845b44791a3022e0a3bccac70b9e2b2234acb2b0b9e2cb218ec8a713c63004a244201858208045b18d4e86330c743738318877b4cf48e68cd8863b0c745858790863b0c648d88b91063a2db4a338b5e863b1a541de8319172223145b486c10f0a51dc5b292b719a21de46c9852908420d4412691a70cde0c72462c695079a0c642fc86211722195c24b88c508424322462c8a70bf2188432b91bf1ee2208c2f78fab0cf60e1234ac3bd06322e4434a8b2890970ba48df4695a37e0b2c7208ac2877b2c245828afb16050c6652283bd0d561a5418c86bf16450c6634a83191096057c5c888490ef6264a34ac319077a1a545bf484b86320ef434a894916011a56355868f1c1a15dc28c91510d0d0ef618c83bd0c5e15dc35786dd0a3248ec8a880310d0e595436185ee877b00941de8b5d16a22d6434c94aa877b00945a9802510960ef41e68b71170a4fb440687db11890c6618c86810d2a2d8c5fe862f173633125feca45148e2dfe52683bd149a2bec5b843bd879a2bec1de4b6f805e557a4a4cb0912922c0a34ac69516170d7c71891bb17351a560128695004a2c2c5a94b638cfa0eec28b934896170c6426594a11095264e69e8abe92930f344c98b0c877b41045b7431986322c2ca86843d077a1aac347894896172c2c5ae8b5b16a22d5c2e794ab0d3a2af2585c31923760d7c5b1802516a62bec4254319863229143528b63149a291c57dc3cd2939266e31a947a9327410458546a58aee18bc2fb469596ba2bec5ac43198d2a222c18c868f0d5648249fd93590c6e178c2f4852904d21b24343834d05f629145b18b91149a1a9452384cf079a264c61c8b0c9327410461c8b0a8d4b264c4cd8849099a1a9218cc69511160c643c8cb5d16ae312c5ac43198d2a222c5b1888b07be2e44012884b16a6133c1e6913f1f4e1e445868b89170a0c6434c856b1d49212e4258b8296c72db45af8b7116de56348204b5396d22d9457dc69926cd1a5634a868f0d56353c2ff8dcb148a293452383cd14a21e468208a4e8d2b2bec1608351049a2e445a9879104d207fc5b18695209d2d8e78c86c31b951a5616082690afe07fc1ef8b91004a2ff42f786c3008e1a5436c8bc724462dfc55f8b0316c62d9417e856b23452dfe1e6884b9702212c5bf4bfd8db632f45fe8c2b0a1e30ca3c8c5ff1b961e42827cb6d16be2dc46388b6e96a72d4c5808161209d2bee1608afb0d8617fc0238c218d5614225e3d16b22ca143c7d3479194a6291c5278791178e293257dc2c107be2bec134820103fe))) (q (ReplayFast.packedGroup 6 0x1e46318863301b91bae3c88aaf0f221bac57a448b8c624e9c24586128f232c441a9892715951de63459364863b2164453410b8c4217e40858384808f011c373878884031aac310947b040218143108f71070a0ef4160831c8d2b18842fc8385269619fc33d91db06750b8e3498abc8403150c171410b84020ef2023c93914162bec023810b149a2884345869506a24fec2948ecf14951a569c688488217042c34a8938808f011c4b146958d560c4c41a45cf8bfa1d32085c0470216173c34a8b29165626143bc8501164e07343458f772ad614a42958b2127f6381c59247799656568459646958216173c52686950a02011c345877910ea1e440e5868b2426485c3ca83511dce4fec67189f48ef3042c34a8501008e1de45264695a31e1a54526889d0b9d22ae0e58ee6913b042c3458693184e484c3ca81cb1dce27dc35bc5ff0c59173e2e790290d6d21d67438e5f16f11e460e786fe8ef3265c69886ff8d165624a9f92168d2b011c34a89988d6f21d402387910d161bfc02387910d6e23e43bc835303963b7a43ac0470d2a1e463c88b088dff2cac6138b2c8d2b1a2c4ce45cf8216173c2808fa70dfe28c22e7c047113a22ac47c85cf17062ca44cc8b7728aa2b0a2e7c68b0ef21a5443a83530b9d22ae44e804711561a2c8c0887491572c24594899916ee2b0c1a981cf115522764cf86b7004a20dc317889c933f042c18a85011f4e1a2c41887ff11ae14a47ee8ad7161a2c048ce8b0691af1aac3824875965a2dec4cf88752431173e95e85cf1d0d044e06781128d6f011c35b479197062ca4561868906a6235a35bc7910d161adc596899f10ea0c6a35bc69b0d6d227633883ff06bd21d65878b2d06a62b221dfc50103c10ae680b9132808f0ae4023836710ea342c023810b0d26592415c804706ce21d41a5810b0d261b245c08c01113a38b40d78133026a13bc2768363077e19fc721850b0bc6563c75243bf86ce21d4a7986df0d0e18bc2f08611077d30061b3887506961a4c364889d1c5a03e4874935d026a13c4600867d1a7718d436f4b81808e0ae45c082e51c592e0615c889d83b2142a023c2b9246a011a36cc38f1ae9110636c889d088611046ea489da226111c6ec46d99bb6449c22291148cd30a8c8334589803a09a2023c2b90696042c34986c90bfa011a071c0e3173506b691d81ac808f142c15c834b02161a4c36481d91702011c33e86af0cd204cc09a85890a82597cb0a8eb1272e120c2f284c3020e009452689c71e32081401f458983b2432486f86d92476162406b80f9216519a60ec834b2c1213c495c935d21be585406780d11139011e1a586930d9234ec099813522ca13b45e5836306961b24b0b80470d0e3d9c33451658a8247942f08eb08cd32f2c1b181d922ca150c33491510db6035c8748588a2cb076486f90c99f8a413e91d80d69a772f2c1a586930d92585c69d85430a82227269dc6dd0c6a3ba25c0c10b05720d2c8c642b994622bec15c8b79127245945c042b982161a4c15c8afb2c92293434590c895f7413c49ccafb1a7624e28c7cdc31711463634988d485730ae451851658d165572864ca4b2ada291215cca4d21920ae437fc6ff0d162b5e5258ad714151bfe3458b070dfe556a864c2b9209f14040854fdd96562c848128b269f574dfc61e4fa796122ca45bb8ac31f3f0d4c0e88edfa77630f24a4c435129139e61238243158b03fc8e442b98572142a4c9d10729f523e64c98b0e91572e0c5948e7915850ae676f82b91116009238bcf670f7d0ae608588f911563b7c38b8541026648ec95681350a8605fc18a910d1e4e3e7c03195b302223e9c06796232392184467a91231f5644d423f8ac5229e0ae485e90dd01d64972562ce6120f6592c5624fab857a2efa7d3cb231fd60de486e8cb102aa33d278cca53233e293a49cd18114a523e638b8315029e23e435780250ac224e247ccedf062a23e436f86371e3123e6045808d00220c4447c4f199dbe1b7c38b8315029e150c59189390c5e0092789c2431962091a49cce971e4e05447f5489d8d261b2444e8939164658040d447179dbe1c5c3718025260e0c54899912309ee053c7934f119fd633d40aa8f269dd331cc591931b01b93b7e18a95ad06d924e62788561035e06a42308057127248ea685c3131a153b3e0e695889d4b21d474dc2f1180126764cf8c271339399e2a091969cbf3ddca9f92189cab03e405c4e3986520ef2453c8a71dd138464538e669b6f229c7ee4db3914e3b7a41ac8a7106932664538c989aeb229c71c420d914e083268ec8a71a39342e4538e5e90cf229c4334ccd914e342a5d6c8a7175932f645393208523229c1484285914e0a123d1c8a70f4531ce453936286c3229c1b04c4b914e49b2624c8a72c9900a64538028982b229c60a4c33914e3c42615c8a71d9d300645393229363229c4d84bfd914e36ca098c8a702612fe6453951085b7229c16d4b9b914e58625c8c8a728852e1e453961e970b229c9354b7f914e38425b8c8a719990efe45383be96db229cae84b69914e57925b3c8a72b752d96453958a96c3229ca7f4b5f914e536a5adc8a71e2521c6453887096af229c98c4b55914e49125a9c8a7259d2d4645393dc85bb229c16e4ae5914e2b92591c8a71d352c164538c008f1f229c3c7471d914e1c7206ec8a701b9) (q (ReplayFast.packedGroup 6 0xf40344c3782a2055c61b4e579146395a97ac6d52caa17ba978c4950acd4bb61e383cb134923ae97688ea852300d421d8290a5a3074496852ef8c1e54c2976c6812c1914f6357862f0aee16e431786af0f6a1b7a085c62102161b7217bc54123fe0bdc29e8ae0a5cf1abc31791d0a5a3072c4ac52cf8eea30f28fdd1fb1b3d4b260e88bb693e3025c4f847478e8e319a963c1d10df14b16a538794a58719f427851d18aee47448d085b8a57f0dcc19c52bda29e473664291cc98af121462b52bb8a6e1392957c107238654b417c52a9881a3d12925c2290489205e40b815309bd2bce0a48af29a7334e49258c66a4d34c1c5dc865698ab0ed4934803318a9252e4a58466977f19645df8cb2a5174d3411d928aa5334a6467c8413226d4a6620c840b19f54a5684b8246a51712f432f4af780a246d4a4791c8956354ac0644aa395460d6c1ab8af695472a8c1aa8ab0a50f040465952838d1a1bf2940cd031fea055479952799b862ab2939c47d0d91456e0b884d9087614928a4c0db06e534168ad914908263412937d3a9153d42062ce859b210149b6937926d226e10548a1526fa28e49bc8aa44e18f423f549b5880b09c111ee2be847b24bd359e06780d10c7931562be8cc8974f0af417c4ab38d461b4462a885c839307245d34aa5820e0be2490cd0322aa10448a346ed92422acc1aa83571549091e12586ed048d2e4e2fe93511ace17ba5aecb9316b949c62fe846aa4df102489f526d881e102c89d526b8d5a142a613c0db184d49a620393ad076a036cb3b52639b26334430f95f2999317e466485eea4bf10cc9a84ba38afa17da5ccc68b0d1a2e620e4c1c90a562e8a5d3c1c9174d495679e84091e89494e2fe8022829b053478d49fb87920f2c4fd4d1f8a1e347a6b6d0150822401a69ccd3902ae35b2920c40710d539369208c829c6f1cfc44a840d0e86000c72681831c6d3936725840d1c99494601883e4a49b3ffca128d0e9e77010c1398f3b266d2d765c48b5d094a2dea925d633190545368a683e2a48b108478552419ea6105c79e51cda33647320a3c14727c9488e8cd93071e7d4076012901ca3bf477c9275219a33621aa8fbcbdf25de03846ed51dda336539c2fb51dba3b616742cf9124a3b741cc2cd907ca3a70f7c5b49350a39b4c1c2fb4023804617c26b3c2c304d12df602d83e4828f359c0a34b6b819e077a499d09323ba1efa44ec89d16d614ac5be486b90d624ca8cec23129d1436686c919d08361054675519d99ea105c88c4ce399c646728d1c3d7097d3a260f482071d11467e303874ca33b33d489784112245465e308930728f5463e3058786905b20b42b34b9589422e528b2c0db06e944d6892907d0b3e44d22c3c2050b0d44ce8ef94409dbf338c76f50d9a25e33c420c9114a1931a343d0880b07961614335936aa167011c52a502b858e1b7a80bc35b28312346302808d0112234414d4b35899a2cd27eec54125312b2e01982e9041a18141a28aca9f4f146c92f49ef839a27ba7bbc1cb130d3dc68838ca09e334ab46504c2b826a04cc6154b1196222a22694d4e328052cee0e58f18931718442b34987931607444db44af930e072ca2e8b3a81c70d9c07140f381e612ba34dc69b1a511e8e01587a297f303c45fc4b5b981e2d6a685c67f1a153d9e25b95829dfb0d149204ec585763b12607c573181d35e60418d78993b1354ac3425986a2096214ec29d0be12ad60328ab4932b1aa44ca43f180860fc23a8c1e90ea1205616588148f4700743d14c3381de3272013c1b7004d12b607784ac801306f40044341868230ca6e6c5ff1df92fe60db8dcc8263246c09849b3aa062fe24c3c98703a226ca78cc1d112d53b7e88c9123081244ba685c6851a16597a767c35b18791fce0a487f296a70dac5a94ea583b2582408b80d69d0f1a1cae5902a9cbf0dacb114e4382e2412a145c28b21b138b60e6855c9bb3121c2448f609b670c541244aa98c0a4fda1d1c34d01560e8a050c0a1074527964f28aa896670c5465941c98a6e0722112c2f3049609242d382c7058a089258acb3306a62c52644c2330cb912062408c889a1715046854d31ab2e159a685c97f0dc121ae43593e11a0e10546894ce3abae33c4209911e999b1a4484a458b8276000a176c6910b160bb261cc34d17a5309e06882f88ecf4eb43b386dc981f0f4ca694c01997e052c31a843c970702a42334b8180aa01640d74b798ade4f141d694e896ef36cc28f4b2b85ca4502594c217041e00d2379d27f2bf6164a34ccc0f0de61a62593c3950acd2c96209840f18c52c46513835514711a6634c8a96961b188c93a4b0983962622176c4eb0d0d051e95f82ed199a051a259c4bb09660372583c2f307cd2c0600d80b695f718a405b80d6844b089432c4af58982493c083839e93833eec4e0887695af015c0d74acb84be0a5a564c6c70cb12b0e791815519e115e62dd85b9092215e238fc4630e3e119a557c603289527de02e951893eb183491f499f890a1efa4cec4d10a6e30e24ccc53f0872147a31dc63b0c720372453c13300691a5e29786968d7304cc45346978d2e190435c406f854e01ba4c2c2d12c0d23e647c8a529273180ca1549278c3e3d3a0c5c18b002e063a47cd2c3008e1bcc565489d8a6e2daa058c34d016206aa43ac1490a6e481241ac1d900d9) (ReplayFast.packedGroup 6 0x4d9c1a3808d1702186c0e290f10d2a199c4ef861f275a21ac90986990ff22dcc5c6844d16f5277e0f98daf009e17e49ca824d0cba3d3c16582392cb6081486c9457242609d43ca89ed13be568c4fc46678bf2199c5c385ef0d024efc2815367a72a0234259860326ce03646d752fd8bf217ac97e53958d1e2af49a2c1f304d24c0c3128e3aa66f4ffc2058419194d36be0f9821a972f36bc21a962b27292e265c494368cdb17f49a293368ccb19b45cb8664a82b218c4284ec182963b049804bff97fe1cac5ea47178e2e0ffaa09c4ef035d50361a592e88e33039438c540986660c1246ec40911b9501e199915096df2dbc0fb4e439ace07922a7ce430a9d1d9e8498766a80b4c7490449b78f7e267c4db47b58f6a48229ffcff70826329267dc41b081e33ea927d3a9249d4ff659781aea4a3006c928539ba73610f29bad3a9288143e606790f8a0930aec9044dd79ca232ac0a98ee099fb101420180d119f937566eb8c45081a3752823c54708052ebe5d78bfca037184498386dc9edb41248234e3d891251ea69bc4890c79008e2fd8022986b00bc00d821a96870a844a3860f0e6926de2488566855734dc80a901b0c8a3f6a0f6c1ed05562d0a4d1c34d186906063a0873f081206047b6818126ea38f24cbc997134626da7b1cf631ea54fde1068294a7eb1a3c44750b9a46642e4a6e53eb8c220ed420183b70a3d4f9e1da8bb92b56118a9f2c20512394e563038571123a10d460043db8c0253041ed8c0f0069008e2b88022a407480c9ca53e18ae253529efc421230542ae13890aaa7bb15c429853db8a5e4f1a642cc852b56163a9e9c68d14dd4f1e2aa90b9286d4f160e88a3aa787211c27853bf8436596ca5a53bd8966560a9ddc68d14d54ed65b48466a75f13448d3534f8bf20d8432b477990c64ad21bfc2cb06fd144e9a792d2899f133c28945c18c5e1702335d36b0cd61de2084c0a902114eae2ae85550a5e26ea9d2d64f097d39d63068dd09147000c45182731ce9151e15f8546a66b04544c9442f81a210bc99a9676993b0afc64e539f8d8e0e82821c135208613c29c9c5fd01a210bc2588e26a7230f2c52b528f8d16536265bc3df10d5031602a80c4972b466c65b846897134a3c8444b5d96ba2ea45ca8b8895972b2c01a538f9bfa14c4063952b1c214e3602c821aa7131e442dc5387885e59da9c2c08d01120a6a9bfce6d0bea18c41dd5377803200b41f2960e9b2b02346ca536980a20f929b3c0ad28514b560b6833ea4bf4b546144daf8bfa0d1ca398dae933319f44cc5257a4ae0e6a8f6c3ff2512124486f503988ca067c2784ee38922124c3714daf886a56c25c1c115220e06a2580cafb160248ea5a9cdaf0b4637e24d9d1470b4642124bdc97b0a621e14306925e87eb17f41a2826307f602bc0548ee301122d844d98b53263a10bc2f9428d9b3612dc2fe843507ea119c054828d06c2196a33ac4b720710fd6305843525d219d4298862506c212cc5c1439d849a0c8a0f7c34325d219cc33c85fd06ce47b472c94f729e61b7c1fa85eb16ca076c987846303de0e7277ec60d2c710fb621a80cd1dfa1a041f6536584c658e431992bea5c701649718136a627388cb2d42038602080a5b1c68116c5497e431944e97cf47ac9894b97849a2e5a421cbe710851d7e2fc875ea48f1a0429049278bf2249a0b4c2f105be05a406e48a58d5e2292101c57f04052b2e0158aca885300742144ec18bf63b0221bc57d086d3b8e2be925e84b30b2c12c46978d421a5a3f9c6a90fe5381e3468ee289030ad424047a581e21e92584c37716110fb692383ed1c0d10a601584289d83036c7604c6f8d4231ba14cc17f05310fae0ed83ea938321dc9c389c09e9306bc08b923a9b9b51c436e4ce59796266406e41779b9a4cec64f801b003e3eec672868302ee3d22672c0cd19ca10f270ec6932b7134c64968c6b0e56387405c8fbb1a61269691989a4a09332d42069048a6c725d404b8a6496ef2da45bb5361891e2c8a04ec0e70139413e0a98edc961b15c42fd85f5161a32fa5b1cb630bdd30ae3408c2b09e12c06580904e95f707641a58afa956f2adc55d504f83b23a94827535987261b229abc3f3148d4d5641b862f0d5e372c8f29274a693128ca878a4aa68f0d9c1a185fb0ae253f4612839ca68b10d429880cd16921254064429d868a098c14e53418dd60fcc4f2533da20a44242088ce8a677373402b83faa66f10d42988b491ace4cd62448e26a66310849974af989d62be2997c60d1e7d3d5e69381551ead4c964358046914b15dc4529324a6532dbc91c53258aee1a1c8d685170d494c8e3178cbea643122424386e2a5f34c742f94abf84c64be455f531d8c6e18d406e428b80aa0a2a98dc5f926d14c661b496229357133426889aaa62b041c26050c98ba24322989c62f1cda551412e836ca5b74b6c634530f96ca119a75fc2f51d7d4c363108aae95ef2bdc122530ba3861b8a5dacce3008d2aae5558bb4a60b0db41c249a3894e128c4d14c018bea17bc31b93008e8730041d7814a8e831d0c3a08002922324449ef502b845a2b7481552fd8cce195a97cc67b19b14bde00e822c9dab50343b946e584d2476406d86371da21b92722c5f10be615f421e4437886e18d42f74c9f9b9a014c1fd476f8ede391464f81531da901a60a88c78807b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6040806724d641dc97880790f4a200466180ff1cf641aa03cc0f324d641dc2398801198603fc83582a7054641bc83380790f9a1edc2f590750752110c328842509ee3de42868efb066a05f2400c071038a4892079d07d01e641ac0818fc101fe200466149838a1a49d2400c4f7233a3bea079c08100ce49ac83b847325e2037c15480f30f9620044c18f5d83824afa73dc64720f51c1e07c80f5049100f6661803d203d002e83c800b0e0e41d473d8da901f23d7273dd07900161c1c83a8e7b198603fc7aed06b05520a8c94c907c9cf749ac83b84731cf641ac0818fc10f1a055c7354e7ba5e201e43e78afda53a30a23c6c07115f91c1e935907708e61c1c3e687b70e161e3483580f9020603fc6d48fc108861d6c8684afd822a2bf23c6d26b20ee0a9c151906f20ce31946d4878d1eba41c23c6c78d1c021434287817f23223de2632c0f501ee4952383d2f124d641dc06f84a9088636a407c879f20d5002e935907720f211cc978800b1b5203d407c80f720d61e7c661806124d641dc23980df0f96260c57e91071ef101e6978926b0f3e41da005d26b20ee41e423992f101be0344040800b1df6018c0e0880125f9002e935907720f211cc97880df01a2033c065800b1f8203f43d78cc320d600e403c87070fa61e7e632907a884f330c01c926b20ee11cc9788e7a80170204935907720f211cc9a2879f004e002c8cd90750886109a9a2d2f124d641dc06f80d125fb1f2c254844725f94cee0318efaa62339ac9509074a5e349ac83b80d125e241ec20a92fd97de41c2978d26b20ee41cc207907aa57f3de48838efaa54305fc0c18f79022e46da94cc5eb20cd49ae0808107049143468688afca4b31d6c73552559f82330c912cafd233b055c868c1151cd540c6355836d0dbd3cd625984669de71a9c1ab860f1c252d6e6078b2916b53b4601888591f7610f272bc6ad0a111bd65aa8e111da10a460b98290841b1bd4a26820c9c9b114425f850107bd381e6e18d44977b258c0968a4688ff50c452a44458a5e434412841858a365952087c1850082043c041806708fe0aa438d92d924ca1c2c0b3809b0a1a10fc21e43a7874e1114328957d01352b2e24380dc914713bcafd43f1854a09cc040806708e2492425183f08c9f193c45192551ea5228e205840f1e71193e7a28f41082a3cd22bac1490aea33f4ad58403177200c49568e4c8aeb053c7a244e1950a170c5404227844e07ec95f43e78d164eea0a1ce5704622ef477988a3046608c40a183e71eee436481843e7843a1384813951f07ce15d428083d721f208b2270c4e1216628c45278a0b06ae052418586fb10c6193a270c4e10b8e2a4451d8a1506ae0fcc0a4899510ba193e995860d1c75138650b8a97147a0d5c0a4830b0df6218c95a85011505050e77988a3046608dc118821d1eee4364818919d0286285c54b8a3d151629b41ab83cb09c21834a27885d0eea052418544e18d1629b451e86591122197430189d3092e297c703953309c1050e86c9031233a1a3c2e38e3b1522285451d83570d46453c008821d0c1a0b1ca27822d10ba007401780330f461dd409e936f2c5e0c2c94c886b1452050cad7864f15964e8c40b89d0a33b42cc5188a4d141638ec3069569289d436686c8a4f0b86293286cc5d10b962a2a818ca8d1ece29427bbc23118d93bce1188c6d1de53dd651c8a8505a2273a779c6cb1de63dd45458a8d0b9642ca7bad0b31ecf17442e38a929e2f28f40e88a829e1b13ac1f24be182922f84aad4ef3846646fa72bc6b3062a228e6e1823106262ef47794817902e228c72b4bbd94a654245de4423803a108a779c3131ece08cc118914f13ae286c0a781491de63c341368f169ecf453c119823106924c427a7cdc3151d2ef66e18a99152a294c9eb85c7151d26264c48bbd0826103c6554bbda006106c6534845977a21126b6c6410955355628685489a430e242b34cf380524bc2677c5fd1c4d32361a58ccc96f70d2c0ec831324ad0a76304857124b2098c48e829d018e4cea186c6a3061a57349124b3f8ade1ab48ce42578696095a59ecf3f0c0252b432c8b2d890632f20a3c313028d2c3e2bb8cd1233650ca584d03128792c163458a4c835b19f428093a916122c1426a84d30d0a1a0434984eb29d21efc2db81ad27521efc2db94e903c2187ca20846b087a17d4364834d068e46820d6c2c70cfa14049d486850d261efc0f084d709a61b1c0d68b872cca21ac02385e3257d2c262758cd2960b140406581e493f306841a749ed971a2cb41aa8b0e93bf08641088034931335b465743099aaa0c246d44987a6c62762433c1f7011e18041f38657091e32f20fbc57103ee12f44898c4a8d334c0c32c41f78c02334c636848324ea219c2b886911202134c43b81f70d3207c493589ea8d33180466983af09061a442b88c6d24ea2404269886710ee07dc1ff92a10982041c08090f90d321ac435e8cb283ef1a1c0fb81231891219e04785710d3212644898b048d3318049a586210cae04c432c4695835e06ac08b96668ccf262458481cd167911364c381cd1eee2cfa0f9c86709e101666778cf30a1e323202ac1f3268a0d1c7ad8daf003e017402c805517023dd47b381d7011a17e474892fd06c234820f9d345068e3d6c0f993d5271a3dd46d7804f003e4e54a2b965b04ca) (ReplayFast.packedGroup 6 0x11cc004925d20ea1794833406f81ce0204000856d20e611c492e9067056e3844142907d20ea0ad493e929a80930aec1c792fb03ba0d1c9394041802641c41248027230e3f02009c013082a41ea009cda9088e0f0424b8013009201040478465115d01066618447008a009c7e0804102c64ec438085510e1638040bf93088093004c661906b1b522bf4223870d0f721f3c4108c3b04de41f483385eb0bb241d2009cda900920064027901f20f6160c2238045004e3f0400095a70082004c22380e7004e3f0438687cf1c0212a40bf85512ca1012600091c8808311d4239907d16fe41e2009c74b0f4e0124009820a804f009c77d81511cd620046618001212d009e4008cc30002598c956400b80a239e411d95a6800b0e9c83a4001800a00046d480f524a9000603c9079000a3f0493590770aa611cc97880df0102026425487cd0f961f44385874500162fe404d8001008600e4013901f198608ec83582cd013d002e0208e6b000a3f04037817f0306002a04cd26b20ee111c04c9070808349ac83b807920f200147e0855308e64bc406f8041030e046483880992b02026a04cc06f24d641dc068843f088649d483a4005813239ac07e8cc3000a054c08e409980de01e483c8cd71ef206f4002809903ea033c0688ae51b52020407e8cc30072040c835926b20ee01e483c847325e230a48fb8701054e0aa4151870b20de41f4833833104d217ac135902320e9026606780d115ca36a404080fd198600e4081906b24d641dc03c907908e64bc480f8c2923ee09cc38082a905461c2c83e9067204617ac83a406f80f20014342850d0a4205f4002806f02fe048c0ba833720ce02144bf906f055a01e483c81c30132330c07e8fc1030e06147354099a4d641dc03c907908e64bc401c8bde80df49ac83b807920f2001497880df18ca36a404080f31f8203f40818cc320d6018401c81671a5e3bec0dc81c71ef2043c0d8809920de01bc38441b995fa1cba0d8c0fd198600144bf819302a639aa0b3c07920f206f47ae40f398ca36a4935907700f241e4239800525e2037c2a98d2f1df6046407990708233111cac08e0080f304640d880791f82001407a8da902ce060c0c38f791cd624c40c2c04d23dd059e0c2907124d641dc07a8da9088e03fc83581b1000a01e47e0816725e23804384871326721f4c61d907d037234bc4bf83f71df6443c7bc41b981fe41ac0d8800500f23f04341867f181241bc1cf837919963bec0dac14912f106c60c2907100f23f04978926b20ee05fc0d8811901fe03d48358da91b7a111c70092310e261f4c61d907d108a41bc1cf8379164106c608c817f030a41c400280791f82059c341867f25e249ac83b80df181203fc07a906b1b5201142238e01021e1c3c38887130e8a1db43e98c3b20fa21148378379054e074c16b849f19964cec42a4185800a34bc0798efa82cf06cc08ecd2f1df5046692a8079800a1a0c33f80d1181203f4661807920e2332c77d8153153e158473584ef2052141a03cc0cf01a22b946d480fd1986032c5ab906b000a1a0c33f86851812332c77d81530ac239ac8f1811900f209ac139826f203e419c0fa8c99238e456c1344079a4d641dc2238078821f0014341867f0d0a033c604826b04de40ec83340f3800a03cc07e810f1f8103ce0028cc302a603ca087c15101e739ac08c88a28017175c7bc4005801649ac83b80df023a41cc033847118ca36a407980ff01fa41ac7e0800520e2111c022810f20de41ec32388dd0f9e1f3493d87b70e1610ac0e091db0a1a0fda087c0fd1f8203fc835808125e249ac83b80df054e06d473d8752800b03cc07e8fc101fe41ac6328da9010249ac83b811d20e611c4033800b01be03440288005087e110c83a83af107606141f0850d1ef213bc0d88e6b19b6043c932907d0e3617ac334400581e603fc8358c651b5249ac83b811d20e611c497880df000a407c9f187130fa639ec255400581e603fc8358c651b520474839800b25e249ac83b8005008e163483d86470cbe2942002c0fd1f8249ac83b847125e2037ca9595970aa2143425487cd24c21edc38581c108ee1d6c00290751cd6146c95081151ef206e40b340f398ca36a49359077023a41cc23880d1019e032c66182531f822d5c83580f318ca330c6d492f115fa002c93590770196034406782531f822d5c83592f10f9e0ea42528a9f263629421d4d26b20ee0474839847125e21e7a129c1c524a9070606f875b013611dc988411d823a05f63838da8823b3024068800b20f615b483892f124d641dc06f8447023a41ac08180ff19860704129907d02fa0ed4aa990750daa253c31f91bc84a711d46b6417da0e249ac83b84470122002c97880df181216a40be907508de12a42a8862f2a5507067e087cd0e161e3492c417da4e2145a08ec00b24d641dc60480d120f64bc416586470c221efc52885af0cb903ce978926b20ee037c83d8c290c8e496a005c00b24d641dc83c85531f8203f4081824880f34bc492f8820801741e400590730e0e36a403c8fc101fa03cc213907481e703f4661803901e649ac83b847325e24ec4081906b01fa330c040806724d641dc23992f101be111c2f5907120ce0a8c08e928525c24b649ce81bd257d047613782a300ce094c8a581e7203e312457e8719037a07047bc811d1df5)) (q (ReplayFast.packedGroup 6 0x4de401790f1197e3b44284411d8a8246b4b0a811d0092399c2a084bd0202053c91a850910ee050469c828f05220a5c2ea8a92852f293c148c5c90b9a2942147ca951532172c529411d8c6e360c06480dc809358542a08049106a1b8437182bd020e0472024c62b069605fcb0a80c9041a15041bb8d8301c60da47749379020e040407d811516320a3c024947b1fba47949f583f90bf6179402380250522339c62789f319c10a46148815525524932148c91f200d012614786d7009214242f08c4280930d2cb0a820d0192038c07d81ab051e14742a091ff2b7a1a3c28080490d0e0074a04428fac2a083406480e30a82041c8a08eb1024f0c4c28440c9841a150473380db01a20a3cb0a848309624c84244812701910a3e2a08e6703b210e4064420d8a82399c147820d0522147c21c85411cce0a3c10682910a3e360c1a488d50ce61b8403391e5175a2e442f582eb2c2a03ec9514289a00e3ffc2068cae841b15046c190df051e0a241b483491cce0a5c77493972b7a56e4361869304190a5e4cc8dd88523136c0ba428facbe19dcadc4289906a4c8416d42838c422a6454a8a8f0ad624a43c4427faaca555213dd5432a71097e6f594c284b7134c2908fbb29725162129d4330ce20ffa10cc61f161d0846222860d1611082e8da934d0b2d07f62698f4c83f72ef41f9873483eb245c65341d382ae413a0e3cd8f1b1213dc6a541c387e615d20e0cb730a6e2e3209fc13f096e246c0e082f5269d04fe09f81c18c02196448d865f097a0d8209fc1c1027e18043488c8f10cd070609f85710c0231b42c7886712021d348ba8cd9197e2c3463e92e510ed04fe6688f3f0c0215c463685f504f608ec14593030ca60b2c61286230c0215c42c7840119c618846368055040a18042b8858f0b0218fc0e086b30a0204fc5de80031d2e177413f41c198da18042b8858f00ba246c3488509267e2d8457c40a38bf21a6465f409f813e180c21a88eb10f611b42f982910c4a0d8425980a2837f180c715409f886a180c0df86c9065e148c29284d3013e070c233409f813e180c0df93a10d920cbc291852509a6070471381c3896e241428141c18c0606fc36480f9097659820dfc08d0c0619dc36286790ce6147c0df81c108cd06fe33b851f0ce619e4362808d037e070625b84b329ee12620dfc6772b62027c30192f31c4d027e301834503823d6c46882e9013e0a7c14b80a904b63844259865a813f027c30183450d923d6c46881c1037e096c1418f34837f0ba433c834511a2180c14d8f0701521c7432c409f83820d14301851b085a027c36483450cf20ba49db833f16aa02a425d81be813f0704218842d0a36023c1a28603005e006c1818341067e2d5416e825b01520a7c9de801b1eb6027a0e0d02f07d906fe1a2860305360a7cac1825f189106e60ed9319106e03720d8c115033f4e6427841878d1a283a0c2d4d507ae238c615417d9a8a162a0b3c12d141d058e0d58629004f03ec01341279ec22c0408ec67d19c9046603e86948223248467d9143082633fa087d14f058e08b401781fd03f646dc0ba8f73067102d698c80b481e7085414e40ed8ae2033410882191e0a10ec01a40b3972e02ca070c4b92461030e2fd935519a5014e0298117033204da05ec56f0b1e2fbc62340b58ade17ec99193010b2102b602e83e2806700cc00f821a813f4534a4f4099ac6233da03cc6ad2a6a3e72037c3571c25019e2a091e505921b82024c34b294500e601c8000808342748bf85a322dd00f684f859f22e100e6b259134804f117c0938fc480270d3446a400b84e60aa432182d4801314348d940059ff21192000c0271f82000400490770aca077c0bf80271f82002483b85650026302401e819303423de498b907127f2002c6d48013198600e4070800920ee00048e284c720f2120c002403d802601046614013801241dc0138fc1236a24ac2b2850b0aca004a01dceb10a09004e28292c32451002e0049077004e3f040058013015a00ec8eb8cc28077009c7e0800b033e0102009c013004e3f04005819f1cd6068c00490770002302403e8cc300762cdc83984c1097e120c24490f720ea41f483d906b0b362102009c0271f8200242b290768017002483b80271f8200042b281de8013004c00480271f8200046048049198601bc0008013004e3f040ee8067017a030c1bb8c0900120124005907304d61e1c149828f20d60b4c01e4067802600240138fc1000230240248cc300ce01be95894991cd6006c0a992ad1df5019e6048001004e3f0400480130092330c0768377001641cc238806705261e1c80f8289051e01ba024c49d231e1eb2009c009004e3f040cf8e6b0092004a037d06b2ce2419a024c07d0011002e004807d0012125c0138fc11986002c0098e6b23364ac447780b48027004c661400b8012009c7e080011812002c020ce6b0027054c0a78efa801702d40cf92b108c21e1a004c01320e201040a78efb00c636a407380271f820004604800b1986054c735804920de01bc0ee8b2f234a05fc0d085611ef21b2483c8111001101be6048001004e3f0400990710082053c77d800b1986054c735804909de01bc0b5813a80df01040138fc1029e3bec6048001002641c40058cc302a639ac024906f037e018c6d480e703be05fc0c991a91ef2044403790790013) (q (ReplayFast.packedGroup 6 0xa6e0919408852f012491d42018092080212dc02f085107de6e18a98801f18c400741ed8d8e3a1a0e1d25123a506de2da8d5282ef19ec97a40efa05e2dda074c0db1bb103362fc8c548147028c636406f853a01bc30c81c280df28e40748a83038617fc0668a2700de397412680ef150e1a2436087852312284a077c06f038617fc0fb406f9512284c35180cd144e40cc5888a3901d22a0c0e1826b117603bc8c4824d1cda1834037881f061903be0748a8303861dec60e81b6819b03a45418577038628e40f680ef23d62a2406683450bfe2304509936504b60c0c42d9195294e30745348a8102ee50fc4ef40ef852e29a40de8a8503da296c5259349097e0f1c0778a8107be17448b44297a18e070a12dcefd289d07b60f681bd150a03a454181c31b2e2a042e88a4a83db0a740f681c30c1607de0748a830c5e39748f5825d206107b60748a83038606dc3458a391512284c1ab86a301d22a0c0e181ed12d607dc51389f52c7107de0748a830aee1a2c51c8d3f12f629d20f6c0e9150606f4542868b14262a2451c81c303da093413191fb144d07b67368d710c1a0b2c415944e837b03a4541861f1122070a0dbcd97150103be0748a831b2e070a074c29b038603a40778a870b92212c54240ef853603a481485990386050c07781b7150a172c52541b7a806085430482e915ed03be54085c7149503a6509829b1472070c544835701d203bc54381f715021384345860529120a5a077c1c30b8a096a074ca891472289c0748a132066513c42e877506ae483a037d44f10b61df469e81bd231221743ba806f2c5e3be4077853903d903a651390331472284c54483570d4e0a6c0e188bb117e183c30a86170b3a0c341ab826b2c5e1f643ba81b70f2e03a4966429d9b862a1a14dca4b07e6284c2cc8574852f0c6c4b5425ba8022a020fbd4010387284c0e18a8504b62a0c0338a4a83870a5c51c81c31496096c5418dc3150e1b9c5448a13053607dc16583f31ded07de66985710bf2197c35d8451098256bc0fb429b9b862a1c50982971472070c63685710dce2a242fc814b0bde01543068b3b25190a5e6e18a87038615c44898c6d0bf2096c2d382f306262c1c124820b8202082a0e1c25b1506292c54085c70386284a12dc8c104b60c6412d8dc3150e18bc90483510aee39bca198a391eea284c1f4814906f626543cb425b9b862a1c14d8b0f052e2a04345825b14722a244e78a852b2a284a14dc25b0c1a0a5c5408a391512559c42d944f14250a5e4608297150a187c59e42979b862a1c12d8a391512273c1688a130d462c24306806e84b7370c7378a86841b1ab42fd848b017907f63568b790b2502d631786af1cb602d20ccc4d31f7642b441c81992ba903b6076829c82eb15949ba411d83c238542b292408237101cad5857327dd032635692290c02509c62383ad1821019e1f985cb0ae9008675380211c4101262a091ad023a150410693fb0d5601240ba81fd041a03242a080492c2a019c2808d83023647fcb148b6501ba04040ba8297008e03ec34786ab1996465c77488d504b622c47b38d3884b70f7c0018d65266e3d9c12d81cb13e22cc212dc25b13790a5e35593fb0bf647a40fec32b0e0905d60ba820d0a820324b0a811b0a4617840338d832c52037407d965f02022d948ff868f0d56332c8cb8501034e07f448080471c6e34e4148c25b2cd226f212dc5c70b9626fa106c04902ea019c06496151b060c5410682c70a123eec01491b5163d0836024831502ea0324b0a811b1b0600a4106960301b9083631b81758192585408d80490a82479433e851f118a10d40ba80cf098505d62a086e30092479433e965f21f619eca3d83150a3e360c0649615023608342f886c7227205d421a80671e263ba4284931304b508368af82c5250e312a0bac541041905065a98e0a82371504241848905dd019e033811b09a604ea08dd1ff00ce342c08d868f0d561a1a08dc1410a82019c06496151b0600a431b892b0236228c284813704b6007447941418a82012446291ff00ce342c0649615125651ec8f286e30cfa597c87d85f122720504363836b255e2cca033c0c92c2a24ac2a080670cfa19cc3558c0b0a3e597c0cd83f90092150446285e111aa1b8c75e836d23860b146d940678a82012403381710e09019e2a086e1009247f48668066823b012441f406780ce0324b0a85411896148a04ed17b1c1202748be40c9809220fc6c1854101921b8c98e80c90a821b8433e851f076a4fec0ba8049020a03f418a8bb4819305d40648291019e075c08280fd023a14048cb804705ee32da148c0491b06150414b8c150592123c148836c852f05d42a0947b00920c548f2867d2cbe441c28f83b5203903260248d830206032497d8b51052e479460581dc852f01242a0848f05234ecc0ee40c98206150437086e30cfa0af428f848f019105d60248541027e05d4081828f17a60d1497d86e3057a30e470a80c8851f2e9c9854175809215040ba85230a3e19f437090fb029505d62a08175041b012437191e50cfa597c87d8cbe82eb360c247863716460bdc2b885e1019203f408e85011e1104760248b328193360c2a08db7182a2b84b2f40499b06150406480491722076c06e86370dc50126064820d0a82399c024811d28f647946e686e30cfa038c28f81750282) (ReplayFast.packedGroup 6 0x20c0428f85136a0ce48ec81ff23423df431788c70d561a3c04180870ece3ea42cf8fac867326d419286ab0d1e020c043808524120ce47c28fa10bc617a41c29371246e3dac7c7834186f2228219cc9b5064a1a3c166c19d05990c96355868f010e02040428dbb1af20c949fd92090a32178c2f48be8864b020404380851b7643ec6bc43198c863ec213dc9b5007609ea186cd6b1b0216746bf42db9342231a141c6a32b9d09ee28082f7068e22cc0418087010a2284454887f1136133413d88c9027e230c1e59207116e012446786a12b9e4fc4a5085290c1a42a4456427b8d1a3e62108c2770ec23b9a01dc03b11961404459868f0312305c8d488688313062439c920b214d06260418081025a063a0a0c3672a8900ee037803b116e021c13d889680770b6c465868f0076305c8d4806f10d2020c04081cd025a48340c4403b80760d0c4598c170e9900ee44d803b0d1e01bc4678c1723520844434403b8076253449d88ff11d2020c04282fd06b60c943c28778819b231c040808502820c646d28dab0bd6166c6d8403b8d1e17e48d48147120a00ec189894124520a0c46380cd0cf6244c1a0830d08720ce21a0c5a705e62ada19cc8c70bf2020c040808502820c646b58da517da17ac57a86568283231c1868081010a37042f58140863302042ce859f1bf617ac71a430d810e02046f98dac807710d401d42838e56395414180b885ef1a3c16642dba46a232a166cc170d910a0614089270bf20bcc81a8e3b044a4a2c25e862523924bdc1214283a4860e7a140c50b124e0bcc914867d206a1414112827d925646d427842619cfa250a0d5cc0310d103d694991c901ea06aa109c9111bad070601a9501026d059e06792de823b059c4ae40d388b612fa04ec3490d8e38fc0f08e15015e140404e40af8a8e0ffa04ec09d023a2aa204ec09d0d8e02bc1a48e3f0f52385408e8ae508cd027636380af013a0d2471f8e15068a4d0c06982811dda40842fa80470afa21ac10983e281a702bc04e80d30c1a1b1c6e58dc314c631b414140d386921b1c71f81e10f520d1413e409d815e0d243638e3f0f5238540f08345038a027408e85611d62034c14384671b862a5454c85770c2618340e08f0328ae1e8437b82611556298c4f685d11d99098690b8b4f1dd64f420e0c6c71c7e0d2470a87a9015e034c1a2811d239602741438dc3152a365c36384670f520dc470a831505b623e208ec3490d8e38fc381409d9c4a02bc3638e3f06921ea470a85990c7a17cc14381e1013a1594233409d815e1b1c71f83490f5238542cc863d0be60a1c1408b490ae20094a2b857d0d0207842a8834504d607149a18dc30ac23ac43d0883110161cec13084f102524a4c0c8811d0fea070404e42618f520dc41e0918727da0b3452640afa8020d243638e3f03c202bc13082e9062a23e42b28ce285d34a4c07e835d239109863638e3f069238540f0834504c215844e04261a4ea10f415f84f0815f02bc04786c71c7e0d243d48e1503c20d1433e84d309aa135c1dd826105d20bdc5a88d7485ef023c57293f685d317ac13ec5611d51098634083490d8e38fc3d48e1503c209f449c925304c20a1c58183d90aca11aa13ec6c704fa0ba469240af811e0d243638e3f0f5238545ab80ae85ab4a4c27840af86be0bdc2f583490d8e38fc3d4834506e215dc04781e1061a08a416a84d309aa135c581937f015e4fda186c31504863bb412442d58d2616ac18a88f9003615948e582d485ef15dc1a486c70be216dc140827d0cfa0c54125929301fa0bbe8e4805109e10bae30f8d9304fa2b2216dcdc326862ab499e42d5a4f24cf2169c5c30b8e2942166caab02210af615e9048836b07340da42b58ff23bba154c19302750a8e96889ef12ad01a6488841b082a01a462e41c7838e3f641378fcd1fa213dc76942539db632940a98e4a842314bc1089025039a1b2c2a8825304221264252817f0e5a3012129c211087e12942a8852f0c7e12fc61642118552084429786a1056a0b342bb800f05461a2c12994ec85470aa415a82cd0422003c2bb82a3149a129c22282538c1a094a166c2d521720a8c3f595671d862e7a15ac2a90d1e08442fe82a30c7e05fc18b86cb0aa210d4166866d0d021a0c33d8dfd056a54ac8e2849519de119c38f85f3050e1d32166c4350d1e17f42bb800f0d5a4e3c34284d30e3e2ac426342a9842217f485c82a3059a1b2c2a88a950aee0aa421a8dd1271e183433b867d0d0a134c38f849708890aa616a82cd0fd6559c7618ba085470844169835b059a14bc15184a7055211142aa860d0ff21fac76182db27ba2c2456d42dba7ba2b7a151c2cd0a5e1a84151885b29ba1b3c3068f3f2336294ca1e8a4e85471fac76182110a5e1a8491987f7232a1b3c30693dd1491084615190cb04210a8e0bf852f054634ac42d88612ace1ffc4d242a38a5e0734ac48ace84230b6c0bf82a305d62c84253821085d739bc15142d385a64ad216ed4a705a90b6e166863f0aa22d74637835b15a50b5eab382d58ff248ca166c69723010a8e15182cd21722d62169c8610ffe48ca166c4a7055231bc1ad8ad08547269c154899083d70a8c0f592a4858f0ba449c41fd8ade07f215ac54d1bf90ab635686bd190a338a154c4a727b50a7e0a48edc85134cdc14440ed923603b214ec3b11e19)))) (q (q (ReplayFast.packedGroup 6 0x577c02a824f0a0a213417644319bca34042ee9158885750041b788672bbd00f601e859d0b364232077d46d01dd0986130956a88530c4c1404427a10226ca212c519034d100611b81fc87ef1aa40a4965887db14acaa343bb91ce24f477343a99dc6101a145c28b01f24d742cb43a7842634e44c4841b081e245c62f42ed87ba180499f813f05da08e485b8b6087071884b16891b295a2cb48df43798c0e57d21a0ca5506b62882006c00d09010ce60068c32864b003455a4321801a331a18cc00d10a50c36006924885ef359c69b848900d6353216dd50f2b850b362a186f4856f39a454a428d9cba1b0c45242838f160f249c8427b8d961b9c102427793c6366c65e893884eb1aac91492b70c4e157c644857884ab1f7c3b886a9029213fc3f9402980522ff2108d23514fd081653d820514ce4324524420594f6140453f806f14921744345952683ff500402341ab997e0934636820504e9067625f8f22831309bc139902c821b36d440a8271206d03b62289620819b19bc43240c18a8a3ab437140a38dc600a42b340878d464fca042c6910bf64cca041c4971e1502065318973012e275a03fd359062900ee36384611b7a06bc08b88a2801b370c066803b10fe0204041807f001a072c60b806f119206ac39e873b10061e6c1c182cb1d96197a040c07f0102021413b87630f3222aa041c07f1196062428088b280ff0034434403b8106021c03f87370fd2362c01d88b680ff033400680830102028c434403b80fe233c465800d0076012443488a100de300c0e7873d0e76200c3cd837d06a24fec05fc52929a101fe06680bf021a02fc006807f010e020406083ed01da21cc43c868b033a3ad443e419d91961a3ca6740c1801a02fc43680c10f0a5052086cc030e7a200c91940cd8076228205fc03b114217fc46594351136020c0428fa3019a020c0428fa30f0a218cae288c70f021f1445486a1017e4fc473a88ac819b00ec46481bd0f061cec3bf880911960a34066821911520b6c45640cd801a00ec45088c90356230c09f806e8183003401d8083010a21b47d1886e817f021c04095be8147072c0c6400d919600ec13d800d068e0bda006c00d03fe26d40418087010202141b780a3017e220c48188d306ae3e848608de1033a404447f82d121c20adc91340bf936a07fc00680a306de1a3c04180870102021405f889311e20d4c18f8fa11bc21e040ce876304ee3a444a640bf83fe0034051836f010e0d5460d8083010a417a051c08311ea246448688d925661e144318d2c801b020c0068529014602fc47a88d925664b2c69540bf814600342948083010a226c14188968147028c0ff800d0a9624fc48189190d1e020c040836f11e20d4c6b985e526e207447b240a383fe00342a58083010a028c48c890306de23c41a98f80814707fc006854b014623d4041808506de23641ad8f80814707fc006854b01060214051836f11a60d5c7c040a3810602141aa836f1f0100360ff89b50d1e0204042800d014602fc6df819d01823a4419240c1810a028c05f800d010236fc0ca8fd103fe03040e889188183021405180bf001a02046df81951fa203040e888f4818307fc05f80850146020c35095cf010a0dbc46c835b218502fe06088c7014607fc4da80bf1b260c9205fc9b503fe028c06088c7017e14bc0418081010a2464449890306421e043b182771b26253205fc1ff136a02fc29786cd059903062cc80a3001a07fc4da8081010a0ed406082cd0a5e04340668e34821b24640ca80bf06de02140e88fca818316641da80a303fe04340608085217e166c862410d83fe0dba066c4f7220e3542060c6cd017f2464481835311e1028e4da80a30bda17ac8d08cc523420ed406640a38bca003434795e6801b04342f5810d03fe26d40418081010a17942f6800d1afa3ed40518faf0cae48dc7c98645129a245447f86a12b9d028e2f68cdd017e244c2c4400d821a17944da91a101060204051800d2bd20adc083801d05f20864463830d017f11547e2400d801a196466e400d801a030405f8083010235ac6c08d7f1ade1d642ce8254814704342f685e503fe26d40418081014635ec5fd8fb30422195c1a0923706323e42108c1ff0671028e08685ed0bca26d40ff8211064a028c49b868b067108461088657068314bc4a642118aa612941a0821112322424296853112150d0644288930a6214b444442118102021410843258106020404283a6821b020c042810d1f120c941bc83411f0d0e9e486893f144e223449d8fa31c9e09da1a0c08501062fd40ff868f06820ce21bcccdd08aa120c2fc8e45248e17c21a0c10d010602142a98f5f182e4dc219cc083010a243449f905f144d0c9604180851f12183408681ff136a1a3c04180850bc24dc47af82cd0aa63e1c22a8d87009638bc0ab8c8a859b020c0408085121a24fc513888d27e23e8c34f8781118e1d8c10c8277127507fe03f81ff2a1a0b349fd947b219a3052166c2cd03fe26d4355868f064a0ce4904808501063e0408685e1070a179c9b892371ebe0d047bf433983fe26d416683250db602140418f8d0672305c2f84339810602142bb88c7076a3e0c2cd8c52864b5434355868f0bd648247198d4e859b07fc2d688d683ff26d43478325059a0ce44da8083010e02147c282c103fe305cb3b41ff810e) (q (ReplayFast.packedGroup 6 0x3acc009431b8c3e1972176c3c9120d0a3e0838e81051d0ade306860f056d0b4e251804685330f2c02342059d661ada052c2e105a628dc4b481cb014a28440a4850114ce0a64a3e90a6814b02941708015040a25a40378a77039e1a2c13d8a7f28de2842052ca7b014a08161698a36814b01bc0528969144a073c52484a70df20d4c50840a580de25a450882ed014a0b4c3b58a36814b29ec1698a37149208142538a7701e602944e642ed92d20bb4169831b1b862ce218dca4906362b6456f81cf094e132218dca4914fa01bc34e85d50d6a073c253884286233acc60642ed9b862e92169cdc305a629f2170cdc314f90b4e169850112d22f3c53342d384221b2c2a4806f0a5e28440a48313029e3c92167c1010abe471215ccdc31de90ab620d80468497104c02341ff9b86275a0f1cdc31529051e08181e2808f1e2402381470496293c0ff8a55216620dc05e894083ff1e2402381ff0a02291a0ffc1ff099a1a3450586a30d96092c3c4847f14620ab4a448a2118d21dcc37d877d1066218c33242ad9462282c4b1828b8396429c9c0892e83ff282c365878904961a3ca408341144230f43b987d723522a82023c78903fe39bc518804714aa01bc505826183a242c2023c789008e385c0ffca4f028f051c0ff8a54828f0984345828b028e294451886fd14150986130940114990a2e3c482610496516a0a3c789002a2934345869f04c207fc0a388910c1a0a2c12594350f110a2e375923e84c31e24145801514a209844e382d103fe282c7798a5485172934130868b03fe29544e39567104e216c1458a5105a64bba145c1ff14aa0ddc125847f14164cac30694b10cb109865188261148e0a2c526878903fe295434f824b1416133476382fd29022882145ca310f120984523824b0d7e19ec7f2858e84c307fc52a87890a0201bc130801514a253749ed886104861ffc919818512c509863c48a310a0201bc0ff8a55149a10a49478a5083ff07fc1308a3114161e2402386ab0b32092ca60902b232e053c0a4828b17c62fcc2cf8bea85171e24023801514a2092c34789c705a2484c720879514423b9c0e593a112c5098691a878884971e241458a510d1e00545268261157a092c34580471462258c23f831a8517092c51885ff0bf6271c0238b0508fe4b02130c5ff0bf629343458047049628c451089c714aa0d542fc92c114a1092e3c486c71cde0c4c1458a51149e594c2fd8a45149a2c1486c856b04960984037424b8f121404125428b88521e22125ca451792291a121c2db00dd08be03e9097035d085e7a583d7042e083c35c8b2884371d1c5928922840f081c167941c8417186c10d41f18602420a0f3c5fd0c6a4e1a0efc6910bf64e820e4cb6518e6159c247937108cd05de6e18a70818301049e640a585a22f12027d329205501060208e6f00821abc31786df071a1ba436c91ad26321e3c98d81b90a5207146e1806f14c607dc2528c190ab101060e28041062603040ec838d009e237c98e86e30a5202946e18a1b0392298a052c5f9014a05da0e4c06f03ee1294aa386612ad503060278041071a237c060931d0ac21b8a060c1df009f01040a783131b860e4c1cb81db03aa03dc082931b03ee01bc50d8a63094a05246af8081231a141a020c04118da3bb402085fb298227ac3488395049101066e19029152a01041a482e50bfe4e144408369196603f45cd931d18b608b401c83b5039101066e1902906ee010406088e521ba082c0f882490096013c6ef821b1b5e03940f390bd110e1d5a0f8c1f123424f5444389d6841743741258243209a012c8d08ddf078642f2060c0412052370c17882df071e082c46686d9143619f433f822f229e08b472c801d005e030405b83111c8e27a2117c14f1cc1082e0208033045e082c01580190435082e1c782df1b8640a454a83a9224600e431a8b7f0f5e0ae2060cdb7018248ea086cdb5021a36646e24041a36240a4012403d807a01020bbc6df0dc639dc21b817683931244411418386963d2406b406d83b22f2c41a806d0a86028a08dd31916c901b61a5806d07360d6474d40ef92ca04b452b409f91da1b4a00ac905002901562139086802b046c17994010d2201549eb823924520054077809f212a0f6cade834e81df046c9eb8239245219ec9f78055042e1804a6080ef02364f5c1c182f3085504466ad81831d91032668a8f4302aa401202ac11b0c02500417980c927ae08e4914867b27de044411d838324d2015409f9121055a2272088c0371b4501569eb811b05e618040e48239245219f417a813f00aa14840f1819723d1015608d8239245219ec09f805529aa141202ac11b047240a411d860129820b84064822d05e65004359813f0b0218fc145805506de4d0408840558236500411c92290cf64fbc0e482f3027e082ca568dff00aa0782105c13f0d22581491641c98236072411c93d682230fa408841c9827e0bb428241118862044401b8d05084e07241054431913a10c202ac05502950e964518f1885db046c914867b204e08ec9f784ef049f053c650420b9a02104c8ac411b8c02197c105824f0c02197c32c8489180e509c08d424f8c0219643dd8bbf0626093c1d2862105d90e9609f93e10a090bb609f8601157656bc433424f8c021eec6698601280204fc3488bbf0d7a15c463683a50296) (ReplayFast.packedGroup 6 0x383480d4163a0521aac3708089264a052e9558566817b124c2ce4089817a01240448501289a473c09d855f28f6122435586e10aca0d1ca448163280e08c205ec0bd00920224280944d239e157ca3d86ab0dc200b426482010d06060c28d91b30295060e09d84890abe1b842b28183022e179c0d282758d8e058a0d2c42b0b06069486684690985060e09d80492a9e060c3824201895210f409e801d060902f62af8ac0811302f42af96290aca0804166808916c90806355855f28f6122405e8293005a1b8410085650a020a9c2e2804b1b4209d2166c1a701162d92153c1af068e1c12149cbcb136203ecb0440bd805a1aac2af86e128f608042448565008e14040249029029e0a4c1538d390ede004416680bd0d7e0b6450c8a3f12e2052470742d985a21bbc51a40bd85420b442e585d10e6a22c435f80bd146a2cd4303953701dd0a9e016850112a2012400984d1054d0b362af947b091258a425e80dc854f402c4e542938abe51ec24496290126040406e42318bbe10f2100c489020e038c01b40a9a0aa09cc6f4405d9922143c684402d805a017411e902880bb00b410a8501005a01742b282930402012435585a301520f7c928859b06220c12100c34d2bf902a602e855f0a02011c05488b1040217442e382a1256e1cd2100c5010276053c2b28d388153140409d805d0abe02a4023820118ce3a8c2068eaa84030804355805d0abe1b84024802d0a021594054829304620c440bc82cc84630a4c814823102760a9ca3d84890d5616bc00886ab1cfe186438242a7808e501c04a8e37052102a6706919680bb01748cb883723d6175202ec02d052600b402486ab0a02168c02380a910d60f7c02e92510c164ed2054c215005b02a417380a9005a1aac06a85431a7600a415385671a420d3470a402d808e140416c8019005a024c1ff830d07c221ac2af84c30ca651ea186c60b28024dda16cc2bd01b90b36280813b029e011c71b8e0d0b920a461488046854f58a4215860b17a60374a3d848909260a9c11f9028854f14041ef810990d6011a054c6ab01520a540848181133636540548295021214d20c0c049059904260548d950212040416c81810c1611aa0c0cd950152042416c85ff2806040407e85670a522aa4280804701a209ac02485510856122c4d1845502f2175409d8cdf030226ac0bc80df019e053c1b6864f037649b403182a7135a26bc033897c854f004c97684e30faa1fa49af83ab08de0f9425682a71ffe191c18643e5a1de103c87343aba1d612b47fd42d980f6140416c83df0c1244a216cc0cf0c165004987843307c9042628080d101520a542ec85d707f60f7c25c810905b20eaa2ebc6ab0baa14c41988245233248221fdc0a9008e1aac435855f0dc2033c1fd861906d914d606e8b552ac502a6280807d015209d602486ab04ea175a054c0a90a0201f42ec83df008e171429a886b106e465a2ecc0490d56365c2ebc04f048914d6023807d07be21ac29a85d58d5616722e9c047003e1736293886a8153365418880a90442140403e80490d560914027863b0f691726280813b1a7117162af80fb1c7a130a2e1c1a7247614049284329a8f6150c90485fb197e2d54866832923d116fe35585fb136a0124a4486e50e8516d60248012809f3acc02741c99d66072203fceb300fd16be759939a8b5b3acc58d425f9d66097a2d5ceb3133d16a675989b68b4f3accada45a39d662dba2ceceb30e2d166e75992dc8b2f3acc8f845919d6656e2085ceb30215162e75985d28b133acc49941ed9d6607b22c1ceb3235115f67598b268af33acc40845759d664ba22b1ceb31579152e75985be84433acc11045499d662fa22a3ceb3207506de75981b68a833acc64745319d661efa28eceb320d9146e75987648a2f3acc2d544ff9d663a42090ceb3024113867598dea89933acc6a744bb9d66223a259ceb326e112ae759937289533accae544a39d6655e224fceb3299d12767598b5e891f3acc9d0448b9d6618b2240ceb310e111fe759935288ef3acc99944759d6648e2239ceb3212511c6759932688db3acc87b42939d660a4a22aceb323c110f67598686886f351c4af443180de25cc7618a2c885f3acca06442b9d661b22209cf311fe6055468043dba8ae484a1e5c485015d0b862fd8cd10c3e2774a5f42119d6652dc40841bd9d6646a40ec803a814b036c2174013814a004c51b40a585c248d4052419d85c612fa052c2e1014a053c0de804704222b640a4819d094610a45ce419d814a06f421f82e1062610a40ce421194fe02942a481bd087e011c17084a10a5e0c4c21484bf2259029605282e106262cac0de843f18a22bec1a581d904221b2c92b816d02d62fb40a785010232011c65083a5289a553c93f8b1723da37541e390b51eda09c44fe41bd837a296475982e1014a0844365964916f50ea61fc86be84f73b7c02341bd8a0a3acc17080a5029e06f4b2482e3159a2e3c25f81490ac60c4c79141bd85c202944b682e1159a2c4c5c78c410421004e170801314ee0ea40238a1105c2004c53b801514f6019c53c4013942206f453d82e104f629fc00989cd06ae55ba0dec3cb05c21a2c1bb81bd109e482c2808047285a299a1e5c2e104f629fc1ab92c88787172c02343a9841a25021cac23d18d90e0e759964880273acc00980a48683))) (q (ReplayFast.packedGroup 6 0x79e06d81e681db0ebc07644a1805a5992005c043001511c601681e488df164457d446b871e569222cc01501b10fee1a383fa87eb035467941ed803607b21f8d5df1d810f2635785c081e706641e491eb0bfe0d1407981e3010607dc7a790410e9a0ae21e4c199010607dc8f581e328020fd47a794570b0d06661e481f7093e0f240fb83f1074e0c341ca835503321834302940128ae10ac22ad1af05962b22221cbcf05990f262ff940128ae0c34424877b040a0e541e48199840a0e542ff830d2802515c22a8198886739cc1b443c9856e09346cf836883330e9c1aa8141247d02ce1e481f700de110c41884330fb61ffc009819902ee47d41e080b323f2399401284970d02373c9c14443a8ae4f84a0d443383ee01bc02384a711710f2613592e6833325240cc81e307820f5c8208f4e877b12941d94385a9ca078a0a0c6a306d1028e317814080930e9c0ff9065010601240fb8013029e0da418a8ee709a20524354837b038a2f947878351109e1f8caa580a2828f020c1668081074e073c72a8147098a3632136c08117b106261a893ca8217042c0c48db904da37220c4c18921550d2684b84f085130f24023426f8512011a12ed09709e214120c0c4752055020e37380830a15042e8168d9d04de40f2041c083005a4c341d94083809200b421f810b1842278c2fc862101062d8c1c28e4507e20d9c264410b8c4217e4024843f005a04fc7a7874d01060d241a1810b1616011c33d81e30cae17bc24b9244810710fc09f8f4f0bf218840c08be704ba078c33d8c210bde176c023842101063e2a0c0c6210bf210fc024843318423abc1de8ebf030110ce31085f9087e01243a684331d5e1b7c71c810a886717e421f80490c4219ec3578cd90bde078c8a791bb062a00e212ec049157e4c144f1825c88631aa496d441b8942011a1fdc30325a90fc61a484fe82df05bc00943e59b8610c215bcdc3056d02066e1808082fb370c0be43e19b862bca1e9cdc316810f1e6e18ad28767370c53143ab9b8626e21d3cdc314810e566e18a2c86d3370c50d43299b862ea2193cdc317750c766e18baa861b370c54e42e79b86263216ccdc313850b366e189728577486402342af8b8e011a14ed5bd00250a4e269801284ef0b44a578a0e84bb17fc12e86251c8908c6358843c84373eec00941f383e610f2100c421037b147c00941b390ee004a0d2caa3162900ce02386c70a0207645e581bd02d6450408c803305762d920a5c3c7008d03c62fe93e7008e00941f980e1862a448a063d5f7008d02a6096947f214d029e017831c8113031c0094069913e004a033c34b09fd013e1a185748077445c889850f1f2900ce2b38501007621ac293944d006500ee95680310b9900b6023808900ce00ec435806719a600b2019cd39042601a420d8415194900b6016804f0076029c30885430a4e466c01985d70d49029e027803b00ce0224023886b0c2240a41198e308077013c2a1809300760af4658403b807640a40278611046e38c201dd029047a01f40338089008e02a4053803b0a0200b402389fb00ce27241e3891d14d5029e05380470112019c03e9029047a02a4016916922ba03841f9835f19a62802070c5d126362752053c501005a012400980470112019c03e9029047a02a4268804f0ac2029c01d852901c20f9407889c90c8e103c6f484430a221fb448e835f2636202450189a1140903c6814823d00fa011c6f8905922c203c48148237029e422c32781b307e1038620a89fb081237e482e90f5088e1c540f48237212102a607080a9082a10246fc905d04e643d2054c3e50152103c6f8827320b10386070814b081643ac82b82731bd9052e880906304e63812070cdf521e609cc82d40a7814e400c80a840b1ff5029e0538fff081e3fda053c4150812401a033c03b0a02546c1ef85bf009e140401d91f3255a15b42b08089014e0ecc1ef8067205217ec15740a7808e0f84028814a80cf052c023403b811200b403380cf007633bc053803b00ce033c2808089126a00b4355847123aa50141b4834e814f00ec0448047005a17f423584630f5a486201dc0670a02022402785610a86011c01d80a70d8e046443586111cbe1752053c03b0112011c231846b233601f4435403b8d56013c03380cf0302140404489350ac2150c024803b014e116497c40a7809e158401d9489037a019c280808900921aac23383af0c6e058c19485c280cf14040448935009e15842a180490d56037403380a701c200eca448467075e058c0d385c322a214642b8843c82c72df44518571095103862fe80e080cf14040338089126a013c2a180dd029e17f42b0804702c6069490c8462834b04ec2b683a682c701f403d894b08d5019e02785610112011c28080670ada40a40a78395029704ec1d340678c0e013c0448047005a46ac7ce87ad0c2221aa027c04f19a6013c81486ab0d7e005437080890a0200b42b38ec50e0a461c0338f7713ee0914255858d064e10aa033c015008e538430383d302763044642821b054204740338734809f1aac35f96290d561b8404485012052013c4f192b7232e09dc1ef9325012631cc0a5404f8d561b840448501005a01240b185671d8a461c0c18e0d009d060e4fb8245053a15e20b1d47b0d56022428081630ace075c38283472b3a4c720b1c6ab02c6) (q (ReplayFast.packedGroup 6 0x40120c4c06b00521404061903f097e39340de8ac70931036625784dd0899030e03582190051028603580290a020f6410c84be813f2254125873e80d703641eb809f0052044c285806b01420624061808506e9062628580a10052041c0808189020a0f5c04f8d972572044c41a93cb018631b413483f11d063a048cd814f03fe08c40e38017186d08c604080028313083c925406b813e03641eb806b0986122479f40d99e9e137404f81f6814310cc285409f813e12d4285409f805208c46038189013e1d7c1198388813f08c41ee8f4f07b2036401484c1013e0bac050409f892e0f0404f4231846200a415b8f4f05c2548215bc58110b2388c5b48cd0846300a42288cd0844f10741d340d98052036400f83d9026a0e8c11382b724c605c41a3953c844f334401441898b76194c4fb40d9805203641d78cd081b311641f184b70a15027e34587a10f8a0ecc0ff861d059900a6014809f07de468c012409f813e00a4041830c813f027c1f7806e813f00a41f7809f071a0f5c8d19401071a036466791b900220f0411383b3031207fa113c38d0c02530406c81e3074e02041798bd71576092c2cf89eb02022f0a0c4c0d903c61a7c36584971062387c3e382e70892590417993d70842183411383f1031248fa04fc02906d208c41ab802903c6125c14981d1013d08c61bb86cb00520fbc008838d07ba0f541eb91a321f218041b994c110ce50042b88cc916c208c2014c029002a112c1f78497236a12f421f8a8b010628ec548806f06ae521c1f981490a23265442e443f855e020c54b806f0a5e10fc333855b0fee46549ec8a3c887f14bc04182e313ca4ad443087ff1e2e156a014c3ef2346393406980290d7e19ec35582f70bdd00a61f791a3087e1444014844b087e0fbc8d18bb31c9a13ac24c81bd09a214dc8f340298a32112c1f791a3097e10fc00886ab00524a5c27591b5029e06040c193f50622113438291c5219a052476c4519887e0fbc8d18511089612fc008835706a62ecc355802909d646d40c08183062228aa288cb4b055e2d12258d5af2292131a225c43f07de12c48d1844b15d112f618982248963005450a844b855e10fc1f78ae315da020c577852f002a2b9c24b84291572251486b443f8c7e0fbc1e184dd097e0f5c54543ef8a02078c1f7838c88670c541c443ef878604fc0fb439d8526157c0de438d83c60abc7a743898aca13bc8da824e863f1044897431d8a12395c91442b7890644aa100c4870e6106e629b852b0639064629794d0831b0ecc09f8f4f05da0ae20bec2891c3d013e0cc804f072a0c3416681f70bfa05f41eb891d07e2108421a8161133a50ec95386630fe20adc3c2839c82fb013c1ca830d059a515c219899d0995051618680f3076602042888d31028a05f41448f4f027e07dc16987a11c061f1429b818d089505f62b380f301020ecc0ff82cd02fa14dc1f7818d852608020bec3b31c0637bc1698e83230e07dc0018c4d027e054c42c92ad1ac1051628880f31a6202041d9830d059a125c2b28d8f0a6e36140a282932975046e20e83a701e610fc1c4819102fa0634258937920ca046c5cd81e3177206e41f98fec831b0c34350945f099648fa0bec41d074e03cc0be83b300820c7a0bec0f3071231ac040843f059a0c34360873d031a057c28c817c8323125c0ff82cd010604fc25b84b5097a0c347a783b3010231ac144861d0f921cf40c8818d1c0e057c83281b302c214dc1ca8b671bc90e2620e83a701e60e342b3937920ca14740fb838903720c3442485fd272615d48ca857d01ba0e4ca0c8d330c66078a0dcd06503721b8c1b481e3029e4c1c0a483f31e5514762b3851d07260a0228cd45f03650e261c48574871b0ecc04085670e560e3416981f705020e4c27f438d9bc60e346ed451182ee381c377443f81e6144404083b3083a0e9c21f830d038a1e843e28519089610842b38c6b02fa517c28dc2930379146624b85668a2303cc20e83a7087e07141669483109246541b4850d861a1a8c36884cb0bfa34fc23b8394887f0714832808303ee0c7c1d99379107a159c0f184b107862e6c5dc83f3228d0c7e1b481ff059a10fc04b831f072a51ac1b393cd220e39540a48d56863f16d416681611f560c7a20ec2cd0396143420e81f68a1b020c186850d242e0d5c1b4450d83960b32265c30d03ee183430781e3086a001a20ec0f324261e5477381fe87cb10d426940f3859a03cc0cc8395010607dc05f83b30b220e9c1f2865500dd0f96424877b0b6a058420e42218c6a10e425c8822817f088428682cd24261fe403783a7017e144428688490fd20b341f2801309960a4c5e6817687cb03cc1f2450d833203cc1ca82cd0b6a08840b0850c8a2303cc1ca815f044214361d386c10f0a107669e8368808f1074023441f883e011a204c409008d103e2078046881b103402344118822011a20bc417008d01de03b8046882b1054023440b8816011a20cc419008d0f161e28046894f129c02343f387e6011a26ec5d1008d136e28684dc82f314340bc44d98a1a48ea0bdc50d02f5004e290801289a7148c00944c98a4a004a216c42d002510d621a8012887310e4009443b8876004a262c53f002512e62a2801282e705cc009417182e2004a256c4d9002512ae26d8012844f43e45c341f983f2089a052c5fd0149) (ReplayFast.packedGroup 6 0x8e07385fd01ce008c17882e5023e02e4874846f003601b208fc02300660bc408f82cd08de3a94036c5b500da0d9c26c411f82fe00cc17282f3002e078c0fb808106d2000c0a481150786358a073c0e70066160c17282f101720b7c00b808100060da423f8541084604546e9822d0611039e0198583059a008c2a0847f08ee00cc2da81e3002e0e540b0836902920bf407287370faa063c90f809102ee062c5ca83f303623c7a072c39509a21fa43bd921b0a2a0c8c2948421049a047c370402381ca17ec17982e505be11dca6095e90045039601982f30596078c012945726da0c34a9781f68133039c0728e84806714047378313002e00cc35f867b008e04ec3798c51191a045c23740338a0200b47378313002e074c0ec834b179604648a0816b18a21504019814f263e11bc1ef8e9b02da2fb48e683f5162e076c09e927f2a9e007456e8001049e335404c8cb5188a09c440f424f881a08a6a078fe283b731642068e8e83a714047378313002e02de09d80479d2e011c74695ab1d1e092c2078c59236a3a4a023c41508163a4c5dc8e8e802f005c0238e0706260a0402380171c0e047401689471cde1cd41898b4305420f0c05b835106b610dc1a1948107320b2c32588271052201c40981d30bf622c20e9c3c30ad642249f4829926ad02de0238017016e381c737873505420f0c016894716861a7c08e831303b61b4442f86f70c960b2c27a821d2b4d02de0238017016e0c4c737802d0e6a251c08e81d3068610dc1ad84290542405c967885c83a7251c39a869f1dfe0e841cd8b4305420b2c1a886d1078620aa093c149240903360669204808f04a4b0481d9008e159c2c8858308be012c1a581a9002e441c0938ca0831307dc16983b2808f04a42c18047016f005c28440a597020912023c5912c120c4c62880330abe01f405b935d0ba5005e2808017027e02947a78189092e0ecc17681d303c60e341f993ed0f66011a0e9c927002d062600b82f30636140400b813f1e9e02941d982ed01060c340f1838d27da17e44028369016b11dc3b88ecf0729029633a80178252005c0c480a5016a140409480170312013a0cfc7e709f502d605a81d30ace04a400b81890a02044c1d982291c3a34c412791b5020213c46258293033e3772127c129049d074e28080b50252005c0c481f703a613c42b2829304a60ecc169912d014a067a129c5010252005c0c4804f045304a400b81890149074e0948017031202940ed80b52cda1404094801703ee13ac2b281d3033e06cc0de9107043e0b4c21a83b283a7053c85040b5825214042af80170312074c05a8e1d03ee07d61d9808105a6376a05ac1290a02005c0c480b5009d074e0948017031201f40a783eb19410626b0481d9069601f47b881a8816b005c2a180a502d2450200bc0b5029e005c2b384970a0204a40e984f10cfa1a0434282930b5607d40fb830d033e062411e82370b2616f47a7882503c507d626b867d02520294a79834b052e06a20e9c0170ace140409491b500d634e20cfc537061906260648189190205446564189825210340ab825282fb349c68f8c9a802f053c00b41238246400c80a824b1955048e0918411081e32ba091cca7055a401a00bc1290abe005c278867d0d0a16a4091821302fa094c20b8409194d05f60ab815118f2102463d41238252005c27886850cfa16a434085010abe08f40fb859302463d3c0a884dd1e7a3d4c2048f448247164c7a784dd202a3ffc2049006802f04a4280855f0a5215b4091966d047a01f403d8ac52c1207dc052830d0d36005c155860d0d9e31b41ed885a802f054400b8d5f1ab6103c6b14123825215b42af80c3842634e4156840f03e902d60ec850103ee0e4c05a8199059a07fc027842b076617ec1698f4f28ae05f205ac1d9014b14041b482cd0b6a164405280b50146222ca2b839506a24872052c5010b220da40a486a9059a41942da84d103c6030c0f780a507e60e5427e82fd02c21f84acc877d0fd614a4191851526f2093421089b1023f19ec9a840c38a02078c2c881ff06d2052435482cd0b6a134404181f707660104094904707860fcc16984fd0fc21f943e187b10c3a107c1e0819f03a5029e79181511fcd0286896850f1f35027e05084eb0ade1ab41eb83d507ba00a46cb892d087a365c3568b7900222d848d08229006a047c091856f095239bc4a08b3f046e08cc04f83ff29ce3474771881703c20a8c4ed82ab1c92256a04fc1e1013e042c4ac895512a63e7c4ab40a19b2e13ac2b786ad087a02841ea83dd00222d8473786ad07aa30441ff8b790d8e4ea49dc81b681431ab41eb83d507ba00442bd803509de0284091953d0d8e3042050c56f0d5a07b4608402980d614040148015234500a660380290aee01ac06180a1031200a43568501002216f423a8e6f0432029a085c4df0496042a0e3cd0104964512053c1c7014e10f20e3c3d1097d029e01a8123095205d4053845d034d0626014806b0d5a00445818c070af5030e0358029043201ac27580c3090e1404726873103121322061cc0700d600a428080c323be116c0f08941072647a2061c1c700d600a435686bf00d6140406180d8838f06248da81b30012071c15b824b2002143c7b442b7990e143c654418980d600a4356903f031235a409182318aee10f20e3ccad0496))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc16881cf028e2ffa0efc1df03b605fc04181ff03ee0e9c04082d103ce06240f68e5518d6304a0f6c08317aa0a3c13641e782fe10720efc01700de005c041807f01720da20edc5ff09160e520ecc7311a7635520e9c4ed0326013c0de41c98822243c747419f8076105c02c418fa2423e5c287911c831b0634125840f19e1063618f8cf4831705ac6758411222105ae204841719d905a6341867f0b72124c04a414582e2004a04bc0970755050621a8462827b3f7c67483cf02ae045474541399f6245f42879178824f318c75c824b1d4d046e68d850f1a450446253864881e3314484b40e783a235da059c06707661a2c2c081f703fe559c4278827101202cc0f1802501ce25bc820806f05da05da059c377062e14f2033c3170b02019c0ff80b30bfa11ec0f383ff0792078c00b80f080cf1a2c0fb81ff061a019c4c283a680cf1a2c909885b0bfa0c342c182cd06d20d6c286402f83fe0c5c05990650c0e00bc29480672836308436e86e105920d440e4811a80cf07fc18b80b3199a419423d8571042e005c1a7402f83fe0c5c05993e10b6a1344610941b0c0e0c5c23d857100ce10845c98549005e136a033d1a70b690126186804902361a6c91f860d09fe019c22a83a6809304fc0248017074d012620e835500920e52071c14b26d502960ef803480ff04440374035891e012403f8035010a141a01ac0a51e9e01fc345804910621ffc3f786c10f3a17e401a834701c60714314815f25a601ba071d55507a63b9c1944087861a51940374035806a0d1c043804900fe3d3c34580e3010a06e441887ef2436057c82540e38092140a01ac347010e42941a0848f024e15dc1c1828d0d5e099c0f6803508e60d7a043c1271e9e1a2c33f80e3235a18bc29486e90dbe2d8419883330d4a021c21093ae81c701fc65c8b6101c605c404340e380fe3d3c071830c824f158c03f8049070602947a7868b0f420e9c03786f703ee0ecc073c2d11782193203fc04900de0e0c03f80e705c6134429583692a8e04461de81f681cf0d0483280b481cb023c264407f870601247a782b902ee0ecc8fa87d70ff2158c03781f718e212940f180a3297a0c32024c0170092123c2fe807f1e9e038e345945f06d20d5c1d34049861a020c0fb80171e9e02943458341074e0b4490a804880ff0d041a38171091e01fc852833b067e02d416085e50066132426284ab1646554203fc34702e207c4043848f09fe0d0434283030026132410584c5011e179401a833d0c521bc40ec8b231d8a01fa05cc4d107d902d61a381710526410c1a38171010e07c4453951c814b0d040ff40a19e42004a043c4ad08761322042c3472a0205c414984c903e2410c21d8b6c80ff0c54120404f8142449a019c17109a5008e08b8d68802f029405c85910066021400b802326f215d42fe9393068604e403f847b06d20e5417e804f0b6a46b407189b102c2078c203867d184203940a4873707e648bc0c7818b012206c42788111022e05ea027c57506860e54186804f09960f940af8086804702942c880e7016a31ac0528591010a008c0198017061a02041b48003022a05245e88145023607141a8835b27960e5205ac0e7014a164404280330ace0714395808106d202d40a2811f83122f62073c0850082159c0528591092e02148d68023018216d401980e70ae217ec6368cd300123002073c1e31e9e0e341d9828927da20343e38081089d0296042803303b20d2c86f8b8304ae13fc7a781f7014a46b40f18bc106d22ee40a483f31e8902960428033069613fc2178583004620d41a890df03b2039c05280d104ea057c0b895710619029604290df1796008c41a8365069610bc0ec846f16ce312c117816d066a12242fb857f06c615dc11680a481cf20d486f924322ca130a03fc08500660a0403f9482817300cc16640858b2200cc05c808506d202d6041830d031a04fc7a785f9124e078c1c693ed016a2012042c0b90a52008c019811f06d202142da80c1029e0e540938149059a02040bc8161247a3522042c11f04ae00cc05c8085283634c40c4855f04d902160198369061a047c29480e706b602141ca411f823e16d40198f4f017214a401181ff06d21aa42688149024e0b341d982890312187427d87df0f81049e0a485b509a21aa40ec8835279a0d441ca8c3d033e1dda08fc03328ae14a408f835101cd047e08f8023106a0fac9e5411f8066047c186836906b60e5208fc0330a52515c073c06d061902e6217867500660da405c80330a52039c83282cd0d520524ab9816103de0e52073c033017217f423b804f859a0c341ca8d3f009e506a05cc5fd0b6a14a4019847706d20c341ca82fd06b6049a036c1412521008e01982f305ca0bc416f806d01ce047c011830d03ee04f405c9065159607d209ed06505e211bc0b5815f06a23a6cab884c4804701b4019830d02d2047c0a782f301ce008c178813d0ace130c62b848309120e74a6585371fd105a62b28017006601b4073811f029e0e3c8328e9b02d24a4c58c81d31e3a31d420b8f2283a7047c073801700660b94036814f03b20e3c39590651d3605a458c9293057611040a483c682d33a5470c83e109ee3a642498e8e827b00cc284411f804608cc1c5839706b20b7c74d83f50b76124441640e7804600cc832800f1d3501b6011883702d1) (q (ReplayFast.packedGroup 6 0x39bc01d8501205205bc03790d9094e44ba0b7c97100de2a6c16b8a8c82c3009473784bc8283272420d82d313fd04fe5d78024827b312c28d4139804a00ec1898e6f0d7e40a433e867b1c3a04e409e939f073e52042c784f124864b8c2119294827b009435f867d05e20d2401286bf0cfa13c4012813d070e38741898e6f0076108c12391e90bf64b8a09ec0250272387435f867b0cfa39bc189803b07361b1c278858f08464b8c1234139804a00ec2809309004a00ec2808b6b0d7e19f4737831305aa32ca098d05920c6102482e411fa9f212fa089d19b07fe01740188d6880770094189803a81af035c1568415081e341a06bc0d71a1e102468b40e58706067202ec0e501e2017408984190237046c64b4113a2c6143c7d2405d855a105402e40f181e20ab420a8d0c81e3348c20c916681cb05f45e384170271035e20b841122c100ee01280e5069640a491489410cfa13c401d80d7070603c492b9039076a09ea06bc02500760394914867d09e204d41a583f9128240a4089839b07422b1487480d717da473413d4113804a00ec07292290cfa13c48148501252605846aa8112807700941a5922907f240a4280803b295211b417190f91ab100ee012894117720394914867d09e224ac1a583f92052140425f838308a6126492b851b032600ea024d11b22621024892403b809200ea089c27b2336064c0cf81d281cb00941a583a9004a0c4c07240e7810233b2072c0250a022504628966d044a034cad580e181c202060c680812245038667a8ced00520632062c171232503061a28347054502fe15682b4816328fc54d826114310296ad58bb92206105c884409195c614bc5774081855a447a035c40b083233b2033c24b0451012e0c981e080930164206818e80831c140ec932d0e6100be0128015097d00960179401004900be06083a7004a01ac285813f031201240358041010200ba024c041059900be0ff80250a1604fc033806b004a142c09f8049005e0a4c02080bb018203845ec8bd502262a92020c02518da0124012804107aa15cc0bb858e80830124012802f052601ac02080c10122086c2c68075014a05bc14e84c9091a2a7c0d3804b2b6e576418a9279027902960248025005e0a4c04b8b288123012401782930122025e04580e4812301240998b29004901ae01780250c0e01241eb80c4805f0094048802f08b2050403588490fd246540208025027e06e47bd80bf230501ae0208025027e06e46aa81ff07660c34040809717b624b4a13402f81ce02440178025009202c4052923d19a60204035811e816302440ff80b105a204c404881ff008200bc0bb848f01c20b620bbc5fb004904c6a7580250c1a06aa058c041004a0c9c26880b0812f0104012813f03723554012813f03c6488c91e83f3184637dc063809681cf02440ff8041005e0094186853701ce07dc16880a50312020491e8fcf17aa2f6c098826c81cf0c3429b8025027e11646aa8c31083902fe210932f004902c629b86a129da4cc48d34091816202440ff40b1ac220092048c02f016207dc012804907ae02fc9f28090817f012405f8024816302c40fb40bf87860e12058c799070622ac166409185a2009402487630dee09e48c58091092e0de2017c0b1005e0c32058c1ff072a0d5479682cd004a14dc22c88e100cf0b440fb4035a336146a012c025006a06640ff403580ce0ecc7a78289004a0c340588035072a03041d3835506de0da418a9103029221649568f1a80cf3d3c13580b1017e009418686a1006a0e5406083a70d16019c25b80e6817f009418680b1006a0e5406083a706aa02fc7a740e183961b043ce8ee703ed02feab3885b256a01ba058cf4f0d1603041134025810601040588025017e182c9f380e103c502fe0bb802e816302c405f84bb008102fe0bb92e7008102c60bb80411e9e1a2c05f80c1069e02c2017c04101060304017839482ef010456380410706012404181e3004a411c070c0c107e603820b0c293032607540d984c9028f215c142400f801e03ca0a0c041061903ce2a684350a35030600b850a816315d402040498092141a036d2031975012600b804903ee05dc03682cd074e1a3403680f303fe529c3ca88aa80ff0a64060402f80fe00bc7a74087886a119a036c06d014a0e52036c3a706d20d4ca0d884925fe1dec0af9189049a01b40cc8041016235c40e2837e80db0e9c1b4804903ee506c1a992c103fd0126041941b074e0124186806f2426216c036814110a20e52036c06f28360b340e78086809305dc1d3941b01060c340a3839506aa020c18680490a5201b20a3c13f006a110a073c3551aee039c94881c52b2601ba0a0c3471eb600d2092c12509b5031621a8f3f0ae217d41618595028211a4980848f0189010629980408183137433540b39daa31a2051c4f103e604cca4b81b71c5101fe04180b3074d010603780a300fe2f9c03f83410b6a010418b81e301e60b34a2b816124460fcc0bc8bf68147164403fc07f002e01ba03fc06f00820c5c04183a701663d3c2fd85710b6a31b46698c011306036c2a186351d5101061ca808300fe010406080a3268e0b2ca2b814703ee0ecc0128942828f051c2da806e80ff051c2da806f072a02941138395014a076c03f82cc828f077c1ca80a5059901fe2a8817f010607fc0fb83a70102) (ReplayFast.packedGroup 6 0x4e40058a0906aa281c0a38347029e226403b83510036159c08c852904265134aa08b710c52057c03981708037005c0a38139001628241aa8a07068e053c03b83510ac2006c010805b0a6e028202dc12b025e15840e280451ea2054c69191871dda08dc5ee906121360f14192401b8ac207141a38899289a064caa08b710676006c02d86850d061bcc0098a150a6e0a645ee40219d6e008429b919b0065051e00b8139141204ec4ae811d029e072c72885611c2a044c0104139802e002c1ab8077029250441a8814f1ea604e4294856127163b844b08347023231fc20c815709cd04e600b81490ace3d440e285370152258406fc347014305c40504077802e28d41ab8a0e8017002c00b8045027601dc36580df029e56bc8a481dd042608fc03e823d046e4724b36801f07fe04e40a38eb91d42102c75341478292047209cce211e2a357c7788f011e7204b40f482991e75037e09d8e9d023a05240a78f2e8017009402286cb02fe037c8aa8139029e15847978ff102aa054467f8e9d047e01f408c823d0eaa425c8718de32cc241446b3800b22ad04e606f856722a6053c0eb8f2f028e450c8cd81390d0a14dc0de4139804a051c8a1804522aa1af40bf853108e6124c8ab815b19fe054c20c8e9d22762d1c0d0813882b701148aa823f00fa4d348718de3001641420a3d1550816092c89d918719fd037e00b86cb06de56bc8a483471972037c6398c15058a051c825815f2ae205c20a3c0170d9645241b7868505f60c0414d8e290026101401e8875142d037e00b836f068e4524ad7856116aa037c1fd959e81bf005c1b79149068e153a053c19f12cd01de00b8a0f029222d4365807712ce033429485370ace0a7495681d71ea63cbc8a48c1508d63d5478a865d0c8629ba04dd52b068e051a031c02526b6164a027c461096501160228cf1009e466c040404f804a018c7f3814f008a087c04d85010ac20aa402784d28137005c0318fe7029e011410f850503c24ea427681d303261cc42644063808a33c40ab8ac3022a3a4a022c025002e056c0a780a71d2601347f3909700fa2b140678ddb21b6011401685012cce550409d81171f3603d41a6834706e209a4884816521750116012807d1bb6056c0a780a71d2614142779115008a13b40268ac521b6425c06f80d101263c8c0318fe7205244bc2a6840b225a447c1ff8405015e466c01886ad03e605fc28d8441224e013c26c809b08f20ccc38483392211056e01280fd027a4724b36801f222a14040ad911f063a100a0adc40b225d04f600b96648223129c5c540c781a2036c243813c806b15b401a4085802e0d349fe8222801f005c0424007800e031c0ad81cb02222a6c0b78a9707860fcc0078191804a005c1df416f804a0444063816f0a0206e20b7c1ab002e001c08880c7153601bc25393ab29ca1fe4ab38a908223005c012815b0396031c01681e1022205bc0c841b7897e090c80a4191804a00b40378191097e090c602955a83230094016806f29ca1bfc546416f802e0094016806f018e056c0f086ab0396129c77792c70ff21ff41a886f727f61b7cab0860d242619246028029059e02bc1374111804a072c8cb811115260fcc50c814f053d0446012802d00de1aac2538eef258e2f143fe835105a21bdc36f860d02221374324411182220f0c0b74111804a00b4088806e82df274ca008a8a82b7009400b80c7000e28fc521802d03c20094016806f039a129c71687fb0fee1c9400b80251412053c0a482551dca092c0ad40c7802e001c0418a43035601bc0e7819d002e00940418a970356078400a8a9107e60abc007d047200d001e012850102de01bc29781d5000e073c0c887f90fee1fac8ca82510c1a003c0db8f3f018e559c54640c7818e56245454007802e14bc51f84a7018e11142aa8a3d0c1a1fe400387eb036d07560128017002a180c90892330fee4654128860d0cae196424b82cb178a559c51d41b78842460c21a400f8c1a01bc29786cb000e4f7c007416f804a1404012801700de073436581b9002a06dc20d93ab0ff214bc2ac95670cc205ba0dcc01700de07340f084bf04864eac602922a836f2bfc52e41ab8a0200920cfc017146a067c53481ab0ed6283a0d5c025002e28d40cf8a6914e61aac0d581871b8d06ae00b802514e6067c51a8a69039e07840a78be0833f0094016807714e5067610c802480ef005c3508a35141e0d5c0a481cb019a24bc29c853b0f2e1e4c3928775132a46540ad830f06160fcca27807705fe0acc18c411397de466c1ff801f076e472c08981bc8333005c51a954914d1063e0128a6b002a29ba0bec7410e7e102c390873281d3009435580e92ac105de8148024823f088408f4147828e35540b8833b0d0a132208dc17d02ee103c08d417782ee34520c4c7a304b505e608b805309b210b423241779a22143c649416f95222854297954680770a0c7db40178076005c2824139999a5882063c4a7278d00ee01283130075027e0128015013d00ee09c80c70076333c03e816e818f009430c80c682c3250401240c7804a04e406391b5005200ec28081612266053c788416f804a04e44a080e7831a56ac07340c7804a39bc09c803b0a0210a40b786bf07ae1aac0bb806f05b644bc60c8ddb0786261c0638a5e82ef01bc16d8a9b183249da0b7c0250852))) (q (ReplayFast.packedGroup 6 0x19c67e8045016e448c20a8070816f103c2048f271fd644640a884ef008d01c678f91111fc613bc035c1511d1d019e6508b47162e019c02284151e21019e6508b47162e05845dc806b1e2101660bb805880cb01042fe808680b3019402c8161000201bc0e883f300e22bac1578feb00ce448a052c06f097e0444022407187e6052478f8ed700cf087c202406582c205dc54b4063810612fc2fe8435023d01660bb81528093041c0cf4037899a24948344001806e0124016800119fa101414480a519d100060d5800100b201240fd8001005a3c7c882822103ba05447f140598356000405b40498356000409d802d008e00364a3811d06ae06e409681d28003000400680e70aca157c01b95ab035632841d28f1101da045c14e806700b1003601b80010356003401c810304f619ec1a08049194255049c682468093534c2c9858f1b421b1cafe40399772262a006c001001900c61448404801b159402281d70ac200dc08180d70cfa466c2018405257a06f401880db2b4e017426c8259091d000601b8cfd00fa024c0d5802d001a00e400083470d2a15940eb8045029607e41448b512b4d00e601b8cfd005a46d4b36804504424414207910c801b00dc67e807d035600b4006966d230e033c07f8695069a0d1c12082d90f7a0624134400d806e33f403e81ab00020d1c34a856503ae011400e800c806f06ac18e401d88121054891400d80e20bc42079118800306ac01681a1000208ec562831d003e100c031800d008a052c16c80c122210036562801f03560c7420180ff212e08d401681a10aca003401b803904860ac2000c02d034201c40d580010abe04048e4801f2512007466980c11e3a445c27b82f0803b3c6c3d5910a800300b40d0807d0356011400e8257212e599c9499541289a100c06781170ace1a5411681bb069a0004134806519a6094461a8d67021a0124120832121a9007603e92710039052e88184092209007603e81a71dda01f40d391cb0ac200741a08045005a068403e814b2206374c82284471391052e022802d034201f40d582390482069408682d30296110413482c30bda2dd4af88a9a834f00b40d08567034e0ac47d384410349009e9448485003e513401381ae81cf06ac18e80e685e70b0422d84c9065610aa0fcc1a103f22b72178d1112cda33b2176d121224a1b348824021844200820ded19b0c2206f2175c01b1a82054a173c9970836129c4d442838d1a029a0c4c18911f506960d2828315a90b9600381b885c30444037420f8a5601ba0c4c20f0311093e0f1857a818308e414c824e802f005c06040b1802e02c2020c01700810b7e00b84b081b3005c06c4025aaba0092016c02d00490b6e2ea8024857b0af401241a5802e0692153c017054d0b6600b934085af0fdc0124015802a009216ac017249d077600b81dc859f005c38142cd802e57fa0e0c01703810b2e00b84a1004906d600b81b4841b083401242c9982200920bac01702e907f60fe80248547005c15142c5802e569203cc07900490b067268024835b009400b81ac8577009400b847083f3005c0fc42b9802e27e215bc01726e90ad600b8f168567005c33342ab802e390a154c01727890a7e00b93348537005c69a4297802e5722147c01713250a3600b853c8513005c8a44285802e2c42141c01715450a0600b8ba684f3465c0124275802e12ba138c0171c2909b600b91c084d7005c2264267802e25da12dcc470049096600b847c84af1d540124255802e0962129c0170e0909464828024849f005c4f34243802e2792120c01713b500de00b80368473005c376422f802e236a114c81d0049089e00b89ba844b005c65c4221802e56ba10fc01727510866ab08024842f5434012420b802e541a104c0172a0107fe00b94fa83ef005c82541f5a8f600920f8d43d004907bea19802483db4fec01241e7a41200920f2c6bd0049078e356802483c31aac01241df802e25e20edc017131d075600b88f683a7005c51a41cf802e28ca0dcc01712c1068600b836e833f005c17c417f802e0db20b7c01703c1059600b8a3c82b7005c51f4155802e28ea0a9c0171485049e00b8a08820748a401240eb802e2d32055c0171301026600b8a1e801b0d3425d81af085602ac87440039d72000c00b80991d4e0034631841902a902661f48003024d00360068003808a08dc738823d1cc607a40818e85054a3ae403e8003013209cc84c8ebb00c23a7c64a8599260e3a9a030c04304e61d3c94f87490ed2082426e9266801b009400b802d02063a14631806101d63ae409384191d4256ac1d6856d17de1664a738eb722923aec74e86430019040e0128017008a040c280823f18c63ae40a981270832466c75083ad17de0f7c5d880db01a2180ca0b4103829e011411f8213020600820aacea117de4ea40a7821282a7049c0128c63008a3ae420c8ea1041a56aa0a3c017184d04e6012823d080104be0128233047207f2095c19f12f9028600b926e80e7005c012800b00e601dc34686a1014228242978445099a155430687fb0fc613e427d83e9060e206c2b485a1286628f2050c00b00e601dc29784cd0aaa1fe43eb921f09c60f040398357003601dc08e8cd3142a0f341c18a0c80e731bc005405ba8161572025c0170095008600b81e48017002c037401b802e350ca08400b802e) (q (ReplayFast.packedGroup 6 0x1014009852b012206cc28d83f30326065c5c284ff2286086c215845705c1004e064914522b2461c205913c8007000c00981012392007c94491b51256086c03e803d01da14ac06781d1039a4f0c05540cfa00a40642058ffc8027000c00984ef0052053c69c40c9838e4562009c003019e00f40768551034207440e680c90156004c0d8852b082502ae05581db1882077a064c0c904cd033e05280f704dd032600180a501da03dc13780c903a2033a064c03d01da15440528003002614ac0d880c905b215ec07984ed1a72092c2058d0c81e713c40f981330609033e11781d4802706cc28d821b033613fc009403d81da15440018d55090e54ac0798c1e800703b42a880031aaa54ac149803d2cda097201ec0a5000603b42a88d55019e053ca95810909de00f2067c5ad0a4d00f614984f1006a59b40514003814a03b42a881a100061a0434284eb09da4e6426b829309aa00f429580eb00fa02d406794e902f6099c2c5817c81d703c469c40cf800613b403e8846807b012c05a94e90b1601ac10791588007000c01e810909de030e0a780a381860274109403d807a000c02ac0a5016a126a001c0a501da15440d0859d01a2053c001805509de59b4109928108260ab42a98ca280ab09740254003814a466c2ce814f01a2035405e851b007a03b42a8852b0006106c0d2805509e209740bc805c80ab13bcb368d39055a428a001c0a520263d440e88151036a000c27780a2807b029401e85ad080500f607681a1020613c401e812300aa0b6406788fd1a25033e2a9809d02ae345202ac0550aa6456404d914480ab450c8aa824b19fd00f605280ed0342053c047966d00fa013c05a80cf01a240d43ae803d00aa03fc0489153081e4512048c5510a5e024458e8f9f01d503fe87280ff20a5040e05280ed0aa2068408a84ef0212023c12e804f00fa02d406780d1206a1d7401e805500d6439409880ffa10a3a246f3403d84860b6401e908f1e8e0524253852f15e103de242859c81db06ac03740e7807e0a8a070c1d107023bba06bc0e10c1e035c50c40e181ce183c0ad80d78bf21664365860d04a2195c32c80d7010e423c36680e081cf1b2c1ab860f0b32183407380b100de05241f980cd132a14a43cb837d038a159c0a78bb91e8a03047a340e78d960d5c2cc860d0bf21964934808701c30b1421340d7890a0ed420383b90bdd000609c8000818b04bc00040c18286000205bc25b000102d611b8000814b0794000408f847e0002043c2330001013e11e8000806701c40f1803302de0b3c138802d0356158409d8113049e023c8c383df24a215dc2ba85fd0b6e16f4306821d009e021c23383af09b610f417d80a1023a003455989468143000c04ec09d081e0ab462f409d813a319a027c3df009e015c14381c2813b1044755408f8002078c019816f059e09c42b08113021208dc24d4033868200ca035c06b082a102c8a1406ba276103c89b404b809601ac20a84171a0501ae67f841922a9012e89d8cf9055a44fa019c00103c6012c2b08565013a022c0eb81ab0aee1e4403580a10b6e08dc115919b164617dc01983fd00ba04942a3408b8116023c049801c814315dc0f1879100d616dc8d085ad23b9027602581d70aca078c0d5807107be24d404e87910706474204ec4bb07bd026e207824b1a450206085803e80eb0114084404b838a06740ba804b0aea17f40d1808708ce1084037820f2309012e10f85050682012c15d828d0102032c05a404b800214140ce81750aee087c166807103c6012c2ce85b70eba08dc08484eb10b2145a025c1c500e20b3410f819d02ea1414037834104da053c2bb81e3044a02d403a815f009606540d6813d0422151c2788bef0b6e18342d982e1279e30bc5f8810b293501d61a3850500ea087c2a68021033a05d42bb833b067a1a142f1904303de472c02240818e6246b203cc079181e0b22038c20d000101ae0f185772711017e0af84cf02e1013e07b804f00bd018e03181ce80cf18e424881f480b300b402c4063894a056a02cc1d903d9011e24481f4808301040314045a3362fbc00ec05d09a500060a7800080371a84266852f2791004e2d384be80030584009801d042a0054000804700b2019c02281670035019e009801d042a005495e8405028e0922022c18d008a05ac04082f080b3011c00085050026007410a8015019e0344659840500920114070818a808f0004282801d002605dc00a8eed19fa4d3403e81011ace0884a958379008a029405b82ec803b31b4009401b809232ca009c00100260164365801b003a074c0a4806f188214bc16e8da701323c940dc835101350076000806f00b2006c00983e72915006e09381030cfe004c02c800100de283c0e882dd219e25741a8801b232603140af85128027016436581610002011c10f8021080a004c00e8b47252609ea00ec045043e101436580a10392019c155806b230e0074af8406ba14205343668cf680cf101408190350cfa0bd427883c12cda06341784013800205bc3658021043e028416682d5056e0414301810305c636dc1fc867d0026027415c82e9029a42842968284808f05840338cfd00e224ac8da806b008e3f842058fea808f05840338cfd00e224ac03591b5008e3c742058f26808f019c038892b02c20544023406b9e3e01ac7f1407182c2) (ReplayFast.packedGroup 6 0x6ac0078d55041e000c00481ab011e013c14a80b501ca0e0c1718599000e00ac0a08043082a00fa021d13d21da09546f7402ba1a643fc8308c3f2135005e00481e3000605b40088683220e06ac072800717de13bc2de80b50145004600481e300060d1c0d58209000e00140f984ef15ae1202004c1ab0012005c0478010802f001413e40118012013c03e802b080a004400180430566011c1f9905d1bf243d413982a3002e088a021c009009e01f40158405000e01840218fbd1fae400c6c680b50091010e004804f00fa00ac202800700060c5c2078d891f723f4c79b804304e6191c05a8fc30ea20a940f481eb198242647e690010bd64022030c009009e01f40158405000e401c7ed8fbf1b2202d47e483f31d1101267e382a503d20184630404787860abc135801504e900ae004800501a259b41a44011801200440018347000e01f4a09401180060d1c104800f000a002427880a5009a03d408b801100b20ccc2cb4011800a002412e800f01a21cc400180b519fa0b8c6b380110052423c15a4029841e003a008c00f000e083c06740098006004405280090b162ee48cd95ab08064c1c308805d066e2e8a004c009003b04242778007018500260528009000a000c25f81670622012400e8181048a4f84108401d8012000c0728011000e007401484ef013609bc15983c304d500a600480110402000c0728007000a02ac27882c1078200a402382b304ea089c135820f1711007600180e5000e0014883802301da13c2004c00305c6411c0048007220e03a400e40098022020c6aa80091772466cad5805c801300440418d55000e00740158123001200a4023d019201e143c7b7402b8022020c6aa800305c600541598275041e0fcc1579172803b000c1718083002a0044003809b04de0acc15782748023004428d83b5000606cc0b9800f003a00ac02392eb005f10d4023802f00a6001c1378003262a12fc64f84ff05460cbc040402f88a200bca624047800a000c27880ab014a1144160931509fe2b2419685e7087900ae008851b076a06cc003810909de441c051401d802210e428d4011801e001c0088491018e12e424a8123044e0acc1f980d722ee45c41568d188023153400280110992020c0a78435003900460018011068a1b1c0078005012e05cc19591b70a9a079c08781e101064ab400e8b5b0422091409f85b105010046001801102e6153404192ad0b9e007630880071d0203e2008c54d000a13241da842b000e020c0a780111d0217ec07493248023467c2d384572649003e0078002800f000c019800703220d1c0d5821f01ca101408484ef002205c40ff40118322000c0d580e5000e00cc10f84050e62083c048400781fa001494982ee800b000c33e868509d606ac002803302de162c072813d021100160d584eb000e004400283cb04de006659d82e4800b00440038293035600146aa84d709d604248cd8d69003900460038293035600146aa84ed09d6000c1a380e5051e083c0754007811e01f4002800709da06ac27586850006211c81f8011020207dc36393a506c22b22008c67d00fa13b4423903f09d606c4340804f0b26023c00281ab0d0a000c05a81f72a4a4034b30904702fa0a4402340058cfa13b40d5829309d61a04041814f0032004403e804f016a164c2de8847005640fc10b817d05220104002804785ce3d8a020c201008d00ae33e80b5009e001c149800300b20dac06e820300f62c0a00cc67d0d0a09e403385308023053c04184ed035613ac001810904de02ac07280d91a71001e33e81ab0526135c27586850056006406580d5002208a404985890116026c04184c68007000c0f080db00821674041802d00de053c0798007019243f40c28065024e056c04c81cf02920bf45f88f41204a212427982d680cb020c016806f03a2019450c8a0d07762712032c02d00de05245f88024800f000c016806f000e06e44ae8f9f12bd0106001802d00de020c0a78041059601f403280f301fe0aa40e8812705ca056c0a4808509ba24ac7a940ff80060104165814f0106041407f812702aa040c0ad4105940e28ac51481038292137477240ff800600b404180f3008202d4027807d059603fc50a8a1909ba20bc6c88fc9040e3efa07fc003005a020c079806f06a64b1a079c06f094e28640ad80ad9f3e28aa032c00300820784270805101e60f8a020c003015a053c02082bb00ca03e608480e989de03b206dc0db02fe0862056c003015a09e2032c083005a03a4263404180060784068859d00ca0104084406589de000c0f080d10b3a00b40a780ed006601940b740ed814600a469c40ad80ce0b6a042c00303c213c421282a680cb000c041802d00ca12fc0a7827903c2097c27084eb015a0f8c0c089f700a2015c15e808504da028a032c003010600b40f080ed097613ac27783d901e615e40c08297048a0af409f819f01f20192079c003005a078403e91b500c903b600182790082042403e92708083000c01681e1008103260c2802e81572134017409b9aaa083c8b9916b081a349a009d19b0026146a048c091013645b41568d14812345f4693841122e500f68099019082a3ff200fcd5502ae046a009c4910a99000e0d080ed0aa2000c01982eb043e1534202801f0a5e004a00fc00301da15440b7821f0a9a0b3417580330342)))) (q (q (ReplayFast.packedGroup 6 0x2a5c1e1814907e63ccc0188f448017000c00280230066008400380251686035c0b283410015009601981c5004a4a340b24025829e0524004402195362a4c06b83f3029214449954013800a01bc012803300420aac15b80b10006129c039915722aa004c0a94025800601bc0038005005200940e881b71fea068416f8383202a129c1504025800600940374029800601bc003800500520744012c1d3004a054a014c0070052000c03780a7054204b425386f9037100a60378023000a001c09480b1094e15743fb919500520f0c0b28a970026513a014c00500de129c2ae87f7232a00a437c81528053000c0f1806f094e1a8c03996130da212fc034860d117a4742012cda702a2433a011c0030046271450c81872582049a011c003000e0d0408e401f94320d5c0ad401d800601dc5394019ab8e2992009c6430c820382003c0070682000c37780a68023000c01d400780060044003800514322a6c537815b151a004c515828b099a25c4a50838314c1005e964806e8027000c00280111536001c5468a191732000c17e815b14de01b426680b3294210c41268a610ad20222008c003000e0f9c002801103a6272c13b8a728023000c00383e7000a01fc5488155142a56544e8400f8292049a005c00300160b444e5928313a5002e00183571de60dec9628a6c800f001400380030dde29ca003c0070006334c2fd8c6d00f2013c642809d014a51340b140078006001c00780110aa2002c001800519a617ec2b8807905ee57ba008c00300de129c0e88eef0ff2200c3eb879d1dce272c85784e8801f000c0028153024e001c0a4814f001205942fd80788013166406b83c307e63d649838f44800f2864001800702b6001454d8a6f06ae01b41458149019a25c4294834702e2051434281f6800f000c0028a9b27a629bc0ad8a2b099a0d5450c81a1029201b48f3828b05fa10c40a7852912e215a470d829d0de500160018007005a01bc0028127141e0744008921e800b000c016806f000e0014004800f03a6052490f84cd0faa1f7416b87df0e520bf49008159013214a40e281cd03720a740b883472aa100463ee87d70f3a1fe483485291aba07b2007c02d000601bc0e8814902b21c8c39487270fae200c3cd921f03323b9c4e580a70976295a004c00314de55340ad400780060014016812900de002400782a102b6001c056400f80060024016806f025200140078283014e04b40dc81d11f3e00dc21b852903da0d44960895100060d14053831117a603bc45888e7244251a2007c003000e003c0e98099099a0bf416b800305362122007c00303c23e7c51180370a52094a004c003005a01bc0c38025024d001e016817104150016002802d000e002403781d104fe000c0e895550ff2200c3eb879d1dce003c09584bb13c1003e85389c509762572004c02d00de049c001829b2aae54e2002c005000f056c016806f03a209fc50c4005800e00b4002806e800f00b4037800700060744aaa87f90ff6200c3eb87e30f3a54e477389c51a52283a003c003005a0f9c0378025000b049c03180b88007005c049800903c60014008800700060d740078c9d0025005e00b80190039005e0028011000e13c400481e329ca000c188835d001e327400b8bef01aa03440a38b612cda04840c14007802200240f18005000613c400f8bef075a03540038b7907ba2d840904007800a0044278801f17de0344b36800f154e00d400b8019000e21649568d690426004400781ab000e0b9c69c82ad1129007e002800f0006007c10280ba803f000c1028005002213c400c800903c606ac00380030056008c046802f10b200a41af8577274e09949e080a1024615342a3801f0a3500be03880088057001400884f10012078c108858d016d008e002801109e2005c00c800903c6001c0158859072200a42bb81230b7a021c011402b801e00240d5800703fa027c043803f016a0a8c09140298012078c00280510902002405a80948047003c0d580d901cd006600b80110012078c0d5800f000a000c25f8c9d06ba13c4069937d00272d841184011801e06ac00284ef0022516402694b70026042400c802300521264017851a80530024009835e8033003c0089459009a13bc00981090046031a009c011001e0afc8cd85270046146a008c009001e00440578055001e004405784ef000e004c1374017833a0022009c00f03560062008c00909de004c3638003068a003c15f81ab01a2425ca6b80112512122424193a50b7611a40438aba802700240f180130aee12a2009c42b001e13bc0d58137009a004c057810909fe17f425f4013801e002409b804d057e06ac00180112512031c0208489292e07da008c009001e0afc27781ab0212466c033852700ba004a007c00700060d1c00781a90266005a007c00903c606ac0018347001e0a7c1048007000a05b40088169016a005c27881af00ae12741fe80e8802f00240018011001e05a405a8301035603941a3813509de07041fe8108801f00240f181ab001e000c00b802902da004419980588053000c0d580e5001e0d1c00381a90c5203d427781090e62011200bc003035603940078347000e355400b81a90c5203d42778074802f06ac0078d55000603940038005220e05b40088333066e005c2788053005600a401e80f11ead00a60d580288057) (q (ReplayFast.packedGroup 4 0x26001800702aa074c14c80010106054c00181d3001e006a003c0150001001626680e28003000400380050012000c037835102520034175801d0162004c03784cd0016054c29784a72a8d002e03781d1001609fc10f854d01bd004e1a38a1d024e0744297805f0aae0cf440182630f3a3b9c4e24009800600040028007001200340938a0f05d6123c26680130bf62852009c2eb0706528400c4009800a053c0048a9b0292004c54b801f07e60f0c7a2856519fa56ac7a98c83082e3cf200fc03907e60f0c7a24013800600140048a9b0002001c00682eb068e053c247801d025200cc0d7806909ca04642948d390ace137407d802708be2a44261848903e1002600180050002001c00682eb068e053c00e8129003e0d5c007800902ca00cc95d8068801707441308f9f04fe01a451740018006008c00280070252004c005814900020a8454d8021019a078c29485370ace053c03480248003000c00280070002251c0018a730d1a054c960834113b1000600180230292004c0058005000e04a406685290a6e02940a785670012009403480a70e6a04b40dc800111620a6426e8f3d1a723ccc9b483b105e60f7a000c003025200046cb80c50ede0b444a84025834203dc76c8f331e56055c2058c77236a3ca2005c023029e00cc00280210016) (ReplayFast.packedGroup 3 0x4a3408e40098006000404180150026366c3018aaf096e24e425192d7014a023c17581a10096138405e8bb126c20022009c0010ac6000c000801500220f7c04182eb034244fc0528013018241fc00c80f7226e167c7f78a6c8033012c67e806a80270674000400f8002152c00180010106001c053800f143a25d40e580a8801f000c3508001058e029c00a80111122183404191f50faa4654368849f05d5002e003806f03a214bc1308557128a2852004c0030212494440c92ad0145001e000800b024e0024037802d02a61a8c0038155001e06740b2400f8ad60abc06b83f30b0a203c2d2400b8006001c0aa829903a5))) (q (ReplayFast.packedGroup 2 0x1bc0e880a702de04ec0048e53001a106420a805a801b0744274815d0fae02fa004c003000e001403781d10002020c00a88b1001a2eda002c0030002005400480a7001e0044009800501dd004e0018fd5014d003e00180090276003c0008083000e2abc25b8939037e18340a7808f2336028c05081c5128e) (q (ReplayFast.packedGroup 1 0x4041800b143a0054003800500de07441f3937b145d002e0028001002a002a006c003000e001400080830c7e063c5398077002d00260018007000a) (ReplayFast.packedGroup 0 0x38001010600140378009001a002c001838314ca106ca4640038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37462 : (runProg 6 (evenMask 217) (s37462,get4 s37462 0) p37462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h79 h84 h90 h91 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7468,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z6325,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2809 126),(R Z7025 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4196 u91 91),Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R Z5397 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4416,(R Z7725 u116 116),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5521 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2280 108),Z6853,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4966,(R Z7852 u116 116),Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5695 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,Z6931,Z2560,Z2560⟩,⟨Z3594,Z7334,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,Z7495,(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5328 u26 26) u90 90) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z6622 u116 116),Z1871,Z1871⟩,⟨(R u117 Z2853 117),Z7048,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z285,(R (R Z4263 u26 26) u90 90),(R Z7630 u116 116),Z285⟩,⟨Z1129,(R (R Z5419 u91 91) u100 100),Z1129,Z1129⟩,⟨Z2041,(R Z6783 u28 28),Z2041,Z2041⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7147,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4484 u100 100),(R Z7751 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5587 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6873,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,(R Z7251 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z690,(R Z5001 u100 100),Z690,Z690⟩,⟨(R Z1658 u128 128),Z5826,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2625,Z6954,Z2625,Z2625⟩,⟨Z3623,Z7364,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7517,(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R (R Z5350 u26 26) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨Z2884,(R Z7066 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4288 u26 26) u90 90),Z7654,(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R (R Z5446 u91 91) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),Z6806,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7175,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4672,Z7776,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z5636,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,Z6896,Z2430,Z2430⟩,⟨Z3470,Z7273,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),Z5048,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2665,(R Z6980 u116 116),Z2665,Z2665⟩,⟨Z3671,(R Z7413 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7558,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5370 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z6742,Z1969,Z1969⟩,⟨(R u57 Z2936 57),Z7089,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4342 u91 91),Z7699,(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5487 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2145,(R Z6827 u116 116),Z2145,Z2145⟩,⟨(R (R Z3260 u125 125) u128 128),Z7197,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4939 u26 26) u90 90),(R Z7801 u116 116),Z609⟩,⟨Z1578,(R Z5665 u100 100),Z1578,Z1578⟩,⟨(R u108 Z2487 108),Z6914,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3528,Z7296,Z3528,Z3528⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5212 u91 91),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1760 u100 100),Z6173,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2748 117),Z7003,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3718,(R Z7445 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7473,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5314 u26 26) u90 90) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z7034 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4223,Z7606,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5402 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z6766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7127,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z386,Z4427,(R Z7736 u28 28),Z386⟩,⟨Z1358,(R Z5526 u100 100),Z1358,Z1358⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6857,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3372,Z7232,Z3372,Z3372⟩⟩,⟨⟨(R Z674 u46 46),Z4986,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1635,(R Z5705 u100 100),Z1635,Z1635⟩,⟨(R Z2585 u54 54),Z6939,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3608,Z7340,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7503,(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R (R Z5334 u26 26) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1895 u53 53),Z6654,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2858,Z7053,Z2858,Z2858⟩⟩,⟨⟨Z289,(R (R (R Z4267 u26 26) u90 90) u100 100),Z7635,Z289⟩,⟨(R u7 Z1139 7),(R Z5425 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6787,Z2052,Z2052⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7155,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z440,Z4524,(R Z7756 u28 28),Z440⟩,⟨Z1475,(R Z5592 u100 100),Z1475,Z1475⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨Z3439,Z7257,Z3439,Z3439⟩⟩,⟨⟨(R Z701 u110 110),Z5009,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1672 1),Z5850,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6961 u28 28),Z2651,Z2651⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7524 u28 28),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6724,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7073,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4303 u26 26) u90 90),Z7667,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5452 u91 91) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u100 100),Z6812,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7181,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4708,Z7781,(R u43 (R u12 Z503 12) 43)⟩,⟨(R u126 Z1541 126),Z5642,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6901,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩,⟨⟨Z768,(R (R Z5197 u26 26) u90 90),Z768,Z768⟩,⟨Z1724,Z6005,Z1724,Z1724⟩,⟨Z2671,Z6985,Z2671,Z2671⟩,⟨Z3679,(R Z7421 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4059 u26 26) u90 90),Z7572,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z5375 u26 26) u90 90),Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z6748,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4359 u91 91),Z7706,(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z5496 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6839 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3319,Z7203,Z3319,Z3319⟩⟩,⟨⟨Z623,(R (R Z4944 u26 26) u90 90),(R Z7810 u116 116),Z623⟩,⟨Z1588,(R Z5670 u100 100),Z1588,Z1588⟩,⟨Z2507,Z6918,Z2507,Z2507⟩,⟨Z3547,Z7300,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u117 Z2758 117),Z7009,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3733,(R Z7450 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7478,(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5319 u26 26) u90 90) u91 91),Z897,Z897⟩,⟨Z1825,Z6510,Z1825,Z1825⟩,⟨Z2831,Z7039,Z2831,Z2831⟩⟩,⟨⟨Z247,Z4248,(R Z7616 u116 116),Z247⟩,⟨Z1119,(R (R Z5407 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6771,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R Z7741 u28 28),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5531 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6863,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4991 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1643,Z5729,Z1643,Z1643⟩,⟨(R Z2608 u116 116),(R Z6944 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z7348,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7507,(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z6701 u116 116),Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7057,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z293,(R (R Z4274 u26 26) u90 90),(R Z7641 u116 116),Z293⟩,⟨(R u7 Z1146 7),(R Z5432 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6794,Z2058,Z2058⟩,⟨(R (R Z3069 u91 91) u107 107),Z7160,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z465 u26 26),Z4632,(R Z7762 u28 28),(R Z465 u26 26)⟩,⟨Z1484,Z5602,Z1484,Z1484⟩,⟨(R u43 Z2408 43),Z6888,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6970,Z2657,Z2657⟩,⟨Z3656,(R Z7390 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7534,(R u65 Z65 65)⟩,⟨Z1044,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1044,Z1044⟩,⟨Z1951,Z6731,Z1951,Z1951⟩,⟨Z2908,Z7077,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4312 u26 26) u90 90),Z7677,(R u71 Z322 71)⟩,⟨Z1197,(R Z5459 u91 91),Z1197,Z1197⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6817,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7189,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4921 u26 26) u90 90),Z7786,(R u12 Z547 12)⟩,⟨Z1553,(R Z5653 u100 100),Z1553,Z1553⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5202 u26 26) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1743,Z6033,Z1743,Z1743⟩,⟨Z2678,Z6991,Z2678,Z2678⟩,⟨Z3692,Z7431,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u100 100),(R Z7589 u28 28),Z141⟩,⟨Z1082,(R (R Z5380 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6752,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7102,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4367 u91 91),Z7712,(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R Z5507 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2187 u110 110),(R Z6843 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨Z635,(R (R Z4949 u26 26) u90 90),Z7826,Z635⟩,⟨(R Z1603 u79 79),(R Z5684 u100 100),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3572,Z7308,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z6213,Z1771,Z1771⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7014 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3741,Z7456,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7486 u116 116),(R u65 Z20 65)⟩,⟨Z909,(R (R (R Z5324 u26 26) u90 90) u91 91),Z909,Z909⟩,⟨Z1834,(R Z6549 u28 28),Z1834,Z1834⟩,⟨(R Z2848 u53 53),(R Z7043 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z268,(R (R (R Z4256 u26 26) u90 90) u91 91),Z7622,Z268⟩,⟨Z1125,(R (R Z5415 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2031,Z6776,Z2031,Z2031⟩,⟨(R u57 Z3020 57),(R Z7136 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4467,(R (R Z7746 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1459,Z5575,Z1459,Z1459⟩,⟨Z2334,Z6868,Z2334,Z2334⟩,⟨Z3385,Z7247,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4996 u100 100),Z683,Z683⟩,⟨(R Z1654 u128 128),Z5776,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R Z6949 u28 28),Z2613,Z2613⟩,⟨Z3617,(R Z7356 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7513,(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R (R Z5345 u26 26) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),Z6715,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2868,Z7061,Z2868,Z2868⟩⟩,⟨⟨Z297,(R (R Z4284 u26 26) u90 90),(R Z7646 u28 28),Z297⟩,⟨(R u71 Z1161 71),(R Z5438 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7165 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4654,Z7770,(R Z488 u76 76)⟩,⟨(R Z1495 u125 125),Z5630,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u43 Z2418 43),Z6892,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3454,Z7267,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5867,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z6975,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3665,Z7404,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7544 u116 116),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R (R Z5365 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z6738 u28 28),Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),Z7084,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4319 u91 91),(R Z7691 u28 28),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z5481 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),Z6821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,Z7193,Z3256,Z3256⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4930,(R Z7794 u116 116),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1564,(R Z5658 u100 100),Z1564,Z1564⟩,⟨(R (R Z2478 u46 46) u64 64),Z6909,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,(R Z7292 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z800,(R (R Z5207 u26 26) u90 90),Z800,Z800⟩,⟨Z1756,Z6081,Z1756,Z1756⟩,⟨(R Z2689 u20 20),(R Z6995 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3710,Z7441,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4099,(R Z7594 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5392 u26 26) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6756,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7112,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4376 u100 100),Z7720,(R u71 Z363 71)⟩,⟨Z1232,Z5511,Z1232,Z1232⟩,⟨(R (R u43 Z2210 43) u44 44),Z6848,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u79 79),(R Z4953 u91 91),(R Z7835 u116 116),(R Z649 u79 79)⟩,⟨Z1614,(R Z5690 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6926,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7322 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z5257 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1782 43),Z6270,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7020 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3759,Z7462,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7469,(R u1 Z4 1)⟩,⟨Z859,Z5300,Z859,Z859⟩,⟨(R (R Z1815 u100 100) u107 107),Z6326,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2812 126),Z7028,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,Z7599,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5398 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6762 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7122,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4419,(R Z7733 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5522 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6854 u116 116),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3353,(R Z7225 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z654,Z4978,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5696 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6934,Z2576,Z2576⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7496,(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5330 u26 26) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1873,Z6641,Z1873,Z1873⟩,⟨(R u117 Z2854 117),Z7050,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z286,(R (R Z4264 u26 26) u90 90),Z7631,Z286⟩,⟨(R u7 Z1132 7),(R Z5420 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6784,Z2042,Z2042⟩,⟨(R u57 Z3031 57),(R Z7150 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4486 u100 100),(R (R Z7752 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5588 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6875,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3433,(R Z7252 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z692,Z5005,Z692,Z692⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨Z2632,(R Z6957 u116 116),Z2632,Z2632⟩,⟨Z3632,Z7367,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7520 u116 116),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5351 u26 26) u90 90),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z6720,Z1928,Z1928⟩,⟨Z2885,Z7070,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4291 u26 26) u90 90),Z7657,(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5448 u91 91) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),(R Z6808 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3204 126),Z7176,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4676,Z7777,Z493⟩,⟨(R u126 Z1530 126),Z5637,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2435,Z6898,Z2435,Z2435⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),Z5056,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z5977,Z1713,Z1713⟩,⟨Z2667,Z6981,Z2667,Z2667⟩,⟨Z3672,Z7416,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z7559 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5371 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u110 110),Z6743,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2937 57),Z7090,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4348 u91 91),Z7700,(R u7 Z336 7)⟩,⟨Z1217,(R Z5489 u91 91),Z1217,Z1217⟩,⟨(R (R Z2157 u44 44) u46 46),Z6832,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7199,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z615,(R (R (R Z4940 u26 26) u90 90) u100 100),Z7803,Z615⟩,⟨Z1579,(R Z5666 u100 100),Z1579,Z1579⟩,⟨Z2489,(R Z6915 u116 116),Z2489,Z2489⟩,⟨Z3531,(R Z7297 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z808 u79 79),(R Z5214 u91 91),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1761 u100 100),Z6181,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2749 117),Z7004,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3719,(R Z7446 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,Z7474,(R u1 Z11 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R (R Z5315 u26 26) u90 90) u91 91) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1821,Z6425,Z1821,Z1821⟩,⟨(R u126 Z2818 126),(R Z7036 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4224,(R Z7610 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5403 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6767,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,Z4439,(R Z7738 u28 28),Z387⟩,⟨(R Z1362 u28 28),(R Z5527 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z6858,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3373,Z7235,Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4988,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,(R Z5706 u100 100),Z1637,Z1637⟩,⟨Z2596,Z6940,Z2596,Z2596⟩,⟨Z3609,(R Z7341 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z7504,(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R Z5337 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1897 u53 53),(R Z6666 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2859,Z7054,Z2859,Z2859⟩⟩,⟨⟨Z290,(R (R (R Z4268 u26 26) u90 90) u100 100),Z7636,Z290⟩,⟨(R u7 Z1141 7),(R Z5426 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z6788,Z2053,Z2053⟩,⟨(R u121 Z3045 121),(R Z7156 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4536,(R (R Z7757 u28 28) u116 116),(R u12 Z444 12)⟩,⟨Z1476,(R Z5595 u100 100),Z1476,Z1476⟩,⟨(R u43 Z2402 43),Z6885,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3441,Z7258,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u110 110),Z5013,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1680,Z5852,Z1680,Z1680⟩,⟨Z2652,Z6964,Z2652,Z2652⟩,⟨Z3644,Z7383,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7525 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6725,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7074,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4307 u26 26) u90 90),Z7673,(R u71 Z318 71)⟩,⟨Z1182,(R (R Z5453 u91 91) u100 100),Z1182,Z1182⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4724,Z7782,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u126 Z1542 126),Z5644,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u79 79),Z6902,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3491,Z7280,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5198 u26 26) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1726,Z6006,Z1726,Z1726⟩,⟨Z2672,Z6986,Z2672,Z2672⟩,⟨Z3689,Z7425,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4060 u26 26) u90 90),(R Z7578 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5376 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z6749,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4360 u91 91),Z7707,(R u7 Z340 7)⟩,⟨Z1222,(R Z5498 u91 91),Z1222,Z1222⟩,⟨(R u108 Z2164 108),(R Z6840 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3321,Z7204,Z3321,Z3321⟩⟩,⟨⟨Z625,(R (R Z4945 u26 26) u90 90),(R Z7815 u116 116),Z625⟩,⟨Z1594,(R Z5680 u100 100),Z1594,Z1594⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z7301,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),Z5234,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1766,Z6205,Z1766,Z1766⟩,⟨(R u117 Z2761 117),Z7010,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3735,(R (R Z7451 u28 28) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z7480,(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z6513,Z1828,Z1828⟩,⟨Z2833,Z7040,Z2833,Z2833⟩⟩,⟨⟨Z261,Z4251,Z7618,Z261⟩,⟨Z1121,(R (R Z5409 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4452,(R Z7742 u28 28),(R u1 Z405 1)⟩,⟨(R u84 Z1438 84),Z5534,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6864,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7242,Z3380,Z3380⟩⟩,⟨⟨Z679,(R Z4992 u100 100),Z679,Z679⟩,⟨Z1644,Z5736,Z1644,Z1644⟩,⟨(R Z2610 u116 116),Z6946,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,Z7350,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7510 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z5341 u26 26) u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1903 117),(R Z6702 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R Z7058 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z294,(R (R Z4275 u26 26) u90 90),Z7642,Z294⟩,⟨(R u7 Z1148 7),(R Z5433 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,Z6795,Z2059,Z2059⟩,⟨Z3071,(R Z7161 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z473,Z4644,(R (R Z7766 u28 28) u116 116),Z473⟩,⟨Z1485,Z5607,Z1485,Z1485⟩,⟨Z2411,Z6889,Z2411,Z2411⟩,⟨Z3447,(R Z7263 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5861,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6971,Z2658,Z2658⟩,⟨Z3658,Z7391,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7537 u116 116),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1953,Z6732,Z1953,Z1953⟩,⟨Z2914,(R Z7080 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),(R Z4315 u91 91),Z7679,(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5462 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z6818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7190,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4922 u91 91),Z7788,(R u12 Z548 12)⟩,⟨Z1554,(R Z5655 u100 100),Z1554,Z1554⟩,⟨Z2463,Z6906,Z2463,Z2463⟩,⟨Z3505,(R Z7285 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z782,(R (R Z5203 u26 26) u90 90),Z782,Z782⟩,⟨Z1744,Z6041,Z1744,Z1744⟩,⟨Z2680,(R Z6992 u28 28),Z2680,Z2680⟩,⟨Z3696,Z7437,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4079,(R Z7590 u28 28),(R u12 Z152 12)⟩,⟨Z1088,(R (R Z5381 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7106,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4368 u91 91),Z7713,(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R Z5508 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2200 43),(R Z6845 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3331,(R Z7213 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z644,(R (R Z4950 u26 26) u90 90),(R Z7830 u116 116),Z644⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5685 u100 100),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z7309,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),Z5246,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1773 43),(R Z6225 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7016,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3750,Z7458,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7488 u116 116),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,Z6577,Z1837,Z1837⟩,⟨Z2850,Z7044,Z2850,Z2850⟩⟩,⟨⟨Z269,(R (R Z4259 u26 26) u90 90),Z7624,Z269⟩,⟨Z1126,(R (R Z5416 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2033,(R Z6777 u116 116),Z2033,Z2033⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7139,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4468,(R Z7747 u28 28),(R u65 Z422 65)⟩,⟨Z1461,Z5576,Z1461,Z1461⟩,⟨Z2336,Z6869,Z2336,Z2336⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z684,(R Z4997 u100 100),Z684,Z684⟩,⟨(R Z1655 u128 128),Z5818,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z6950,Z2619,Z2619⟩,⟨Z3618,(R Z7357 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7514,(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R (R Z5346 u26 26) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),Z6716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,Z7062,Z2869,Z2869⟩⟩,⟨⟨Z298,(R (R Z4285 u26 26) u90 90),(R Z7647 u28 28),Z298⟩,⟨(R u71 Z1163 71),(R Z5441 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,Z6800,Z2072,Z2072⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7166,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4663,Z7771,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),Z5632,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u43 Z2420 43),Z6893,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z5041,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5872,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z6976,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3666,Z7405,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7547,(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5366 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1962,Z6739,Z1962,Z1962⟩,⟨(R Z2928 u128 128),(R Z7085 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4320 u91 91),(R Z7692 u28 28),(R u71 Z332 71)⟩,⟨Z1210,(R Z5483 u91 91),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z7194,Z3257,Z3257⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4934,(R Z7796 u116 116),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1566,(R Z5660 u100 100),Z1566,Z1566⟩,⟨(R (R Z2479 u44 44) u64 64),Z6910,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3521,Z7293,Z3521,Z3521⟩⟩,⟨⟨Z804,(R Z5208 u91 91),Z804,Z804⟩,⟨Z1757,Z6089,Z1757,Z1757⟩,⟨(R Z2691 u20 20),(R Z6996 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3713,(R Z7442 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4100,(R (R Z7595 u28 28) u116 116),(R u84 Z179 84)⟩,⟨Z1103,(R (R Z5394 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7113,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4392,(R Z7721 u116 116),(R u71 Z364 71)⟩,⟨Z1235,Z5515,Z1235,Z1235⟩,⟨(R (R u43 Z2212 43) u44 44),Z6849,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z650,(R (R Z4954 u91 91) u100 100),(R Z7840 u116 116),Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5691 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6927,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7325,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6273,Z1788,Z1788⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7021,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3760,Z7463,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7471,(R u1 Z5 1)⟩,⟨Z864,Z5304,Z864,Z864⟩,⟨(R (R Z1816 u100 100) u107 107),Z6329,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2813 126),(R Z7029 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R Z7603 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R (R Z5400 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z6763,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7123,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4420,(R Z7734 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5524 u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6855,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4979 u100 100),Z657,Z657⟩,⟨Z1633,(R Z5699 u100 100),Z1633,Z1633⟩,⟨(R Z2581 u54 54),Z6937,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,Z7501,(R u65 Z26 65)⟩,⟨Z943,(R (R Z5332 u26 26) u90 90),Z943,Z943⟩,⟨Z1893,(R Z6646 u116 116),Z1893,Z1893⟩,⟨(R u117 Z2855 117),(R Z7051 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z287,(R (R (R Z4265 u26 26) u90 90) u100 100),(R Z7633 u28 28),Z287⟩,⟨(R u7 Z1135 7),(R Z5421 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6785,Z2044,Z2044⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7152,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R Z7753 u28 28),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R Z5590 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6876 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3434,(R Z7254 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z695,Z5006,Z695,Z695⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6959,Z2634,Z2634⟩,⟨Z3633,Z7372,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7522 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5352 u26 26) u90 90) u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z6721 u28 28),Z1931,Z1931⟩,⟨Z2888,Z7071,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4294 u26 26) u90 90),(R Z7658 u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z5449 u91 91) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z6809,Z2080,Z2080⟩,⟨(R u126 Z3206 126),Z7179,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4688,Z7779,(R u12 Z499 12)⟩,⟨(R u126 Z1535 126),Z5640,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2441,(R Z6899 u116 116),Z2441,Z2441⟩,⟨Z3472,(R Z7276 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R (R Z5193 u26 26) u90 90) u91 91),Z758,Z758⟩,⟨Z1714,(R Z5990 u28 28),Z1714,Z1714⟩,⟨Z2668,(R Z6982 u28 28),Z2668,Z2668⟩,⟨Z3675,Z7417,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,Z7567,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5372 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z6745,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2939 57),Z7094,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4350 u91 91),(R Z7703 u116 116),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5493 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6833,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3263 u125 125),(R Z7200 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z620,(R (R Z4941 u26 26) u90 90),(R Z7806 u116 116),Z620⟩,⟨Z1581,(R Z5667 u100 100),Z1581,Z1581⟩,⟨(R u108 Z2498 108),Z6916,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3545,Z7298,Z3545,Z3545⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5221 u91 91),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1762 u100 100),(R Z6193 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2755 117),Z7006,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3721,(R Z7447 u28 28),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z7476,(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨Z2825,Z7037,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,Z7613,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R (R Z5405 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z6769 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R (R Z7739 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5529 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,⟨Z3375,(R Z7236 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4989,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,(R Z5707 u100 100),Z1638,Z1638⟩,⟨Z2605,Z6941,Z2605,Z2605⟩,⟨Z3610,Z7342,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7505,(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R Z5338 u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,Z6677,Z1899,Z1899⟩,⟨Z2860,Z7055,Z2860,Z2860⟩⟩,⟨⟨Z291,(R (R Z4271 u26 26) u90 90),Z7637,Z291⟩,⟨(R u7 Z1143 7),(R Z5429 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z6790,Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z7157,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4560,(R Z7760 u28 28),(R u12 Z453 12)⟩,⟨Z1479,(R Z5596 u100 100),Z1479,Z1479⟩,⟨Z2404,Z6886,Z2404,Z2404⟩,⟨Z3443,Z7259,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u110 110),Z5016,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),Z5854,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6965,Z2655,Z2655⟩,⟨Z3645,(R Z7386 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7529 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6728,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7075,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4308 u26 26) u90 90),Z7675,(R u71 Z319 71)⟩,⟨Z1184,(R Z5456 u91 91),Z1184,Z1184⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6815,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3231,Z7183,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4727,Z7784,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u126 Z1546 126),Z5646,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6903,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3498,(R Z7281 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5200 u26 26) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1729,Z6029,Z1729,Z1729⟩,⟨Z2674,Z6987,Z2674,Z2674⟩,⟨Z3690,Z7427,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5377 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1977,Z6750,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7100,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4364 u91 91),Z7709,(R u7 Z341 7)⟩,⟨Z1223,(R Z5500 u91 91),Z1223,Z1223⟩,⟨(R u108 Z2166 108),(R Z6841 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3322,Z7208,Z3322,Z3322⟩⟩,⟨⟨Z631,(R (R Z4946 u26 26) u90 90),Z7824,Z631⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5681 u100 100),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u57 Z2521 57),Z6920,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R Z5235 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6209,Z1768,Z1768⟩,⟨(R u117 Z2764 117),Z7011,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3737,Z7454,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7481 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5321 u26 26) u90 90) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,(R Z6545 u28 28),Z1830,Z1830⟩,⟨Z2842,Z7041,Z2842,Z2842⟩⟩,⟨⟨Z263,(R (R (R Z4254 u26 26) u90 90) u91 91),Z7620,Z263⟩,⟨Z1123,(R (R Z5410 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6773,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7134 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4459,(R Z7743 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5541,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6866,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩,⟨⟨Z680,(R Z4994 u100 100),Z680,Z680⟩,⟨Z1646,Z5750,Z1646,Z1646⟩,⟨Z2611,Z6947,Z2611,Z2611⟩,⟨Z3615,(R Z7354 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7511,(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R (R Z5342 u26 26) u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1905 117),Z6713,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),Z7059,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z295,(R (R Z4276 u26 26) u90 90),(R Z7644 u28 28),Z295⟩,⟨(R u7 Z1149 7),(R Z5435 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,(R Z6796 u28 28),Z2064,Z2064⟩,⟨(R (R Z3092 u44 44) u64 64),Z7162,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z484,Z4648,(R (R Z7768 u28 28) u116 116),Z484⟩,⟨Z1487,Z5609,Z1487,Z1487⟩,⟨(R u43 Z2412 43),Z6890,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,⟨Z3661,Z7396,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7539,(R u65 Z67 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5362 u26 26) u90 90) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,⟨Z2920,Z7082,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),(R Z4316 u91 91),(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5463 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6819 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3254,Z7191,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z551 12),Z4923,(R Z7789 u116 116),(R u12 Z551 12)⟩,⟨Z1557,(R Z5656 u100 100),Z1557,Z1557⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6907 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3506,Z7286,Z3506,Z3506⟩⟩,⟨⟨Z798,(R (R Z5205 u26 26) u90 90),Z798,Z798⟩,⟨Z1746,Z6057,Z1746,Z1746⟩,⟨Z2683,(R Z6993 u28 28),Z2683,Z2683⟩,⟨Z3707,Z7438,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4084,(R Z7591 u28 28),(R u12 Z156 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5390 u26 26) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7107,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4371,(R Z7716 u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),(R Z5509 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2206 43),(R (R Z6846 u28 28) u116 116),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3333,Z7214,Z3333,Z3333⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4951 u26 26) u90 90),Z7831,(R Z646 u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5686 u100 100),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 Z2542 121),Z6924,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7314,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R Z5251 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1776 43),Z6245,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7017,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3756,(R Z7459 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7489,(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5326 u26 26) u90 90) u91 91),Z917,Z917⟩,⟨(R Z1839 u44 44),Z6578,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2851 u53 53),Z7046,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z270,(R (R Z4260 u26 26) u90 90),(R Z7625 u116 116),Z270⟩,⟨Z1127,(R (R Z5417 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2036,Z6780,Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z7140,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4472 u100 100),(R Z7748 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5580,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2339,Z6871,Z2339,Z2339⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z686,(R Z4999 u100 100),Z686,Z686⟩,⟨(R Z1656 u128 128),Z5820,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z6952,Z2620,Z2620⟩,⟨Z3619,(R Z7359 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7515,(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R (R Z5347 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z6717,Z1919,Z1919⟩,⟨Z2876,Z7063,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4286 u26 26) u90 90),(R (R Z7650 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5443 u91 91) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,⟨(R u108 Z3107 108),(R Z7170 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4666,Z7773,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),Z5633,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2425,Z6894,Z2425,Z2425⟩,⟨Z3458,(R Z7270 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z6977,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3668,Z7406,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7550 u116 116),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R (R Z5367 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z6740,Z1963,Z1963⟩,⟨(R (R Z2929 u116 116) u128 128),Z7086,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4322 u91 91) u100 100),(R (R Z7695 u28 28) u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨Z1212,(R Z5485 u91 91),Z1212,Z1212⟩,⟨(R Z2131 u107 107),Z6823,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7195,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R Z4937 u26 26) u90 90) u91 91),Z7798,(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1574,(R Z5661 u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6911,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3522,Z7294,Z3522,Z3522⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5209 u91 91),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1758,Z6138,Z1758,Z1758⟩,⟨(R Z2692 u20 20),(R Z6998 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3715,Z7443,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4111,(R Z7596 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1104,(R (R Z5395 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6758,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4404,Z7722,(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z5516,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u43 Z2213 43) u44 44),Z6850,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u79 79),(R Z4956 u91 91),(R Z7846 u116 116),(R Z651 u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5692 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,Z7326,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),Z5269,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R Z6286 u116 116),Z1803,Z1803⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7022,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3761,Z7465,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R Z7472 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5313 u26 26) u90 90) u91 91),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1817 u107 107),Z6377,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z7030,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4216,Z7604,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R (R Z5401 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z6764,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7126 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4422 u100 100),(R Z7735 u28 28),(R u71 Z370 71)⟩,⟨Z1353,(R Z5525 u100 100),Z1353,Z1353⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6856,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1634,(R Z5700 u100 100),Z1634,Z1634⟩,⟨(R Z2582 u54 54),Z6938,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3606,Z7338,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7502 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z944 84),(R (R Z5333 u26 26) u90 90),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1894 u53 53),Z6653,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2856,Z7052,Z2856,Z2856⟩⟩,⟨⟨Z288,(R (R (R Z4266 u26 26) u90 90) u100 100),Z7634,Z288⟩,⟨(R u7 Z1137 7),(R Z5423 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z7153,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4508 u100 100),(R Z7754 u28 28),Z436⟩,⟨Z1474,(R Z5591 u100 100),Z1474,Z1474⟩,⟨(R Z2347 u125 125),(R Z6881 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,(R (R Z7255 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z700 u110 110),Z5007,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),Z5846,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6960,Z2635,Z2635⟩,⟨Z3635,(R Z7375 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7523 u28 28),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,Z6722,Z1937,Z1937⟩,⟨Z2897,(R Z7072 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4295 u26 26) u90 90),Z7661,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5451 u91 91) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),Z6811,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3208 126),Z7180,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4700,(R Z7780 u116 116),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u126 Z1536 126),Z5641,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2449 u79 79) u107 107),Z6900,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3475,Z7277,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1723,Z6002,Z1723,Z1723⟩,⟨Z2669,Z6983,Z2669,Z2669⟩,⟨Z3677,Z7418,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4058 u26 26) u90 90),(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5374 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),(R Z6746 u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2940 57),Z7095,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4352 u91 91),Z7705,(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z5494 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2161 u46 46),(R Z6837 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,Z7201,Z3318,Z3318⟩⟩,⟨⟨Z621,(R (R Z4942 u26 26) u90 90),Z7809,Z621⟩,⟨Z1583,(R Z5669 u100 100),Z1583,Z1583⟩,⟨(R (R Z2504 u110 110) u128 128),Z6917,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3546,Z7299,Z3546,Z3546⟩⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨(R Z1764 u100 100),(R Z6194 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2757 117),(R Z7007 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3722,(R Z7448 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R Z7477 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,Z6470,Z1824,Z1824⟩,⟨Z2830,Z7038,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4236,Z7615,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5406 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6770,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4446,(R Z7740 u28 28),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5530 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z6861 u116 116),Z2310,Z2310⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4990,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,Z5725,Z1640,Z1640⟩,⟨(R Z2607 u116 116),Z6943,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z7347,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7506,(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z5339 u26 26) u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1900 117),(R Z6681 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),Z7056,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z292,(R (R Z4272 u26 26) u90 90),Z7638,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5431 u91 91) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,(R Z6791 u116 116),Z2055,Z2055⟩,⟨(R u121 Z3055 121),Z7158,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4624,(R (R Z7761 u28 28) u116 116),(R u12 Z455 12)⟩,⟨Z1481,(R Z5597 u100 100),Z1481,Z1481⟩,⟨(R u43 Z2407 43),Z6887,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3445,Z7260,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u110 110),Z5018,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),Z5855,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,(R Z6969 u116 116),Z2656,Z2656⟩,⟨Z3649,Z7389,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7533,(R u65 Z64 65)⟩,⟨Z1025,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6729 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2907,Z7076,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u26 26) u90 90),(R Z7676 u116 116),(R u71 Z321 71)⟩,⟨Z1191,(R Z5458 u91 91),Z1191,Z1191⟩,⟨(R u57 Z2089 57),(R Z6816 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7185,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4732,(R Z7785 u116 116),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R Z1547 u90 90),Z5652,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6904,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3500,Z7282,Z3500,Z3500⟩⟩,⟨⟨Z774,(R (R Z5201 u26 26) u90 90),Z774,Z774⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2677,(R Z6990 u116 116),Z2677,Z2677⟩,⟨Z3691,Z7428,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z5379 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6751,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7101,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4366 u91 91),(R Z7710 u116 116),(R u7 Z342 7)⟩,⟨Z1224,(R Z5502 u91 91),Z1224,Z1224⟩,⟨(R u108 Z2177 108),(R Z6842 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩,⟨⟨Z632,(R (R Z4947 u26 26) u90 90),(R Z7825 u116 116),Z632⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5682 u100 100),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u121 Z2535 121),Z6921,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z7305 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z827 1),Z5240,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u43 Z1770 43),Z6210,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7013,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3739,Z7455,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z7482,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R Z6546 u28 28),Z1831,Z1831⟩,⟨Z2843,Z7042,Z2843,Z2843⟩⟩,⟨⟨Z267,(R (R (R Z4255 u26 26) u90 90) u91 91),(R Z7621 u116 116),Z267⟩,⟨Z1124,(R (R Z5411 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2030,Z6774,Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R Z7745 u28 28),(R u65 Z418 65)⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨Z2332,(R Z6867 u116 116),Z2332,Z2332⟩,⟨Z3384,(R Z7246 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z681,(R Z4995 u100 100),Z681,Z681⟩,⟨Z1649,Z5751,Z1649,Z1649⟩,⟨(R Z2612 u116 116),Z6948,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7512 u28 28),Z35⟩,⟨(R u84 Z1004 84),(R (R Z5344 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),Z6714,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2866 117),Z7060,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z296,(R (R Z4283 u26 26) u90 90),(R Z7645 u28 28),Z296⟩,⟨(R u71 Z1158 71),(R Z5437 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z6798,Z2070,Z2070⟩,⟨(R (R Z3093 u28 28) u64 64),Z7164,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4651,Z7769,(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z5616,Z1490,Z1490⟩,⟨(R u43 Z2413 43),(R Z6891 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),Z5039,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z6973,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3663,Z7399,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7541,(R u65 Z68 65)⟩,⟨(R Z1048 u53 53),(R (R Z5363 u26 26) u90 90),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1956,Z6737,Z1956,Z1956⟩,⟨(R (R Z2925 u116 116) u128 128),Z7083,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4318 u91 91),(R Z7690 u28 28),(R u71 Z328 71)⟩,⟨Z1206,(R Z5472 u91 91),Z1206,Z1206⟩,⟨(R u121 Z2119 121),Z6820,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3255,(R Z7192 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z557 12),Z4924,Z7790,(R u12 Z557 12)⟩,⟨Z1560,(R Z5657 u100 100),Z1560,Z1560⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6908,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R Z7290 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z799,(R (R Z5206 u26 26) u90 90),Z799,Z799⟩,⟨Z1755,Z6073,Z1755,Z1755⟩,⟨(R Z2688 u20 20),(R Z6994 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3708,Z7439,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4094,(R Z7592 u28 28),(R u12 Z159 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5391 u26 26) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7109,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4372,Z7718,(R u71 Z362 71)⟩,⟨Z1228,Z5510,Z1228,Z1228⟩,⟨(R u43 Z2207 43),(R Z6847 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3335,Z7215,Z3335,Z3335⟩⟩,⟨⟨(R Z647 u79 79),(R Z4952 u91 91),(R Z7832 u116 116),(R Z647 u79 79)⟩,⟨Z1606,(R Z5687 u100 100),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6925,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3578,Z7320,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z847 65),(R Z5256 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,Z6265,Z1777,Z1777⟩,⟨(R (R u117 Z2771 117) u125 125),Z7019,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3758,Z7461,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7491 u28 28),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5327 u26 26) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1843 u44 44),Z6602,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2852 117),Z7047,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z271,(R (R Z4262 u26 26) u90 90),Z7626,Z271⟩,⟨Z1128,(R Z5418 u91 91),Z1128,Z1128⟩,⟨Z2038,Z6782,Z2038,Z2038⟩,⟨(R u57 Z3029 57),Z7146,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u100 100),(R Z7749 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5586,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6872 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z689,(R Z5000 u100 100),Z689,Z689⟩,⟨(R Z1657 u128 128),Z5823,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,Z6953,Z2623,Z2623⟩,⟨Z3620,(R (R Z7360 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7516,(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R (R Z5349 u26 26) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨Z2878,Z7065,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4287 u26 26) u90 90),Z7653,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z5444 u91 91) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z6804 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7173,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4671,(R Z7774 u116 116),(R Z491 u90 90)⟩,⟨(R Z1498 u125 125),Z5635,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,⟨Z3469,Z7272,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),Z5044,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5961,Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z6979,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3670,(R Z7409 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7552,Z88⟩,⟨Z1054,(R (R Z5368 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1966,Z6741,Z1966,Z1966⟩,⟨(R (R Z2930 u116 116) u128 128),Z7088,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4328 u91 91),Z7698,Z334⟩,⟨(R u84 Z1213 84),(R Z5486 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z6826,Z2136,Z2136⟩,⟨(R (R Z3259 u125 125) u128 128),Z7196,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4938 u26 26) u90 90),Z7800,Z599⟩,⟨Z1577,(R Z5664 u100 100),Z1577,Z1577⟩,⟨(R u108 Z2485 108),Z6912,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3524,Z7295,Z3524,Z3524⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5210 u91 91) u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1759 u100 100),Z6146,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2746 117),(R (R Z6999 u28 28) u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3716,(R Z7444 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4191 u26 26) u90 90),Z7597,Z194⟩,⟨Z1105,(R (R Z5396 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7119,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4411,Z7724,(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),Z5519,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u43 Z2214 43) u44 44),Z6851,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4965 u91 91),(R Z7848 u116 116),Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5693 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6930 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),Z5295,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6305,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7024,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3762,(R Z7466 u116 116),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37462 ok37462)
