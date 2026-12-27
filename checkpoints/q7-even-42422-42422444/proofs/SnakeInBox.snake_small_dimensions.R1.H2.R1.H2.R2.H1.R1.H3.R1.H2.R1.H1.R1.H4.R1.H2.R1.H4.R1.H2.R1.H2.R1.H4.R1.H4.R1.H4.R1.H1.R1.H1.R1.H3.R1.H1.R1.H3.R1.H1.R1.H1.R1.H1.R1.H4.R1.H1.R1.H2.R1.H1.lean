import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25466 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150638988642703196188) (lf 155653) (lf 155653)) (node (lf 12349472904) (lf 7305586267904576503816) (lf 12349472904) (lf 12349472904)) (node (lf 7449731143) (lf 855775195645329446) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 112711552835717) (lf 9371900851529957670964) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607919) (lf 5534689831825006821388) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621060294) (lf 1071964470836527172) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227941)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 7305631310497920057364) (lf 8523341883) (lf 8523341883)) (lf 57731139018789) (lf 16644104312)) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 7231844337501482516506) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110620845065368920025317422) (lf 1117021358502264856))) (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 7969714090555602108424) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132505178579089) (lf 7305766433879904206896) (lf 132505178579089) (lf 132505178579089)) (lf 69826438225983)) (node (node (lf 1695889) (lf 8634112153373526245428) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8781316788803793485836) (lf 12550840499) (lf 12550840499)) (lf 51683154083914) (lf 3309873)) (node (node (lf 1237015) (lf 9150666030031676768320) (lf 1237015) (lf 1237015)) (node (lf 4362584112) (lf 7969786154746709934100) (lf 4362584112) (lf 4362584112)) (lf 131407143526567) (lf 1026915279751708696)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (node (lf 7046995977) (lf 87967909838880) (lf 7046995977) (lf 7046995977)) (lf 140203773485231) (lf 8412526031313100505116))) (node (node (node (lf 13221568645) (lf 128654404042796) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 792708308187611144) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 936857586492899398) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (node (lf 4228276263) (lf 76972793561100) (lf 4228276263) (lf 4228276263)) (lf 1745101) (lf 3285391)) (node (node (lf 50031738724379) (lf 8486529206778466173004) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 936830093333495828) (lf 13624713411) (lf 13624713411)) (lf 7584161895) (lf 1026926274868150296)) (node (node (lf 105563922071696) (lf 8855491124144743727206) (lf 105563922071696) (lf 105563922071696)) (node (lf 1053962173398221003) (lf 999900283084193824) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129789599792) (lf 9371810766343270563868))) (node (node (node (lf 9731907717) (lf 8486367063997741006900) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 882780300735184904) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 909831585313407038) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157)) (node (node (lf 1812111379) (lf 9150611983537613340730) (lf 1812111379) (lf 1812111379)) (node (lf 34088820293658) (lf 828744804740546580) (lf 34088820293658) (lf 34088820293658)) (lf 6913040483) (lf 139647037456408)) (node (node (lf 18143888236557) (lf 8486529211176512684116) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 936849887629803542) (lf 125908377182403) (lf 125908377182403)) (lf 131407411765419) (lf 1035947767908483096)) (node (node (lf 10773348927598900822020) (lf 7305541231908302716936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 999887085186564128) (lf 112713566560397) (lf 112713566560397)) (lf 2023635) (lf 8634058096983858167836)))) (node (node (node (node (lf 286731) (lf 9372062967922403770396) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 675614717875765256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 7674737338654227218470) (lf 14966989007) (lf 14966989007)) (lf 66528373178456)) (node (node (lf 918828891648401540) (lf 9150566944242804670516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766673) (lf 6124985642184786214924) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568620961942) (lf 972886378143219782) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227943)) (node (node (lf 46732801122309) (lf 128655746220096) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200686117051) (lf 720657311219318804) (lf 140200686117051) (lf 140200686117051)) (lf 57181383196708) (lf 864776894657298456)) (node (node (lf 4228112407) (lf 8855464095949909688410) (lf 4228112407) (lf 4228112407)) (node (lf 4765294601) (lf 936849887898239002) (lf 4765294601) (lf 4765294601)) (lf 132507192090855) (lf 1144050653250650136))) (node (node (node (lf 1089541) (lf 112161729380396) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 792708304429416456) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422773392) (lf 882802290967740464) (lf 131955422773392) (lf 131955422773392)) (lf 140204310388927)) (node (node (lf 1433759) (lf 9150639001836842729524) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 828747003226963980) (lf 12550824083) (lf 12550824083)) (lf 14967070923) (lf 3260743)) (node (node (lf 18143619768341) (lf 8412670172889455689804) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389089) (lf 7674701299961603538964) (lf 106115691389089) (lf 106115691389089)) (lf 131407143297191) (lf 1026919677798285336)) (node (node (lf 18143888220177) (lf 136355548954736) (lf 18143888220177) (lf 18143888220177)) (node (lf 7047159817) (lf 7010528447911373914144) (lf 7047159817) (lf 7047159817)) (lf 9372026984762366017710) (lf 9150395794262824747036))) (node (node (node (lf 882786900221427845) (lf 9150611975841031946284) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4228243499) (lf 972878683709308936) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 972891881070067792) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 10805715085) (lf 9150539925943575281722) (lf 10805715085) (lf 10805715085)) (node (lf 64875347197990) (lf 882806691430170636) (lf 64875347197990) (lf 64875347197990)) (lf 1826911) (lf 3187075)) (node (node (lf 102815008792731) (lf 9150621000632472748108) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 7305631311597431685142) (lf 14161600707) (lf 14161600707)) (lf 8121032805) (lf 954875276826345496)) (node (node (lf 2886000675) (lf 9372026979807314968678) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 855771897110446112) (lf 44535388921925) (lf 44535388921925)) (lf 16175186096) (lf 8633995046589074866204))) (node (node (node (lf 352267) (lf 112162266251316) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 8191246156226359771144) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054535) (lf 8781623061066245931070) (lf 14967054535) (lf 14967054535)) (lf 3277079)) (node (node (lf 10134659219) (lf 9371981919621785370682) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 8191029990041315360788) (lf 105015911211163) (lf 105015911211163)) (lf 7181459491) (lf 12080701492)) (node (node (lf 17594132365324) (lf 9371972926716181774420) (lf 17594132365324) (lf 17594132365324)) (node (lf 125908377182341) (lf 7305793441184017317910) (lf 125908377182341) (lf 125908377182341)) (lf 130857655943338) (lf 15704342552)) (node (node (lf 10847144907794593103878) (lf 828743704423596040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027432077) (lf 12348882980) (lf 14027432077) (lf 14027432077)) (lf 1728691) (lf 128653330300956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412526040109193527340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 7674539163777948139528) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 7305703380186586021930) (lf 16040714443) (lf 16040714443)) (lf 136905775325369)) (node (node (lf 647185) (lf 131953475846196) (lf 647185) (lf 647185)) (node (lf 16174817457) (lf 7010429357724455305228) (lf 16174817457) (lf 16174817457)) (lf 5973385241) (lf 3162411)) (node (node (lf 99516339626117) (lf 8486529200181396406336) (lf 99516339626117) (lf 99516339626117)) (node (lf 140200551866527) (lf 81370840072212) (lf 140200551866527) (lf 140200551866527)) (lf 15369781444) (lf 1053928081825431576)) (node (node (lf 10805829783) (lf 9150639022727563657306) (lf 10805829783) (lf 10805829783)) (node (lf 7047159879) (lf 882790196339834906) (lf 7047159879) (lf 7047159879)) (lf 140203907735783) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 8486457131592242069548) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 7674593206973476683784) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 972874283515314224) (lf 5704933443) (lf 5704933443)) (lf 140204243140798)) (node (node (lf 1187857) (lf 9372062981116543303732) (lf 1187857) (lf 1187857)) (node (lf 3557179428) (lf 7969687071156861091852) (lf 3557179428) (lf 3557179428)) (lf 14698504347) (lf 3195211)) (node (node (lf 48930482233367) (lf 9371900864724097204300) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624272032) (lf 7453367392674450538516) (lf 106115624272032) (lf 106115624272032)) (lf 1071983720075411622) (lf 1116991671687872536)) (node (node (lf 10625612834976808763408) (lf 9150621013826612281444) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99739700883462732043010058) (lf 828759099197227040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372022478413690945710) (lf 8633913981795782049820))) (node (node (node (lf 319495) (lf 9372062976718496792620) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 7969849198544423469064) (lf 7449600047) (lf 7449600047)) (node (lf 46734747664404) (lf 7305793463174249873470) (lf 46734747664404) (lf 46734747664404)) (lf 3244301)) (node (node (lf 11879456905) (lf 125356808634426) (lf 11879456905) (lf 11879456905)) (node (lf 12953526453) (lf 855760901994168332) (lf 12953526453) (lf 12953526453)) (lf 14967070927) (lf 85770966892568)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 792716001010810902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076604459) (lf 14227767320)) (node (node (lf 12013887651) (lf 9372063014101892137072) (lf 12013887651) (lf 12013887651)) (node (lf 43985633099844) (lf 882793494874718240) (lf 43985633099844) (lf 43985633099844)) (lf 974947) (lf 8412670146501176623132))) (node (node (node (lf 42334217805837) (lf 9150503893848021368884) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 909801898499457032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564253847) (lf 891820485338775620) (lf 14564253847) (lf 14564253847)) (lf 3244315)) (node (node (lf 10403111059) (lf 7822338327135587500096) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 7231817312605183361044) (lf 104466155389082) (lf 104466155389082)) (lf 15369789603) (lf 1035944471588290644)) (node (node (lf 88521223348365) (lf 9371981933915436531796) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 8191246163922941165590) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826572574827) (lf 1035953265466703896)) (node (node (lf 12416589991) (lf 7674512142180183867400) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 936856480001851428) (lf 5436465227) (lf 5436465227)) (lf 8121147495) (lf 8486529180390187106332)))) (node (node (node (node (lf 1597573) (lf 7084387488397454164012) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 7010483398720960593928) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 855777394668585002) (lf 1712209) (lf 1712209)) (lf 136905708208312)) (node (node (lf 81605370723245044590002182) (lf 8634103146174271488052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 7674512144379207122956) (lf 1466419) (lf 1466419)) (lf 16644776148) (lf 3178801)) (node (node (lf 954848892909928580) (lf 9150620994035402981440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 7674611227969055965204) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 61029942616103) (lf 810742494416699416)) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (node (lf 7047094341) (lf 747685501624156192) (lf 7047094341) (lf 7047094341)) (lf 140203907735727) (lf 9150359765465805717532))) (node (node (node (lf 4630683653) (lf 119858310889516) (lf 4630683653) (lf 4630683653)) (node (lf 11611226252) (lf 7305676339897124077576) (lf 11611226252) (lf 11611226252)) (node (lf 1794259) (lf 909834889216999492) (lf 1794259) (lf 1794259)) (lf 3227907)) (node (node (lf 5435957261) (lf 8486367067296275890234) (lf 5435957261) (lf 5435957261)) (node (lf 12349513906) (lf 7231844329804901122060) (lf 12349513906) (lf 12349513906)) (lf 999919527894007962) (lf 3342687)) (node (node (lf 48929945329673) (lf 126457528238156) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 891794097059708948) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 1116994970222805016)) (node (node (lf 88521290514576) (lf 9371999957110039068772) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206375243971) (lf 891813892027105312) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 8633913994989921583156) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 7453367386077380771848) (lf 16040468655) (lf 16040468655)) (node (lf 14564368581) (lf 8781532989073698357310) (lf 14564368581) (lf 14564368581)) (lf 3244303)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261812) (lf 7674737324360576057356) (lf 136352328261812) (lf 136352328261812)) (lf 17114587343) (lf 125353386082328)) (node (node (lf 981886983818403986) (lf 128657088397396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6778626117) (lf 765694407004733462) (lf 6778626117) (lf 6778626117)) (lf 58830449360938) (lf 1080980466318344216)) (node (node (lf 55528894341157) (lf 5903588682303826657288) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 909815092638990368) (lf 114912724082885) (lf 114912724082885)) (lf 811059) (lf 9150539909450900865052))) (node (node (node (lf 95117487743109) (lf 8486457135990288580660) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 8191327221019652587528) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716423) (lf 8191291225207982391364) (lf 16577716423) (lf 16577716423)) (lf 3211553)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 693635713455046676) (lf 4362592315) (lf 4362592315)) (lf 15772442819) (lf 15301927012)) (node (node (lf 720662262378037388) (lf 9150666041026793046100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 999881587628425238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826438324303) (lf 1144039658134208536)) (node (node (lf 12349472934) (lf 5903633718300100444168) (lf 12349472934) (lf 12349472934)) (node (lf 5302214727) (lf 114356189265956) (lf 5302214727) (lf 5302214727)) (lf 974951) (lf 9371972895929856196636))))) (node (node (node (node (node (lf 286725) (lf 9371999917527620468764) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 7674521149379438624776) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8781505954281794551846) (lf 7449862223) (lf 7449862223)) (lf 2089207)) (node (node (lf 112711552966797) (lf 119858847760436) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 5682263784414951669772) (lf 12953460909) (lf 12953460909)) (node (lf 999917878626533526) (lf 7969930297422576746566) (lf 999917878626533526) (lf 999917878626533526)) (lf 3309861)) (node (node (lf 46731190542357) (lf 9150566950839874437184) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 7674566191972782178324) (lf 8523341871) (lf 8523341871)) (lf 57181383442500) (lf 16643981323)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (node (lf 5436399685) (lf 7305631313796454940698) (lf 5436399685) (lf 5436399685)) (lf 110621361578709332567638062) (lf 1144042956669141016))) (node (node (node (lf 1597587) (lf 8855301941074556616748) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 8191075019440519381000) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131955422773452) (lf 855780693203468336) (lf 131955422773452) (lf 131955422773452)) (lf 69826908110910)) (node (node (lf 1302663) (lf 8855473082258443518004) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 675616912335618060) (lf 12148170915) (lf 12148170915)) (lf 51683154083866) (lf 3350935)) (node (node (lf 2080579607) (lf 9372026958916594040896) (lf 2080579607) (lf 2080579607)) (node (lf 4362584096) (lf 792714905257377812) (lf 4362584096) (lf 4362584096)) (lf 127008828350631) (lf 1116987273641295896)) (node (node (lf 8191210140627843104918) (lf 131957099724906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047159889) (lf 7305658338692754096160) (lf 7047159889) (lf 7047159889)) (lf 140203773452495) (lf 8486313007608072929308))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 882806691161735176) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 108864000032838) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 5436088337) (lf 9150503897146556252218) (lf 5436088337) (lf 5436088337)) (node (lf 4228177943) (lf 7305658327697637818380) (lf 4228177943) (lf 4228177943)) (lf 1745053) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 8634103159368411021388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8781587009179482718228) (lf 14161584323) (lf 14161584323)) (lf 8121032807) (lf 1080969471201902616)) (node (node (lf 1335331) (lf 9150639029324633423974) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 101165808025632) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129386946608) (lf 112160655638556))) (node (node (node (lf 79174032212100) (lf 8855301945472603127860) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 7453376393276635529224) (lf 16040452263) (lf 16040452263)) (node (lf 14967054547) (lf 7969930293024530235454) (lf 14967054547) (lf 14967054547)) (lf 3162391)) (node (node (lf 5570207763) (lf 9371972912422530613306) (lf 5570207763) (lf 5570207763)) (node (lf 32438948806682) (lf 7305586274501646270484) (lf 32438948806682) (lf 32438948806682)) (lf 7181475939) (lf 10470088732)) (node (node (lf 15944730714125) (lf 8634103163766457532500) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 972878684648833046) (lf 125908377247941) (lf 125908377247941)) (lf 129207851638955) (lf 1117012562409111576)) (node (node (lf 1368103) (lf 5534689829625983565832) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 1071944679627227168) (lf 13758980237) (lf 13758980237)) (lf 2023603) (lf 9150566931048665137180)))) (node (node (node (node (lf 548875) (lf 7084360466799689891884) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 5903651732698609958920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 891803992664358950) (lf 16040730831) (lf 16040730831)) (lf 8121139304)) (node (node (lf 918828892453732493) (lf 125356405981236) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607917) (lf 6272559594774731063308) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568218308758) (lf 936859780147445834) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711)) (node (node (lf 83418980732527781374738436) (lf 131954281152576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200686117039) (lf 765693303332306964) (lf 140200686117039) (lf 140200686117039)) (lf 15369781444) (lf 10469212184)) (node (node (lf 6375596055) (lf 9150612001129799385178) (lf 6375596055) (lf 6375596055)) (node (lf 5973352519) (lf 855768598575562778) (lf 5973352519) (lf 5973352519)) (lf 140203907735787) (lf 6641602571436743295004))) (node (node (node (lf 872488965) (lf 9150503889449974857772) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 74773770305544) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422757008) (lf 7674737344151785357360) (lf 131955422757008) (lf 131955422757008)) (lf 140203773386943)) (node (node (lf 1695903) (lf 9371999930721760002100) (lf 1695903) (lf 1695903)) (node (lf 837768498751226002) (lf 7010456379322219577356) (lf 837768498751226002) (lf 837768498751226002)) (lf 14967070875) (lf 3293511)) (node (node (lf 13745439023113) (lf 8486457149184428113996) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 7969849205141493235732) (lf 106115691323553) (lf 106115691323553)) (lf 135805189808295) (lf 1035926877187244056)) (node (node (lf 35736342732825) (lf 139654620758136) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 7305676353091263610912) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462) (lf 9371756723147742019612))) (node (node (node (lf 1105927) (lf 8855473077860397006892) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 101164197412872) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547396) (lf 999913478834339920) (lf 48384216547396) (lf 48384216547396)) (lf 3293449)) (node (node (lf 11879456909) (lf 9371900854828492554298) (lf 11879456909) (lf 11879456909)) (node (lf 64875347197974) (lf 909828289194442764) (lf 64875347197974) (lf 64875347197974)) (lf 1576312102422429726) (lf 3219847)) (node (node (lf 102814874558611) (lf 9150639015030982262860) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 7674566193072293806102) (lf 15235342531) (lf 15235342531)) (lf 8121098345) (lf 13690830872)) (node (node (lf 11476983971) (lf 9372063008604333998182) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 7305793446681575456800) (lf 44535388921869) (lf 44535388921869)) (lf 132507124760752) (lf 9150503880653881835548))) (node (node (node (lf 614411) (lf 8412634130898297126964) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 891787499989942280) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577716441) (lf 1071961172301643838) (lf 16577716441) (lf 16577716441)) (lf 3293463)) (node (node (lf 10403094675) (lf 9150639005135377612858) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 675621314945531924) (lf 102816351084699) (lf 102816351084699)) (lf 15504023779) (lf 14227767303)) (node (node (lf 88521223397525) (lf 8634112170965712289876) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964839618) (lf 7674728322658879438870) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 129207784521898) (lf 16107044888)) (node (node (lf 15503515811) (lf 7010429355525432049672) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 104460584468516) (lf 13758931085) (lf 13758931085)) (lf 135255098540210) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 8486313016404165951532) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 693629116385280008) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 792726999885283370) (lf 14966972615) (lf 14966972615)) (lf 16712122584)) (node (node (lf 385055) (lf 136351522422836) (lf 385055) (lf 385055)) (node (lf 16174686353) (lf 7231790286609372577804) (lf 16174686353) (lf 16174686353)) (lf 66526426865689) (lf 3195179)) (node (node (lf 117110136348821) (lf 8634103152771341254720) (lf 117110136348821) (lf 117110136348821)) (node (lf 864796144299262110) (lf 7674593213570546450452) (lf 864796144299262110) (lf 864796144299262110)) (lf 1876164) (lf 1080949679992307736)) (node (node (lf 12819112095) (lf 9150666044325327929434) (lf 12819112095) (lf 12819112095)) (node (lf 5973270537) (lf 7674737332057157451802) (lf 5973270537) (lf 5973270537)) (lf 132507192058063) (lf 8412490002516081475612))) (node (node (node (lf 1409392645) (lf 8634031084182186917932) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470540) (lf 7969741112153366380552) (lf 96768634470540) (lf 96768634470540)) (node (lf 1745107) (lf 972881985465417790) (lf 1745107) (lf 1745107)) (lf 140203706269886)) (node (node (lf 1140957193) (lf 7822284280641524072506) (lf 1140957193) (lf 1140957193)) (node (lf 3557179412) (lf 693631315408535564) (lf 3557179412) (lf 3557179412)) (lf 122610245066955) (lf 3342667)) (node (node (lf 48929945346057) (lf 119860458373196) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624206496) (lf 7674728321559367811092) (lf 106115624206496) (lf 106115624206496)) (lf 1108012517094375590) (lf 1144013269854748696)) (node (node (lf 106113677910173) (lf 9371981942711529554020) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291179273090748661770) (lf 792721502327144480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974385) (lf 9150422815860589019164))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 855758702970912776) (lf 11879702699) (lf 11879702699)) (node (lf 48384216432660) (lf 7674728344649111994430) (lf 48384216432660) (lf 48384216432660)) (lf 3260685)) (node (node (lf 14026940553) (lf 126456320278586) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184565) (lf 7305793435686459179020) (lf 136902151184565) (lf 136902151184565)) (lf 17114587355) (lf 105562176487448)) (node (node (lf 837756402579759250) (lf 8634058127770183745620) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1613893) (lf 82470351699990) (lf 1613893) (lf 1613893)) (lf 60480320979018) (lf 1026937269984591896)) (node (node (lf 15235113123) (lf 5460866824533992112136) (lf 15235113123) (lf 15235113123)) (node (lf 43985633099788) (lf 7674737335355692335136) (lf 43985633099788) (lf 43985633099788)) (lf 974931) (lf 8486457122796149047324))) (node (node (node (lf 80999653353768227677749252) (lf 9371864822732938641460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 7969930263337716285448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577667223) (lf 7674755369545411149892) (lf 16577667223) (lf 16577667223)) (lf 3277083)) (node (node (lf 12013723795) (lf 8412634137495366893632) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 7305604288900155785236) (lf 102816283967642) (lf 102816283967642)) (lf 15772475619) (lf 14630469639)) (node (node (lf 10805813397) (lf 8855491114249139077204) (lf 10805813397) (lf 10805813397)) (node (lf 1026937276964839556) (lf 891795196571336726) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 69826572574823) (lf 1053967664244621336)) (node (node (lf 12416508041) (lf 7969660047360073564168) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 107759119400996) (lf 5436465223) (lf 5436465223)) (lf 991351) (lf 8634103132980131954716)))) (node (node (node (node (lf 1204359) (lf 9150422824656682041388) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 7231844327605877866504) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7583965263) (lf 8781505956480817807402) (lf 7583965263) (lf 7583965263)) (lf 16711876792)) (node (node (lf 1187975) (lf 8855464075059188760628) (lf 1187975) (lf 1187975)) (node (lf 434227) (lf 7969660049559096819724) (lf 434227) (lf 434227)) (lf 1794139) (lf 3211569)) (node (node (lf 954862087519248530) (lf 9371981922920320254016) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1144019321196232862) (lf 7969759133148945661972) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 57731273252903) (lf 864785690750451736)) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (node (lf 5436383241) (lf 855771894291660832) (lf 5436383241) (lf 5436383241)) (lf 140203773485287) (lf 7527082315773431414812))) (node (node (node (lf 4630814725) (lf 9150566939844758159404) (lf 4630814725) (lf 4630814725)) (node (lf 11812577420) (lf 765686710423339016) (lf 11812577420) (lf 11812577420)) (node (lf 1728707) (lf 936856486981271620) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 2214731785) (lf 8855301948771138011194) (lf 2214731785) (lf 2214731785)) (node (lf 101167217918100) (lf 7305631306099873546252) (lf 101167217918100) (lf 101167217918100)) (lf 1794261) (lf 3342697)) (node (node (lf 48930482233353) (lf 128656551526476) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570601027) (lf 7674755343157132083220) (lf 5570601027) (lf 5570601027)) (lf 66527500755045) (lf 1144016568389681176)) (node (node (lf 105563922088092) (lf 9150666049822886068324) (lf 105563922088092) (lf 105563922088092)) (node (lf 129206509461699) (lf 909828290536620064) (lf 129206509461699) (lf 129206509461699)) (lf 62129454063665) (lf 8412580074508629049372))) (node (node (node (lf 1630343) (lf 9150422829054728552500) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 7674728314962298044424) (lf 11745452199) (lf 11745452199)) (node (lf 14564368533) (lf 7674737351848366751806) (lf 14564368533) (lf 14564368533)) (lf 3260687)) (node (node (lf 7674638256168252833928) (lf 8486529196882861523002) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 891789699013197836) (lf 1531963) (lf 1531963)) (lf 17114587295) (lf 126452897726488)) (node (node (lf 981886983952621714) (lf 131955623329876) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 6778691653) (lf 792716004769005590) (lf 6778691653) (lf 6778691653)) (lf 495454789460115498) (lf 1117009263874179096)) (node (node (lf 55528894275589) (lf 630578717038575624) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027432139) (lf 7969930276531855818784) (lf 14027432139) (lf 14027432139)) (lf 679987) (lf 9371900838335818137628))) (node (node (node (lf 95118293082253) (lf 8634031088580233429044) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 972852293282758664) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966907031) (lf 936856481612562500) (lf 14966907031) (lf 14966907031)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 8412670166292385923136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 828750302298767380) (lf 69823350956091) (lf 69823350956091)) (lf 15772442787) (lf 15301640203)) (node (node (lf 1302559) (lf 9372026969911710318676) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 1071939182069088278) (lf 13893165251) (lf 13893165251)) (lf 69826438291535) (lf 1117019159478976536)) (node (node (lf 11812520072) (lf 6124994647185017716744) (lf 11812520072) (lf 11812520072)) (node (lf 6375989323) (lf 118754235842596) (lf 6375989323) (lf 6375989323)) (lf 17114800375) (lf 8634112140179386712092))))) (node (node (node (node (node (lf 548869) (lf 9150666010240467468316) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 7969669054559328321544) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7305793449980110340134) (lf 14027448523) (lf 14027448523)) (lf 2023655)) (node (node (lf 774704907479523460) (lf 8412697181293080428596) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686289) (lf 5903624713299868942348) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621060246) (lf 936857581124190278) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162407)) (node (node (lf 46732801155093) (lf 125357211287616) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691405487) (lf 7969714097152671875092) (lf 106115691405487) (lf 106115691405487)) (lf 57181383442468) (lf 17046757502)) (node (node (lf 4228112411) (lf 139652607492186) (lf 4228112411) (lf 4228112411)) (node (lf 5973270597) (lf 7969714100451206758426) (lf 5973270597) (lf 5973270597)) (lf 110621361578709332299202606) (lf 1117024657037197336))) (node (node (node (lf 1597603) (lf 9150449846254446313516) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 720650714149552136) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 7305793455477668479024) (lf 114912791199888) (lf 114912791199888)) (lf 69826907979838)) (node (node (lf 1433735) (lf 9150620987438333214772) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 6272568601973985820684) (lf 12148170899) (lf 12148170899)) (lf 51683154018330) (lf 3211591)) (node (node (lf 10256524826167014998022) (lf 9372062987713613070400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362469408) (lf 855785094202769428) (lf 4362469408) (lf 4362469408)) (lf 135805726941383) (lf 1144008871808172056)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (node (lf 5973352457) (lf 7674593220167616217120) (lf 5973352457) (lf 5973352457)) (lf 140203773452463) (lf 8633886960198017777692))) (node (node (node (lf 13221601413) (lf 8486529189186280128556) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 891813890416492552) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 936859785516154954) (lf 48933972369429) (lf 48933972369429)) (lf 3211529)) (node (node (lf 5436219409) (lf 116560715481146) (lf 5436219409) (lf 5436219409)) (node (lf 7986470951) (lf 765688909446594572) (lf 7986470951) (lf 7986470951)) (lf 1679517) (lf 3342703)) (node (node (lf 85232590831888008332066826) (lf 9150611993433217990732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 720658406167543830) (lf 15235326147) (lf 15235326147)) (lf 66528037642341) (lf 1116998268757737496)) (node (node (lf 2617548835) (lf 9371999958209550696550) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 7305766425083811184672) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507191877809) (lf 8412634117704157593628))) (node (node (node (lf 106507) (lf 9150449850652492824628) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 7674737322161552801800) (lf 16040583343) (lf 16040583343)) (node (lf 14564352199) (lf 936853183077679166) (lf 14564352199) (lf 14564352199)) (lf 3211543)) (node (node (lf 1812127763) (lf 8855473085556978401338) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 7674521155976508391444) (lf 105015911276715) (lf 105015911276715)) (lf 7181492323) (lf 10469212171)) (node (node (lf 18143888187405) (lf 8855464092651374805076) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 101165136936982) (lf 117111747289221) (lf 117111747289221)) (lf 130857656139978) (lf 15301640216)) (node (node (lf 6912532515) (lf 5903624711100845686792) (lf 6912532515) (lf 6912532515)) (node (lf 14027432133) (lf 93465468026916) (lf 14027432133) (lf 14027432133)) (lf 1859795) (lf 125354795368476)))) (node (node (node (node (lf 286739) (lf 7822230229749414133804) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 7231817306008113594376) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 936839988938145830) (lf 13893198023) (lf 13893198023)) (lf 8121139288)) (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833297) (lf 6493920523659648335884) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 972891875701358672) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 99516339626131) (lf 136352327729216) (lf 99516339626131) (lf 99516339626131)) (node (lf 140200686117023) (lf 792714901499183124) (lf 140200686117023) (lf 140200686117023)) (lf 1876194) (lf 1026906483658555416)) (node (node (lf 6375858207) (lf 9371972930014716657754) (lf 6375858207) (lf 6375858207)) (node (lf 7047094343) (lf 7305793443383040573466) (lf 7047094343) (lf 7047094343)) (lf 132507192090831) (lf 7527046286976412385308))) (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 7231871349203642138632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 891809490222497840) (lf 1728595) (lf 1728595)) (lf 140204243271902)) (node (node (lf 1695919) (lf 9150666023434607001652) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 7231817308207136849932) (lf 1482805) (lf 1482805)) (lf 14698569931) (lf 3342663)) (node (node (lf 48929945346069) (lf 8634031101774372962380) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288670369) (lf 855765300040679444) (lf 106115288670369) (lf 106115288670369)) (lf 1108016365720846534) (lf 1053941275965161496)) (node (node (lf 87045020344130017658339344) (lf 8634112179761805312100) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829174317131) (lf 7969759139746015428640) (lf 58829174317131) (lf 58829174317131)) (lf 9372026984762365821102) (lf 7084387479601361141788))) (node (node (node (lf 73735) (lf 9150620983040286703660) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 7305766411889671651336) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547348) (lf 114361558171728) (lf 48384216547348) (lf 48384216547348)) (lf 3178765)) (node (node (lf 14026940557) (lf 8634058113476532584506) (lf 14026940557) (lf 14026940557)) (node (lf 64874541793302) (lf 936849886958714892) (lf 64874541793302) (lf 64874541793302)) (lf 1576329145188204574) (lf 9059893259)) (node (node (lf 120407060603027) (lf 9150666036628746534988) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 720658410730946582) (lf 14161633475) (lf 14161633475)) (lf 13282196226605860044900) (lf 1026932871938015256)) (node (node (lf 12013854883) (lf 9150666053121420951658) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 7674728328156437577760) (lf 42336231399437) (lf 42336231399437)) (lf 132507124760752) (lf 9371864809538799108124))) (node (node (node (lf 1155085) (lf 8486421107193269551156) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 7674755336560062316552) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054487) (lf 7674737355146901635140) (lf 14967054487) (lf 14967054487)) (lf 3162395)) (node (node (lf 12013707411) (lf 9150666026733141884986) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 828747003763834900) (lf 104466155454634) (lf 104466155454634)) (lf 15772459235) (lf 14228185172)) (node (node (lf 86322065875085) (lf 8855473099850629562452) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 882787997316579350) (lf 954875284410613892) (lf 954875284410613892)) (lf 1957999) (lf 16643981336)) (node (node (lf 15503581351) (lf 7231790284410349322248) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 1071961172301299748) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 8633886968994110799916) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 6125039683181291503624) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 101166479114282) (lf 16040714439) (lf 16040714439)) (lf 16712122552)) (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (node (lf 132504104607889) (lf 7305577262904345001996) (lf 132504104607889) (lf 132504104607889)) (lf 8120901657) (lf 3244331)) (node (node (lf 117110136283269) (lf 9150611986836148224064) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287689390) (lf 747678908983590932) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1892455) (lf 1116978477548142616)) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (node (lf 7047012361) (lf 891797395594592282) (lf 7047012361) (lf 7047012361)) (lf 132507192058031) (lf 8486276978811053899804))) (node (node (node (lf 2483134469) (lf 9150539918246993887276) (lf 2483134469) (lf 2483134469)) (node (lf 11812577450) (lf 747672311913824264) (lf 11812577450) (lf 11812577450)) (node (lf 14295916739) (lf 1071961177267748926) (lf 14295916739) (lf 14295916739)) (lf 1148553160883421374)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (node (lf 3557064724) (lf 828750301761896460) (lf 3557064724) (lf 3557064724)) (lf 122610245066907) (lf 3277151)) (node (node (lf 18143619751945) (lf 9150566957436944203852) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115221553312) (lf 882786897804951572) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720617126) (lf 864793387331960856)) (node (node (lf 106113677893777) (lf 8855491123045232099428) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385855918090) (lf 855785095008075808) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856913489) (lf 9371783744745506291740))) (node (node (node (lf 1122439) (lf 8412553066105004310580) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 8781505937789120135176) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 7969876249829001691198) (lf 14295916741) (lf 14295916741)) (lf 3162383)) (node (node (lf 11879587985) (lf 128655343566906) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 7674728317161321299980) (lf 16711622837) (lf 16711622837)) (lf 14967070879) (lf 116557292929048)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5167947843) (lf 7305658333195195957270) (lf 5167947843) (lf 5167947843)) (lf 60480320978986) (lf 1035944469373550616)) (node (node (lf 1017911383730471075) (lf 5534653800828964536328) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 42336164282380) (lf 891800694129475616) (lf 42336164282380) (lf 42336164282380)) (lf 974899) (lf 8634031075386093895708))) (node (node (node (lf 81000833945388945089052676) (lf 116560312827956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678096) (lf 8191291192222633558024) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967005383) (lf 909834883848290372) (lf 14967005383) (lf 14967005383)) (lf 3293467)) (node (node (lf 14161207443) (lf 9150503900445091135552) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 7674539170375017906196) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007363) (lf 14630469643)) (node (node (lf 10805813389) (lf 9150639019429028773972) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 936831192845123606) (lf 1630279) (lf 1630279)) (lf 62129856897071) (lf 1080989262411497496)) (node (node (lf 12416589961) (lf 8191020976244990836744) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 936857579513495588) (lf 6376005711) (lf 6376005711)) (lf 8523800679) (lf 8855464061865049227292)))) (node (node (node (node (lf 1335431) (lf 9371783753541599313964) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 7305631303900850290696) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7583965261) (lf 7674737340853250474026) (lf 7583965261) (lf 7583965261)) (lf 2089087)) (node (node (lf 1302673) (lf 9150611980239078457396) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 8191020978444014092300) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3244337)) (node (node (lf 954862087049461892) (lf 8855491103254022799424) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581121) (lf 765693307493105684) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 954857684640038936)) (node (node (lf 12819095703) (lf 139653278580836) (lf 12819095703) (lf 12819095703)) (node (lf 7047159877) (lf 891800691847495712) (lf 7047159877) (lf 7047159877)) (lf 131407411994831) (lf 7822230220953321111580))) (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 7231916385199915925512) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 972885284000301124) (lf 1728659) (lf 1728659)) (lf 3260675)) (node (node (lf 3288473609) (lf 9150449853951027707962) (lf 3288473609) (lf 3288473609)) (node (lf 12148162708) (lf 7969714092754625363980) (lf 12148162708) (lf 12148162708)) (lf 1794253) (lf 3162479)) (node (node (lf 396334361072533512) (lf 136353133035596) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 5033746499) (lf 7969930269934786052116) (lf 5033746499) (lf 5033746499)) (lf 7047274597) (lf 954868679756480536)) (node (node (lf 864779649745649808) (lf 9372026978707803340900) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982156300482) (lf 936849888300892192) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129789796432) (lf 8486367050803601473564))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 7969876220142187741192) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 891817186803892286) (lf 119311307415701) (lf 119311307415701)) (lf 3293455)) (node (node (lf 1204243) (lf 8634103149472806371386) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 936825695286984716) (lf 34638576050203) (lf 34638576050203)) (lf 1144036915530023070) (lf 136348502523928)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 855785094336987158) (lf 55531042086981) (lf 55531042086981)) (lf 131407411962059) (lf 1144030862041055256)) (node (node (lf 10773132750418740527108) (lf 6272523563778688778248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082829) (lf 936836690403262496) (lf 114912724082829) (lf 114912724082829)) (lf 64877763379250) (lf 119857237147676))) (node (node (node (lf 112711552868493) (lf 8855392017465150701620) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460911) (lf 999873891047030792) (lf 12953460911) (lf 12953460911)) (node (lf 16577716375) (lf 972885278631592004) (lf 16577716375) (lf 16577716375)) (lf 3277089)) (node (node (lf 1220629) (lf 9150539929242110165056) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 7010483405318030360596) (lf 4362592303) (lf 4362592303)) (lf 8634112179769926238370) (lf 15436144742)) (node (node (lf 2214846491) (lf 9372062998708729348180) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 828750302701420570) (lf 15503777987) (lf 15503777987)) (lf 69826438291503) (lf 1144040757645852696)) (node (node (lf 12349390984) (lf 828744803935240200) (lf 12349390984) (lf 12349390984)) (node (lf 7449731147) (lf 101166210678822) (lf 7449731147) (lf 7449731147)) (lf 16712130791) (lf 8855473069064303984668))))) (node (node (node (node (node (lf 155659) (lf 9372026939125384740892) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8191029983444245594120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 882796793409601574) (lf 14027448519) (lf 14027448519)) (lf 2039929)) (node (node (lf 918820095555379332) (lf 8634058110177997701172) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686381) (lf 666609713080860684) (lf 16174686381) (lf 16174686381)) (node (lf 1108004269683425430) (lf 8191327255104513048646) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3211559)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405471) (lf 8191075026037589147668) (lf 106115691405471) (lf 106115691405471)) (lf 55531914428452) (lf 774704900767711256)) (node (node (lf 6375596059) (lf 8486529214475047567450) (lf 6375596059) (lf 6375596059)) (node (lf 7047012421) (lf 720660609754202138) (lf 7047012421) (lf 7047012421)) (lf 110621361574202983892762670) (lf 1144046255204073496))) (node (node (node (lf 873787397950718084) (lf 9371810775139363586092) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055131685) (lf 765686706262540296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 7674728336952530599984) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 140204310388959)) (node (node (lf 1695879) (lf 9371981916323250487348) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 6493929530858903093260) (lf 12550824099) (lf 12550824099)) (lf 50033282596890) (lf 3227975)) (node (node (lf 86871553228934) (lf 116561923440716) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389105) (lf 936849887495585812) (lf 106115691389105) (lf 106115691389105)) (lf 135805726941351) (lf 12080021528)) (node (node (lf 35736342749209) (lf 139653681234026) (lf 35736342749209) (lf 35736342749209)) (node (lf 7047094281) (lf 747685506053357600) (lf 7047094281) (lf 7047094281)) (lf 9372026984762366017742) (lf 8855247889082935050268))) (node (node (node (lf 13221666949) (lf 8855464070661142249516) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 936849886690279432) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 111063023288394) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 9731940489) (lf 8634031091878768312378) (lf 9731940489) (lf 9731940489)) (node (lf 34088216215574) (lf 792710507210866700) (lf 34088216215574) (lf 34088216215574)) (lf 119860996178076) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 9371972922318135263308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 828750302432985110) (lf 13624729795) (lf 13624729795)) (lf 7584161893) (lf 1144019866924613656)) (node (node (lf 2885984291) (lf 9150666050922397696102) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 7969849211738563002400) (lf 1679437) (lf 1679437)) (lf 16175186128) (lf 8486421093999130017820))) (node (node (node (lf 221195) (lf 7822338320538517733428) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 7969885227341442498568) (lf 1450033) (lf 1450033)) (node (lf 14564352151) (lf 972881980096708670) (lf 14564352151) (lf 14564352151)) (lf 3227927)) (node (node (lf 5570224147) (lf 9150620990736868098106) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276699) (lf 7969669061156398088212) (lf 105015911276699) (lf 105015911276699)) (lf 7181459523) (lf 1035913685262712860)) (node (node (lf 17594132414484) (lf 9150611997831264501844) (lf 17594132414484) (lf 17594132414484)) (node (lf 125907840311429) (lf 855766399552307222) (lf 125907840311429) (lf 125907840311429)) (lf 130857656139946) (lf 15435874328)) (node (node (lf 6912598055) (lf 6124985639985762959368) (lf 6912598055) (lf 6912598055)) (node (lf 114912724033677) (lf 96764002959396) (lf 114912724033677) (lf 114912724033677)) (lf 1859763) (lf 126454307012636)))) (node (node (node (node (lf 548899) (lf 98967589650476) (lf 548899) (lf 548899)) (node (lf 129204361732267) (lf 7305604282303086018568) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 972868785957175334) (lf 14966972619) (lf 14966972619)) (lf 8121024600)) (node (node (lf 385041) (lf 128654940913716) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 828743704692031500) (lf 12953460881) (lf 12953460881)) (node (lf 8120901717) (lf 999913473465630800) (lf 8120901717) (lf 8120901717)) (lf 3326247)) (node (node (lf 117110136283283) (lf 139650862661696) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866543) (lf 936830091722522644) (lf 140200551866543) (lf 140200551866543)) (lf 15369781444) (lf 1035913683047514136)) (node (node (lf 10805829787) (lf 9150621008329054142554) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 7674728324857902694426) (lf 5436399625) (lf 5436399625)) (lf 132507192090799) (lf 7822194192156302082076))) (node (node (node (lf 2483101701) (lf 8412670155297269645356) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 7305658325498614562824) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 936845486496284720) (lf 6107603027) (lf 6107603027)) (lf 140204243271870)) (node (node (lf 927837191354318982) (lf 9372026952319524274228) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 29140480991253) (lf 7305604284502109274124) (lf 29140480991253) (lf 29140480991253)) (lf 14698569883) (lf 3162443)) (node (node (lf 18143619768329) (lf 9150539935839179931724) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272048) (lf 7305793440084505690132) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720846502) (lf 1080962874132037656)) (node (node (lf 10625473221738958618640) (lf 8855473108646722584676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 765699904562872352) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762097385646) (lf 102265050841116))) (node (node (node (lf 188423) (lf 9150666019036560490540) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 7674701293364533772296) (lf 7449468967) (lf 7449468967)) (node (lf 396363501956268052) (lf 1071971072872398928) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195149)) (node (node (lf 10805715081) (lf 9150566947541339553850) (lf 10805715081) (lf 10805715081)) (node (lf 64875347099670) (lf 101164465848332) (lf 64875347099670) (lf 64875347099670)) (lf 12913288357382577569822) (lf 1105931)) (node (node (lf 120409073885339) (lf 9372062994310682837068) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 765694402843934742) (lf 15235375299) (lf 15235375299)) (lf 1925227) (lf 1117004865827602456)) (node (node (lf 15235080355) (lf 9372063010803357253738) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 7969876233336327274528) (lf 44535388872717) (lf 44535388872717)) (lf 16174940336) (lf 116558702215196))) (node (node (node (lf 42333143932933) (lf 8633995059783214399540) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446929) (lf 7969903241739952013320) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577667271) (lf 7969885260326791331908) (lf 16577667271) (lf 16577667271)) (lf 3195163)) (node (node (lf 14161191059) (lf 9372062984415078187066) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 7010456383720266088468) (lf 104466155454618) (lf 104466155454618)) (lf 15369789635) (lf 14227767307)) (node (node (lf 10537361557) (lf 9150621005030519259220) (lf 10537361557) (lf 10537361557)) (node (lf 1026932878448541828) (lf 7674737329858134196246) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856929895) (lf 17046683672)) (node (node (lf 1035923583015338118) (lf 7305577260705321746440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 891820483057057828) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 9150395803058917769260) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 828750301493461000) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 7231979454286396899370) (lf 16040845519) (lf 16040845519)) (lf 136905708208312)) (node (node (lf 647215) (lf 8486529193584326639668) (lf 647215) (lf 647215)) (node (lf 8855301943827497320592) (lf 7453151215494289850380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16711885013) (lf 3309867)) (node (node (lf 810733704834072708) (lf 9371972915721065496640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1144019871287689374) (lf 6494019607249497178132) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 61029942616135) (lf 1144000075715018776)) (node (node (lf 10671579287) (lf 128658162139236) (lf 10671579287) (lf 10671579287)) (node (lf 5973352517) (lf 936833391868379162) (lf 5973352517) (lf 5973352517)) (lf 140203907735759) (lf 8633850931400998748188))) (node (node (node (lf 2483200005) (lf 9371900847131911159852) (lf 2483200005) (lf 2483200005)) (node (lf 96768634470540) (lf 6494019600652427411464) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 891820490707484740) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 3288473613) (lf 8412580091001303466042) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 7010483400919983849484) (lf 101716973740181) (lf 101716973740181)) (lf 122610245001371) (lf 3318163)) (node (node (lf 48930482233365) (lf 125358016593996) (lf 48930482233365) (lf 48930482233365)) (node (lf 4765294659) (lf 7674737328758622568468) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 12482723864)) (node (node (lf 864779649745649808) (lf 9150639028225121796196) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 882806692772347936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856913457) (lf 7822284264148849655836))) (node (node (node (lf 1237127) (lf 8486340042399976734772) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 7305793433487435923464) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 882809987549134910) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 14027071633) (lf 136351925076026) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 882782499758440460) (lf 16711688377) (lf 16711688377)) (lf 140202699612319) (lf 1105944)) (node (node (lf 981886983952629915) (lf 126458065109076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5704884293) (lf 6494019608349008805910) (lf 5704884293) (lf 5704884293)) (lf 60480320782378) (lf 1053958868151468056)) (node (node (lf 55528894275619) (lf 5682227753418909384712) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633050636) (lf 7969903254934091546656) (lf 43985633050636) (lf 43985633050636)) (lf 811091) (lf 8855392004271011168284))) (node (node (node (lf 81000834017446539126980612) (lf 8412670159695316156468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 936823496263729160) (lf 11879702701) (lf 11879702701)) (node (lf 14967005335) (lf 7969930296323065118788) (lf 14967005335) (lf 14967005335)) (lf 3326235)) (node (node (lf 12013756563) (lf 9371864829330008408128) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 7969687075554907602964) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 15301640199)) (node (node (lf 10537312397) (lf 9371999948313946046548) (lf 10537312397) (lf 10537312397)) (node (lf 6912860231) (lf 972859989864153110) (lf 6912860231) (lf 6912860231)) (lf 69826438324327) (lf 1117018059967332376)) (node (node (lf 101166882275464) (lf 666607518621007880) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 108858631045156) (lf 7449747535) (lf 7449747535)) (lf 1040503) (lf 9150611967044938924060)))) (node (node (node (node (lf 1597575) (lf 7822284272944942678060) (lf 1597575) (lf 1597575)) (node (lf 1053944579064430763) (lf 7674566185375712411656) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178595533) (lf 101166881767472) (lf 132505178595533) (lf 132505178595533)) (lf 69826975227999)) (node (node (lf 1433745) (lf 9371972909123995729972) (lf 1433745) (lf 1433745)) (node (lf 483379) (lf 666609717644263436) (lf 483379) (lf 483379)) (lf 50033349713947) (lf 3260721)) (node (node (lf 954862087519248516) (lf 9150639008433912496192) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356162593) (lf 7674638249566820237332) (lf 35738356162593) (lf 35738356162593)) (lf 131407143526599) (lf 11543085080)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (node (lf 5973254153) (lf 972865486348124192) (lf 5973254153) (lf 5973254153)) (lf 140203773485263) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 7305703361494888349704) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 107764488405060) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 5435957257) (lf 7822338323837052616762) (lf 5435957257) (lf 5435957257)) (node (lf 12349513876) (lf 720652913172807692) (lf 12349513876) (lf 12349513876)) (lf 1794205) (lf 3260783)) (node (node (lf 1269787) (lf 139651667968076) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8191291198819703324692) (lf 13356277955) (lf 13356277955)) (lf 66528037642343) (lf 12885426200)) (node (node (lf 105563922088080) (lf 9372063007504822370404) (lf 105563922088080) (lf 105563922088080)) (node (lf 1053955576194228418) (lf 972878685319921696) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129789796400) (lf 9150449837458353291292))) (node (node (node (lf 9739988966106397196292) (lf 8412580087702768582708) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 8191237149027105013768) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 8781541996272953114686) (lf 14295802005) (lf 14295802005)) (lf 3326223)) (node (node (lf 1543675923) (lf 8855464078357723643962) (lf 1543675923) (lf 1543675923)) (node (lf 34088820293674) (lf 972854492306014220) (lf 34088820293674) (lf 34088820293674)) (lf 1859683) (lf 139646432641031)) (node (node (lf 18143888236565) (lf 139652204838996) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 882806692101259286) (lf 125907840311491) (lf 125907840311491)) (lf 131407411962027) (lf 14630469656)) (node (node (lf 10773348923200854310916) (lf 6493884492663606050824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980293) (lf 972865487422292000) (lf 13758980293) (lf 13758980293)) (lf 2023651) (lf 8486484144393913319452))) (node (node (node (lf 95118293049477) (lf 9150539922645040398388) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686383) (lf 1071931485487693832) (lf 16174686383) (lf 16174686383)) (node (lf 16577519767) (lf 999906876395864132) (lf 16577519767) (lf 16577519767)) (lf 3195173)) (node (node (lf 46732801122323) (lf 9371900858127027437632) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523358271) (lf 7231844334202947633172) (lf 8523358271) (lf 8523358271)) (lf 1876069) (lf 16643981319)) (node (node (lf 2214846487) (lf 125358956118106) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 7010483408616565243930) (lf 15503843527) (lf 15503843527)) (lf 110621361578709332567834670) (lf 1080992560946429976)) (node (node (lf 101166882275464) (lf 7231799291609604079624) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989319) (lf 7305766428382346068006) (lf 6375989319) (lf 6375989319)) (lf 2040055) (lf 9150620974244193681436))))))
set_option maxRecDepth 524288 in
private def p25466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7416f4dcf804a0dba6e6c29f05c1335612085190b6e33540f44dc79b8e0c4a6e5c20b1b930b6c1894cb3882a32ca6e3c2650c5937160c98329037d370e301862c9b83060c07281249a7f09946c24209847e34fc1044dbf8cd20492336c62b04ca0c62326c2f7064506b6072817d0c9a194c336867d028606b46dec2db063a0c4a6ddc64700bd36e619f836e9b6f0cfc1b84db580be36ce32186630d8136c66bb805e9b5f017c324867d035d36b633381248d2301a411381c70d210d161a283430bd536ae0c981be9b1b077434086949a4702dc01a822d1a4535be06b84249acf10741e84d3789de009a695c42f1a4f0d5c2254691847e1a42691c0651a4d34560328d36999b014468a4827807e0702365c17f1a451b261218d668d8f100c6b746c587f634aa361c05b1b191b060bf88268d7b0e94666405f809a017a0a1c067028501de0328076841301a4104414580ce05120a3c067028d01ce0328072876701ac1d9437980a60de2092c04f02490ec603583b0876b01ac1da407580ca01d2105c06904150ede03583b68c731b1c31c46818d8e1a0232ac6c90ca91aee36486bc8d5f1b2435746a38d461b1235cc6a30d751ade35186b88d6b1adc36146838d6e1a0a33fc6c10d6919f6360867c8c6f1b2c31b463f8d9619fa008c63f002118f631e80108c7318e400846378c6e00426d4c25d0b160c2411146178bfe185a658c0d31961326e02c8c9a83df01640f7438180b60e02093c057024d369e2fe86129b4b010465d4c9380b2324a6d1c2651a991a4634882089b4317e42ee4d9f8322346602b8d189b3b13e40134d3b817a34ea6cdc0570322049a685c24301820c7c13846939a161a4a031c03d00aa031c0314d99887212e26cbc58b0c651ace35186b28cdb1b243364d9580ca02dc116803500e5364e0cd8d889b2306440574d1d9a3a082a655c0411955363e2fb85dc9a1f097c2d84099813216e468741e980a207a232dc65b0131363606c8d8b880e02ba6c4c0d91b0f10240574d379a6e01da3d6c2ff0f59361620a80ae9b0709fc0574d8181a202ba352c66f0d4935fe06c8d7c8d631a9436586b09afb094c057428d851a02ba6bdc045010d35e602c8255015d35de32386949aeb10840574d73819a08ea6b8c25f0445197e32f80989adf18842674827809a04bc09246558caa026240cc8190602209a687cd0f04e9345668a81e89ad701346b54d6d8c8e1a726b5c02f00bd35a60268d0c9acf0c7c13a4d658cce19c234bc6b70d2d358e12c85b09ac303a46a446ad8d461ab269bcd370131195e32b80989a3f0b7404c8d1f0285357e12c85c69abb191c328420780d2081a3abc1cb04b6088a396c7110e5a21ec08187a48e231c4408081050fa91c463ab81070e21356e21784930899197632e80989ab304a41594cd1853a0aca348c69119a209c26abc29d05c5355617f83209aa7066418d4d51853e0c041704171819205c26a7c29d05c1353620580ae9a97105c26e4d31818e34c26a4c057033a049a68ec0991a3a1a4a6a3c6c90d211a2636386888c8f1b1c3234d3b80a234ea6a2c12f0359350e14e82b09a83035c0df4d3f8d26342c1394d3d807e32ea69dc02d00bd193e365864e9a2334441394d398d961a4a697c0511a5d34de32a86c90c9934d606683e7008a0222699c0b7045a09ca698c03d01091e563ca87a303b21fc232cc65901311a9e36386a69a5f07240f44d2d840a2392695c33d06f134a612e82229a4f01cc1388d258c9e342e365869a8d43101405746678d8e199a320c6410d4105c60b88d0a8cc71b243314d1b809e346a691c04f005e02ec0978d0d80be026468686428ce71b0433946858d921a12337c6cb0cdd348604c8d1f8cde347636586569a37039431dc0990cb218ec33381249a3303a409346798cf2198636586608d1b19043464d1789c6154a68ac68d0132190432e4d1384ba087a688c0991a1f1a64686c6c90ca9342e02180849a1317d431143178bde182a18ac31701520c52683c5910c5d18262a586088c2f125c30b41cd839a073c2f54d058be2150c3044d038282059a680c267064106f606b81bc99ff10bc2514cfd8bee189267dc4190b8d33e62fd862e99ef03e467ac0f70bd533ce17782f1054e0872678cceb0bd533be1998ced852a0a040574ceb8042008c27e4ce983a6097c10e4ce784ba086a215c25b0439108e21180a1085533962fb82ff0591338e00a802306d9338612e821c99bf0c241774cdd88f611d407d4489868e122266dc40d068e0f1266cc2d10571335e66b8a73071a299a66bcccd14ee0e445324cd584e6334e3428cd18d921a62667c0a1015606e2666c3a3071629aa665c05b0c0a0e02334c6c10cd1332615082b8998f029c0134cc5881e0f12661c5ff0c2533062e385cf04b232fe20b80ae997b177c2f284848c3317f430c4cbb819e070602a80628377070404e81ba997317ec30b4489881a0ef2241c4890bc2120a65bc195037132a61a08ca8996b101c659c05b067e0e02658c407085132be0ca840909b932b602a8407070132ae02a80d300c532a61ec8ca7880a0ef2652c5e90571328e1d784a09943097c10f4c9f8396086a64ec3af094d326e2948c92993303e40aa44378be6183221ac435086e009a64bc60d0baa0ac264ac29f05f20b7a649c1cb04b607ba648c41d1279) (q (ReplayFast.packedGroup 6 0x4a44f8446b814e028c26e849708d627ac25e801f00260db45038f1b00b6015c0978f16940f016c02a8a7714ca27ee1c38a5a93d7029c04d84bd084911ae051846b01363b5c0df49e782562d82370c4970bfe18543698055014e026c00d801313d61b8453a89e7084a27d626281188dc3006c00989fb0dc227d24fdc05b00ae2de41ca8b7093eb04ac0978b0693cf015c02a8a0713ce288a4f5c0a301360b5c0df49e7825227d2370c2d502391b4e75d86e90dc2184476b86d313c70bfc67e46e98dae28645718f0b0bf60b5402d805900aa006c00986e913ce125c08e86ed13d6278c08286fd13ea18ac29a49e780b2015c02a801b002627ec09489e7092e04724f5c05b00aa006c009811d0dda04144f7851b13ed278e02b80550036004c08e86ed020a278c16189ea943317ec051809b1dae06fc57180551446016c50e8a2500b2285428d805713f20b0c50c862b0a6a1bf2571c01b00263c2c16a8497023a028c04d85fb1dae06fc24680571e3e1bf45d286d7025e04d4575839515c52e96053809b00b6016402b8ba5084a3c845a68bd517c22e9c28e8be30c563c8e1618bc89e43016c1ca83a107ca2f2a5d2c05b00b22e945e9851b17b93c7e053809b00ae007c0098f091e320dc421486d71e363c76097813515c93c6e5e683a117b93c6602d80590b2214d278bcb6f1e2b0e545ba4f1389863c46262836c9e1f3c2436c4f0d86120cca785c5fb0c293c2602d805909d614ca783c24119993c162f285e903a93c0e0e28f01849e07a277fccc707013bf620a8380974b2e8c1c78ba49df7028404f862b0b610f861f08ef986820ef225ac4b502b53bde24e81469deb013c0c5865c9de710ec1a785ea9de317ac777c4110aba3bb61a783be8e531ca4775870d020a1f42775c101020e1d4a394c7290f42040c43b4ee980e205a2773c5fb0c253b962c88ee38c0218b2770c545062d113e1ad844f0bae141a76fc35b1dbb138c2814edb86b215242814ed9832639b2223c5d7088e141a76bc2d70c293b56275850a9da714f4768c4e10a053b3e152810f05793b362b78ecb89ca154a764c083046d3b1e17f83229d8b01140464ec3865e099c2df4ec18bf213942ee4d078c02341a75fc2f70c5d3af614f83011d393aee2ff86149d730d742814eb78522173a75ac56d0c453ace1a9850e95db2bec5768161151d3ac608282b29d5f17cc3054ead853604041594eab85360aca754c4e30a093a9e1d78552894713242514ea5840a0b8a750c4e516ff08142aa4afd853e3a72170c29f05c12ade21c84d309712aae5558ea115fa058c55b4aab95562dfa170c14105c13a8e17c832295df162c2e64aab95de05945554ea182be05845484abd82c62af224fc49f09be177274fc5771a113a7610282de83a307440e985ea9d3717ac0e982f29d3301a411f865c9d2f0fe419e83790d620eda74ac3fd067a14741bc4e93877e12f41e24e9180d60fec32a4e8f849a063432c4e8d83320ba40a94e8b81aa3992744c0d5032a02ba61ecc3d07363122743c5f10c153a1629f860a9cef015c73b442d891610b42254e8389c6141a740c42f089939fe1e583c9152539f613683209cf717d43124e79953604cc5404e7780b6120a73ac4150c590b3e06b80c915310b1e16385d5059d39ce234834b0c5a147c1c04e7188d214b2737c52903dd35762178ca280e735740394e6d84ba02ba735c56719b539a607b82e702b6134c18a4e6781be03945414e65832602ba31dc04f0c7535de6bb82069cc707241034dad81be058c338c1831b5a19c40a14e51838e08ac1034ae98142027c31585ac8d2708fc1388693040d2b9e2068e5095c72b9c574846915c539860cc82e904ba0c4a72fc2e919cd397603883d69cb7155417b820305d9396610285711835395e27085049cab0b5c30d411f81d6054a08dc11f002a046a729c25d063139461a3838086e71764283436b86d600641b94e4f8c26177c2864e4d85360ac2725c2910b91392621984609c8f0a6c17f82ca9c8b17942864e43842a0bca720c5710aad38fe27685649c7b0a641594e3b89e2009a71cc06700d6386a71bc5ef0c1938d614883349c6711342e9860c9c6317442814d3789e234da146c27b051938be2cc80ae9c5b044c15e4e2b8c0618c2714c2150acd389e276850c9c4b134c3184e23842a0bb2710ccfb07a5387e141832e9c3b138c2ac4e1b885e129a6a9c25d05d2354a70cc6030c69385e02886ab0d4e1a3432c800903d1385606480ae9b0f065406b8d869c2713cc2b24e11807a021a707c19701e2054a706c4b51931382e301862e9c13065c0934209844e071c1044e078b8a10a26cec4fb1b39347e28f85250bd50d261a583490bd5092603482491a3d3476034824905ba3472702c0d1104d380e1a2836c9c03101c1c04dff8c3a13326fec5970c5937ee2ef86149bf3015c0ce80ae9bef06440df4df5833e049a6f9c59f0c5937c6276850a9bdf0c9c1894ded8b1615a26e5c247039201a4028865d0d2e372a6c8c0571b2137ae27085069bd302b42124de78936051a6f2c1a106250c1e18380ae9bc7095c0d08d88997f068465f4de18232047c07682b89b47067402b8da29bbf0d141b84ddd848214642db8580997f099465f4ddb89da15aa6ecc0cf037d375e04f809d0625375609286690c79374e20384249ba3) (ReplayFast.packedGroup 6 0x16c02b8a0102e6291429a8a1d02fe037c09481250cce19ec33586410cca00e453280c3035e05740b289e10186015402d8057140205fc06f8129024a19ac320866900b228bc04d804b0026021411289f5147227b4118841b147e1b3c120865a93eb030c02a805b00ae28040bf80df02520494333867b0cca34e402c8a2f0146006c12381c9040e0b6c0d7815302be283a01cc05500b62874053809b084a10a42d984c513ea00cc01c89e107ce295a4fac3c70c9e015402d80571402037c02c8a2f009602d44f083e714ae0f744f68a6314720ce438249ed8136004c042822500b2016c02a8a2f046228fc12080c104e502d60b280b48e0b01a40e48636816b02d403a46fd898a109229acf2900aa016c02b8a010652293402c82c3145d05ce053809b00b6015429a8f3f17c21c147ac842502e627d44f74173814e026c214805b00b2015c02a83ff1ebe27b451689ff14c205cc0c5851b14363d8451e85c50a621bf27b0c51b0482030470b83790016003c7834f5f814e026c2128055070e27d44fb4f5780b601547ab4f5997c21c147ac4f5d80b6015450d8a1f070628727acc05b00aa3d6c7ac8a569eb727ec530838314ed3d66532839914d53d5e3708a449eab016c02c86050a653cf602b805513fe0e0c50149fb871a27ea59ac38314c127664ff838714111c164ec8f3d07421c1479f805b166a2ce24eccf3d07420e6c38289d89b5f04bc6d74f538c86017a7a6c22d00ed3cf63828be100b63cf47a5cc6d074e31c279ec05b17c21c1479f8b2f166b029c04d842513eb116c4fa47058e0a0e541c48be100ae2cd479e812f16d93cf60b98bd08e0b14d45f08389071e0e547a5818b07fe3d3463d86cd00b601640258c071e7a30a42e285310e0a32027a6cbe107120e3c1ca80a7013610a463d4f4b80ae2db25f0cf3f014e026c00f80131e9a3d2c1b6845d17c20e3c1ca842516812f8602a801f00260db422e80a701362f8421289f09e973cfc7a58f531e9a3d541ca83e516813d5602a83e513e13d4e7a68055071e0e344fb4f4d80b601547a18f4d1e5f2cdc79789ee9ea3197c7a7c6b709953d3679f8f4b8a6a132400f801308ba0dc47a3850c9e93081464a4f4780b6015c2f285df09153d162b982ff1a113d0e053809b1e553d062f485e309153cfe29a8e77899239da79ec0bd04823cee32a863b0c86000402f4f3987220e7452b4f379e6e31bc1d48c709e6f0e7c79b4f3587120e541c98c7c9a5f07246664a7983b20ad2537c393072a0e3c6464a678a323c0a519c2471a5d27ce1618c0a8e0b147436d47018c7e1a6a376ca6b070a2982374ca3314cd0dde12081c5045a345403b83770ca21a240f446b1977a0e3c5dc45358a6a1ac44f946e194960e1c52145358a6a11ac38086e90dfa150c38245358dc211ac38080550dda123c79a8535146729741c38a7a8a6b11ac38086ed091e015479a8a790dc2016c00f801306da14d466b860e8a6b0f1c02a80a7013610a41ec8a6f00b201545198a7b0a6a146c37e4f3588d61c04376848f0dc21be61ca860e8dc311ac380805b00aa1b8437c86ed091e3cd45338c6f1e6f0e846444f3588d6126237cc9f308b61be24ecc05b19091be6370805b00aa1be45338a57073a1c1237cc6e1014e026c02d86f918de0e6c64184c108491be61d487048dc311ac38089f31e6a1b8437c841908d61c0402d80550dda123c78d8f368dc311ac38089d90dda123c24c846b0e02016c64486e10a861bf24ecc9f308d61c0479a86f988ba0d8c37c85490e0b11ac38089d9062e1c1279ac0a70136016c02a801f002610941b6845d1e723cd47998a649e73029c04d8425003e004c1b6845d00b6015479bcf3314cd3cd602d80550d793cce79983a5074e3222799cc8307523212797c3a7167127ce4f9805b167211ac38085431e5d27ce053809b13e60e3c1c4839516823cac59a4f319b6635aa4f9c46b13e53cbe2a486fd1e121be24f9c05513e60e444fb49f380aa27cc7978be113e13cbe053809b084a3cb626084989e1f1b743068d050c1e17b436d85491e1d3c66275850c990f17942ef848693eb006c00989f48dd3181437446e1814e026c02d8c87190610a478c86050dc13cae1f284248d6311ac22d84988a6b0cf41fc80a70146145478c84dd09361ac41bc45318a6a177c2984f298146026c0df4f279e4e0e841c48c429e4f30dc1ca8c3e97070e2461d4aaf955e2e0c0b18aba955f05940af8aae82e7028c04d817303713c9602d8057169204ac5804f098c0a3c22790c1c51e0d3c7e26184989e37117424c4f198c023c62358c6b10761346e0c18d1a9e2f028c00d84c502a9282e217844a93b3180c37449d793ae27640b18a0a93af05940af89d696f32b8c522446b95c2330c23586d7092e028c04d81bf0036004c5bc8b71174a04a45f0811d05aa33f602d8055148a0e345254be180b601544fb838d13dd2e9602d805700aa28241c68a0096f3016c02b83a7071e2dcc0978bd496e3016c02a8a25071a2872583c29b1d812b8e1c7839b186d2b862ff8ed69447041422941e79ad6190c0f3865488d717fc23586128dc3029c051805b00ae1b8426e46e980b6015c21984868dc310e424346d3949204c44fe446b8dd21b4c23586e0943304a44fe4a07940e04bc09a8ae0940f2bec0958b468dcf131437349eb9406))) (q (ReplayFast.packedGroup 6 0x19c2364c0c10d911b1e0c686c68d8b014c36245a78336169a335c19b0cd527d629c8e5693db098c737466d834219b24f3c0f11c1106f60ca81bc896b066c25a49e1833638324ecc55f19d1275e12d8c9e93ab07d42e544a78bae129a4a4c25f015d1c1627285588dfb00940f746f98bc60bb2378ce710c251b9e16b8f0a8dc717f476b46e18bce14ca36ec2a105dd1b6e1138d0a8db3104412f85610b551b5e20b81a10c56137236ac6030872134c24046d186ba3a0a332c665157a2e12367c5470a82152c4d846cd871e0d52357c6af19ad1af63578a770d7a29ea357ca6f1e6501ce4b7835d129100ae0158072896b03e425a4683818e384233dc78d0f260d743c74637907a0d74416461189ee009a2d4c2f3063510ae2b08e928167072c2154073816601cc02f45a7881e12dc26e444389f20ee42b2442d8c0a14b20b9c19d063102d62d380ad0b51029610a8234807335940a3402d8536177200ec51d1e01004e02b8039003a004c0168393072a2dda016c05700aa28141c88a088027015c02a801d0072004c01689f9088610b2016c39500ae02d42218b4c8027007401c801307120e3c1ca802d00ae02941f28b6c814b015c5ba402d872a0e3c02b80a7013610945ba4013803a00e4053809b003e004c05284250cf600b2052c173003a015c02a80a513aa059426286e2814b015400e8057007210b402a8057014a2762216cba51405106e328868103bd02d602b838f1e2900b602b8f3d07120e3c5b5401d807200b41c4838f072a007463d844302e600b409586cd00720e541c4801d0c6e037c053809b00b210a421284c1093211ac5e88c0703160ffc05d80b50c7630a412785c5190100b600e863702e600e40168129014e028c04d841b0932130c26081b9084a3d7220dc0a70136015424b846b1eb6132420c84251e8e3d5420d402d803a18dc0b9842d093211ac01684c91e8d10b6051809b00aa006c00984c3098212ec0dc86d102aa021c4eb402d80aa125c7aa86d50db6142c36c835b0a7a298200ec6830c6e00e40b9802d003a04ac22c801f00260dc41b68f090837016402a841b085a146c5188443142910b637881030dcd106e02a8a770886289200ec6370836125c00e8637083618441a9848d00b6015c36a846b099210b2330c3270b9d106e31b848d1e1d00b631b848d02e604a478781730252069431b801d00b6015c00f80130c2211ac264849709160db421c8f17005a106c330468382e61a0c09486d68d0718dc01c8459071e007c009836d0146026c26281b916e119ae25b81548c9f05fc327441b82e6037c20d466582ca057c55846379cee199431b8173025611ac36e4665807218dc1c986f88c6f05cc31b812d0dad198607e805513ae05e436846378c6e1b5a327c0c10c7518de02a803902e604a4510863714ba0e0c2218a728c6f01540b981291442028c04d801f00263c4c0dc401d82e6007402a803900ae18dc4fe8389071e2d7c7a189e68c6f05cc00e812b1eae015400e817302563d0c327401d80aa007431b864f99fa291a31bc055003a00e47a186e0814b029c04d80a4803b00e4053809b00b60e3c1ca801d01663c9c6268acf014b0f9c212404b8d06077a016c01f00260fac33d401d82e600b402f8039072a0e3c0b9802d014e029404d805b00b2015c025801d0c861914357864f1e4e2ff45b28c4d01be10941e383d907ce311c56783f9067a0ecc03b87050a9e089410e8c14835b037c09240858316049201cc05b00720214793803900b60214053809b18860e9c7958c40810b00e40428443035a0ca479441ad835a016c02c863718160b0c62e463780b601641d38c090586316a0d6c05b00ae06b229ac26d0649110e05380a301361bf40dc43559e960e6c1d08c84810b00e40b9805b010a0d542218bd500b6029c04d83a7084a2f4a221c05b0a6a2f521aac05b00ae2d2406f8059174603f4792802d0096007c0098abb00ca02cc33586650ca201d41e38b9d1ad6071432286370cc20d540858bcb08860db2332c05b157602cc07e8f250cc919ae02d8abb00ae2d2402c8ba301fa3c94016815d155e19ac1618bc48cd7006c051815305b6016c7468bab0cd608ac5ce466b80b2016c5d181c9048e02cc6d882068a6b0e9c1d08bd307ce2f2a0d6cb6f074e2dca05ac0df0d9d021605a8039074e02140b980bb005a06b402d805716e502d605a803902e6015c02d8b6f01be04d420dc0bb005a36d2042c0b5007205cc09a80bb0146026c02d80590036004c0ae816502be106c6048ad9172602140a9822505b614d41188bf5183a35ac0e282471aed14d600d80a302a60b6c02b805b16de01646048c2b0a6a34ec161864318b6351c7468e631839106e0b9815d00720e9c20d816500b619ac56d46cf9b6634ea33dc45906d919ae04d8013010e028c00d84bd02a914d602d801b048209341238c211d1a304220dc15f00b62e520d6c17f1b5d02d601c8173026a02ec01680a70146026c02d801b084a0f1c20d8535098a12f41f28155155e06b41d0866b0ca202d456d466b826a02ec332c02d1b7506b605280a300b6015c5698b69171a02d40d682c318a114d6053809b07d2109220dc0a70136109401c805b02e6016420d8ac307ce30141d08c0a8837015c02d805916aa037c053809b084a0f1c01680b50ca2199c360403980aa) (q (ReplayFast.packedGroup 6 0x1a0c11d455790b20efa256c40517f90f8e1f1828b12d61c141d584bd0daa12b41f1896b0aae0a2c537897712ea24b42f785d10536182c28082b094df080c1d58e1c8e0b1b8c38246d5895a0f8c2ab828b040612f425f83ab1c3a1b545d187c8895b155c25f84ad12c62e8c3f944ad87c6080c2564711891a1c42256c28b075612b24b5c3090c6212c4455c5e319bd155e1f18203097a0eac2ab4803880a0efa388c43910051c162e785c9080a343a2abc28b1586155c70e886f0dab0d742e8c3d10832173a2abc28b113212b65c6855687c7080c25e8987097e0eac2e884ad1dca0f8c3828e1d0daa25d451e896a8dab38747088ee50daa38747198a3d1b611b5624686d48e0b3b941f1870512c610e43018c0b14dd1c16388870512c11c463828ba30fe10f8e1f187111c3a228651e88a0895b17ec5b4862d05ca12b4778471191321c1444b45d1840612f44c383ab08721c442e88e1d12b117464b1870512c215642ab860509be17442b684811a3a123430689668e2310e4455820d040612f44c384bf07562db45bb871095632ac422847119c3a1c4449d835d08a52db621c820d040612f44c384bf07562db45bbc48d0902120c2f1817309620bba5b6c72916ee265a5a4caff16020e1c5844a6f96922db44db8a6f0fe52db62ac85d71a4d2d264a287c514df041c71948ab840612f44c384bf075622ac25685ff09021234561888f1c3a21ac394835708a522ae1d584bd04060f8c56189871156155c2ac8e1d0ada137c272842d112d261e1a3840d077d0f8e44e8e1d11510b8e17183e3130d1be637c8630894b04fc25249a38ada345a4c6c2f305da06640aa498986320bb24c3c287046d254e04e895292e7180c2f545f1813e02842f8496d83561d924b2c0ab0631254e0aa80a100460f121bbc0b706ed2376055812685c7131417148d58046006408e40a78ba2156200fc01f014d233621d8026918f26542468605110f12042f2842c910b04146ad4807827e386a3f0c28704751ec62fb860985fe188a2adc5451d5d029e05383c485c712f42ad82030756233417187b10fc2201c30448038c0a1202304ce1d0c1236cc72084a70282238a3f0c7b1110e1d5c66d82030756201c70e8609094e155c2ac856f09be22145f081410fe118264b287f50c12237a3d8c20307561ec44038e1d131239044c647b1910e1d5c66d82030756201c70e89890aae15642b784df110a261a171c4bd0ab60b8c10187e111aa231c40187b106022e92463c203100e254c4638da111b9235644388d504062e9417b8e1891ab080c4a988d48fc312f42ad87e105c5254e0a08d56919b221c2e485c704a610142f847e1919a1f844a9810719a1221e208825f0be1129e253855885c712f42ad880705c522163008536900f201c11180ad078a21661a78b6a90ab094c5b6480783a61432171c20307562b0c4038e1d05c6215444281410f41201e42c88870f4a18260a08e1a8be3088c01283c48ab7083460384bd1692268c6088203075617c42ad860912da15642e8880692db25dc2f788078a96182a304c9751c8225f22adcb9319b6080c1d5897312f6156c704896c8be318241068c07097a2d244d18c111726080c1d58a6f100e17c42ac84df0bae123c70645f19ba217c24e2c53f062d17c666d85f11c1227122f8c5f11d09201e6e88ba3100d29be10183ab14de384472085591012137c2eb81071b6938465d188009c1313ac2164a6f932620142178107089a12443c24609897a301c4d18c1104060eac304887b1102390443e46098756080c6038b49097a268c6088a6f1c1238442ac85d1091e1822708cdd1115d3836759844a9c130eac1018c1114de22ae4558dd1891e38da6ddc19701e205526daceb308a13046301862d08221b641e284eb069a30425b5c3410a15268e5a48c07097a0eac5b58203134536ce70e8e410ff12e4e20885ac93472e4c4d14b6b96d6370c2088629078a0d341a78c109b63041c3fd4daf887a03a42454c1d89c214e42814b49897a307460383ab07be144c1018b9312b2080c5a489970fd226046d0c35b020e10bc2284d77885e3596270829b1b4133f667e89729a77324c0fc4d1d8bfa14b267ec57312d533a62b8857712d9335e08381050e2d327e1a680230bfe3206093848a983b17ec3168411078a0d341a78c1c988f009c1548c3d887a17aa35ec5fb1bf91abe35786bc9843041c0828708983b17ec608c5eb05ca18c2605c48d0901301e1438c04949330f45244c0587b6173a5fec4110b992f8670e855711be15bc46d4bc5851208ea4b8c56f12e12eae141823a974b37443d84ba3820e3aaa5cec10708992e562b98d08972738744cc8e411339268e4d38997134a3b844d14b8d8ada17225c2c54313291c2e08281070e15156e2bb84e50ab52dde22685d70ab12dc6083845296db097c2e44b6b8c6618c430086d896d317ec3184b65850e173a5afc4031a292d56142823a9693222c70e888e958721dc70e887a957b0bdc1994abb889a2ac62ed82b285c715642ec84e305c62152537c8b1115a39044544a4588de39ca124c185049128fe0c28d1c885710442154a3d8a763a1a51cc3591da528b60288e8e899b0fd42664a21834239a250ac0d3104d1b3620c86cc940b00d47a649fb872a27ea4ffcf351e6d27f60c38ef693f3095c745467181ca) (ReplayFast.packedGroup 6 0x222a222c2af00de0f041f1c6031bf90dce1ae8a0a855f01bc15787f90fd2131440a42cd86e60ac2157c2af00de20541ed8cdb0b8e173c3c984110b620f142fe834f0c2a07c429942af80de1fcc15742b590e62232157c7f900de0eac49582af056a0f8c166899b09c6111421784a11a2e187c016444590761f8c4a084c512690b3666d83ab059a0eac2ab42cd8bde0b6c4bf842f110a386c4398671132a181414d85dd059a137c0f1853287c7224c1f1888a856b12b426287ee855f24ac3fc806f19b60eac33a8559088a0abc48685ef120a20840ec82b51d06112430642af885e0abc4cd84e31a2e387410184a11c36187c09f88110bb90abe21785ef118e138c15a82af1c6d231e71b88730f8e231a222c4451076201e6d0899a888b17bc4bf84e3056a38dc22282af8bba11241578e828ab3220c449842f0bde222c27185590bba080c14c88068ceb0eac44a89850cea26fc6d088508ceb10bc2d982db133a345c70e82b5049603fc2508e1b0806061c0a186750d6a28f42c2492d85320bb23fcc06f0fe624ac3fc888f020e265c53c8840925701bc171881492530a44602486f80420872436c21d05d920de740898a9063076475447f997461fe2417c06f10291cce08187328ff301bc40a87f90756345c2b6881f87b6171a3fcc06f0ff1205653783c0900f201c179481185320bca256c4ad07811fee2f185e70a591fe644587f390b229bc1e247d597fa345a037c4bd00dd1f2676587f08cc315b433047bb8526173a330cd170cc11e96289850d06ce38ea3d0c2f71a011e767758eaa8f2f0a4419747939abe173a3c6cd630b9d176e24686128bab0a4c05742b5856a0acc2ed85d508a214043054553891e10da223c2931b050f8e2a48ede845f06ac393406f87c612fc561822f00de1e3c3e88da10f390f4e2fd862c80df0f8c0378ac3045e0f4c22388331b42258a223c96b0756111c47d881f0f2623c2223c3ab088e154c68b856d0c5a17ec6d088348aa73b941d589610aa6259a223cee5088e345c2b6863305ee301c1904447925220bc4b080710bf21fe21e9c06f158608bc77283ab10f621dc43c8a3d07a621fa117c3e300de12fc772822f088e1e343e487970ff61fcc1ae81d91bd51e361d584bf1dca1e8477287a519f636843c647a58fe2154c3fb47a18f4233ec6d8878c8f431fc427285f9053600b4306867b888a0aca223c4bf07561e6c3d28cfb0f4108be1f1806f17460eac40a8ee5075608bc772844719f6198644b889d0aa713942fd862d0ada154a223c87110d60f4e2fd89a30c5908be1178cd110da28f4435422f902228f4409406f897e01bc11787db0f3a1f541d588730fa60f4c78c87d087a70eac3ea88730fa6261c68b856d0a62078c72587110f6d08be56183e300de08bc419892d00e20eac4b1835907a908be561806f10de0f8c1d58987088e1eec33d8873106208bc1e9855796ee345a1e9c3ab12ce24a44b080710bfa12c41e9861505e21064330422f875621cc418883703b2345c2b6892b00e20f4c2ab822e9257261c495892f1a3a29bc7764837930e259c4b088fb14de325a418c987075620bc41a88311a2e17f42b685c71a4e14b23ddc80d10ce21dc3c9c0711a2e15b47104447888e19ec2f787930f7601c43fcc3d50f9b18341ce860a8f773684494479390e620bc4188d170ada14c43c98e4b103d1e4e0f187118536339233dc931106e25a403881d91a2e0f4c117856d0aaf106413385ca888f219c43b84e31db501be25f898707c601bc6ab84470f921e5c2ab8ac30fe5155e0ec835d0aae200428385d709c2112c3fd85d3891a369a2abc5090a76141c3fd85d70e22112a223cac307c612fc0378d57130e0eac2e98d57075619ec3c9844712821fe43fb88730dc61fc2223c7c50f9a155c27181d9088e0a6c6c74793930e0eac3c989410ff21eec3fb887314de1fc464bc3bf0bfa0d3c29687c78ada1ec23c9c98707561f2c3e287cd14de345c43983bf0ada1f1c1a78d1c8cf70eac3c687930cf6325a2e9c4bf0ba636326d8c7c51b43076472645d39b4225043fc88730ba61c443f84da18f8a076453c85d308923a0a6c6c4bf0f1a33ec3c94d5787561eac3c587a51aae3c6443987a29aaf0eac6ab87a49ab7178c76b4d578f361e844a0c35d1c3a0f5411586d080df0f8c0378ba312813346038835707a925061d58ac3102912b614884ac80df01bc4378107096238f41794557875633444398a79128a155c4a04d27869e200a668ca79128d01be0378ac390b22b0a439c4e50aee154a037c86f130e0eac03784b105e20bcc17b85e30bce33444398cfb86ba325a668c89f113a3a7c2fb88971d6a347264bcd170ada33ec1e84c118c2a302e0f885c880df21bc4c382db075612c417882f305ee178c2f38c0b10e601bc70e4c0b913e17bc74f88971816188a5bbc56d1c9521ce4398b771a2e302e2b6852c80df0d7468b824b07aa1b44038806f038e363472846818d020772437c3e314de0efc012885590aa087240ac815113221bc1ae807107a9301e13385c897fb15b46e14be184ce08d21f1c3e3174b0a1c11a4b938aee1ec2307c0cd010d174e30685d30bde183c64b844b0a021fe25bbc86b10da2db62bb8d168aaf369c2468aba87c712f41f18287095a155a561c3bf14df1014382c4110b8d1b5617b83208ba3)))) (q (q (ReplayFast.packedGroup 6 0xdc2618954806f069c0b784c5126e20f448289970df61bdc0ae82db097e25fc1d78269085e1bfc445829b1c9a0acc11380a7006d09a6217826911160a6c15981050ec909a619082f705fe1b744ce813f09462da20d3c1a7108209a46d0888e84d30b4c0d3876912120ad44d384c5127612fc4c0826909862562134c42f06ba282c22881371d8d069e0d384c5097e05bc64e85ff04d220e44148637105a176c505426984d20eb43688c9703b2220a1d6cda110d109a66638874834f131425f84c305a60ad40d3883910521c7c416849106e5069e0d38269192e1d2c1ad8491141509a60d388f912be249c1d782ff1c3a0c841138c9e834f240437a86f312662614668875f12a225042fb8625075a3b1c19080c1034e09a47a84cd185fe2612663cda11059328e0ec89f485a717fc1698614993f0d647414c9d8bfe125c3094c97875e2502636c1130575313e2ff85d2980f041455d4c0585ee39f25fece9b0941185e16b86169727138c2aa4b7799f2105c5b44a3d80b636124d1c3af1a2d1fce0828a78889f04140ec844e89d3041475542b585aa3c2a158c485090e104c26e416f897e0ad40b787f31dce123415884c3110613a443a4961815610920b7c2a1147a05bc15e46f189d61bc243bc43b12e51bfe15086fe8fab103c1e046ff85aa0ae2256c09d11550ad626282b5095a0a8453784c30dfe25644af87d510ee255a37fc2b513462ddc4b089a50dfe24ea5bbcdd11305268e4d189aa92c3130c15a84ad0542258409f8b6d1ba224f243bc4eb0c0a17ac21d8b76856b131415a82b110ee21a215ac2b109860f1c15a8877854229bc261896110ee2ddc21d85ff10ee17aa537c1110579174e16a8614856b2254447887511060d5c1d78a0b0ba60ad2498c2d71c690ac615682b0925715c43d848ab85e6394c17743d584da16fa158c8ab0fe63b9c24684c5098612fc51e813f125624c414d82b30562144c1a983d5020a282c3af43d5905a254453783af04560f52498c92709d224ca495c95909d22602455ca3d0fe6130c0a784c5126222ac09f892b05360acc082875e925717fc2ed892a9263256414d8eb10ed124ae2178c9d089a04143a548ab92a2249c4af83af10e63c644ab47f3897e12b233dc40f077d19e6101855489d3144c1a98a0a89cf22ac33c41438cf63b0201bce4d006e0a6c01684e91946177464e818709ce03840a1463d8c7a21a2256c4c5095a130c49587f310e221fc69588889143180c40a47f3895a130c49584368c7b34ac44144ad898a130c256863d0aa624f44a98983134a22841ab8ca30fe61324772463d898618f236ac3530a2518f6493895d12a225642f983af0c1a1b5430544ad898612b40ae863c8dff123c695463d85b6154c49e89ab0e061bfc4a98983134a2e4c14d83570bee328c2ee83af07aa24c40c384e909ce00cc07f8143828619cc31e44ad924e25744af895112b20ebc2f984ac8dab0e7436a4b93927a254c4c18c9d134925864b084a1002e00945bbc36d0a1d2db62178c9c960f005c012836c958701040fd4a6f924e25444ac84a7875e129a51ec9610a190f461d783d09347261449f848f141524fe1ab893e92d712443b649698bee188a450c9a112a62c1c4d24877829605240a784f109de331c450887692c3179c27884a092a7260c217895c926311444ae492b9126123c43a492990660bb21ebc06d07ad23ee207841107a52376272856f0aa9231e2a585411149228626e8f469133152c4484887892e3b9a442c83305dd21ee219897290ef20cc013814b09411fce3f9898290670a9c1548026905f336c1e088dd0915207e455881486630c241984679861233cc17881af84be18ba085c10b0cf206ba40ac3090c6120461a083be8ff30a9c27885ea8fe726a449e83af1acd1f5627285771cb634223e8c1b506651f361d788728f9302d4627479d89e213ac77f46d587460f422ecc5d9056119d617782f304ba05ca338ca0b132119862b685be8b8309b42e046338daa386230fc4971b4d156627b85ea89430bcc67082ee803f128440a84c1003d155e1d1839d072231b226fc5e705d9128625d801e8893152475744458a92182a171c4f10a19059e0808166855f18142f5406f808e0dba00fc06f0fe620bc157801f10f6258c1718da11065007e03787f309be24a425084df08921314157806f19b60eac53783c5069e007c68e856d1a2e1e743e8401f94de007c1d5881f0ada155c5b48599062211122abcd1712d223ec5c9896089430abc224806f10ee336c1d58a6f078a0d3c25089a31a391286157844909be01bc1718a6f10ee181c1d588790aae1984250455787562db444044df80de0f0422480ab0786336c64f444980de1fcc22444ad9c6e1f341e883a3062d1126157806f089225741d58cdb095a345c2b685f30c0a18342468886895b28f44ab4449855e25521f1c3590a050abe03787f3055e01bc00f83e316d21af418783110782111625680ae87c701bc1578ee50892137c4cb83e3138635dc4c843e380de0abc22484451dca137c66d83e3078a0d3426286030902123471981070fd1137e44c88a111511126224806f0fe512b61498c048893112403782af088a0b8c1f18ee5075612842b684c51a2e2e8c3e444a1878a009400f86330c5a0c3c18885e3043a02bc262895305e5112615783ab0faa) (q (ReplayFast.packedGroup 6 0x3792418c7371eca0b5439386e30e7e3b9c78c87650c0220c42b6862f0c5a0684189826108d214c2418c8310e3e0be41908b9384ce2e4a7b2cf651ecd3da6184832e9ecf3c2c3b64ebf8ada3afa7b2cf190eca11442ad876a8a5b166c2964dcf802e373a7b1c41d18f53d86021808c9ebf07646a14f5d9dce11a468e445180261142737c0cf03711bc637883d29c13105c7374db58b360f4a6b6c60309b618c2691c19b1b691c06300859b0a5d09c605e823f038e00bc11382710e0207725c3c31f0486348a5c0cd6d1ad5042e1e98de319f1022606f817f021500f601e808885bf0c0414f82de960b15c42aa466b842a0bc417685e701ee19ac2b54aa989e638220b2c165170e2aa248dc5891c2505960b28aa89173246c18088b89603158410e4ab9816a16ac20b8630955b39a43184163955a058c0af8ab8955b2ab40b28b8095e72bcc54a4af795362bdc0b08b0495e32bc40b08afe95e72c040b08af295532ad40af8aa8970f058c5be4af996122a7c0b08af896c705940b18b86883700d4116841b14091b4e369813b025e2d8a7adc021022d3d664a081169eaf074410d4b3996820e3c59c4f55881e3be27a8c49b02a93d360e88ce69adb35b41384811880a20427a5c0151e95026612280988d27071c11386929e97008c1b74f47804a008c15583449e8704a454747fd8a8e1ff279fc03f0239002e0058f3d801e333279bc90f0fde06ac3b74f358cce06b2799c1ed015d3cae27a837d0a653ca6301862d09a63c9e20783bc9e2b17a42f18484938b1c7c249882c8f7313cc297416f8f723c543c8816f0fd63c9c3f68317138a15143f38f190fc93c9e37182d70c2a1f9c2f185df19b214343cf87e503b214e45f4416f8c3a3c943f2829102dd3c961488f190b9e17242868513081613b42d88a3f04c607ec78dc04103813b0e17b8ec29e2f0bc4199818f1ce53c561418f150fca05be78b816f0fd93c5e00986e305ae1f9c197833505ee064c5ca87eb0b9e17241328e729e2b0a0c11a8f130fda0c5c28684eb0a861f9a789c6e305ae34ea442c28b0665015e02b888501e2009a10bc217041a00da787c21f0436074c2b24f0981a6265a1eec0cd080a0f74043801907793c0627685669def162c2e44ef18b16159a776c4f31c513bae1c48c7a9dc310e4269848a9db704ac0948a249d970a7c17c82c897272e4c10182349d6b162c71f4eb385161722758ce29042a137a502c0b71409079e02881e686ef014c1bb46f18bfa1bc2754c68b0c92017c00181e89d37019c68d4e8f850e080213cc28904f202ba745c06313d13a260238ce302313a162fd862d04ca2da2228c4511a0d0db6023836c9cef0a9415d4bdb87922f6a739c0d71a9906be317825f035e0bc407b81549c5f165c717444d885e040c2264e71865e39be12c8e889cd30c3418580ae8f1b1e342e34bc5891e25623cec07b178916b604f80a10b59031e06385130a1a17942f385df09de29bc15e8f1b021a1e743ea40c7898a031a374c9ff0dd1398e0fa86ae9cb70dfc2c9842c9caf17842f180fa9b1f0d9c28940c79b1e0a1c289850d0476179c2ef80450986380a044c0c70111394e27783610a15390672085129b1f130c6c746458cde19126c7cd8f0a25394629385ea9c8f02b41318e1c9c7b10142124d8f9c7a389c78c8d8e9c7b38f4720c36d09de143271ec27f1c7638f400b80411e3207bc16c81fc9c7b0a444d3809f013a06d418d83329c77389c01b498586d22612719c047023934ae69589249c43064c0bc4e1d884a172a708c43b06a128664b084dc910721d45058882940f08e411d827b044527a65038a17143227a2706c227064138262c48566987b181461e4deb93ae20a26e8c4dd0b4e36d60d082ee9b67094c12c85669b63094c10d4961813a25826c7c9a71b1b28fc2e44d858332056a6c1c341004d35de24788c49acf0a2c11d48a99152205a1a6c34d0779358e13285b09abf104c1c04d578bee391a695c2f911dd1ac63588a169a4f380477e85ca9a0310f407d49a78b9e269c2e4498185fe260267dc33f16d5338617d8cd1853a3a72454c85b040a22a2663c56b0b1e086a64fc50d0bce13bc27882bd192f04340134b6b85460a94013498586c22612239c0ab0701119e23984670bd528fe04f80a10b61269e2058424932f10242124985822625fa4c0c301117925ae4b5895c92ff3b3c15e82a3004d2546475857711cd029e05389aa8e770be439d48b3860222ca4a0c0ed01de17aa49dc0a1015606fa480c1c9147d210620e85c2907301ec11b4307897e131410a84ed0ad6159c2088b6b07790c161828306905f01ec14482369053181429747d5890e37d424046ff813e027418c46fb8a7a271a37bc25706311bce42781d911591b4617f8e7c8c6f0c440a482ee8c4b0c3c2cc862e835f0c3c0d782ec8c2f123c4aa461189ca15522f7c7d5105d176e1be852c8aa718142f584a389ea18420b7c5ef088900de2618036814f257c249876e806f029c0b780370923154c4aa4037814e05bc01b899a814f112401b895d097e00dc26280a688a3164477285c91bc6171a1d6c56d17250b4e26c862c84d3080c0d3c56d0aa9029e4d289831086325c49e4037834e05bc01b80a70c2e2552053c4bf034e05bc01b899712fe10bc053888b05363b043718994814f0b4c01bc1a702de) (ReplayFast.packedGroup 6 0x3982072c24f01a61aac54a840701ca320c0eec519153d039602a86870d1634e431f8669024a0b0c00080e51cce2a440cc8e6d150e02bc545825703ba2a32641cf03150d1aae069824f0a3a1aac74a8337152e2a4c20283d908491aae35486ab0cd21a34092800d801a07a261bc0551b0130361208247151a35fc5454a3582fe28d2604c46d15352e6e28d8a9e97332cec1674b75951a2dce0fa8a8e96a3146c0f44b45871a2a7a59dc38f0706274c6d28a9295ff089c1394aed870e2a4a553c0691a5d2a8e5458e61150528d62368a8090230f64408421f80aa034c65f40098b6e146412081c300d2019c0048a8b150633540f482e904ba0894347821f0d46153c2c041c384820144666865d1a22070c0e486b5044a2a2c2c08e5f19ce153c17284a09463103402d8e6d1516072466a8227150d28be5408a1988f62a724e2c2c31501267648b8a8e872311b454d8391153d25ae132862b1406358a48bc917150a366c07980f11506061c0c28a9d152233742368dc5152a2a6c1c582ce922f05f44f38a8291ff007454a46bf84a20fdc1c0847b0a2a2a74310818d0b0a133433f86be8b6b16d42db8a99151a095c36143378a3a0cdc200837883bb071c11381dd1a9e081a2e6c0af1c5e37f420485cc91c725ac24784950ea11bf62948263082a1bf41c048cb886639c20b2c16515d922e645c82f911d122de48b82f911c521ae17f8301116d207617f88b8903311bc23285ea901b206417f82f910391d1e23a847903991cee39d874682672efc50b8133168d1f4e00b81ee8f73260469547ab860222d23d1c0bb1a891e3e3c7822b044e2a9a3c7caa304522d423c5c9c510851c761bb875c8e3311fc2f547078e0e1c643c781050f151c66080810310191c1e38e8707020e1c623c9ce7f16651cce3998b3b079a2a62399c3cf07922a5a387c10510d501ce03989b08bab17f42c487b889ab0bcc0cc82ec889f1c3c3e981050f450dde66b87330f5505be1aa85ff11fe17242ea816f037b034c0fd416f86aa10242358997097a13740cd817b0bfe23fc2e485d50c2611b436b89f304760f941e38e270b1215b426a8793119606f42348615091a132450c81c1142a0b540148377089e3cdc4f1816e889f113c5cc8b4505862e6a227c44f133a14f4280879502c62bfa227c7b1089d0dde5178377174128be79b89e3089d0dde5d98abf17aa0ddc5d34a198bfe23fc2e485d503f527ce06683e9132d23fe23583550812171406c8997097a0f6c26e85650ad2179c27d8d23050e36c22c7cb4d1e462e9a26ac46b06aa17fc30984630812004c26a85c91d6603646768281132e0f6c2b285690bce348c78744d58bfe10242c785c511fe135425584bd1ade0ccc18d8a03095227ca501c5e70abe16a24f9c5eb05ca15aa47fccaf0dae0cca3c9c46b193a13243c9895e9197102425f84c514311e4e4f188f8889f208439f885d089e24120b7c73f02de040c229835306b637c448245d58c26163c2c48463039a07ba0a9c0f702a5163646582f911fd0d562e78b7306aa034478d43558b8e1e4c2e7858913e60d545178b73140628d41ca838d0b1a068452784971ef20b0c518458d8b8e173c2c6879300261752501cc0913e60d545ba8395071a280a5bacc0913e60d545ba838f141130262e789f308da28ba51ac0130b8e173c4f9835516ea0e3c51a8a53052632fa51ac9f306aa2dd41c78a4b0b9e27cc1aa8b75071e07c41618a3496eb004c2e38c4d0f76330465f819f18ca2dd42e782c303e230325b9c9f306aa2dcc4fd8b3518f60e2453b4b35871e2cd25b9c5cf13e60d540fa8b73189a0e0c61f4b73870e0e3461d4a2f9cc6186a4f9c46908f2184a1aac0130b8e16343c985cf0baa0d542e7819f03422dcc62e8c4303e227ca1aac5cf145e0d525b7c399190528be06881c103ea010461b839918810d56357835514ca0e6452b846b0b8e1e4c2c6858908b23de45178f5509ba1b5c0cf8a4d058628021aac5c70b1a1e4c2c4846b06aa0e9c22c8f7918123d5426e86d7033e316c1618b6e9eab12f4713836a87bf0f7c2548f549ef3389c0f78b77802e00941b8446b8b162ddc1e984c908d52c362728ea695ef10cc1574af39e3207bc0fd4aaf85f23a72332c66515ed28de1158229161928a614385c893bf0e541aa49dd955e2bca4edc9dd1452276c11389de945308a41158a288dc3178c3704a27844e2a32362ca870a022a4a352c6c50d4a27f24eec9dd144e08b451b452d8c0213cc2964f77804a008c15545598c0215627bac4ed004608541548e291bb60bcc208815107793dce10a80a5010f08e406580869ee3134c6e1455b8ab61d9a0b7c16f0fdd35ee0e2824103d10f9e1f38d7a9edf13646fe449389261d9a3ecc7d9020a1ea27b6c127004207ba7b5c5990b913d9e70485c69ecb0dfc2414099818a0262738cefd0915387e279856696ef162c085c5c70216172240fc195031e207a198c30916ee2da41988cf89b6b0b5c70f43319ce20cc25f0c4f30b36159a418c2f9192a0c841018be08e0301ec11d455b9e321d94228876b0e02156c3b6470188a21dac78c87650a8e1c043b48f190eca3b74773849706b61d42380c8311eca0b5439386e30e7e11443b58f190eca13cc2cd8eed0e021c7c0f8826d03b22f9a418c6e30c0220c43b484f30b3636d4380862f03da))) (q (q (ReplayFast.packedGroup 6 0x6c01080031512093c1268241048e2a845488a8d1516181c54c864713f202bc61b8a8513a61aa416d883305d22a0c049821d051a2a1c57485ab153a025c07a844115020f140978a971ad619144fe40979a3e0782049ca89048e2a2c1268a910d520ba4011801b002a20cc1278aa10042157c0498a9d087a311c23e80fa81272a241238a8b049e2a842b08a97049a2a4435482e915060b6c04b809301ba12744fe8f4f0ced1aa65448241151a000c11e8647049a2a4400d80af048e2a2c0108ce705120c4a323ca89049e2a8420a8a95003600ec303c24f1542000c2058c0c8a9b18a42af85ea899718b42ef856487b3104410fc55d1d2507861c78a9482f7289c5428415036214541c0833f02f506c612080c102fe07140f4868b0d1a19fc2348a9d07ea3bd4553806b15162a5c2b08cdb0936132a0cbc2591a9903965458069044e3442061ca9f01860cfc54984691a7d030e20980550006357c2348a9b01862a2454f83a31532034c79940c381ca030c54c8413144e2a140018197047a090461b8a8c832f357c28a847b150205fc1618a9100ba2a9c74d8a8b03622a0a072c0c3153211ec54084751abe015400183f71542347c1618a91197e18ac132831b00c220ca061c47b1502030c550821f0af1030e5138a85150205fc07240038186274c0018a99013a0704020817b95260e6454f40c380062a6405fc3a7153d017605f80c3032d00ee5a28a98800700ec546800316e6274a01dc0ab013a10a42d9800313a632ac54f86c500ba2a2454381c504ce07e400189d3144e2a140608241153e0274549803b070e2a540e08019195a14540f486870d1e1a2431f86b90d3a07842a68275055a181c18e82d8814719a43604003953e0174544800301762a140c881930c8d000e6cd805d1512000c051817b15220b0c2388a8082f7064c0ce8a85025e2a02001c3d9152e01ac02e8a890d522a74580817b00062a846c0805d151201440bd80ab013a190c74882411c0e2a326a2c3a11525342e0e8822296031aa454e83fb152e0f661d08a9307b22582354c05d1512067c0d086478af22a02042c223078a0b6c6f3405d810a191c5428a2713a601745508a9f074e2a641d0839515262a542948cb48c8f36f4042812f01462a046d28a9e810b3774042824b818202f40cbca85144e274a042c6a902f602a454781f313a62a7c543804d0496065c3258a9d0c82351454882431d222a5c0428a8103222a1418f86db1a16094454582251542072c5804085951e07cc6a28a9f032e2a7435486630c8e2a140c78e6701093516354866302f606740cc8a811cce0492354c643049636f2128c2451a89092e6ee80bd1b01065e0d081950c8e2a1209dc67f0d51028e54d8e7902760644542405d8146017454f40a3880637f454e819f1cf1017602e8a8901462a040978a85032615e2051c191150a04ec6d28a9a80bb013402e817b04a2028c1258a811522065c0c88a83150a019c05d8655151e1a646b44dfd8802100c54a8def88d22a726d2c39508e22a52128c25103262a146d2812f1b7b32ec4e942519976274c12880671506063c542812f1b7909464e98a9104a237bc0978a8f150a07c40ca8a8d153e2a7405e85b70806188477a86b5072a0e841d38585152a2a4c54c8515196937be4e98a911b7a2a146978195153a100c128804f02f6343405e8ddd9afe2a326dec647153d369665d81a1153a100c0cc8a8313a602ec0518e9a8c8f35fc3238aa1151a2e064e98a91063e090c05d8a871702089c5458c9b1b370e5454a464793a602ec5488d7f151a16dc364869d0c8e36066b58a869aff07c45474d6983e22a3418f8d458b6e09d2518cd2f1ad1092e0c9819d03322a145408a83017604bc74d40a38156027405189d3011e092c1288a8b15223b640ce8199150a2a04733812f1e622a1a001c04d049e1464666865500063d4a35fc05b015e39b411e826104ae2a2c5448a8d03921afc0f480bd0d1e1a8c6ee855114622a5a697c02f150d334e06a8d90944f289c65dc1f3151d289e54f8a891a5e36946a28a9519a632ec545801900522a1c36281c9144d35166d28a93070e2a7a513cefd0a2a28cc343863f151e077c0fa8a269a5f369454f8a931a5e34fe1ce8a9a9a5f2a846978a93153e2a2428c80cf150e1b14781838707321a3c54a8a990d72101c2a684250c0e3cb2697ca9f0b6e2dd2695c3a107020cfc5494cd3882a033c02a8ed904be2a446c889c48d7f146c28c8a951a7e2a82254c2dd028d031655085b907ee031428a823d015a1afc540804f03120b0c544825b0a462a2c74c86b50b0216142a88621152e2a742548e6a95ff16e4062823d04c209745448a8b150e28cc6698afe8d7f0df435f4bc580d207247834a35951215e61618a90814f2a84200840307fa2a5454e8a9708d22a6c70f8469130e336c26084d31b4e029c2bc8bc51349014e0348529152a014c54f80b10142027404f8d2b13a6034c0678c3715322a1454683f30b7608fc1138d1103022a7451a838b153534ae29485f099eb04bc66bc1271501330611f8227170236f410345f1952a12d61ca8a9e8363016c0d844799bde2a3a0d8c2e9096a104c0d08e6d03622a5c25b85f108f2056c2b18cf48363104c0d08e6d0362320e2348a9a8d57153c11141b18162013c1f8806b0cb619f409881b1063a) (ReplayFast.packedGroup 6 0x2a240788a8300ce0b040e14085830a2a8435580f1150605f416081a9152e0614550801b000600ec05780b1011e2a24028806700a6037401180210cb6197433986b5049e2a9c2c38a8b0a9e0212160c1851542023c0ee8a88849f03c4541817d011e2a240c28aa10c3a07740478a8900a203c4541806700a6006c001803b015e02c432d8673043e2a540d48a9702762a4407a80f301ba008c5538a8b06360b6c0a3849b078a158c38c421f830a2a8400d8003007602bc058808f151203c4541806700a614742008b99150a05f470b8ae8801f003c1bc41a9830a2a8400d8003007602bc058808f151201440788a8300ce014c06e802107fa087c30e81a9152a14745cc8a8502fa196c32e8391154e19cc35a8a9d151627f412785868353087c30e818515420ff400d8003007602bc058808f151201440788a8300ce03cc0298cdd153a061c0d4421f830a2a841fe801b000600ec05780b102762a440478a8900a203c4541806701e6014c06e82c1152a337418d8a9d05b6061c69089fc830b000c09d8a9101e203d4079821f058a061450185ea830b087c01d83390b5e16cc00180f101e603d409d8a91058a061454b801b015e02c4541805301ba0c6c18c82db063a33b454682750d3619bc4fe847d15390ce600180f101e603d409d8a91058a061454b821f1a3e0b0454a41858aba15840c285ea858b087c01d813b152203d407980231ac6347c54a82c11d262a5a160c01b000600ec05780b102762a440478a8901e22a0c02980dd07f20b041c88a9c8583014403381870cb619cc18d82db13f9087e00d8003007602bc058813b1522023c544805101e22a0c03380f501e6014c011861d0c5218ac2f58a9d030e087c54b83fb0353127432d867f099d061631485a88077023c54481a9030a2a2c0e483ef01e22a0c033805300762a542098415153a2a840c381dd199900ee01d81a9030a2a2c1f780a102762a440478a8901e22a0c02984071b46102454a8aa1153a14740c38aa6835304ec548808f01e203d4001805d0d4e2a642048405097206a44e980bd01762a34542832b1a8106a6541805d1532101454b8409153a12742038aa1144e05e42988a27150a2a2402e8a99080e2a5428e87df03521d820c2c99d002a06142068405152a2a64050838f0382274a0c2c0f11506019c02983ef011e2a24028865b0ce6197c359818501ba008454b82c104460b6c4fe8a9d08260e4454a42c1952e2a841f7806700a6014432f86b30cba1ad42a78e3f0582127454e841308122a5454c851d067a160420e83b285830fbc0118015076e0ed419c83c706de2a4a0c2c3ef01ba008420a841708222a5454e8a97093a27f419e84b48277023c544805101e22a0c03380f300a6037401082f7030a04ec353868b0ce60b041f78415082e104432f8a95153a2a5c359849d13fa0cf416e86b9076d0b06345867302761a9c0788a8305ee023c54480f501e6008416085151a3e2a5423f82c5151511fe0c2805301ba008c0e482dd154e28cc0a383f90d0e126c54b8d39078a153c10542c58c8e157c15742c18036000c057868b0ce604ec35380f11506061417b808f151203d407980dd00460084362847f05822a5c4808647198a2a2c24d84a88583008c09d847f0d4e03c45418185011e2a2407980f50036000c05786c50d1619cc17b80dd00421b1c32385b11516189c16e85eb028e0b14160849e8d8f01442a7847d0bd6157c363447f82761a9c0788a8300ce014c0c2808f1512014401180f301ea006c00180af0d8a197c359868b0ce60bdc06e8021153a2c0454b849d13fa0b7454586470abe153c2f583b7067a11fc54a4b0195063a4c480c0510a9e1584363c90115151b163628a9d07fe0fec54a8a9707b30f6438c46c588f62a541f98a990d8a0fe454b46c596021084777847d0bd51a2e09d86a701e22a0c0c2808f1512014403380f501e6014c011865b0d8e2a7434583f30d3f11ec54a468b804603cc07a813b01e22a0c0c2806700a6023c54480510d4e196c00d800307de02bc3638a9d0d3e1a2c17b802115320b3c6c48a85151a0c7c13a85b30d8a2a541fc8a97160214545198a8b0ac2191a580c5ab0b5e157431385ea8d8f0ffc54a86c59a3e3bf2353c01b000602c402e80af08162a6209dc0f11506023c544801b00062a8435380b100ba02bc54c84070812101454a8a9d152e127409d46b98a9e191c545413b9d2a04ec36346a7954203c45418185011e2a24028806700a61ae4355865b0cb219fc35386c5152a1474574cf3d06f11b160788a83030a008c23d8a9d0c4213347008a988d73181428a8aa101e22a0c0c282f7011e2a2407a80f300a600842f584f30c8e2a2c55386ab81e603c42018401153a337454a464785de088a047c0f501e600840f7808f152a1676291852b0bd512d61db824f85b61aaa047ccbb096a274a029c23d0036000c029824f1542008404781ef0b3a02bc54f8647152a0e3454c80d30d530e544e94647811e191c1278aa08c8f00844f6424f849e023a322c01b01a6362a029c08f00a62a84127c2451bb909364fe8a9680a7014c20a8247952a025e205803a80a7023c11e801b0042000c057809704462a2c11f8a8d048e014c5434247852616aa04bc23d0036023c0118015004220cc21e81ef01271484728408f811e08f406e8023002a)) (q (ReplayFast.packedGroup 6 0x2a3406a801d1502000c1618a91151e0c9c0db41c3830a2a3400e8a81001e2a0c0018259012e070c1618a8515220cac06a8313029606da04bc00f1506008c010806900d62a2c04b8a968387061454682590d4e0074540818b00a6037431d812f1e8606a60fa89d2830b092c00e8a810316024454a8053028f2e6c00540978822158411181510789002e70b800b06f1003e0488a95003a2a04027805300ce060c0618a8903522a3404b824b0a2a003c54e83ff0cbe1ab4574400f801e2a840c28a910c56051c00d8003003a04fc0118015063620cc68041a9801e2a8400e8a8100ce024454a80530036000c12c86a7035202bc61b80d501b2274c5428a99025e0fcc68d41a9801e2a840488246812f003c5508091152a025c546824b003a2a040c1805300ce013c0e1865f0d6e030c54482c31522051c0078aa1027e395c01180150036000c0ee8a9d043e06a400e8a81030637fa10fc01d1502000c09f8e57001e2a84546814701862a241618a9103ba2a7400d80af0496060c0298067009e070c32f86b70cae19bc06e8023043e1874267849b093a2a5c2b083c4843f000c51f831b0ac20b6c12641dd8036008c00a80210c5625ac623831a8387007454080c315120b0c5488147001e2a8409f8091152a008c00a801b00060fbc1ff83f9015e2a7454b862b1df615840d4c31b106616a20c2c0c3151200744e24147801e2a84061813195120074540812584ca15e2007c0c315120074540818301222a54029851d0802003c16181311521003e0488a9501862a2428e801d1502037400d8003001e02c402e824b015e2a6454682c3081210145488a8f153a2a5c1938dc90d49003e0488a950802030c544851d003a2a040c18067009e014c32e865f0d1a1ab400740f584aa07ba078c091168a2a52061ca9f01222a5454781f30d51024600e8a81009e014c07a85150122030c544852915422a7c0788a8300ce060c0a3865d0c821ad40928a911afe2a342db825105fe1612092c01d1502013c04880f501862a240788a830306014c0338a9f0a522a840f6852b0a46145401180150036008400185b5188e04920a3c0f501862a240f6801b000602c402e80af080e2a62092c31b0c3a18b42c284130d4602bc058865e81e303dc07c859c8187030c4e9801d150204940c58a9d08d203c2092c0230036005400e8a8105862a4402980f50a2a02440988003151e04945468327062620cc3618a9900ba2a9c5458e611a01049600e8a81151e0b0c54880c313a603d428a805301ba092c0928329150a04bc6df8ea8824b03d40a3851f0a4a014c0488515003a2a041618a910262008c00a801b0042000c09241478496024400e8a8105862a445508009153d04c612b825d151a2a2c1258aa68187007454081470276000c07a8091003a2a045138a8502fe030c3228a9900ba145454781f5151a2a1c54f8f210012019c5508a830a4a147c67b40c38a2a095c0f6825d151a2a24545824b1789024604889d3003a2a0409880c3028f2a44161813b99762a22061c09113a60fbc07a801b0006030c0578e6d04ca029a061c0d301862a641fa8a9c826302444e98a27150a03d428a801d150200540988f4303822a6c0fa81f301a637f45468a89150e2a640d88aa0812303d400e8a810046005400d80210006024473c812f1bfa2a3c5428aa113da149428f8a8905862a441328329024b311c18940918122025407a8515003a2a0402980dd024a19a47548a890a522a8454f8dfd027503d60118381003a2a0402980dd002a008405680a107de104c206840703de2a7454b8a991512062c035805d05862a44547863b038237144e9812f150903c654d83a9153d023e54e8469010b0e9454d403b9afe2a2200ec05301ba008c07880f301ea2a0c033803b011e0074550825904ca097c1318a8d15222a2c544824b05ba01440428a9508f62a741ec8a9713fa0fec69040858076007455082631512097c54581c900a602145cd81e8810b00ec00e8aa104c62a2402880f115060994548825f15160b740e48259151a092c04780ad00ce014c06e80230d0e1a2469c866f0cb2082c0a383f90a9e021200ec03b003a2a34129825515162a240c286870352145451941a9830a1a1c01d801d151a095454482531516072447f803b003a2a3412a8a8901e22a0c12b8a9104a62a2c16e80f305ea15b466e8e19153a2a7c310851911d106160788a830076007454682571522094c54582dd04aa2a240e4808f015a014c06e80231a7219bc10581470a9e1544042c49b078a2a5a00ec085152a0074544803b015a008c0f68380810b0074544808513a601340788a8300760984548825b1516092c047809f00ce014c06e800308021974124864102ba061418e831f036e2a120c2c24b04a22a7a042c0f1150600ec00e8a8904c22a4412d8a8b05ba2a445138a85063e092c3498a86803b023c0788a8300ce021454e840303ba092c7908a86801f003c00e417d953e11c409dc3a91535021635580510496023c01d80f11506019c029865d0c821a3409d8a91010a274c5138a850d9216dc54f413b84ba2a2c0e4801d0d3d023e0788a83030e05f454e8a85144e274c042c47b152a0e4c604403b81e22a0c10f8a950076061c50c403b8036000c01d80af010a2a1416781851542334c54685b907ee02c409d8a91011e) (ReplayFast.packedGroup 6 0xe6c02f82cf0039001e00d800700772a1404a82ce800f00244e9800700722a0400d80b1025e3cc200dc097152a006c02c841300762a7202cc0591522006c02e8097152a016c00489d300060214540818b153a32fc0538aa0810b03c454c8097152a00244e984710109016600d809701f22a5200dc0f1153200244e9801b07362a4a00dc097152a0cfc04c8a8b01e22a6404b8a9500b6006c0018059070239b40578a9104be031202cc00913a6013400d824b00b22a241208097152a103454b8413153a3a4434c80f11532105455085b904ea0c74056800302462a44092861d0631049600d805915120904125800913a6013402e8097152a103454b806b0cbe1adc0788a990826133454e4123803601645448241049600244e9804d012e2a542068a9708262a74748869901e22a6420a8aa10b7209d418e86c912762a1204cc0f11532017404b8a950036016454482410012274c125804d000601a40e48aa71d32145434b86b507362a4c19f8ae71dfa0e0454b8aa1015a15442dc80990416160c18e82fb1b962a42078c05d012e2a5402d801b00b22a24120800913a6092c001840701e22a7c057825f1516048c5538515074232d4549412381e2025c54a805b080e000c0578265152203e60c4818d145d03c602c8097152a2a840788a91151200244e982c302fa2a02078c097152a101c02e800913a6000c053c6bf153d017604b8a9500b6006c02c8a890012274c125800307de00e402e89c51cf22a447368a8b01e22a6407c80a7154232d4549803100be190c54f86850a3228ca078c0f1153a01645448039138a2a4404b8a9500b60fdc65f8aa0814f000c04b8a9500b603e41f78059151200e44e28a911cda029a07cc0f1153a01645448039138a2a4404b8a9500b632fa078c059151200e44e28a91012e2a5402d800307ea100c1fd8a9915422a5c13286a080bb0fbc04b8a9500b6000c6fe8aa100ba2a741fa83fb15322a5c3508ae70b2a10a202ec09700b9037600580030246335a02cc0590187025454c405980b2096c54582631542006c125800913a62a7c2db8a870412153c2a88a971022351202cc059012e2a5202cc095153201640018d8a812f2a7c00486a8807700ec5474095953e00241d389d28077245c0c58a8080372a3400d8a9e803b33d4542401b8076006c00185190a362a8454a82591479006e00489d30036016c6cd401b80362a840048003012e030c5448531012a35f40578a8b003a095c0348a3315221a2400489d307522a6c2348dfd145a2a72061c0970012274c0018d7906fe366a04bc00913a602546cd80091a56274a04ac00913a6000c0568395152a1b0c04a401b8012274c001801b012b0e9c54c4091848a1962004cb75012a2a8402a80091532034c0018091080e02bc543813b153e16dc11e824b144e2a1428c81c503d2335434482270d3a2a2c364825d1521025602a80091532034c0018091080e02bc005826304ca2a2454882c319ad024654a800915322a7c6558aec801304ec54f800915020e3454a84710129002654f8009071a2a52004ca27150a05fc1208051153e16ec1258091012e2a6c061865d0c821b245488009154205ec54340c387ea37ba04bc3a3153d024654f8091012b0e8c54d409180d62a5c0338a8300d22a2c5138a8508d22b9c28a82c3150e2a440d8818480bb11a454a40539d1a2a0a00ec01d13a500e60058003024d007605d8a8504962a3402e8a9900062a3c1968d40803703640cb400f8026000c00782591b11003e54289d3151a006c544800f13a604bc5c08a9e801f2a144e9801b1512003c315801d0b4e2a5c1fc8a950a521d1c0f7401d800618ac0078e671506007416d831a8037003c00182c3152218ac18d82db0036399c541801d812a1b5c24d80390d81006e25586d6801f098c1328a348017008c0488a95001e2a0c07b80f900160fbc20083ff07f22a8454e8a97096e0f142ae85eb0c4e169a005c00f15060074540805301ba006c00180c3153a04940058aa1012e105c05780f115320b3c6c980d3150a2a344e9812f0c9d03c609280c3153a06a40788a8901222a5400e8a8100a604c4542817f028d04c60488b3b1529002e0488a9501e22a2428e80c3153a04940d4801d1502014c00d800b02fe2a145138d8713a60e3c54c412581e22a240488a95003a2a040928131154214741618a9104ae09745468a8b15fe28cc54c868f0d5a3a5419b8a9719522a4a098c0f1026104960788a89003a2a040a68125154105360078a8301862a7425b8a97093603c45448091152a0074540851d05863a5c548855104ba2a2a078c0f104b62a2c034805304aa2a34125801d1502013c1308a910312196433380dd029a2a1431d86c11e8607cc4e9414d944e274c078826104c6027c0618a9d001e2a0c0488a95196e0e3c0a68a991c1632ba078c0f101862a740d4801d1502006c0018a991b0e102454280af02fe034c4e9812f01862a740078a8301222a5400e8a8100a6037431d806b07122a5c54984b7195106a600d8003016201740578409153106167718d52818706140618a88830b07745428185151a024454a81c31542147400e8a8100a62a3c10f80bb0351087e0c5800a83bb0614546821f003a2a0400181dd058611e4548421f803a087c54041dd801e2a0c0a581dc843f095c2bc41dd830a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c11a44ab9e320dc2254c38716dd127e63e8c8907063232207c4b3081e0d32220c301117510fe2f58441087e009a249c92105f223b223fcbe317aa14745d3447d803a1044714447b89f6084c2b34479842a08da227ccbd1051054e0cc82e702a5103604e80ab08510de61bc81610f690e461c88cbc880b10e4242422980022c6c1148b20880302dc34843ff80ba1c4c083872e87fb28dc00043f99396274429c89be87ef18bc70486308493036421442478492091a1fac48d1d010fce1ad8ed087e3180c19f82c507010fbe5028d251a650f9e0c98d6c87c32d8c55f815f15650d5605c835487b310441de43b7828235421dac2870a26173c135823a876716dc19043b185f20b821c9c68304650dde1bb871d0fb6040444043919abe321a1bcc7ad02c30be418087c080570584015435587960fc468a41678282059a19ec33d0fb2040c080887e867b1d6c38a81070e610ce65848edb16990cde5928bb502522d72196c87102021f2a193c9090fd206ac3b4431f992607bc1318f0085f721ac45b42dd8b163dc2167c5e30bd2342a162c4d91ce90b062f385e30bd207443ab8d710a5d09d607b8158801f035c007423f871a2cd20dfc195037d04ce06c823e80ab015409940858c0a0212001c0d9000505ae3028f2a81bb05ac06e42738c063dba135c0cd07cd06be18781ae84cb103c6e842618aca15ac20a894884b709045a8425596f23102129c26b0aea16fa105ceb304160252128c6810ca1003e205800e849f0a0c11a424d8392324c176424b86aa1e32124c249138e15dc4e642498ae215cc4e14247939627442b789ce847f102c703422b8b36384a10fcf191c4e343c5d2420b88161e5c71a80d7001d08262b5856504be16ba0fbcf670b9d061622e81848307060c3c78aa483d33ddc1a441e7890e03a43ea41e1843207520eec1f7039309840f741c383320c620d8c1ab1a0506a62708eb8832f1764282418f86b6114a0c6c101020a1eda08bc07509fa33ac00b8116831339a46b68e2e80b7016c67d4185808e23541b8418380da1e3c5a7822d16ad05f600b8021023105ee1308de4829b00840128b070f4a0dc20a3c111021a128a0a2c0471bbd04ee227813b0206041c395413b8eaa040443c4133819e3b62098c6010c6104966e3863081df03bc4664123842a3dd4183898c81f3343c6b182ec81e303ac0aa40e58086183a06ec0eb031e0552018c0310121036e79b81bb177d03162c58e0a818715ac11c841107c102fe36780bf0a92150c4d740bf8d9e26ec27f86cf0df5029e012821b0442097c22140a3842a08e204dc11100a502662c5862e812f09fc7b540958516173a048c50f011f179c15e408589ea176a03ac0230032045a034c103020a1e7a02ec05d020604143d3405d8fae040443e40598926255a004c009158e2b041138ac480772d84593812b148d00e6369813280630d841b4845f12fd007610a856a8037045415e400f84ca3992006c0c10121002e39d82ff06021cd2002c3f501720f2c24e81450cee19cc35986530762001403a40098012304c1158be6801308b41148be4800f0664710400384b2171414b400180022a246bf800913a62a3400185f08003000400d809b0c0e030a001c001047e2a2c1228aa10482326c54440018036001c0008031059d0006003800900b2006c06d800b152e2a140078a9500722a044e980031512000432186630d0a2b9c28a800d0d81002e01c8a8100120ff41fd800a80032a140018a8900722a0400489d3025e016400d80db000e003c54a80b100be00740008a93196a14540518ea880072a1c01c8a810012274c0978059151a006c058809f000635ac321864b1a8e190402e8a8b0db600ec548405d8c96190432186bb00b22a34003800f152a006c0588c93193614545508a9f0b6e094413986c9063a089454886ff016618742a7857e80b3001c00d80d9153200c60078a950012274c1fa808e801f00e4540801b00120fcc20083ff15320b3c005caa1001e2a72003c00700722a0400d809f0012274c001800b025e2a3c54283290626014c0188b991529014e15082bc8063014c00380311512002c06e801b00722a0400489d3025e2a1406a8a8d151e0ca437f8a87059e02c402682d907a62a7c64d85bb01c9014e005801b00722a0400489d3025e2a14167805d1cf1002e02c800a8077071c660400b800e002c00d80b1001228c44e9400b8016000c034806b00ce2a2c54b8a8305d212c40ad4031800e00e4540801b0162027c00489d30016000c54381c5010a190c3248d470cfa2a3c04a8031151a3304545803b063a0ca4542817f0f461b2c0ae806700a500ee00489d300062a1c0e2801b0162027c00380850c861a1404a8d4700622a346608a8b03d200e4540803b1cc2079c0c18a82812b00e454080850c862a3c003801b016200244e9804d025e03745428655065200ea042ca870012274c01780391502006c058805f025e2a1405f82ce80bb11a40f04059803600e4540817f150a0b3c0c58a9d0012274c59d83a519062a52018c007151e0c9c018803b80d2019c551403180722a0400d80d5150a05fc058800913a6013479d40078012274c697803915022a440c4800913a6013400d80b1000e002c0018d0d19ea00ea00ec00913a600c400e4007800e2a1a00ec01b016200244e9800b0006) (q (ReplayFast.packedGroup 6 0x212a4dcc205106926be5718383148526761cd8bb6931b09642d54989989a291c1d08c3a9213242415f45d786b6112c2eb85028ba717f42e9455b8ab61dba4c2c2630c5d15d621c86030ae91c061468701015d06be2f18d71035e18ba4bfc2a7042225b617984d501e11b0614386c092d7080c16f494983561faa49cc37d125312643ea473d86c2196200fccc5003d0636610818d0e791f9678c8d3b04691e7e4da89ad1e8a26e23accceb12e50ffe37d811880bb0ffc02e87588d4b136c352422f845e1e7a00dc5e700351a3e72982e30a260da434747138fca25b44824523837e2912266c4eb0e250b162ef8522837f180c16240d781ae06fa1afc4ef06bd06be17284cc8187030c2b34187815206ba0a6c017029900160c38004922f30fc6218383189924260238de080fb01f45aa4901893232f247fc1150d5523a626a89888a570afc15c82a30106378404082238476088c11c4083810614ac111c27704451d261ad83590e91237e0f882348d93180436448bf86b60d6445f46c989461b2246ac4f510ed233621c85529177124418b48b9808e0afa45bc5a5057d21f61be87d890f30c4418780ae82630c44691813090d71244757483f8922182a339ce0b09b219ca21ac1eb086914ee4de853b139110d610881d4855f0abc21a469b8ae226ca157c2110d35068e18a81bb0345051e0a382ae907b0674318483389b6370a40ec07f0fc120461438ba519261d5a258c4b103f51fa640e88b88fcf19740aa47df9ada19a4705465d862235b230bca6f0cb9016602c853b0c2d1f6e1488200823f054c0cc811f05751f662f482a50fa91f5e15c82bf022219623e0c20517511a461518690801f1724197800f0b9d1ede14f85dc8f6b258433747a78cba14342f38a6e8f472e94143876999261da411d44918922150c2a5899f0f46130c3d38491076a1b6a3d6c3630a251e9e2a184910f4e10dc1ce83a30fce20fc72e89388f4f13043d1441f8516107a3d2c52b047601fc72047a38922150c02c84368f1f025c0f746578f1a269a048c65701211246248854b086e12543b5478d819a08da3b4c06303f51b164ef89fb14ae0e6453244918ed21244143823b09821b142e747699e321e342a485f3107a1e3c306839d0fca1da449b478f898212423c6c4c309211da672e83a3086d124678c854909211d9e14386b28ec33af446f46b585fe1ad2298c59306fe14c23abc5d103f51cbe223872e8e8f3c046ed873b8b3e0ef239ac94102311cbe00985ce8123143c04884ef09e21692347c5a50d1d1cae1ca838d13e11c763f381ab0ecd19ee33d801e8e3309ac2e5435f86be142a329c51306be194a389c4ef07211bee67589408db715245c246d389ba352c20485c68d9f111c0fd400f801e0cd2366c43309151b2e78785688d9310d42f546c7897e383c6cc46c5819a269a361c5890b8d1b0610882348c8b19142e345a5822a1692291c5e50a46122a2d2c10f004d04de19181370565168e2d285a3015d0abe07782ae8d7f10ec2a946bb81d6046235cc1ab1d8d022609480888d6f13cc57b46b58642099c359cb8d0f610d362c5834d013110862fd80970b9e10842e645818c0638921a6c34d0b011ab655c862e8d5710cc2a946a984ee0a1405741b7814202ac0db46a7829209e2352c4d9015d1a8e1418f0c87ef102c1f6432b86560fda1e7cbcf17b62f5a1e4c6a3079e0f2c1e48ac8879f30e41e78aca8d472b3462283cd18751a866c28d6d02b51a7e1508e2c86df3d1c1b7469b83d63c1234ccca11a2618d2239c4731a311a5e0ce848a8d2707f40fc80d103810cc616b83308d2305f415e441f86121f440c4c2730311032e065808a8027004c20f443f802610fa259c01309650fde00983f684c3004c130433180260cc2007c013001d07de00981f68417004c10544478026111a347c01312fd0536009814c81df004c07744a38026128a2a9c0130aa5051e00981468063004c018468d802633ba0c4c01303111a2e00986a08b9b004c2e64681802634da33fc013188d19f60098aac8217004c0854677802624a213cc01304f119ce0098e688cdf004c7394669802638ba32fc0131e2d19760098c9e8cb7004c6c1430580260c1232cc01316d5195e00989848cab004c419465380261e92325c0131cd9192600989f8851b004c146464780263852322c0131bc519060098d92815f004c05740278026009a21ac013086918a62c582150b0218b2313c4f910ed18862c38e288c1f097404c4607930e12e22f8c2231ae2097431745e183b2065a041c0830471176e5c985be8bb338c4305434d84ba3c3c1a68f4c8b0337b42c08ef08997004c2c585c71dee132c2b28de30bbe02622dec2871ded103e296848904550d362f0834d081e37ca2ddc19d024916e62468a0a8b6b0d7460e45af98fe31d424e8b908b53179c336856689bf085426f801c8b0f004c6ce45858b363bb22c1c30f0b4218ba2c0c4f91e4d15fe2c58e4a8af3166c771457589a612122b0c0130222325a2afc49b0779146e6358c030a36317a2aec2f91c1a32522a8c105156114ae041823a8a5315bc2de45258a8e26a211fc23f14ee3bac642451f848e31aa267c5650ad6097c7ab44cd84ba0b3a11fc6cd047e29aa20fc41f1ae912de0d58b08896b31ac6308551183112ce3fc8c46831306247348e0a8963) (ReplayFast.packedGroup 6 0xe161a080390986108c24c8384895300e43eb84a9004a27b400c86928c0f0d1c3eb44a98072131425445ad91c226fc303884889533aec254455791b20be448744a9807212a42d685568f2713e43c945ad8986031c1b586e90faa0e122abc0390952130c21183850d5e0dac13e8e270b5912a678f8038893f25ec4b88976872f1ec44864385872e155c1c28c7b071631c21cbc49f095231dc1c68c6e870b0e5c1c28c84871f294c632838f18b900ae5c58bc914a600ac56848b3868e1fea043c0870469147e05f851e891f0bec0fe848f031d1636401898112cd121e43587b9090d123e3dc848f03fb163417f88b281eb080407a81fc8a7f0bec3f489370a7d26be435824713961ec448c448791c226dc14f848693030d5c1ad894490070d641ad892e8c0f3af44db448791c23a74424437b88d2181a104c37b04110fe624383f88e0b12e440187051d25016602c860a92c706ac48649098706315a478c38d070e314a295c52b13f922fe62a8a510742319a29fc4e10a0628e41ad88bf05f223c2295c54b0a921dd21e4c3c9041f083c3e540db87122ee201cc0db0a7e0ae415089b51d1e00e42958909140514fe06d82b9136a0a8c15f81150b4a258c151853f10fb178c43e40db999226bc4de814510d6186c47183151866260406d49bd928626be66482bf007203f40a2886b05720a642f186150c3212ec46b8983121a06c43f647d581a609f230cc86b00161c8c39c8e9d0f01083e4618935036223d2076c09f03dd00e60a280ed05720afc2f485e3054a0a844da8e8f135e37844848019008608e411d820f050a250c4e381bb0072002c18a85e30bd218643ea8d5f1e29186630c89fb11c626f24e3cd1903ce02ac20683810c32238c52449bd947629424d7c2b90bd20a8c15f81150576178c2f38963135d26d613e806301a3034411d49af83ce0d1c1bd837d0411258e22d82be92873aec24c49398bfe079a49bc7e90a7a0bea365c3811dfa2b9c05686ca91b72aa427985891bd522de06985ce8fb3236c50b4793998e159234dc09d0a8b12ec1dcc15511550a5e4f38d6105dd03b615f82b9199203b42f485e305460ee414b86151bc200fc4948a43040236c455442978772242415f8de1007e00640a28cc905720a8c2f385e30bd203b414b809f013a028410d81270d3612f42a28381084609522a2c14519920c540dd87930016174c2a247938072174c24c469b89ba159c24589ed03f91516211849911c61d2c63142978a8a1a6c05682968d3702bc6d982008a8b02a414bc29704010ee615c82bf19920a8c2d284bb0bce178c2f484cf07760ee415c85e90bce178c66484cf09120afc076869b013a151234dc12709ba1b322a2c2b9054617a42f385e31992133c50289af084a095229fca2d0d250b4e301859f05a514ee4fa899a890f14ec29f854513650b86402899305c223b219ac33513510db62b7869a866b257449e899b0b6a2682162c2c50f250b461b689be84fb070401f82be828b0b440a241dd8692121a0a2c145057e34f419a81451c0a0afa0a2cc4f028a0b443eb8025194a130c45b893703ba051416884c3093206cc52081b504fa336405785e31e2a104c3ec48b785a20cd40a282d10fae32940a282d1098622dc49bc0230c0a24e2423c8e30932131451942498492211a45cc95506ae24da3b0c96306ae250a1dbc35906b6249a124c9bd0ec226d20a2c2d11d760b440a28249001d0db63fb898b076e2382124c291028b291416882bf138e295c1bf82490c0a0db478c88b9028a28fa45cca5706da0b4445c8a3e94af0db466c82a50bc617a449448b784fa22da1b6c4c105a23aec1b64a438932378400c8d5f070228c6518848486db0db44e3ca4504fa0b4445b40e1847e038435748b7857207f415181ee86db290c21182d114ae0df445b82d1057e0db451f48b7938e2bdc15188b694af290c2118a571e320dac11f4a5785a2271c57b86050fb2290c21182bf08ba0952525c49911c628ca522c2d10401290e1488a42917322e402d4a4385a20cd46678d6f0b9d29066cf8e77024d28fe24c839c8bdf17bc01183c281c31174744400581c20012239c50d1e3211ca51ec4950fd928ee631839b18a928de19f8cca93ff127453846ed97ba0e3c5ea4339867204d40978aea873f206411f439d873e274c1d4839d0746296a374c6e913fe3ce43764a35860a34a2519c42306d6274a3c9cc3d0d7e009a399c7330f262cc2515c461099b36e435743a5945629041138a3a873f274c1d2839f072e29da1d2ca61074a31ea239c5e50bce177c27784cd057a11cc0f34a3181563462517c02306e128b607a820093a7274c5168399073629ea516ca7307423232513c4c3098a0daa504cedb141128662d282bc940b22e41a082ba9407108c4c4474b8ed610743a548eb939e200447583b7132127f63c285470eed0aee32c82ba93f71034099868b1c2527e664889a893bf161c2b349d398fa31dc1d38a5c933b011c1b843db87b638f246dc99d1779200e1ed88028233008c00c81188d8b027c05481b8865f101c124423f8d8a08fa0eec1dd065d21162a08547108a26cc75e88da8ddb27fc37649899312274c1d383991485274e525839b187d26be0e08115057d095612a89af1706291a4e6c36308450d462f38350938f179c27a84f70577169415d49c59a5a))) (q (q (ReplayFast.packedGroup 6 0x3d622e849e816b2b9c6598564813b245417f89be80b702b4053886c8093060c09589da805707ac0f0401b80720b540a2802b017e006c03181f503e6012478f815d055a130c4718bfb15be30c460780351b2a08b40e282508093027402d8049091a09f418a80630982108c22c84370f7208ec07a88f080b7027413e804900c6016c15e8ecf0bd2178c2f382a308c2010432d823b099d016e04e8315009202fc50a84c100b61ee44fc8c6480b717cc02d409d80920a840298ecf007e1a6c0e0405b817e182a024c1fd0542014c01f81c10d7612b200dc03905aa006c2618846803700e416a802b017e051402d80b5062a09f404e801b091a13042118049086e1ee2024c38f08e2012200dc27d0982108c1ce86af08aa2b9c6598a2b0036159204ec2b7022a043c04e84c108ba108c11f846f10320d2427d8efe816b016c0a2803905aa00ac02982a1017e045414b810f013a117443580b50982161c211839e816b06ec05a824717c629fc5bd812f0ed9027608a84c1084613341ce405b828a00e416a821b0542145c029402b80720b540a2802b03ea07cc02d84c3013a0c5403188e30932068c15e86e1196213141b584b505320bec5fd8c3115be08ec116880c83471264471815d062a018c69e8a15098a0dac25a829905f62fec5ef8c31170e2b7a02dc14500720b5401581f503e602740fe81bb062a018c767832f057a179c15186e100b611a4238816b1e5a21ac3dc802700c212ec13a848905a22aac0d1823b100a09842a384a880b717a4230804100b50cbe04e81fd1d9e00fc15b86aa83fb06ec18a88e3093207f45e38c670e260a64292409d8542014c01f8a1503820274455832f098a044c1b588e3093221ac25a432f81d60274466815480570cbc261802a85830ce450489f68533152c2a48998809331945298b2d16ce04ac3a5402b865e12ec0a2803905aa0cbc28f802b0a5601241bc842305320b0413a8459028a08fc234847106fe08d40d186a886f321ac24384bb0a4a12a214ccaf709ee13d450c40498846181435b82b708b21adc2798433097608fc13a848908d211c41be84cf034619641308079009100ae0a2803903760b5428f8315065e00ac43587b90a56108c1ce86af1b9e3d2c19f80270b4a12ec02282bd04ea0a641bc8aab044628f430c452b89820cba015c1bb062a13cc2608423073a373c7a586af067e009c302843315ee169402284bb04ea1224267822506f200ac51e84950f722aaa015c315001614ac0154379862a19941bc8c6314a20e9c633451f85420cbc57b84f709ea10362d28052873b108c1ce432f80720b540a288e3093228cc19784c50437238c24c821b062a06ec0fe88bf14a22f1c24f813516550cbe01c82d5028a238c24c8a33098a0a840298119093e0a5c37489d3065e103420381fb1156332c2ce80eb02aa2784202451791c6126451984c5093e12f44e9840d01e222aa25ac9f90b1a31da254c86b11d60db476e83590105127e08c899c891f010465587bb03810e16435885110d6273c4778f49124909f605a886b062a09f2104c3690e7907f61bc81fd0412123a1b6c9451376212448a826d10810d2e470820510910bee24c88e318cd09f63dc851e8493151c47185d712b90826081800a81eb2b9c365834b0411020e04188c281b7285c06d8bb681db0a8c07a869301da09f210dc315001614ac63340a7815a2592039c8fd0f6225f201cccc9007201cc3eb408391ea20ac7a4894a80e701cc2548083014e0ae45d282c10f45029e0a2803900e6092406384a9010621ac3dc831504360d4c04285ad06da029c76982fa86db31ac29e82fb11cd0d0e6358c5f072a2952124c6150686178c636421b804a08840a2886b062a130c28983430f7216b410d8085014e09241ad82fb0a7a315a1a1c9430c35020e27c80830aca0ae445987a285f721344e18ebd139509264ba896f0aee25f210dcc5918360d6c25a40a792a223ba041c01900460094221879313be0eec10d8db1013e3872039c0250952051418a803900e6110c435838501060d7c053835309820cfc1a182fb0a3e1d8412485170a8e14f44e0884b11ca3af44e442fb8fd214fc17d424986da0922053c4a900e600e43038385028a0c541af80250886020c053824906da30d2053c4c3004a110c04180a7028a0c543cf849f06b6315c60b853d0a8e27144e0479f828a1d8618a8c348c0f00e4261807306be0e140a285db85f607f43f4835b0a7f24dc7684517893e175c24687d4896b25d44dc88c886db0db43cf8912893f127c6748cfc870b12a40424073870a01cc1a5833f0a1e00e426181450c0e009425485170a7e0d3c18a8221096a176c1248541108a26b22edc5470a7a267a25acc5718d612d43b0835b19fa127a29fc1450a7d145e039834b0072181c2548564870b0df403943518a32145c5ff4073828a0c5401c838510d612a41a880730122313c3dc82470bb501ce01c8a2700e50d463fd82b880e701cc15c85e906a1176e24c88e318d10fe629c85da80e7313c039434f936a03d2039c0390682130c1a783ab028a0e1443584a9062a1ee42878909048e3164635807307f22fb44398501136d24261a7842c870b12a427c8565095213e41c28d1d00720d0426184231be2051418a853f11e324244788c510732316a484cc5d121231923eac939057d) (ReplayFast.packedGroup 6 0x26a222bc7bf11fa040c1c2445588da04920b1c16315e200020bbc28702ed113e4ba88351e922322167c287174a3bdc04b82ce84cb3c744f541fd856e143434785130bbe011c70141af835e07f206ec1ef0392261202ac96d036e0374177864900aa07ea130c4cb04c209941ddc5df1de1032e3c2874f0ef61d6c2da8776811b0eec48a408b819634c4045808d03f6027c3e94445904a1efc47a8903117a05040388ab282ef05dc11d408381060f8c51c84e313850d76301835d069a0a943ac434d9bea0d32221cdcf068a13f221acca11a2618ba1ddc98b0fee0ec447043b9824a064c3184169873a05a41cfc21b0ed90e7641887b2872f1efc45e8903028e340a1c9c49904e90cbe1978744870b0e1441243918722068e73e81a306450e461c98390836320144768785036224821c9c21b065d0df61be891487230c8c29a82f910350e163df88f5028e3ba20d8c1b113250b8624982e086fb246447a85b511f90de62b3856909f20ef21aec43d08ee0d366a486308673055c0cc819b0c610cbe17c87388347068c39143179c8605b405140078c06001c118856b091224a2003c2d30d52001c6b642fb9ee6010c05142df810e15ac2b380190e750b466f2862c858b0d842d24209841221ea157c3fd16150a6600d86010b3613cc14c87d70a6e0d1c115429993ae2f8213ac4d30c0615d441e812484cb162c77b85c71b620094653405b88660adc087805a84a3162c30182dd04a109862c58251869a18b2110c58b04e620cc2238ef680b704542c3897280b306ac3c8401b80b6016400d81eb9e321e8a02dc0590a1a179c30b803905aa051402c82e300b6389c110886b0f720c5407281eb0646086e0d587ec83d706ec412891f117a051c3e040e590d61db202cc0e5028a00e416a805b00b221ac3dc89a511ae2bf4418884281cb051401c82d500b60164435801b123e249445e80e5104a25ac5d240e58f722bf445e4059803601645d2820300720b540a2805b01ca235c64a890c81cb006c02c8ba50406051402d80e503d6325446c41eb828a016c00d8059174a080c0728e37192a016c0b5c4950e6d039648782df116901660a2805b00b201ce2ab82ff0f55016601c82d500b2051402d801b11b626ac46b890d1336268442184e10bee188c765855d02d50166039805b0036236c2f9843709860162039c03905aa051402d801b00e603920b5c5190a09039646d816b127a07ac51c80e482d717cc22282610c19038625d84988123258c3f6407380720b5403984c111c501ce048807309820382072c77b04a2272a070c14500720b544cd805b0f7206ec18a8499178e051c38e853d028a016c01c82d5062a176c17d409180720b5426080e480e7006c46d805b80b6006c04887a280b70a8402d861700b600dc02d84c300e5027659c89f680e700e416a88e300e5024e740845306ba24d2039c43700720b540a280910932024c2b68073013a0d6c22980fd00a502764d889bf013a3422049c05b028a12fc04882a10436014c04d810d0b0e024c2b2405b81220514070805b1c4e05aa02dc2a101f202ac02d80210a8a1a420b5c09102d610dc36d8495062e1dba130c4950ec905ae07081450ada00e416a839713550396471843681c300e40a280e10036039404882a100a605ac348845b004a008425d821b077202ac6918381090505ae126805b02d61b3a070c03900360384072c9d5142a014a070c01b0122014c0728ecf022a277c2c38c93043215940fd85a5068e0eec1498443084a0382072c05300720b540a28091054203920e9c96d03a60576250816b01e1051e3a289630f7d039610d811909320e442b28ae70906348c2d388aa81270994573848281230a8400d8093012220741ce814700a502460498091006d024e00d82a101ca0574143823b00a6018c02181fb0a4e024c29082af0e6905760a282a1003603942ca88e9012208744ec8af70d2103960a2801b0542086c0ae8287174a0e74029823b0b960834031804301ca07ec0098d23058905ae054821d09a905761308145054202440ae816b105213dc2064261828a00e416a801b054202440ae821b09320a84302853102d620a422785e509ee348c5fe844709ba05440138053007e07ea048c039003616242798c0b1051006e168803905aa051414c886b003624844e882470f61006e0a2803905aa0a64435801b05a202441308145003600e416a829910d61ee4168837c812321ac3dc837d0709006e1bc8339053221ac01c82d50036091c04889cb139e0cbc428827504062372197c54107a902460a2803905aa0a6419c837900363d144d7401b8036014c086809101360a841978ed486f30ce401c82d5053221ac1bc8789101206ac4e782d1048e272c272853510a219e413a43798672006c02982a1028a0a64435803905aa0b441238379008e0e4c1b08457081a1fe42f68608873b084413a43938d760bbc17b837d972a26ba1bcc51300350ce60a2829910d600e416a891f05a2246427289250bee15c4150862305ee0bb41018b04865f1afc25542d19e32006a14cce27003509f641888c884eb0a840a288e904ee08d2130c8ef10622492128c9190d721ffa10dc9e70ce907f60fa839283db13dc21a41eb8e2626fc763891483c325d441a88c91e9223f20d1c1ab0f3105760f680b311d100ae2b084f30055)) (q (ReplayFast.packedGroup 6 0x1b448086a500fa131a036c96d041a07b446a86010cfe010c3f08f19093200e403e86a51eca04c4057405b808e0a840038601019613cc2cd85eb085a11d42bc405580a6011e00385d300360514047805b057201540a280070036179c023808a80ab051402a808301fa21ac089806c80ab020c07e886b00b6006c003814500aa023414c87d711aa21f424681e11d02233c481883b1e922642046c86b00aa0514003801b08a2026a041c05b057d015600d800710d60514228805480b7016c00d8145072612ec02dc01b000e21ac02d82b7011a3c642288082811b006c0038433021e04542ac86c880b7001c00d845100b6022e78c886b010726a4124899a8103151c2eb405b898621ac003805b1e3202040a2801b011a0b842a382bd0546001c302886b098232442e182670be208d2040c01b000e1304207405b90d6051402ac4c301ad011e3008ee51a0e16440bd852e800f006c15a8055000e006c02386030cba09cc312872e808f001c262801b0c06016c02a82a1000e020c03e8053052e022c04983ff0102011c11d823904ee1a94356862d062202bc36c83f68127022c3018433097625cc4bf896d09fa08341a486a50d99022e25e821512d9020e4358145121a006c435800700aa014c04184bd0dba03ac6b6815481070bdc0d189a880b7001c260849908e5015600384c50036001c25e814500aa21ac076806d00b61db41ce810304f901b6036839680ab001c25e814510d624340a2886b01da03bc02a84990c06022c3b6821b11c606ec0418b9f044e2eb2045c4350c1e024a041c08b010501563c5805481df03b4003886b028a12f404d40ed8982001a070c48f03f5035e230890c8137238c23080838f7e1d1447e844d1205016e3df8745020623f202ac799106a1c8c226883a80633a142d540078062001c15c82bf0222001c076403986d6108c4718499096900c60038cc9000e00e4003803105720a8c1a740318c06001c0a2803104a2015426984390c62047c6cc89870b76122a02ac14510d600c415a82510106180c00382bf0a26143402382e30bce0b147014031800e3c2c0188145072601540a2886b00b600c4486842301fa06ec24c88e302323a243b683c304360f3c1074055800e0afa018c423097621ac02d8145000e00c40ac8054806321ac21981450062043c08a868104123d8407e86030bde0f243b6405b800e026c713886b028a3c2c1c9805a8137001c43581450976026c02d84971971016e05f836d00b6246451c88f480b7016c51c893c813713b41048df08127162c168809880b7239c3ff83b1131d01564a289b711c21fdc4c580550282129a02ac34b136d00fe20e87c2800f0b5400d860300b6024c1508053052e001c04d869f007e158407781dc807f0844179816d0471001e04982a100a60a5c003801b0c0600fc269843903fa122c4b984bb06921a4427e403f80b620440498053000e006c30182d500aa035c1ff803f1495035e744851280ab0b54435814500b6024c02982a112fe093402a896d041a001c40882970036180c347840d06921b3405f84d909b616ac07882ef05ee035c48c814708fd035e1cf83228127035c00d82d50125035e003805b0036180c07082a301ae07d42f880630465035e16a805b01ae006c07084c3059e1e9c52540e181ae0b54435805b0f4e0af471681770669035e43582d5028a035c15e80fd01c2099c045839681c3016c00385d10961035e435800705aa016c408801b0c0605142f485e7054606bc2f7850d037612c4133808b1242245448c88f51206247c0a38539075e2f62003c05b000e0a84029831705f5001e16a801b000e024e0a2808f89760e4a045c76d04360c92003c05b0036001c15b862701160adc088810d0ac2161c10988df03a9022e435805b05aa001c07e8145121a01b60b4808b00da099c11d400780b6006c16a886b028a0af42f485e7054a024c04780070ed208d2047c5e7011d024e00d805b057a179c16a886b028a130c047c2df19261d5c133890d01170e743b689630649016e00d860305aa022c150808f09a610e402d8bfd13ce0384202405b81160a84047801b05aa134c3018053052e016c24c8404811f022c150801b011e024c01b80cb83a621ec0be815c8127022c150801b0c4e024c13983bd0995024e43582d50036023c02d8e270669023e029808b811612fc16a886b028a243400d81b104a2035c04780cb01fa0b5443588e3089e024c41b40d7811612fc06b41dd8932077206bc01b03620944047835d01160b5443580cb028a180c15e85e905460a9406e86a101ae00f40fd826704fe0a4c35287df090a0bdc2468321122a23d447e83731205035e0bc83b901ae07da0d8c2d510d6032c0478145036209d4421855d11ad09d64d0853b135106c61be8920811f022c04782b70c2d032e261808b80360514237808b019609441ae84c70c06134c21c8275024a18c4245819906f5032e16a846f011621ac0a284570195022e00d808b08de12ec130814505aa21ac25d8083811a268429e808281170b5443584bb028a022c07e81b107220e120acc0bf0105022e16a801b08de21ac0a284bb057a0a8c76781590376022c301834d01ba02fc3b68445043619342c7446f8a2611bc744808f811e1432237c50d0bce1794289801b0c060fc415e845d03cd115e22b84618722) (ReplayFast.packedGroup 6 0x57c47c862304c60bdc18088dd118a080c6ad82ec8327057c47c82250356075c10e803704a60b5c49887db0f2e064c737425392be17dc152421d82be23e4007825283af23140eb8959043a094e4ae8449014908760af820795c223e20ebc1ab12be0c040038cd110e906ae0af88f90afe057c47c82250dce25740d588c5089208744aa41ab92b208140af88f908a2392c4ab856d0c21057e0cb815f118a0be4190815f118a099c136895b0b9215b40d5846b08a22564750895682bf057c0cbc86b12b9057e0af895b032e06ae35a895e832f001c43a815f12b6089423580370ea23ab43e7415f84da08940038875064a36844aa8e270ea200dc0d587ce8263350c0ec80a59c4e2552044c8f90a72065c0ed81d703b2307427086eb0dde0a6c2fc802d1d560cec07186390d2a029446282f91b9a0c8419182cb04de057c04440a584a620b416d820711ba256409880a50bce099c3308e288417257c2fa820b11f228a42b686088417082c224895c855f36d410582f7172a256a152c83f12b90a8e3398dc2825f066c09780268257126c1e240e981d204aa14cc5fb07a6379431742719bae192a131c6e312ad073e25d83bc80fb144c0e783670f5a389c26283b51e3201f41f283eb04720704003811b03760a64131805d04e209ee13d876a8533046c0dd813b04fa09c658189e5074e2c22131c20311ba046c0dd872d064e150458441cf85060fac11d41c989de142a0c1c30905160254759840b060a358c066847882e305c400388a50ffe3ab43bd4171898625bc00388a509d21dea097c5e50bce03ea095c45d1c650126435800711263274095804903e2001c0b88183025e072445386b310c107260038183025e14f42e48007113e1f1c42f41838a8e150444b412f825e226a0b8c513029a07bc13181f10b920124095814d03de098c05681c9000e389c4478c9303e207cc28684ef070205c411a85e7029a07240f782631c4e223c64982ed0a82229c40987e91cb2215a0b8c8af10c6228c2bb82ff068504ae095850d0bbe13c406e412f8a8e14f4451412b800e2234090c53d111501264358c9305ae07c40f18007114a17e409781cf102e0ccc0248121030606444f38f6d05e2027c42d827102e20c04458412185ae04ac15181f1025e0ccc06482708093001c0f981f105ae04bc0e7812b0666205c3988c9302420a6402480c9054a09c670583e704c609c40dc42a585ae0a8c09540498092074e0e982ae8533001c14c82a3800e231c15142999c16180c13180dd04e2005c7ad42718c06382c0da81b30fbe0a920b8c29f059104ae00382d7039e205c0978c9303e207cc1d283331926205c0048731063a03240b88299025609c445887df1c160f9c3018263054b0154356429996222c741138b2284e30a9415a827118320a645ac42b598460a645ad42a597d62d4c14cc30113ce0bc442d41cf9926237a097c2f703c60b1c0e481cf0a1a001c16b873106520bdc45285f9192607c40f981e3054a0b240038449114a0c7414f885b061208d440b812f0a720a8a097c299025e0e92152c2d7000e22742f9860b000e112415242a389220a8a152c543112d0a8e00388ad114a3c9429e889c853328945d08bb304e22eba14bc29705320e541c68a1e85332f4c1d38a1c84bf1a340da80ae82eb0c2414c862f102a0a8c4c6809f04be0ccc11b8175196d0a8e3568299860e03e210ec3090522392c2e782e3012e3bdc10e865e84170b5c105400f85ae0a4400742978dda2892140c65505e909f638e890684f7252448542498bf611b41248b6884eb3bf470085c68437086c1c383a11439007672185e700390986171851300822b0c579809f1c8d09462b783f88493067422a4233928e0bfc4794229832606545b4421b97960e5450d4211874e0e34526420f8a7a0022104c015145d07f604f8de883ef095c67c41ed9606287c0958b4a806300c41e9403f807e1faa0f0c33d023608a20eec801020e25d20eac835020e1e620e9c00107fa08b458b41d18f3204043914141828222220d8c061015d06be0e880868347105c2e5417d815202ac2d8417b8b162bbc04c862d0342004a0bbc04106e1023627d808c82db20bc182416998ba1474600415d8b160314419802b0625056618480f8828f008c0aa41319c461e84052411f8a920d642ec41199d0e223208ac35907ae2eaa089c7ef1d5a1dba088c74d06ae1d4a087c2e50b5104362658ef70b160a2c14082950b8e1a2c186862f1b2e178c32084d719be098207cc2150cd61be2051c0a501461e7403f80f9060a11f42f385870296390a07cc21509be0bc475884110d4d03c61db88b881df3ddc77940ed89b21aa206bc5771d41032e26988a08187162c780409b8a263c647928291012e0b8c0f780e08127071420d408f81f20a342e5408d8426030a045c681087d020e3b183af0e9d01b65738efd0ad1016e10a83bb0c5101562d0859f015d014e1028e9d1d7e1552023c1d10be100ae13d825d0469006e06c8424800f006c15a801b008e0a8400388d500aa016c01581ed0ac2014a015c007008e0a8400d88d500aa016c029802b006d015600380470542006c46a84d300aa0bcc6cc842b097a3ca202ac01b008e0a8421c897309a6001c4f3815100aa23fc480405b800e011c150801b11aa21ac02a829712da016c0f6820d0b4a)))) (q (q (ReplayFast.packedGroup 6 0x51c17840838982180c2198047010d010e3018433030606ec048804313ce13041098273022e12ec07583390bde19743128083051a173445b89e8822f12ec3f386a0808702440dd81830c06001c21984bb16fa045c0218afb098206bc2f78083177604c408081408087005c02184c10426281c32e8273051a08ea0d7c117097602440dd81830c0610cc26085ef04262eec139865d0c4a04c414685cd00f2059208bc4bb012206ec0c18603000e10cc08b85e71eb206bc15484c10bde020c5dd865d0262049c7458164835f001c0c18117097602440dd8b7d15f606bc03182c502820404197826e8283050442d42c583061c543df87b313d20be40798d49176906be0b287bf1d461eca08bc43312e612ec3018007058e130404881bb030617bc1098bbb02620ed42218117035e05941a482c4858f11440c181bb01221304109c42313f22ef2041c183037621ac0418091177507062e189a8804b009427d82130381086e29e821a835f13f400b81ae8383159c1ec856a81a3018c06881c0858b018c06d409181221db215ec4d30d8e3b82151c20b0c0619f415185a10d4906ce0d9833283a3074440b42b79d5601220f3c2b703cd0ae621c8c98856f01d408d83811abe10cc51841e783ce046a15ac0f3187909be191874483ef09640fb426d90f20bb2130c2291a81079e21981e684a708a46ec40598e3e0164410422f9da2086e4a2898b136e1f344df420b8142167c151420591f60efa0c1c00705b101f617f8d55064609bc03e417b8436082a090c58904c1007e00f867a823321ac45640e185c6144c5d28287044635c438c40d787d208ea03ec29b0f62278c7268ce50806060479040699e320b8c03e8eb3012a102c0fe89611ade087c4428da903060c6a024c049001f003c01582831e26093a015c02b009321ac449402b80921314015888d0c3e0ad2024c02b111a369c24688690092035c044835708a601a439340d78056187c44640498056223425f8205005622346d3848d0c7900ae01580490922224a024c02b01ae3c2c28a800f0092048407085411121035e015885d02422254713888f0aee094a015c02b112a217406b8f451121035e42e802b112a1d9c007402b805608bc445402b801e046444880d70bf609b4015888f0982026676f8088805709cc2c58099106600ac146817a84db0464448800f0b7a223c2728869045e0f8c445422f81ae17ec08c8891001e145417180dd01c3144c14380e08233003c08c888b045e01f4434422f8232222c20e8e270a52223a08cc119147221a208ccc1d06b6130404440d79d0e224a007c00f1c4e035c446888b0a7a138408c88930a060d6c64e808881af035c08c8893001e166c2bc84f31eb9035e0078119112608bc06b82618bfa30442ea40d781ae217444a880f0da22242117c0d70ada094c42e40d782321b8c449400f801e2244407888f0232224c11785fd0dc62174495889501ae15b4602862e81af0464449822f111e203c007889104c2222c371885d09c6035a130c00f11220464449822f0dc62174447880f1256225477386f1193a12342b683d50b820e6420e8261110508be08c8893111a17fc76b885d001e2244447856f09ca203c06bcb7f023e00dc1178534801f223c06b888d001e047c08c8893101e1b8c14f8aaf10b9081630f808881af0464449888f09ca203c007811f040a035c2aa88950ada042a007c26d0232224c01b800f056b21740448cc3091a1c9c08d81bb045e01a409e82af88a60a961d08b0884db046464e88928233124408c826d11323aba136c45111762252131c7d1066606542d14261897a21a2129c7b1112906a630188cb02d73ddc313413787020fc40e4411f826e047c78c88d302d6235c6bb8d0482d7047c00388530a260d4c09b80891c9e12345118736826f327446b843702d6327446b411f84c6001c42988d11182047c46b825311a604dc29e81a90111094e1308252823f230408f88d0826f234c24b80071caa14f4773831500e622d439b8853053604dc6334263800e214c26287af1d5a1cda130c7371d5a130c3d742538bfa184c044835b091a1cdc0038a2310a5087e1458657012908765068387141d084610887fd0fe1084629e85410fe9082e5ea8bd107122892103c42f1ee2222202ac0550c41075e08087ec803f12f400f41ab9956144a0cbc1291401057e1ca8b2e826320043f183af0f95020e041878081e3018c4138178814b0e3c1088c5b072a293a044c197040e02243e7831d0262001c43a87510376046c08084b681130294416808912ae3c64078895b08a228a43e3895e81e304c426285b3124e108c1b580f11ec502260038875063a04c4052882d02be256c044895500fa1e9449382671081057e052882d050e173c052882d1452102c0af84c5012e064e4b0870082bf02944168a29043e082c4aa41318262257c0af895708a23c644ad854712a9057e052882d0a8214f44ad8955050e01f41308e408263057c47c82ff0261057e0cb80a5105a0abc131413192d20294416856d14520ecc4ad40a58326256c09880a50a962572052c1ab0326256c0af88f904c614e40524131800e21d410e81d7118a04c40d5421d9d5e25720ebc15f11f2064c4ad81d712be098c16b85731d862e520ebc15f066223e20d5c19702be23e4373895912be17dc0c9895b0ae2) (q (ReplayFast.packedGroup 6 0x21e41468d730b9d03ce691828d0b9e27cc11d40ed8b9218bc322862c81d702544b080ca8183130c1da40b58f62278c20182ff05360c841918e4d19ca03040c080b4818b0d440b440c3850e2d946b989a680f309cc03c408b9e32042c2cc82e303de17ec7b78e45026e0184223808b037a173a030c4db0d2e35b200fc86b02e2018436a801e80c30344044401f80c2180c7b78b7108a621ac00f84bf0186282c41d40c3818621ac030860308a62dc47b7801f006e12fc0628670803f034400380c310d607740ea84e500a6282c3d9801f0fc5018600380c310d6223c40b88651416112c44482071e92165c42d801f803e0182062c29b09ca3b04029842f119d022e7b780af0cd2172412b862e80570224511802a80c3180c21c8581097e3dc455b85990332054c18987f902a2022c057844700c20312068c0d10c06114404b8e53193a03ac14985cf01a6060c10040eb84e61f7c35280af033a232c31640df804a0b0414b83a7071a065c4f740db872a0e1c52f40d181a2062414a85cf01a603161718af2818713b4285857f1d6a21642c580c309da180c06288331e5209741898367043219fa068c30b0b32382a065c0950cde3aca03ec55d1a8501ae30188a109ce0c240658037030e136c0aa886f00d500ce019807c819300cc6ea400d8066003205ac0331e41029e019864e802300cc008408d80663442043c4411245020e0cc819b16d101e6146842080ef001c0244053853a014a038cd4901e6119a036c471188101ae0ab8155002a021a033cf5f023d019643887a900e2205a00fc859003d00ce435803300ca022464e870280cb38e437a403380661c0c003800e806700cc5d18064806700cc37240658976022202dc4c30111010e08280888083390c10a82a905e20c4402a4033898612fc033806b0dea386c044402788fa08540b640238b1609cc16e80c510660de402d8270804306cc12f4005800a130c0dd4005830600142618082800b00142618021177a008c5dc838b07062efc07a8bb680472ef40118bb707322f0a011c33f00dd008601380211772374c06c823a8043001450a837508be036a002c4bb003a130c02181830376020c57d8027156a00145dc8033177600840118459176d008e55a83cd07062ef44b081fd063205545da8165046611243e540218106060c0dd8021002a008c7a582bb176e0f341c18bbd12c207f418c8bb504661124196874e8067130c02180830376060c0138005177212ec01980231e96329c5db8383177900ce26180430976020c0dd8183004e00145dc8033176e0e0c5de83db01a6036a019cdcf0cb632a402086b0800b130c0dd801d044a11c4234800509761222002cb471782062c57d80df156a01945dd83fb000a374c05880d90dfe034c5d88bb513d2090c31d400597762d1c5e0818b15f6013c55a8033000a2ef405c8355079608f403b86510cce06b403681c3066d01b618182fd11ed010e01384c3003a10cc72484bb1e96010c03c8155014e120c046806c814f39247a584c3097610cc013804300f2049a046c0a7036e0d4c1bf848910d605c404687b909be086c117408d95561fb203cc0ab12c23be403689e7010606440c1800582ca2bec5de8bc1156a2df40028bba80db120c51b84848087009c261801d0086067c0ca819b0342060c0b2808315f62efc55a8b7d176a2d1c09681611b59010e00e84bb086639241ef8dcf1e96009c261815509ba352c20980430562321c2f185651156088a021ce491e9637d2013c1830986007434181bb004e020c3ec80db019a374a013c1bb0d063d2c6e7826b008a009c19f86b1012222ec79b402584ca07b200ec4c3008600742cd84bb0a5a384c2608488803b0074021806d004a057444381830fca03aa036c01d008600940ae8887000e03b403684bb011a02d443d8079055502d627680ea80f3010c43d80b501e603247a0406d80f20094021801d00da221c301859b17c21adc279847b040608c401382b501ee25040c181bb01a227a40b2811f192a1c22076c079003a010c012815d00da221c30180ed10f603e42cd8be108f608c401380d1056a03dc4a08183037627a40b2886b0e2903e60218887003a01b4012815d00f2060c260842305a603441c0825481db13b427980eb817e060c0dd8bc301070244224871280f313044438043003a001c00b801505561adc012815d086625cc27680bf00f2099c43589f9038101e600e8043004a057421185d1110e08ec02281831311009602182a30512009403c823a804b010c00e806d041612ec26083bd04560e0400382a30512180c0128083046e1d1c341836f047d01b6003816a804b01b402182a3098212ec012820b003a180c1de802704560e04075800708661b5c2a680f3035103ae14480071c7e0dbc11d80d1019a08fa036c0430416382c6b685a104f20ccc323823a803b010c00e84c302b1007626084c3008608542c28887030612ec02d8423003a03ac31384d5024601b40aa80bf1e96245a075c04302a603e200ec043097603ac10a86031c8600741788489021e1b32075c2151b76390c17882a90622049a021c88710d6130c02140c989b603b2041c42305161e340c440438866180c0218083008e093a041c0830086180c45084d309b613640c380af00f22eaa041c0430506020c786881f037203245d540878cee) (ReplayFast.packedGroup 6 0x5ec08f8727098a1c4c7af80588097053406e81fa808f17ec30a8007001603341b5818502ee131406f804b052e1c4c08f87271ebe1c1a01cc01d0bf60264003861308a209cc011801708c604945b2828701ae2582011c1e90701005e139801d01a2026400f85fb00c2005c1468079098e008c02380970071005e00e85fb00c2026430982490916005c22880210c2a038c0fb81f5047e000c14c40e38b9e07ec2108f08802f007406885fb001611440038f4704120dc400b82ab12e611ac07140d1993a0072066cb65047e040c0fa806301e203cc02c40998dce0072034c0070216047403481fa8043073406e401f88a200742fd801f097a02640038f7100420af204cc5fb000e03bc1024069802e0372010c1e91df9007e235801d803a088408b401d800e11440b8854f09ca007400f8167034600843018165019a043c22881710bf2139421787b680430074003801f025e059c14f854f034611440b884e501a206a430180cd09a6008451c81748043001c0b384c5025a0504752401f803a008400f80d1035211440b884c1147205f2010c01f01a2048a00fc01d003e153c301843500d2048c3018f6f012e3adc725829108a2001c4718499026e02640108e450c56120204cc19f04d6144a034c01d02c2014e27480e4803f007c034801d08a205c4029815c80d3001c00e816880a7180c2728052803f0074003845102e2059c0a5829b1b4206a4068801f028604f200ec54f00d206a422881710a7a007404c41a788a2324c77885df09f603720b4c167025e3d240b440eb88a20b8c3c740cd834e18b2065c17503b205f202bcba5050e085408b820300ae06a41d685c8812b032c0758d6700c6359c26184bb0516025475981fb08160f740668c930396246c51a40eb8982087a065c4c3110a03ac36280ca81d7221405484c101d506ae78c8170835321ac4cd408b90d6022a032c86b00c9069643581d0828321ac0a0409190d602420b8c86b02e1068e43588a8834321ac379419f90d607820cec86b1005065e43589f8832b21ac292419190d6091a0c4c86b1219061e4358920830321ac497417d90d620aa0bac86b10e105ce435894c82df21ac49e416d90d61f2a0b5c86b100905a6435886482cf21ac42d416590d621fa0b0c86b1069057e435884e82bb21ac421415990d621420abc86b1351054e435894e82a321ac4d5414b90d6206a0a3c86b11d904f643588c8826b21ac3df413190d62022097c86b102d04b643587a8824f21ac4bc404190d60102091c86b100d045e43589a4821f134c007410d8976003a085c6fb1e7d00ae01586a281f312fc00740f3821603cc1cc838315b62fdc1168c2c81e703cc07c838d15ae08b45f9410b821604341c38c2717e208b456a410d985e2fe41168adc82172b64615822d17e9040e0818bd317ba0e1c5e6410382062f441c68bca82070e641c18bd481b70b040bd80db074204d40af40db8206036c24e821c81b7036c534410394b20e1c53140f997de08b456940f5941a127452c40f398520e3461240e98e52017409d8ca30e0d038e00b801909f9029625e800e80e7162c316400f800e01cc00780a480e7038c03984c51265038e03983c709860224499875f018b0d5c2a840bf860e015a055c1d90599029e3088203046a099c2a085be805b00b405a40a590d6260a04ec4c1000901ce00380490fba3ab43af406b820a04f202ac0890e160122016c5f509c200b43d88eab05fe355c1918d5501c615f42bd8129014d00460e3801080673d14019404b813a1cac79740419d5a1db201ec215047201ec03f80410296052402a403990721732008c04b002100ae01e802b003a01aa015c6e710d60c2400385810056238c02487ed0112254c5ce402b914200f41848e0b0c060cac015806b0dce21ac20f826302ea00e201ec03d0dc621ac3b6803d0c02166c317830910d60a8c0da8007034a3dc4039403d807a0b5c00382a3036a0adc43580070eda022e0eb804880e7260c08f804902ce1fb201ec073007a0b8c18f808b03fd00f601e8283040201ce06782a2807b153c18e807301163da460f820103f22fa401e89d7159e100460a408b851e0a8a039c10d1e1602fa015c631082e18ba00dc7270f36040c433400b800e022c00580a51e3201cc26884bd0035002e78c807302de002c0be8e4a801701cc0d0819b01563c6417181eb02de215400d824b02fa0d7c6c78e010b920a040798e4f091a0b8c05481ef0342067c24b850d0a2604bc1a980fd0056002c1a18453018a1d52052c6d300e5006e039824b02de109400d8d8c811f031428d4073811e07ac00382e305220a4c13f8e4f092e17fc079850d1e32389c28985e50bce13bc42a8275091603a44f3870501ea05cc17a80f9014a05e426383e500e502960478291052609fc2ff850d0bca3c642778275091603d40b985e703d60b8c713885513ce0bd428980f31a6a01ce03980a481f324ec6c840f58d7a37e45b440f383ea37ec286408f8b9e06ac047851281c3049c7a0408f8b9e0b8c04781fd15e5023e1f285ce80d30a1c07084c30f49015e03480f300ae348c78c8513174a0a1c106823b01ea068c04740f588121c0413540698bce143202bc0f305c601a478c8513050e14342f285df09de08d411d8d27041a0114245817300ad03ce28685e70bbe3dbc07986310622))) (q (q (ReplayFast.packedGroup 6 0x104025804f074200f4508404f98e612745c7404b874e0e6407a404180820e9c1cc8a5e808329d41d08c78804300842d7839b0081011e75d8018805700cc03b40279416029200cc007009200140134013811200162608c9d002606a40158547000a001c0b98359008e04640d481a1003201a2002cc9d002606a4015800500a6130c003804b009e01a2029c1a906b214040038e4d02e9012e0098c9d0056018427985891236396c04281ce808f327400981a9005600140ca402b808e00ac64e84c1032d011e64e80130352001c023804b06b2130402c404b8056106400380470096327400985090351011e64e804700260272025cc9d002606a426080cb06b23b7476881170d8605c2023c02b08323ada015c007098232740098047084600140d484c3009600aa023c4c1008d013e03c81d90091012e072804b034a0d646d08072808f011c2618c9d002606a4027835918f631340c1814500ea2d040298ec5034a2b746d0806480a7327400981150351013e64e80e5189a060c0a284c3009601d45a04047802632740d484c3009e03940a2816f01160d645a0806f18f501065cb8c8f093a322a01dc9f1167a0ea45a04013993a004c0c18145056e3274009818301ca0514261808a802b27c45a08395166d004e64e80e50082130400981970846313459380150076291c09c839500da312200acc9d0982004c0cb8423002a033c7138f1b1daa011c26183e71cdd00560318c9d01ca01042608013032e108c15f8b27177a04a45b089e702f2022a009c51308b23274009809b030606ec0488bc3177e00541d1804f830606ec0488bbc808f06443e440418986117c22d85110392177c27884eb0b4a079a01eca6d093a29d2015c15d14f2012200cc019008205aa00cc04f0032051c7af815e80330064713802a8033006401b402b8986039401581a901121fcc03b40318822157a015c01902b9009e029808880331314013802b06120bdc01e80030032130c07c81a902de06241d78d1702ae067419085b71db900ae0138031098a00aa018c0271c1600640d4803d09c609a400c81a9007a138c01382f105da04fc01885e3008e3b24318862f099215b4753805a808f009c001826705da178c1788031029200640d4803d04ee0a1435286350b4605c426280a704a205ca01ec027007a045a013c0f900ae055c2628151003206a401381170ae2268c0b74027803206a402382151c860bc42f382a1004e025c0244047827e01ec262816f008e028c08b407b80ee006404b81a880b7130c67f8180808f2db402d4019860e131405f801901f2130c0a881171e3205c40c884e50f9a19e40a985f50302011c21782f7125a1772023cd0902a5006600c80f90c06026440a40198306144c05f80f901320c1c00381170092011c03d8603046a131403f834506820bac211801880ff02fc07c8307000e045c024804700f6130c11d807f1e2101ee05080ad098a099c78c8171014e0a6c760842f09860602023c0bf01f20264183809f008e08ec13380b71e321aa417b85ab015218da023c0f90132027c18384c5008e02fc03d8427015e052400cc1970032311205bc3210311027e04f8217061e08d413682590153178c31a4099898606ac05f84c9060e045c04c83af1d9a35740934099860e045c05f84c502e615bc04c40a78d4a2c342b6856f0c66061a04cc4c5017e05cc78c80a702e1025e0a8802d0311025605c80b7163d023e3a48110809705d4080816c804329f44ff8a128033312c24e8b88802b00542608422802b001c025836903520d9400c8015004210641a98961012e0014047810c800b025400240978c0a10cc20484071901012e260804b00421814003836f1e320082025c0210c0a10cc025836109d612ca025c433000600847a58db90946154c72d8961021a012c070408f8abe246c08b84e30a0e0f4406540739cba04b2034ce83022d008664e8021139a0182010c4c3004232740308003026210641a983630182054c72e815880433274034806106c6273406080610026001c1a98073004201e609781a51d5501ce0308013000e05d4020816c8043004c0b885f50832397409a8e4b052215b40108abd0c4501a617f831d0c3a32740b88cb500c20d8c0fe896106320b8c0f7808f081604cc21280d3030607fa030c1710a7a06a202cc1750bc205f2027ce270351012e24d84dc808f126c1e040398936056a007c4b9001d00c60a7800e804710e4007402183fa1ed200fc60300c100760018030802f013c0644013818e000e00186030026173c31282930d4a18b431883110cd1004e00f801308a2324c0d380370c06037401082a701d6007417984af002d007e0098451003e178c360824c803f004c22880ed0b8a324c11a40138cba004a00ec311015233cc0cd86f88027004c3018624802f055464c80f719e1004e00e801301b207ea009c013002d007600980d3002f19a44cb8dc28007034404c801f003a17ec0058451000e09cc30982490046005c21e843b08c61a84039862d1c5604946eb822900721a64023800300d2012c0318f1b01e2016403c8707169101e60e98009027614f439440598e2609f410780588097114400e800b0bf6001c3098099049209cc011801708c618b47158dd7024a08a401c80d100e610f421d801f0d423a4c023800300d22584007804b01b6) (ReplayFast.packedGroup 6 0x56039848d002900462628010802b00140c78088802300040618005001202241ad8005011201242a880168013016c002800d006a02240368009002100360028089010e000400180570016018400687b08023301c024400b80160002007c00500a50006007801100021e1c00d8015000e1c9c71382ff0efe3a7c05a4011800a00040078007002a006c00e801f044a1b7c3ae872709fe144c78c8e2705360d4c3be878315622374760810901fe10c40088e4c803f1c9c00287250eba01f45d1811f1c761c5a00ec02b0037003c0224015801e00043b78007001e1c9c00a80330089005e0558028802b000400780070e4e1e1c3ba802d0099003e0038005005d00262468072800300140348001002e0054671834d0012043c011800f004a122a00bc01b00fe04fc04182b90062279c034801700b2122a00ac07f014a00041a98014803703e4004c00106a6002200ac48d1416004a000c0010846131400280010846029404e842901a6025c003811b00120054009835b00361ca404682a513c9006e6f88ed500390056002807f08d205ec01c80888013001404485b900fd0006002800700fe1234004802100c6025400f801b02f2004c02380a300aa0054000845306b60e6458a8b1116460d5c049403986b6144c046401b800a001c0348f3f009e148c6d74009803e00840318095021e00240bc80fd00260fd403f4009800a006c03f846312e611a408784d9003e008403180a3012a123400380690236012c01c801300760fb4779812b0142158c11d80088077001408d803f002a026c5054039800a01fc231801f003611b4003811b01f60084031809508d2012c329803f00aa005200fc01b00fe008403180a3012a01a409f89e7003e1794291848b0063043c2648cff0025007e04180690bd6013c43b8cf708c6008c15c809f007238ac6e182e9006208dc2b58042803701fc010804700c6028c03485e90bce143c02085330476013c00d83ab003e1324087803b1c161b64252800980c6028c04a804b02f2084400487908077001403f85e90bce010400f8021009e028c0318007008e01a4299823b0a1e0254246807900f6012c0bc8211007a1e5423f808901160204046401f80d238ac038848a803717a400d810f002e003a00dc02100c60fb401d802100c60fb42f380411c22013c051804700d214cc11d85e9003e006c00a404f800a001c03489411e7d006e00280fd0bce143c0318095000e01a400d82d300ee03a40bc8cf7007219542c181b08037001407e8007008603a409d805d0e52006c2da8088808701a40bc803719ee00e2020c005000e01fc01085e70a1e17a40318469002e009400783ed0076013c017808e80770014003874b005f01240208eaa804b01fc0df8024804301fc11f81bf08ca11a42918819002e0084012c34715ce028474940218042003a00bce2b00d20b9c0418084801b01dc00680a700a215dc2b9861d0ada005c01280050112010c01740178076014414d85f5059635940f2829b1c9a076c00b82b2808700141ad8088802f39ec073818b000a02240828431002d00ee14d8ce5014e014414d85770ae617d430e856d000a02241ad802f004a0b22017c06f055a01cc514848d005e114a012c2f7007600947588042814f3684028c051001a016c00284e90111014600685730aee002c713803a801b0bfc190857b0e2201446ab829b1d560bfc191817f1ab23cd4006404783e6011a051c1f5008d00be01781050051017e02f84c500ea3c6424680f9000a001c0448a0b01363a02050c52d08d215e200ecdc30816007204fc083098a3d4204ec4d90816370a04dc08f06b60d5c387409986b61542043c53d07e5013e0278c788033048400c400b80160062041c0830031010e0218086812f010c1308018812b010c1298018803b007400c409180860632046c0430e25022e021827a810b010c092407f9dce006203dc0430cd901e60218a2080eb369c00c40738c260062037c5ff003101b62fe801880d317ec00c406580861ef2030c0431209017e02181ba80b7010c3a0404d80861d0a022c0430e7d00ee021891c806b010c488402f8086202a014c0430e3500960218822802b011c0128b1f168200540f98b13161e09040e2806300020254116802f19aa096c6bd8b43166e14542a08ae719661ccc1f74015804a2c7c4f880bd009a018400a8b41000a00ec1d0847108d22ccc5728b3f1b6e0dac5bb818b0052011456183c713da2c3c0008b43045a09145af402f806a08b434386890c7e1a740ef85471a6500960218019008e2d040f88b13161e07d4003802f0c86198c3428a67168617fc00a841500ca2b941618b290c9200943938dc115ea353c0cc811f0dee184c17380598a462062017c02f008e07c458981f513e202c405d8b0300b601640348ae4805f011c0f88b13161e07d44f8802f00be00ec00a847115ca009406a805900d30b0c594406180c2019600a84710075018601d801515ca2c7c5a089f1017a01342348b3f0316018458986fd161e389c5a182450b6e100c0468225044e02cc58c406183c607ea02dc04301aa37da02cc0431b55015e003800500ae022402c84c5127d016604480490aa21dba02bc1130091014e003888106ee3aaa025c16313ba0e1c1f08af880872b8400c40418086012201ecbf317f20e0c5fb40218042)) (q (ReplayFast.packedGroup 3 0x265430e800d00920d6c2a8855a801f0124006800f09d21dc2007c00f001200b4024400f809200344d980990ef90016002800f0092004400a808880230004001800f001201240098011005a1c5a008c35b0aa20122007c005001e012404480110f8a03143864011800a005a007c0050036003c00687f100be012404480110e521c3408d808d055e01aa00dc005001e005e0448049020e003455d8011891a01d44ca400f80020014007808906b600140068089009204ec558400f800601240048011005a003a008c35b00ea12340134009800a0024044800d0092004400b8065002b041c0378014802f0124002809100da) (ReplayFast.packedGroup 2 0x1c00580490012001400780130002000c03a8019091a00340088037180e1de43b9872119c2047a008c001000a0044007400d801e0004002800d002328a45b284c50b2616540c9400d80120034007800100ea12340028019006e004c001804906b6114c08280670e490036024800d0169003e009800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25466 : (runProg 6 (evenMask 217) (s25466,get4 s25466 0) p25466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h48 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h100 h107 h110 h112 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25466 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z6757,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z7603 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z292,Z5381,Z292,Z292⟩,⟨Z1217,Z6884,Z1217,Z1217⟩,⟨(R u107 Z2236 107),(R Z7817 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3491⟩,⟨⟨Z452,(R (R Z5625 u48 48) u112 112),Z452,Z452⟩,⟨(R u27 Z1566 27),Z7075,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2576,(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R u7 Z714 7),(R (R Z5819 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),Z7299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2848,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5240 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u69 69),Z6789,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2072,Z7698,Z2072,Z2072⟩,Z3231⟩,⟨⟨(R u71 Z322 71),Z5408,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z6900,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3550⟩,⟨⟨Z493,Z5650,Z493,Z493⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7124,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,(R Z4778 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5845 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1834 36),(R (R Z7409 u82 82) u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2866,Z4946⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5294 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z6837 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z7749 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R (R Z5535 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u27 Z1352 27),(R (R Z6957 u82 82) u116 116),(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u126 (R u110 Z2391 110) 126),Z3823⟩,⟨⟨Z609,Z5738,Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z7165 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u36 Z2672 36),(R Z4832 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5863,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1921 u69 69),(R Z7450 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4990⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5347,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1172 71),(R Z6861 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),(R Z7785 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413⟩,⟨⟨(R u1 Z392 1),Z5575,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7043 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2509 57),(R Z4046 u76 76)⟩,⟨⟨Z654,Z5774,Z654,Z654⟩,⟨Z1746,(R Z7252 u28 28),Z1746,Z1746⟩,Z2761,(R Z4878 u76 76)⟩,⟨⟨(R Z888 u20 20),Z6724,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,(R Z7486 u116 116),Z1957,Z1957⟩,(R u121 Z2956 121),Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z6762 u116 116),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z7613,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z296 u69 69),Z5395,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1222,Z6888,Z1222,Z1222⟩,⟨(R u107 Z2240 107),(R Z7828 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3501⟩,⟨⟨Z460,(R (R Z5634 u48 48) u112 112),Z460,Z460⟩,⟨Z1583,(R Z7080 u116 116),Z1583,Z1583⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4738 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5825,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1822 36),(R Z7357 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2852,(R Z4903 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5261 u48 48) u112 112),Z35,Z35⟩,⟨Z1079,(R Z6795 u82 82),Z1079,Z1079⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7710 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3255⟩,⟨⟨(R u71 Z330 71),Z5413,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z6922 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u110 Z2323 110),Z3647⟩,⟨⟨Z547,Z5711,Z547,Z547⟩,⟨Z1638,Z7140,Z1638,Z1638⟩,Z2658,(R Z4793 u76 76)⟩,⟨⟨Z769,(R (R Z5850 u48 48) u112 112),Z769,Z769⟩,⟨(R u36 Z1838 36),Z7425,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2873,Z4950⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5301,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1143 7),(R Z6844 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z7759 u28 28),Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u71 Z362 71),Z5549,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z6993 u28 28),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,Z2401,Z3866⟩,⟨⟨Z628,Z5745,Z628,Z628⟩,⟨(R u65 Z1700 65),Z7195,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u36 Z2680 36),(R Z4849 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5867,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z7459 u116 116),Z1925,Z1925⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5366 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z6866,Z1184,Z1184⟩,⟨(R u107 Z2220 107),Z7793,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3427⟩,⟨⟨(R u65 Z415 65),Z5580,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z7050,Z1487,Z1487⟩,(R u57 Z2525 57),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5778,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1758,Z7265,Z1758,Z1758⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4885 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z6738 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1965 110),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u121 Z2963 121),(R (R Z5038 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5202,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,Z6774,Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z7636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3107⟩,⟨⟨(R u7 Z306 7),(R (R Z5400 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1226 84),Z6892,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u36 Z2257 36),Z3517⟩,⟨⟨Z483,Z5638,Z483,Z483⟩,⟨Z1595,(R (R Z7093 u82 82) u116 116),Z1595,Z1595⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z4747 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5833,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1826 36),(R Z7375 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2856,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5272,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z6813,Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z7728 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z334,Z5417,Z334,Z334⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6928,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u110 Z2330 110),Z3663⟩,⟨⟨Z553,Z5716,Z553,Z553⟩,⟨(R (R Z1655 u94 94) u128 128),Z7146,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2662 u116 116),(R Z4797 u76 76)⟩,⟨⟨(R Z783 u48 48),Z5855,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1893,(R Z7434 u28 28),Z1893,Z1893⟩,Z2877,Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5312,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6852,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7769,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨(R u71 Z366 71),(R (R Z5566 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1431 84),(R Z7007 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u107 Z2438 107),(R Z3974 u76 76)⟩,⟨⟨Z644,(R (R Z5761 u48 48) u112 112),Z644,Z644⟩,⟨Z1706,(R Z7204 u82 82),Z1706,Z1706⟩,Z2735,(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z854 65),Z5872,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7466 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57),Z5015⟩⟩,⟨⟨⟨Z267,Z5371,Z267,Z267⟩,⟨(R Z1203 u20 20),(R Z6872 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2224 107),(R Z7801 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3445⟩,⟨⟨(R u65 Z424 65),Z5598,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7060,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2542 121),Z4570⟩,⟨⟨Z689,Z5782,Z689,Z689⟩,⟨(R Z1762 u100 100),Z7275,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2827,(R Z4889 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z6743,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),(R Z7541 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5222,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z6784,Z1067,Z1067⟩,⟨Z2030,(R Z7658 u116 116),Z2030,Z2030⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z317 7),Z5404,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6896,Z1235,Z1235⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3545⟩,⟨⟨(R Z488 u76 76),Z5645,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1604 u91 91),Z7113,(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2620,(R Z4768 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5840 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1830 36),(R Z7398 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2860,Z4935⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5285 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z6822,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3321⟩,⟨⟨(R u7 Z338 7),Z5516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z6938,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,(R Z2347 u125 125),Z3757⟩,⟨⟨Z561,(R (R Z5733 u48 48) u112 112),Z561,Z561⟩,⟨(R u1 Z1666 1),(R Z7156 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,(R Z4824 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5859,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1903,(R Z7446 u28 28),Z1903,Z1903⟩,Z2888,(R (R Z4984 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5336,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z6857,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z2173 110),Z7775,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3385⟩,⟨⟨(R u71 Z370 71),(R (R Z5571 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1443 u76 76) u91 91),Z7017,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u107 Z2444 107),(R Z4026 u76 76)⟩,⟨⟨(R Z650 u69 69),(R (R Z5770 u48 48) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u36 Z1724 36),(R Z7236 u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4865 u76 76)⟩,⟨⟨Z882,Z6716,Z882,Z882⟩,⟨Z1951,(R Z7477 u116 116),Z1951,Z1951⟩,(R u57 Z2946 57),Z5019⟩⟩,⟨⟨⟨Z285,Z5377,Z285,Z285⟩,⟨Z1210,Z6878,Z1210,Z1210⟩,⟨(R u107 Z2232 107),Z7809,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3470⟩,⟨⟨(R u65 Z431 65),(R (R Z5610 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1554 27),(R Z7066 u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2550 121),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨(R Z699 u94 94),Z5786,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u43 43),(R Z7290 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2839,(R Z4893 u76 76)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z6749,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z7559 u82 82) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 (R u27 Z3033 27) 57),Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5053,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z6759,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z7604,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z293,(R (R Z5390 u48 48) u112 112),Z293,Z293⟩,⟨(R u84 Z1219 84),Z6885,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2237 107),Z7823,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3495⟩,⟨⟨Z453,Z5630,Z453,Z453⟩,⟨(R u27 Z1571 27),Z7077,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R u7 Z716 7),(R (R Z5821 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1819 36),Z7300,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2849,(R Z4900 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5244,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u69 69),Z6790,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z7703 u116 116),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z327 71),Z5409,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z6903 u82 82),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3613⟩,⟨⟨(R u27 Z499 27),Z5651,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7126 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2655,(R Z4782 u76 76)⟩,⟨⟨Z754,(R (R Z5847 u48 48) u112 112),Z754,Z754⟩,⟨(R u36 Z1835 36),Z7416,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2868,Z4947⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5296 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z6840 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z7752 u28 28) u116 116),Z2136,Z2136⟩,Z3351⟩,⟨⟨(R u7 Z343 7),Z5540,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u27 Z1358 27),Z6964,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u126 (R u110 Z2393 110) 126),Z3824⟩,⟨⟨Z620,Z5739,Z620,Z620⟩,⟨(R u65 Z1694 65),Z7166,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u36 Z2674 36),(R Z4835 u76 76)⟩,⟨⟨Z811,Z5864,Z811,Z811⟩,⟨(R Z1922 u69 69),(R (R Z7451 u28 28) u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5349,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1174 71),Z6863,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2216 107),Z7787,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3422⟩,⟨⟨(R u1 Z396 1),Z5576,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7046,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2512 57),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z657,Z5775,Z657,Z657⟩,⟨Z1755,(R Z7253 u28 28),Z1755,Z1755⟩,Z2764,(R Z4881 u76 76)⟩,⟨⟨Z917,Z6731,Z917,Z917⟩,⟨(R u110 Z1959 110),(R Z7488 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 Z2957 121),Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5195,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z6764,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z7616 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z297 u69 69),(R (R Z5397 u48 48) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1223,Z6889,Z1223,Z1223⟩,⟨(R u107 Z2241 107),(R Z7835 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503⟩,⟨⟨Z462,(R (R Z5635 u48 48) u112 112),Z462,Z462⟩,⟨Z1588,(R Z7083 u82 82),Z1588,Z1588⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z723 7),Z5826,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1823 36),(R Z7368 u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2853,Z4921⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z6804 u82 82) u116 116),Z1082,Z1082⟩,⟨(R (R Z2082 u100 100) u112 112),Z7713,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3257⟩,⟨⟨(R u71 Z331 71),Z5414,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u91 91),Z6923,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u110 Z2325 110),Z3649⟩,⟨⟨Z548,Z5712,Z548,Z548⟩,⟨Z1640,Z7141,Z1640,Z1640⟩,Z2659,(R Z4794 u76 76)⟩,⟨⟨Z770,(R (R Z5852 u48 48) u112 112),Z770,Z770⟩,⟨Z1871,Z7427,Z1871,Z1871⟩,Z2874,Z4951⟩⟩,⟨⟨⟨Z88,Z5304,Z88,Z88⟩,⟨(R u7 Z1145 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7760 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨(R u71 Z363 71),Z5550,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z6995 u28 28),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,(R (R Z2423 u43 43) u48 48),Z3868⟩,⟨⟨Z631,Z5748,Z631,Z631⟩,⟨(R u65 Z1701 65),Z7197,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u36 Z2683 36),(R (R (R Z4852 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z849 65),Z5868,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z7461,Z1928,Z1928⟩,(R (R Z2927 u116 116) u118 118),Z5010⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5367,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,(R Z6867 u116 116),Z1191,Z1191⟩,⟨(R u107 Z2221 107),(R Z7796 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),Z5582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z7051 u116 116),Z1490,Z1490⟩,(R u121 Z2535 121),(R (R Z4561 u48 48) u112 112)⟩,⟨⟨Z679,Z5779,Z679,Z679⟩,⟨(R Z1759 u100 100),Z7267,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4886 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z947 84),Z6739,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u110 Z1968 110),(R (R Z7537 u82 82) u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5039 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R Z6777 u116 116),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z7641 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z314 7),(R (R Z5401 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1227 84),Z6893,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2258,Z3519⟩,⟨⟨Z485,Z5639,Z485,Z485⟩,⟨(R Z1600 u91 91),Z7102,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R Z4748 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5835,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1827 36),Z7378,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2857,Z4931⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5273,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z6814,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7737 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z5511,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6930 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2332,Z3670⟩,⟨⟨Z555,(R (R Z5725 u48 48) u112 112),Z555,Z555⟩,⟨(R (R Z1656 u94 94) u128 128),Z7147,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2663 u116 116),(R Z4798 u76 76)⟩,⟨⟨Z787,Z5856,Z787,Z787⟩,⟨Z1894,(R Z7442 u116 116),Z1894,Z1894⟩,Z2878,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5333 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6854 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7771,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R u71 Z367 71),(R (R Z5567 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1433,Z7009,Z1433,Z1433⟩,(R u107 Z2439 107),(R Z3998 u76 76)⟩,⟨⟨(R Z646 u69 69),Z5764,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1712,(R (R Z7213 u82 82) u116 116),Z1712,Z1712⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4862 u76 76)⟩,⟨⟨(R u65 Z856 65),Z6713,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7469,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57),Z5016⟩⟩,⟨⟨⟨Z268,Z5372,Z268,Z268⟩,⟨(R Z1205 u20 20),Z6874,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2225 107),Z7803,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3446⟩,⟨⟨(R u65 Z427 65),Z5602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7061,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2544 121),(R (R Z4621 u48 48) u112 112)⟩,⟨⟨(R u110 Z691 110),Z5783,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1764 u100 100),(R Z7276 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2830,(R Z4890 u76 76)⟩,⟨⟨(R u84 Z1004 84),Z6744,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R (R Z7544 u82 82) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 (R u27 Z3022 27) 57),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5233,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u69 69),Z6785,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u36 Z2036 36),Z7659,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z319 71),Z5405,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6897,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2295,Z3546⟩,⟨⟨(R Z489 u76 76),Z5646,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1605 u91 91),Z7114,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2623,(R Z4771 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5841 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1831 36),(R Z7402 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2862,Z4941⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5290,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z6827 u116 116),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322⟩,⟨⟨(R u7 Z339 7),Z5518,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6939,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u126 (R u110 Z2380 110) 126),Z3800⟩,⟨⟨Z564,(R (R Z5734 u48 48) u112 112),Z564,Z564⟩,⟨(R u1 Z1668 1),Z7158,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2668,(R Z4825 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5860,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1909,(R Z7447 u28 28),Z1909,Z1909⟩,Z2897,Z4985⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5338,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z6858,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z2175 110),Z7777,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3386⟩,⟨⟨Z386,Z5572,Z386,Z386⟩,⟨Z1447,(R Z7020 u116 116),Z1447,Z1447⟩,(R u107 Z2446 107),(R Z4030 u76 76)⟩,⟨⟨(R Z651 u69 69),(R (R Z5771 u48 48) u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u36 Z1726 36),(R Z7246 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2745 u61 61) u181 181),(R Z4866 u76 76)⟩,⟨⟨Z884,(R Z6717 u82 82),Z884,Z884⟩,⟨(R u110 Z1952 110),Z7479,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z2947 57),Z5020⟩⟩,⟨⟨⟨Z287,Z5378,Z287,Z287⟩,⟨Z1212,(R Z6879 u116 116),Z1212,Z1212⟩,⟨(R u107 Z2233 107),(R Z7810 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3471⟩,⟨⟨Z436,Z5611,Z436,Z436⟩,⟨Z1557,(R Z7072 u28 28),Z1557,Z1557⟩,(R u121 Z2551 121),(R (R Z4651 u48 48) u112 112)⟩,⟨⟨Z705,Z5787,Z705,Z705⟩,⟨(R u107 Z1802 107),(R Z7292 u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2842,(R Z4896 u76 76)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z6751,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z7562 u82 82) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121),Z5047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5054,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z6760,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z7605,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z294 u69 69),Z5391,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1220 84),Z6886,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2238 107),(R Z7825 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3498⟩,⟨⟨Z456,(R (R Z5632 u48 48) u112 112),Z456,Z456⟩,⟨Z1581,Z7078,Z1581,Z1581⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R u7 Z719 7),(R (R Z5822 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1820 36),Z7303,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2850,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5245,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z6791 u116 116),Z1076,Z1076⟩,⟨(R (R Z2078 u100 100) u112 112),Z7705,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),Z5410,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),Z6905,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3644⟩,⟨⟨(R Z515 u43 43),Z5652,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7128 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2656,(R Z4783 u76 76)⟩,⟨⟨Z758,(R (R Z5848 u48 48) u112 112),Z758,Z758⟩,⟨(R u36 Z1836 36),Z7418,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2869,Z4948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5298,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z6841 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,(R Z7754 u28 28),Z2140,Z2140⟩,Z3352⟩,⟨⟨(R u7 Z344 7),(R (R Z5544 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1359 27),(R Z6980 u116 116),(R u27 Z1359 27),(R u27 Z1359 27)⟩,(R u126 (R u110 Z2394 110) 126),Z3825⟩,⟨⟨Z621,Z5741,Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z7188 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2677,(R Z4836 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5865,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),Z7454,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2914,Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z6864,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2217 107),(R Z7789 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),Z5578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z7048,Z1484,Z1484⟩,(R u57 Z2518 57),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨Z663,Z5776,Z663,Z663⟩,⟨Z1756,(R (R Z7255 u28 28) u116 116),Z1756,Z1756⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩,⟨⟨(R u27 Z932 27),Z6733,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u110 Z1961 110),(R (R Z7510 u82 82) u116 116),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2961 121),(R (R Z5036 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z6771,Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z7625 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z298 u69 69),(R (R Z5398 u48 48) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1224,Z6890,Z1224,Z1224⟩,⟨Z2242,(R Z7844 u116 116),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z472,(R (R Z5636 u48 48) u112 112),Z472,Z472⟩,⟨Z1589,(R Z7084 u82 82),Z1589,Z1589⟩,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R Z4745 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5827,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1824 36),Z7370,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2854,Z4926⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5270 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z6810,Z1088,Z1088⟩,⟨Z2083,(R Z7716 u116 116),Z2083,Z2083⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z332 71),Z5415,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z6924,Z1288,Z1288⟩,(R u110 Z2326 110),Z3651⟩,⟨⟨Z550,Z5713,Z550,Z550⟩,⟨Z1649,(R Z7143 u116 116),Z1649,Z1649⟩,(R Z2660 u116 116),(R Z4795 u76 76)⟩,⟨⟨Z779,Z5853,Z779,Z779⟩,⟨Z1874,Z7430,Z1874,Z1874⟩,Z2875,Z4966⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z6849,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7761 u28 28) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨(R u71 Z364 71),Z5562,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R Z6996 u28 28),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,(R (R Z2426 u43 43) u48 48),(R Z3895 u76 76)⟩,⟨⟨Z632,Z5750,Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z7200 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2688 u20 20),(R Z4853 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5869,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z7463,Z1931,Z1931⟩,(R (R Z2928 u118 118) u128 128),Z5011⟩⟩,⟨⟨⟨Z247,Z5368,Z247,Z247⟩,⟨Z1197,Z6869,Z1197,Z1197⟩,⟨(R u107 Z2222 107),Z7798,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),Z5584,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7058 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2538 121),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨Z683,Z5780,Z683,Z683⟩,⟨(R Z1760 u100 100),(R Z7270 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2825,(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z950 84),Z6740,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1973 u118 118),(R Z7538 u82 82),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3018,(R (R Z5040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,Z6780,Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R (R Z7650 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z315 7),(R (R Z5402 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1228,Z6894,Z1228,Z1228⟩,(R u36 Z2262 36),Z3521⟩,⟨⟨Z486,Z5641,Z486,Z486⟩,⟨(R Z1601 u91 91),(R Z7105 u116 116),(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2613,(R Z4749 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5838 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1828 36),(R Z7381 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2858,Z4932⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z6816 u116 116),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7740 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R Z5514 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6936 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2334,Z3754⟩,⟨⟨Z557,Z5730,Z557,Z557⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7150 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2664 u116 116),(R Z4813 u76 76)⟩,⟨⟨Z798,Z5857,Z798,Z798⟩,⟨Z1895,(R Z7444 u28 28),Z1895,Z1895⟩,Z2884,Z4978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z6855,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2167 110),Z7772,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3382⟩,⟨⟨(R u71 Z368 71),(R (R Z5568 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1435 84),Z7011,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u107 Z2440 107),(R Z4010 u76 76)⟩,⟨⟨(R Z647 u69 69),(R (R Z5768 u48 48) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u36 Z1713 36),Z7220,(R u36 Z1713 36),(R u36 Z1713 36)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4863 u76 76)⟩,⟨⟨(R Z859 u82 82),Z6714,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7472 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2941 57),Z5017⟩⟩,⟨⟨⟨Z269,(R (R Z5375 u48 48) u112 112),Z269,Z269⟩,⟨(R Z1207 u20 20),Z6875,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2226 107),(R Z7806 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3447⟩,⟨⟨(R u65 Z428 65),Z5606,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),Z7063,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2547 121),(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u110 Z693 110),Z5784,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1765,(R Z7285 u116 116),Z1765,Z1765⟩,Z2832,(R Z4891 u76 76)⟩,⟨⟨(R u84 Z1013 84),Z6745,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),(R Z7547 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u69 69),Z6786,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u36 Z2042 36),Z7668,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3211⟩,⟨⟨(R u71 Z320 71),Z5406,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z6898,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3547⟩,⟨⟨(R Z490 u76 76),Z5647,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1606,(R Z7116 u116 116),Z1606,Z1606⟩,Z2632,(R Z4774 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5842 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1832 36),(R Z7404 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2863,Z4942⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5292 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6831,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7744 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3323⟩,⟨⟨(R u7 Z340 7),Z5519,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6942,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u126 (R u110 Z2382 110) 126),Z3818⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5736 u48 48) u112 112),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u1 Z1672 1),Z7163,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u36 Z2669 36),(R Z4828 u76 76)⟩,⟨⟨(R Z808 u112 112),Z5861,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1919 u69 69),(R Z7448 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4986⟩⟩,⟨⟨⟨Z141,(R (R Z5345 u48 48) u112 112),Z141,Z141⟩,⟨(R u71 Z1169 71),Z6859,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z7780 u116 116),Z2177,Z2177⟩,Z3388⟩,⟨⟨Z387,Z5573,Z387,Z387⟩,⟨Z1461,(R Z7029 u116 116),Z1461,Z1461⟩,(R Z2451 u112 112),(R Z4042 u76 76)⟩,⟨⟨Z652,(R (R Z5772 u48 48) u112 112),Z652,Z652⟩,⟨Z1729,(R Z7248 u28 28),Z1729,Z1729⟩,Z2757,(R Z4867 u76 76)⟩,⟨⟨(R Z885 u20 20),Z6719,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1954,(R Z7481 u116 116),Z1954,Z1954⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨Z289,Z5379,Z289,Z289⟩,⟨(R u84 Z1213 84),(R Z6881 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2234 107),(R Z7813 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3472⟩,⟨⟨Z440,Z5615,Z440,Z440⟩,⟨(R u27 Z1558 27),Z7073,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2556,(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u7 Z707 7),Z5788,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),(R Z7297 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2843,(R Z4897 u76 76)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z6754 u28 28),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u7 Z1993 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121),Z5048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5055,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z6761,Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R Z7610 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071⟩,⟨⟨(R Z295 u69 69),Z5393,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1221 84),(R Z6887 u82 82),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2239 107),Z7827,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3500⟩,⟨⟨Z459,(R (R Z5633 u48 48) u112 112),Z459,Z459⟩,⟨Z1582,Z7079,Z1582,Z1582⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4734 u76 76)⟩,⟨⟨(R u7 Z720 7),Z5823,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1821 36),(R Z7305 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2851,(R Z4902 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5246,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1077,(R Z6794 u82 82),Z1077,Z1077⟩,⟨(R Z2080 u112 112),Z7707,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3254⟩,⟨⟨(R u71 Z329 71),Z5411,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z6906,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3645⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5710 u48 48) u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1637,(R Z7132 u28 28),Z1637,Z1637⟩,Z2657,(R (R (R Z4792 u48 48) u76 76) u112 112)⟩,⟨⟨Z764,(R (R Z5849 u48 48) u112 112),Z764,Z764⟩,⟨(R u36 Z1837 36),(R Z7421 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2872,Z4949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z6843 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R (R Z7757 u28 28) u116 116),Z2145,Z2145⟩,Z3353⟩,⟨⟨(R u71 Z361 71),Z5547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z6990 u116 116),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,(R (R u110 Z2396 110) u112 112),Z3854⟩,⟨⟨Z625,Z5742,Z625,Z625⟩,⟨(R u65 Z1698 65),(R Z7192 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u36 Z2678 36),(R Z4837 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5866,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z7457,Z1924,Z1924⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z5007⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5363,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z6865,Z1182,Z1182⟩,⟨(R u107 Z2219 107),(R Z7792 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3425⟩,⟨⟨(R u1 Z402 1),Z5579,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1485,Z7049,Z1485,Z1485⟩,(R u57 Z2524 57),Z4102⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5777,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1757,(R Z7263 u116 116),Z1757,Z1757⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨(R u27 Z935 27),Z6735,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1963,(R (R Z7520 u82 82) u116 116),Z1963,Z1963⟩,(R u121 Z2962 121),(R (R Z5037 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5201 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1053,Z6772,Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z7628 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z305 7),(R (R Z5399 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1225 84),(R Z6891 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2256 36),(R Z7846 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3506⟩,⟨⟨Z476,(R (R Z5637 u48 48) u112 112),Z476,Z476⟩,⟨Z1594,(R Z7090 u82 82),Z1594,Z1594⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z4746 u76 76)⟩,⟨⟨(R u71 Z733 71),Z5830,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),Z7372,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2855,Z4927⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6811,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z7725 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5416,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1296,Z6925,Z1296,Z1296⟩,(R u110 Z2328 110),Z3661⟩,⟨⟨Z551,Z5715,Z551,Z551⟩,⟨(R (R Z1654 u94 94) u128 128),Z7145,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2661 u116 116),(R Z4796 u76 76)⟩,⟨⟨(R Z780 u48 48),Z5854,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1879,(R Z7432 u116 116),Z1879,Z1879⟩,Z2876,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6851,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7762 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3373⟩,⟨⟨(R u71 Z365 71),Z5564,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R Z6999 u28 28) u116 116),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,(R Z2427 u43 43),(R (R Z3947 u48 48) u112 112)⟩,⟨⟨Z635,Z5752,Z635,Z635⟩,⟨(R u65 Z1704 65),(R Z7203 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2719,(R Z4857 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5871,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z7464,Z1937,Z1937⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z5014 u48 48) u112 112)⟩⟩,⟨⟨⟨Z265,Z5369,Z265,Z265⟩,⟨Z1202,Z6870,Z1202,Z1202⟩,⟨(R u107 Z2223 107),Z7799,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3443⟩,⟨⟨(R u65 Z422 65),Z5586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7059,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2541 121),(R (R Z4563 u48 48) u112 112)⟩,⟨⟨(R u110 Z685 110),Z5781,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1761 u100 100),Z7273,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2826,(R (R (R Z4888 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z969 u91 91),Z6741,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1977,(R Z7539 u82 82),Z1977,Z1977⟩,(R u57 Z3019 57),(R (R Z5041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z6783 u28 28),Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z7652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z316 7),Z5403,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1232,Z6895,Z1232,Z1232⟩,(R u107 Z2271 107),Z3524⟩,⟨⟨(R Z487 u76 76),Z5642,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1602 u91 91),Z7107,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2619,(R Z4750 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5839 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1829 36),(R Z7390 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2859,Z4933⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5276,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6818,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7741 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u7 Z337 7),Z5515,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1317,Z6937,Z1317,Z1317⟩,Z2336,Z3756⟩,⟨⟨Z559,(R (R Z5732 u48 48) u112 112),Z559,Z559⟩,⟨(R u1 Z1663 1),Z7153,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z805 u76 76),Z5858,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,(R Z7445 u28 28),Z1897,Z1897⟩,Z2885,Z4981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z6856,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z7774 u116 116),Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u71 Z369 71),(R (R Z5570 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1438 84),(R Z7014 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2443,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z649 u69 69),(R (R Z5769 u48 48) u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u36 Z1723 36),Z7227,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4864 u76 76)⟩,⟨⟨Z873,Z6715,Z873,Z873⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7475,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57),Z5018⟩⟩,⟨⟨⟨Z270,Z5376,Z270,Z270⟩,⟨(R u84 Z1209 84),(R Z6876 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2228 107),Z7808,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3449⟩,⟨⟨(R u65 Z430 65),Z5607,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z7064,Z1553,Z1553⟩,(R u121 Z2548 121),(R (R Z4649 u48 48) u112 112)⟩,⟨⟨(R u110 Z696 110),Z5785,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u36 Z1771 36),(R Z7288 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2836,(R Z4892 u76 76)⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R Z6746 u116 116),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R u7 Z1987 7),(R (R Z7550 u82 82) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u27 Z3031 27) 57),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5237,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u69 69),Z6788,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2059,(R (R Z7695 u28 28) u116 116),Z2059,Z2059⟩,Z3228⟩,⟨⟨(R u71 Z321 71),Z5407,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6899 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2313,Z3548⟩,⟨⟨(R Z492 u76 76),Z5648,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1614,Z7123,Z1614,Z1614⟩,Z2651,(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z5844 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1833 36),(R Z7407 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2865,(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5293 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z6832,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨(R u7 Z341 7),Z5532,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z6944 u116 116),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,(R u126 (R u110 Z2384 110) 126),Z3822⟩,⟨⟨Z599,(R (R Z5737 u48 48) u112 112),Z599,Z599⟩,⟨(R u65 Z1689 65),Z7164,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2671,(R (R (R Z4831 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5862,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1920 u69 69),(R Z7449 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4989⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5346,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),Z6860,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u110 Z2180 110),Z7781,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3390⟩,⟨⟨(R u1 Z389 1),Z5574,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7032 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2507,(R Z4045 u76 76)⟩,⟨⟨Z653,(R (R Z5773 u48 48) u112 112),Z653,Z653⟩,⟨Z1744,(R Z7249 u28 28),Z1744,Z1744⟩,Z2758,(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z887 u20 20),Z6720,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u110 Z1955 110),(R Z7484 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u121 Z2955 121),Z5031⟩⟩,⟨⟨⟨Z290,Z5380,Z290,Z290⟩,⟨(R u84 Z1215 84),(R Z6883 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2235 107),(R Z7815 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3489⟩,⟨⟨Z450,Z5616,Z450,Z450⟩,⟨(R u27 Z1560 27),Z7074,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2560,(R (R Z4665 u48 48) u112 112)⟩,⟨⟨(R u7 Z710 7),(R (R Z5817 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),Z7298,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2847,(R Z4898 u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6756,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1995 7),Z7598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121),Z5049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25466 ok25466)
